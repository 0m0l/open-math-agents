import OMAReductions.R_OeisA7406_conjecture_R2_H2_R1

/-! Harmonic sums at the cube of a prime. -/
open Finset

namespace OMA.CubicHarmonic

/-- A rational and a finite-ring residue with a common unit denominator. -/
private def represents (m : ℕ) (x : ℚ) (z : ZMod m) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, b ≠ 0 ∧ b.Coprime m ∧ x * b = a ∧ z * b = a

private theorem repr_zero (m : ℕ) : represents m 0 0 :=
  ⟨0,1,by decide,by simp,by simp,by simp⟩

private theorem repr_add {m : ℕ} {x y : ℚ} {z w : ZMod m}
    (hx : represents m x z) (hy : represents m y w) : represents m (x+y) (z+w) := by
  obtain ⟨a,b,hb,cb,r₁,s₁⟩ := hx
  obtain ⟨c,d,hd,cd,r₂,s₂⟩ := hy
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,cb.mul_left cd,?_,?_⟩
  · push_cast
    linear_combination (d:ℚ)*r₁+(b:ℚ)*r₂
  · push_cast
    linear_combination (d:ZMod m)*s₁+(b:ZMod m)*s₂

private theorem repr_neg {m : ℕ} {x : ℚ} {z : ZMod m}
    (hx : represents m x z) : represents m (-x) (-z) := by
  obtain ⟨a,b,hb,cb,r,s⟩ := hx
  exact ⟨-a,b,hb,cb,by simp [neg_mul,r],by simp [neg_mul,s]⟩

private theorem repr_sum {m : ℕ} {ι : Type*} (S : Finset ι) {x : ι → ℚ} {z : ι → ZMod m}
    (agree : ∀ i ∈ S, represents m (x i) (z i)) :
    represents m (∑ i ∈ S, x i) (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using repr_zero m
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact repr_add (agree a (by simp)) (ih fun i hi => agree i (by simp [hi]))

private theorem repr_canonical {m : ℕ} {x : ℚ} {z : ZMod m} (hx : represents m x z) :
    x.den.Coprime m ∧ z * x.den = x.num := by
  obtain ⟨a,b,hb,cb,r,s⟩ := hx
  have frac : x = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    exact (eq_div_iff (by exact_mod_cast hb)).mpr r
  have dvd : x.den ∣ b := by
    exact_mod_cast frac ▸ Rat.den_dvd a (b : ℤ)
  refine ⟨cb.coprime_dvd_left dvd, ?_⟩
  have canon : x * (x.den : ℚ) = x.num :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
      |>.symm
  have cross : (x.num : ℤ) * b = a * x.den := by
    exact_mod_cast (show (x.num : ℚ) * b = a * x.den by
      linear_combination (b:ℚ)*canon.symm+(x.den:ℚ)*r)
  have castCross := congrArg (fun n : ℤ => (n : ZMod m)) cross
  push_cast at castCross
  have unit : IsUnit (b : ZMod m) := (ZMod.unitOfCoprime b cb).isUnit
  apply unit.mul_left_inj.mp
  linear_combination (x.den : ZMod m)*s - castCross

private theorem repr_zero_iff {m : ℕ} {x : ℚ} {z : ZMod m} (hx : represents m x z) :
    z = 0 ↔ m ∣ x.num.natAbs := by
  obtain ⟨cop,h⟩ := repr_canonical hx
  have u : IsUnit (x.den : ZMod m) := (ZMod.unitOfCoprime x.den cop).isUnit
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h]
  simpa using (u.mul_left_inj (b := z) (c := 0)).symm

private theorem repr_inv_sq {m n : ℕ} (hn : n ≠ 0) (h : n.Coprime m) :
    represents m (1/(n:ℚ)^2) (((n:ZMod m)⁻¹)^2) := by
  have u : IsUnit (n : ZMod m) := (ZMod.unitOfCoprime n h).isUnit
  refine ⟨1,n^2,pow_ne_zero _ hn,h.pow_left _,?_,?_⟩
  · push_cast
    field_simp
  · push_cast
    rw [← mul_pow, ZMod.inv_mul_of_unit _ u, one_pow]


/-- The second-order reciprocal-square expansion is exact in any residue
ring when the displacement has cube zero. -/
theorem translate_inverse_square {M : ℕ} (x h : ZMod M) (ux : IsUnit x) (nil : h^3 = 0) :
    ((x+h)⁻¹)^2 = (x⁻¹)^2 - 2*h*(x⁻¹)^3 + 3*h^2*(x⁻¹)^4 := by
  let z := x⁻¹
  let v := h*z
  have xz : x*z=1 := ZMod.mul_inv_of_unit x ux
  have scaled : (x+h)*z=1+v := by rw [add_mul,xz]
  have nv : v^3=0 := by dsimp [v]; rw [mul_pow,nil,zero_mul]
  have one : (x+h) * (z*(1-v+v^2)) = 1 := by
    rw [← mul_assoc,scaled]
    linear_combination nv
  have inv := ZMod.inv_eq_of_mul_eq_one M _ _ one
  rw [inv]
  change (z*(1-v+v^2))^2 = z^2 - 2*h*z^3 + 3*h^2*z^4
  calc
    _ = z^2*(1-2*v+3*v^2) := by linear_combination z^2*(v-2)*nv
    _ = _ := by dsimp [v]; ring

private theorem base_cube (p j : ℕ) :
    ((j : ZMod (p^3)) * p)^3 = 0 := by
  rw [mul_pow, ← Nat.cast_pow p 3, ZMod.natCast_self, mul_zero]

private theorem negative_inv {M : ℕ} (x : ZMod M) (u : IsUnit x) : (-x)⁻¹ = -x⁻¹ :=
  ZMod.inv_eq_of_mul_eq_one M _ _ (by rw [neg_mul_neg, ZMod.mul_inv_of_unit _ u])

/-- The p³ residue of a reflected tail uses only inverse powers at the
smaller digit. This handles the full linear and quadratic correction terms. -/
theorem reflected_tail (p j s : ℕ) (hp : p.Prime) (hj : 0 < j) (hs : s < p) :
    represents (p^3)
      (∑ k ∈ Icc 1 s, 1 / ((j*p-k : ℕ) : ℚ)^2)
      (∑ k ∈ Icc 1 s, (((k : ZMod (p^3))⁻¹)^2 +
        2*(j*p:ZMod (p^3))*((k : ZMod (p^3))⁻¹)^3 +
        3*(j*p:ZMod (p^3))^2*((k : ZMod (p^3))⁻¹)^4)) := by
  apply repr_sum
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have kp : k < p := lt_of_le_of_lt hk₂ hs
  have before : k < j*p := kp.trans_le (by nlinarith)
  have kn : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk₁ kp
  have diff : ¬ p ∣ j*p-k := by
    intro d
    apply kn
    have e := Nat.dvd_sub (dvd_mul_left p j) d
    rwa [Nat.sub_sub_self before.le] at e
  have ku : IsUnit (k : ZMod (p^3)) :=
    (ZMod.unitOfCoprime k ((hp.coprime_iff_not_dvd.mpr kn).symm.pow_right 3)).isUnit
  have term := repr_inv_sq (m:=p^3) (Nat.sub_ne_zero_of_lt before)
    ((hp.coprime_iff_not_dvd.mpr diff).symm.pow_right 3)
  have shift := translate_inverse_square (-(k : ZMod (p^3))) (j*p)
    ku.neg (base_cube p j)
  rw [negative_inv _ ku] at shift
  have eqCast : ((j*p-k : ℕ) : ZMod (p^3)) = -k+j*p := by
    rw [Nat.cast_sub before.le,Nat.cast_mul]; ring
  rw [eqCast,shift] at term
  convert term using 1; ring


private theorem power_field (d : ℕ) (hd : 0 < d) {p : ℕ} [Fact p.Prime] (hp : d < p-1) :
    ∑ i ∈ Icc 1 (p-1), ((i : ZMod p)⁻¹)^d = 0 := by
  have all : ∑ i ∈ range p, ((i : ZMod p)⁻¹)^d = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have e (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
      cases p with
      | zero => omega
      | succ n => exact (Fin.cast_val_eq_self _).symm
    simp_rw [← e]
    calc
      _ = ∑ y : ZMod p, y⁻¹^d := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
      _ = ∑ y : ZMod p, y^d := Equiv.sum_comp (Equiv.inv (ZMod p)) _
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have split : range p = insert 0 (Icc 1 (p-1)) := by ext x; simp; omega
  rw [split, Finset.sum_insert (by simp)] at all
  simpa [zero_pow hd.ne'] using all

private theorem scaled_fourth {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (p : ZMod (p^3))^2 * (∑ k ∈ Icc 1 (p-1), ((k : ZMod (p^3))⁻¹)^4) = 0 := by
  let F := ZMod.castHom (show p ∣ p^3 by exact dvd_pow_self _ (by decide)) (ZMod p)
  let S : ZMod (p^3) := ∑ k ∈ Icc 1 (p-1), ((k : ZMod (p^3))⁻¹)^4
  have hS : F S = 0 := by
    unfold S
    rw [map_sum, ← power_field 4 (by decide) (by omega : 4 < p-1)]
    apply sum_congr rfl
    intro k hk
    have kp : k < p := by have := mem_Icc.mp hk; omega
    have nc : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hk).1 kp
    have unit : IsUnit (k : ZMod (p^3)) := (ZMod.isUnit_iff_coprime ..).mpr
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nc).symm.pow_right _)
    have id₁ := congrArg F (ZMod.mul_inv_of_unit _ unit)
    rw [map_mul, map_natCast, map_one] at id₁
    have iv := ZMod.inv_eq_of_mul_eq_one p _ _ id₁
    rw [map_pow, ← iv]
  have vv : (S.val : ZMod p) = 0 := by
    calc
      _ = F (S.val : ZMod (p^3)) := (map_natCast F _).symm
      _ = 0 := by rwa [ZMod.natCast_zmod_val]
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff ..).mp vv
  change (p : ZMod (p^3))^2 * S = 0
  rw [← ZMod.natCast_zmod_val S, hc, Nat.cast_mul]
  have nil : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  linear_combination (c : ZMod (p^3))*nil

private theorem cube_reflection (p : ℕ) (x : ZMod (p^3)) (unit : IsUnit x) :
    (p : ZMod (p^3))*(((p:ZMod (p^3))-x)⁻¹)^3 =
      -((p:ZMod (p^3))*(x⁻¹)^3) - 3*(p:ZMod (p^3))^2*(x⁻¹)^4 := by
  let P : ZMod (p^3) := p
  let z := x⁻¹
  let v := P*z
  have xz : x*z=1 := ZMod.mul_inv_of_unit _ unit
  have nil : P^3=0 := by dsimp [P]; rw [← Nat.cast_pow,ZMod.natCast_self]
  have vn : v^3=0 := by dsimp [v]; rw [mul_pow,nil,zero_mul]
  have fac : (P-x)*(-z) = 1-v := by dsimp [v]; linear_combination xz
  have inv : (P-x)⁻¹ = -z*(1+v+v^2) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← mul_assoc,fac]
    linear_combination -vn
  change P*((P-x)⁻¹)^3 = -(P*z^3)-3*P^2*z^4
  rw [inv, mul_pow]
  have red : (1+v+v^2)^3 = 1+3*v+v^2*(6+7*v+6*v^2+3*v^3+v^4) := by ring
  rw [red]
  dsimp only [v]
  linear_combination -(z^5*(6+7*(P*z)+6*(P*z)^2+3*(P*z)^3+(P*z)^4))*nil

private theorem scaled_third {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (p : ZMod (p^3)) * (∑ k ∈ Icc 1 (p-1), ((k : ZMod (p^3))⁻¹)^3) = 0 := by
  let S := Icc 1 (p-1)
  let P : ZMod (p^3) := p
  let z (k : ℕ) : ZMod (p^3) := (k : ZMod (p^3))⁻¹
  have reflected : (∑ k ∈ S, P*z k^3) = ∑ k ∈ S, P*z (p-k)^3 := by
    apply sum_nbij' (fun k => p-k) (fun k => p-k)
    all_goals intro k hk; have h := mem_Icc.mp hk
    · apply mem_Icc.mpr; omega
    · apply mem_Icc.mpr; omega
    · omega
    · omega
    · rw [Nat.sub_sub_self (by omega : k ≤ p)]
  have point (k : ℕ) (hk : k ∈ S) :
      P*z (p-k)^3 = -(P*z k^3)-3*P^2*z k^4 := by
    have h := mem_Icc.mp hk
    have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt h.1 (by omega : k < p))
    dsimp [P,z]
    rw [Nat.cast_sub (by omega : k ≤ p)]
    exact cube_reflection _ _ ((ZMod.isUnit_iff_coprime ..).mpr (cop.symm.pow_right _))
  rw [sum_congr rfl point, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at reflected
  have zero4 : P^2*(∑ k ∈ S, z k^4) = 0 := scaled_fourth hp
  have two : (2 : ZMod (p^3)) * (P * ∑ k ∈ S, z k^3) = 0 := by
    linear_combination reflected - 3*zero4
  have unit : IsUnit (2 : ZMod (p^3)) := by
    have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
    exact (ZMod.isUnit_iff_coprime 2 _).mpr (cop.symm.pow_right 3)
  exact unit.mul_right_inj.mp (by simpa using two)


private def squareHarmonic (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1/(k:ℚ)^2
private def band (p j n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1/((j*p+k:ℕ):ℚ)^2
private def blockValue (p : ℕ) : ZMod (p^3) := ∑ k ∈ Icc 1 (p-1), ((k:ZMod (p^3))⁻¹)^2
private def tailValue (p j s : ℕ) : ZMod (p^3) :=
  ∑ k ∈ Icc 1 s, (((k : ZMod (p^3))⁻¹)^2 + 2*(j*p:ZMod (p^3))*((k : ZMod (p^3))⁻¹)^3 +
    3*(j*p:ZMod (p^3))^2*((k : ZMod (p^3))⁻¹)^4)

private theorem harmonic_succ (n : ℕ) : squareHarmonic (n+1) = squareHarmonic n + 1/((n+1:ℕ):ℚ)^2 := by
  unfold squareHarmonic
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),sum_insert (by simp),add_comm]

private theorem band_succ (p j n : ℕ) :
    band p j (n+1) = band p j n + 1/((j*p+(n+1):ℕ):ℚ)^2 := by
  unfold band
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),sum_insert (by simp),add_comm]

private theorem band_split (p j n : ℕ) :
    squareHarmonic (j*p+n) = squareHarmonic (j*p) + band p j n := by
  induction n with
  | zero => simp [band]
  | succ n ih => rw [← Nat.add_assoc,harmonic_succ,ih,band_succ,add_assoc,Nat.add_assoc]

/-- Complete blocks of p−1 unit denominators have a common reciprocal-square
sum modulo p³, independently of the block index. -/
theorem complete_block {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    (∑ k ∈ Icc 1 (p-1), ((j*p + k : ZMod (p^3))⁻¹)^2) = blockValue p := by
  let J : ZMod (p^3) := j
  let P : ZMod (p^3) := p
  let z (k : ℕ) := (k : ZMod (p^3))⁻¹
  calc
    _ = ∑ k ∈ Icc 1 (p-1), (z k^2 - 2*(J*P)*z k^3 + 3*(J*P)^2*z k^4) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_Icc.mp hk
      have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt h.1 (by omega : k < p))
      rw [add_comm (j*p : ZMod (p^3))]
      exact translate_inverse_square _ _ ((ZMod.isUnit_iff_coprime ..).mpr (cop.symm.pow_right _))
        (base_cube p j)
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
      have z₃ : P*(∑ k ∈ Icc 1 (p-1),z k^3) = 0 := scaled_third hp
      have z₄ : P^2*(∑ k ∈ Icc 1 (p-1),z k^4) = 0 := scaled_fourth hp
      change _ = ∑ k ∈ Icc 1 (p-1),z k^2
      linear_combination -2*J*z₃ + 3*J^2*z₄

private theorem full_remainder {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (full : ∀ j : ℕ, (∑ k ∈ Icc 1 (p-1), ((j*p+k:ZMod (p^3))⁻¹)^2) = blockValue p)
    (j : ℕ) : represents (p^3) (squareHarmonic (j*p) - squareHarmonic j / (p:ℚ)^2)
      ((j:ZMod (p^3))*blockValue p) := by
  induction j with
  | zero => simpa [squareHarmonic] using repr_zero (p^3)
  | succ j ih =>
    have oneBlock : represents (p^3) (band p j (p-1)) (blockValue p) := by
      rw [← full j]
      apply repr_sum
      intro k hk
      have h := mem_Icc.mp hk
      have nd : ¬ p ∣ j*p+k := by
        intro hd
        have d := (Nat.dvd_add_right (dvd_mul_left p j)).mp hd
        exact Nat.not_dvd_of_pos_of_lt h.1 (by omega : k < p) d
      simpa using repr_inv_sq (m:=p^3) (show j*p+k ≠ 0 by omega)
        (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nd).symm.pow_right 3)
    have pos : (p:ℚ) ≠ 0 := by positivity
    have jq : ((j+1:ℕ):ℚ) ≠ 0 := by positivity
    have addE : squareHarmonic ((j+1)*p) - squareHarmonic (j+1)/(p:ℚ)^2 =
        (squareHarmonic (j*p) - squareHarmonic j/(p:ℚ)^2) + band p j (p-1) := by
      have e : (j+1)*p = (j*p+(p-1))+1 := by rw [Nat.succ_mul]; omega
      rw [e,harmonic_succ, band_split,harmonic_succ]
      rw [← e,Nat.cast_mul]
      field_simp; ring
    rw [addE,Nat.cast_add_one,add_mul,one_mul]
    exact repr_add ih oneBlock

private theorem tail_split (p j r : ℕ) (hr : r < p) :
    band p j r + (∑ k ∈ Icc 1 (p-1-r), 1/(((j+1)*p-k:ℕ):ℚ)^2) = band p j (p-1) := by
  have union : Icc 1 (p-1) = Icc 1 r ∪ Icc (r+1) (p-1) := by
    ext i; simp; omega
  have disjoint : Disjoint (Icc 1 r) (Icc (r+1) (p-1)) := by
    rw [Finset.disjoint_left]; intro i hi hj; have := mem_Icc.mp hi; have := mem_Icc.mp hj; omega
  unfold band
  rw [union,sum_union disjoint]
  congr 1
  apply sum_nbij' (fun k => p-k) (fun k => p-k)
  all_goals intro k hk; have a := mem_Icc.mp hk
  · apply mem_Icc.mpr; omega
  · apply mem_Icc.mpr; omega
  · omega
  · omega
  · rw [Nat.succ_mul]; congr 3; omega

private theorem child_remainder {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (full : ∀ j : ℕ, (∑ k ∈ Icc 1 (p-1), ((j*p+k:ZMod (p^3))⁻¹)^2) = blockValue p)
    (t r : ℕ) (hr : r < p) :
    represents (p^3) (squareHarmonic (t*p+r)-squareHarmonic t/(p:ℚ)^2)
      (((t+1:ℕ):ZMod (p^3))*blockValue p-tailValue p (t+1) (p-1-r)) := by
  have ht := reflected_tail p (t+1) (p-1-r) Fact.out (by omega) (by omega)
  have whole := full_remainder hp full (t+1)
  have div : (t+1)*p = t*p+(p-1)+1 := by rw [Nat.succ_mul]; omega
  have e : squareHarmonic (t*p+r)-squareHarmonic t/(p:ℚ)^2 =
      (squareHarmonic ((t+1)*p)-squareHarmonic (t+1)/(p:ℚ)^2) -
        (∑ k ∈ Icc 1 (p-1-r), 1/(((t+1)*p-k:ℕ):ℚ)^2) := by
    rw [div,harmonic_succ,band_split,band_split,harmonic_succ,← div,Nat.cast_mul]
    have split := tail_split p t r hr
    have a : (p:ℚ) ≠ 0 := by positivity
    have b : ((t+1:ℕ):ℚ) ≠ 0 := by positivity
    field_simp
    linear_combination (p:ℚ)^2*(((t+1:ℕ):ℚ))^2*split
  rw [e]
  simpa only [sub_eq_add_neg,tailValue] using repr_add whole (repr_neg ht)


private theorem cube_test_aux {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (full : ∀ j : ℕ, (∑ k ∈ Icc 1 (p-1), ((j*p+k:ZMod (p^3))⁻¹)^2) = blockValue p)
    {t r : ℕ} (hr : r < p) (sqparent : p^2 ∣ (squareHarmonic t).num.natAbs)
    (c : ℤ) (hc : (squareHarmonic t).num = (p:ℤ)^2*c) :
    p^3 ∣ (squareHarmonic (t*p+r)).num.natAbs ↔
      (c:ZMod (p^3)) + ((squareHarmonic t).den : ZMod (p^3)) *
        (((t+1:ℕ):ZMod (p^3))*blockValue p - tailValue p (t+1) (p-1-r)) = 0 := by
  let x := squareHarmonic t
  have cop : x.den.Coprime (p^3) :=
    ((x.reduced.coprime_dvd_left ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sqparent)).symm).pow_right 3
  let D : ZMod (p^3) := x.den
  let z : ZMod (p^3) := c * D⁻¹
  let delta := ((t+1:ℕ):ZMod (p^3))*blockValue p - tailValue p (t+1) (p-1-r)
  have unit : IsUnit D := (ZMod.isUnit_iff_coprime ..).mpr cop
  have zd : z*D = c := by dsimp [z]; rw [mul_assoc,ZMod.inv_mul_of_unit _ unit,mul_one]
  have parent : represents (p^3) (x/(p:ℚ)^2) z := by
    refine ⟨c,x.den,x.den_ne_zero,cop,?_,zd⟩
    have hcanon : x*(x.den:ℚ) = x.num :=
      ((div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den).symm
    have hcq : (x.num:ℚ) = (p:ℚ)^2*c := by exact_mod_cast hc
    have pn : (p:ℚ) ≠ 0 := by positivity
    field_simp
    nlinarith only [hcanon,hcq]
  have child : represents (p^3) (squareHarmonic (t*p+r)) (z+delta) := by
    have v := repr_add parent (child_remainder hp full t r hr)
    simpa only [x,add_sub_cancel_left,add_sub_cancel_right,add_sub_cancel] using v
  rw [← repr_zero_iff child]
  change z+delta=0 ↔ c+D*delta=0
  rw [← zd]
  constructor
  · intro h
    linear_combination D*h
  · intro h
    apply unit.mul_left_inj.mp
    linear_combination h

/-- An exact cube-divisibility test. The block constant is tabulated once per
prime. The only digit-dependent sum is at the reflected index p−1−r. -/
theorem cube_test {p : ℕ} [Fact p.Prime] (hp : 5 < p) {t r : ℕ} (hr : r < p)
    (sqparent : p^2 ∣ (squareHarmonic t).num.natAbs) (c : ℤ)
    (hc : (squareHarmonic t).num = (p:ℤ)^2*c) :
    p^3 ∣ (squareHarmonic (t*p+r)).num.natAbs ↔
      (c:ZMod (p^3)) + ((squareHarmonic t).den : ZMod (p^3)) *
        (((t+1:ℕ):ZMod (p^3))*blockValue p - tailValue p (t+1) (p-1-r)) = 0 :=
  cube_test_aux hp (complete_block hp) hr sqparent c hc

-- The first-order reflection follows @galkatz373's argument in the immediate parent.
private theorem reflection_sum_add {p : ℕ} [Fact p.Prime] (hp : 3 < p) {t : ℕ} (ht : t ≤ p - 1) :
    (∑ k ∈ Icc 1 (p - 1 - t), ((k : ZMod p)⁻¹) ^ 2) +
      (∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  have hdisj : Disjoint (Icc 1 (p - 1 - t)) (Icc (p - t) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2
    omega
  have hunion : Icc 1 (p - 1) = Icc 1 (p - 1 - t) ∪ Icc (p - t) (p - 1) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hbij : ∑ k ∈ Icc (p - t) (p - 1), ((k : ZMod p)⁻¹) ^ 2 =
      ∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2 := by
    refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      have hkp : k ≤ p := by simp only [mem_Icc] at hk; omega
      have hcast : ((p - k : ℕ) : ZMod p) = -((k : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hkp, ZMod.natCast_self, zero_sub]
      rw [hcast, inv_neg, neg_sq]
  rw [← hbij, ← Finset.sum_union hdisj, ← hunion]
  exact power_field 2 (by decide) (by omega)

end OMA.CubicHarmonic

namespace OMA.CubicHarmonic

private theorem repr_lower {M N : ℕ} (dvd : M ∣ N) {q : ℚ} {z : ZMod N}
    (h : represents N q z) : represents M q (ZMod.castHom dvd (ZMod M) z) := by
  obtain ⟨a,b,hb,cb,rat,finite⟩ := h
  refine ⟨a,b,hb,cb.coprime_dvd_right dvd,rat,?_⟩
  simpa only [map_mul,map_intCast,map_natCast] using congrArg (ZMod.castHom dvd (ZMod M)) finite

private theorem repr_unique {M : ℕ} {q : ℚ} {x y : ZMod M}
    (hx : represents M q x) (hy : represents M q y) : x = y := by
  obtain ⟨u,e⟩ := repr_canonical hx
  exact ((ZMod.isUnit_iff_coprime ..).mpr u).mul_left_inj.mp (e.trans (repr_canonical hy).2.symm)

private theorem numerator_zero {p e : ℕ} (_hp : p.Prime) (he : e ≠ 0) {q : ℚ}
    (h : p^e ∣ q.num.natAbs) : represents (p^e) q 0 := by
  have cb := (q.reduced.coprime_dvd_left ((dvd_pow_self p he).trans h)).symm.pow_right e
  refine ⟨q.num,q.den,q.den_ne_zero,cb,
    ((div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den).symm,?_⟩
  rw [zero_mul,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr h

/-- A child divisible even once by the prime requires a square-divisible parent. -/
theorem parent_of_single {p : ℕ} [Fact p.Prime] (hp : 5 < p) (t r : ℕ)
    (hr : r < p) (single : p ∣ (squareHarmonic (t*p+r)).num.natAbs) :
    p^2 ∣ (squareHarmonic t).num.natAbs := by
  let q := squareHarmonic (t*p+r)
  have cop : q.den.Coprime (p^2) := (q.reduced.coprime_dvd_left single).symm.pow_right _
  have unit := (ZMod.isUnit_iff_coprime ..).mpr cop
  let z : ZMod (p^2) := q.num*(q.den:ZMod (p^2))⁻¹
  have reg : represents (p^2) q z := by
    refine ⟨q.num,q.den,q.den_ne_zero,cop,
      ((div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den).symm,?_⟩
    dsimp [z]; rw [mul_assoc,ZMod.inv_mul_of_unit _ unit,mul_one]
  have u := repr_add reg (repr_neg (repr_lower (pow_dvd_pow p (by decide : 2 ≤ 3))
    (child_remainder hp (complete_block hp) t r hr)))
  change represents _ (q + -(q - squareHarmonic t/(p:ℚ)^2)) _ at u
  rw [show q + -(q-squareHarmonic t/(p:ℚ)^2) = squareHarmonic t/(p:ℚ)^2 by ring] at u
  obtain ⟨a,b,nb,cb,rat,_⟩ := u
  apply (repr_zero_iff (z:=(0 : ZMod (p^2))) (x:=squareHarmonic t) ?_).mp rfl
  refine ⟨a*(p:ℤ)^2,b,nb,cb,?_,?_⟩
  · push_cast
    have pn : (p:ℚ) ≠ 0 := by positivity
    field_simp at rat
    linarith only [rat]
  · push_cast
    rw [← Nat.cast_pow p 2, ZMod.natCast_self,mul_zero,zero_mul]

/-- A square-divisible child must descend from a square-divisible parent.
The statement covers every depth of the base-p prefix tree. -/
theorem square_parent {p : ℕ} [Fact p.Prime] (hp : 5 < p) (t r : ℕ) (hr : r < p)
    (h : p^2 ∣ (squareHarmonic (t*p+r)).num.natAbs) :
    p^2 ∣ (squareHarmonic t).num.natAbs :=
  parent_of_single hp t r hr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)

private theorem no_shift_at_square {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (exceptional : p^2 ∣ (squareHarmonic (p-1)).num.natAbs) (t : ℕ) :
    represents (p^2) (squareHarmonic (t*p)-squareHarmonic t/(p:ℚ)^2) 0 := by
  let F := ZMod.castHom (show p^2 ∣ p^3 by exact pow_dvd_pow _ (by decide)) (ZMod (p^2))
  have B : represents (p^3) (squareHarmonic (p-1)) (blockValue p) := by
    apply repr_sum
    intro i hi
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have cp := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt a (by omega : i < p))
    exact repr_inv_sq (by omega) (cp.symm.pow_right 3)
  have z : F (blockValue p) = 0 := repr_unique (repr_lower _ B) (numerator_zero Fact.out (by decide) exceptional)
  have lowered : represents (p^2) _ (F _) := repr_lower _
    (full_remainder hp (complete_block hp) t)
  simpa only [map_mul,z,mul_zero] using lowered

end OMA.CubicHarmonic

namespace OMA.Wolstenholme16843
open Finset

/-- Checks successive cleared numerator and denominator residues for a block
of nonmultiples of p. The predicate can record exact exceptional states. -/
private def scan (m offset : ℕ) (accept : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, i, u, v =>
    let w := (offset+i+1)^2
    let u' := (u*w+v)%m
    let v' := v*w%m
    accept (i+1) u' v' && scan m offset accept k (i+1) u' v'

private theorem scan_sound {m p offset : ℕ} (accept : ℕ → ℕ → ℕ → Bool) (f : ℕ → ℚ)
    (k i A B : ℕ) (bpos : 0 < B) (cop : B.Coprime p) (eqn : f i * B = A)
    (regular : ∀ n, i < n → n ≤ i+k → (offset+n).Coprime p)
    (evol : ∀ n, i < n+1 → n+1 ≤ i+k →
      f (n+1) = f n + 1/((offset+n+1:ℕ):ℚ)^2)
    (check : scan m offset accept k i (A%m) (B%m) = true) :
    ∀ n, i < n → n ≤ i+k → ∃ a b : ℕ, 0 < b ∧ b.Coprime p ∧
      f n * b = a ∧ accept n (a%m) (b%m) = true := by
  induction k generalizing i A B with
  | zero => omega
  | succ k ih =>
    let w := (offset+i+1)^2
    have modA : ((A%m)*w+(B%m))%m = (A*w+B)%m :=
      ((Nat.mod_modEq A m).mul_right w).add (Nat.mod_modEq B m)
    have modB : (B%m*w)%m = B*w%m := (Nat.mod_modEq B m).mul_right w
    change (_ && scan m offset accept k (i+1) _ _) = true at check
    rw [Bool.and_eq_true,modA,modB] at check
    have cp : (offset+i+1).Coprime p := by simpa [Nat.add_assoc] using regular (i+1) (by omega) (by omega)
    have cq : (B*w).Coprime p := cop.mul_left (cp.pow_left _)
    have positive : 0 < B*w := by dsimp [w]; positivity
    have next : f (i+1) * (B*w : ℕ) = ((A*w+B : ℕ):ℚ) := by
      rw [evol i (by omega) (by omega)]
      dsimp [w]
      push_cast
      have nz : (offset:ℚ)+i+1 ≠ 0 := by positivity
      field_simp
      linear_combination ((offset:ℚ)+i+1)^2 * eqn
    intro n h₁ h₂
    rcases (show n = i+1 ∨ i+1 < n by omega) with rfl | later
    · exact ⟨A*w+B,B*w,positive,cq,next,check.1⟩
    · exact ih (i+1) (A*w+B) (B*w) positive cq next
        (fun n a b => regular n (by omega) (by omega))
        (fun n a b => evol n (by omega) (by omega)) check.2 n later (by omega)

private def rootOK (i a d : ℕ) : Bool :=
  if i == 8421 then a == 31768904138875802 && d == 2748410302846271
  else if i == 16842 then a == 381308047593933 && d == 36328015273327429
  else a % 16843^2 != 0

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
private theorem root_table : scan (16843^4) 0 rootOK 16842 0 0 1 = true := by
  decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
private theorem first_child_table :
    scan (16843^2) (8421*16843) (fun _ a _ => a != 0) 16842 0
      (31768904138875802/16843^2%16843^2) (2748410302846271%16843^2) = true := by
  decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
private theorem second_child_table :
    scan (16843^2) (16842*16843) (fun _ a _ => a != 0) 16842 0
      (381308047593933/16843^2%16843^2) (36328015273327429%16843^2) = true := by
  decide +kernel

end OMA.Wolstenholme16843

namespace OMA.Wolstenholme16843
open OMA.CubicHarmonic Finset
local instance : Fact (Nat.Prime (16843 : ℕ)) := ⟨by norm_num⟩

private theorem fraction_dvd (q : ℚ) (A B : ℕ) (hb : 0 < B) (eqn : q*B=A) :
    q.num.natAbs ∣ A := by
  have eq : q = Rat.divInt (A:ℤ) (B:ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast
    exact (eq_div_iff (by positivity)).mpr eqn
  have h := Rat.num_dvd (A:ℤ) (show (B:ℤ) ≠ 0 by positivity)
  rw [← eq] at h
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr h

private theorem root_witness (t : ℕ) (ht : 0 < t) (small : t < (16843 : ℕ)) :
    ∃ A B : ℕ, 0 < B ∧ B.Coprime (16843 : ℕ) ∧ squareHarmonic t * B = A ∧
      rootOK t (A%(16843 : ℕ)^4) (B%(16843 : ℕ)^4) = true := by
  apply scan_sound (m:=(16843 : ℕ)^4) (offset:=0) rootOK squareHarmonic 16842 0 0 1
    (by decide) (by simp) (by simp [squareHarmonic]) _ _ root_table t ht (by omega)
  · intro n pos bound
    simp only [zero_add] at *
    exact ((Fact.out : Nat.Prime (16843 : ℕ)).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt pos (by omega))).symm
  · intro n _ _
    simpa using CubicHarmonic.harmonic_succ n

private theorem only_roots {t : ℕ} (ht : 0 < t) (small : t < (16843 : ℕ))
    (sq : (16843 : ℕ)^2 ∣ (squareHarmonic t).num.natAbs) : t=8421 ∨ t=16842 := by
  obtain ⟨A,B,hB,_,eqn,ok⟩ := root_witness t ht small
  by_contra! other
  have v := Nat.mod_eq_zero_of_dvd (sq.trans (fraction_dvd _ _ _ hB eqn))
  have nonzero : A%(16843 : ℕ)^2 ≠ 0 := by simpa [rootOK,other.1,other.2,Nat.mod_mod_of_dvd A (by decide : (16843 : ℕ)^2 ∣ (16843 : ℕ)^4)] using ok
  exact nonzero v

private theorem divisible_iff_witness {A B : ℕ} {t : ℕ} (hB : 0 < B) (cop : B.Coprime (16843 : ℕ))
    (eqn : squareHarmonic t*B=A) (sq : (16843 : ℕ)^2 ∣ A) : (16843 : ℕ)^2 ∣ (squareHarmonic t).num.natAbs := by
  apply (repr_zero_iff (z:=(0 : ZMod ((16843 : ℕ)^2))) (x:=squareHarmonic t) ?_).mp rfl
  refine ⟨A,B,hB.ne',cop.pow_right 2,by exact_mod_cast eqn,?_⟩
  rw [zero_mul, Int.cast_natCast, eq_comm, ZMod.natCast_eq_zero_iff]
  exact sq

private theorem other_mod (a c : ℕ) (h : a%(16843 : ℕ)^4=c) : a%(16843 : ℕ)^2 = c%(16843 : ℕ)^2 := by
  rw [← h, Nat.mod_mod_of_dvd _ (by decide : (16843 : ℕ)^2 ∣ (16843 : ℕ)^4)]

private theorem root_data {t : ℕ} (which : t=8421 ∨ t=16842) :
    ∃ A B : ℕ, 0 < B ∧ B.Coprime (16843 : ℕ) ∧ squareHarmonic t*B = A ∧
      (16843 : ℕ)^2 ∣ A ∧ ¬(16843 : ℕ)^3 ∣ A ∧ (A/(16843 : ℕ)^2)%(16843 : ℕ)^2 ≠ 0 ∧
      scan ((16843 : ℕ)^2) (t*(16843 : ℕ)) (fun _ a _ => a != 0) 16842 0 ((A/(16843 : ℕ)^2)%(16843 : ℕ)^2) (B%(16843 : ℕ)^2)=true := by
  obtain ⟨A,B,hB,cop,eqn,ok⟩ := root_witness t (by omega) (by omega)
  refine ⟨A,B,hB,cop,eqn,?_⟩
  have divRes : A/(16843 : ℕ)^2 % (16843 : ℕ)^2 = (A%(16843 : ℕ)^4)/(16843 : ℕ)^2 := by
    exact (Nat.mod_mul_right_div_self A ((16843 : ℕ)^2) ((16843 : ℕ)^2)).symm
  have combine (c d : ℕ) (hu : A%(16843 : ℕ)^4=c) (hv : B%(16843 : ℕ)^4=d) (hs : c%(16843 : ℕ)^2=0)
      (hn : c%(16843 : ℕ)^3≠0) (hz : c/(16843 : ℕ)^2≠0)
      (scan_ok : scan ((16843 : ℕ)^2) (t*(16843 : ℕ)) (fun _ a _ => a != 0) 16842 0 (c/(16843 : ℕ)^2) (d%(16843 : ℕ)^2)=true) :
      (16843 : ℕ)^2 ∣ A ∧ ¬(16843 : ℕ)^3 ∣ A ∧ (A/(16843 : ℕ)^2)%(16843 : ℕ)^2 ≠ 0 ∧
      scan ((16843 : ℕ)^2) (t*(16843 : ℕ)) (fun _ a _ => a != 0) 16842 0 ((A/(16843 : ℕ)^2)%(16843 : ℕ)^2) (B%(16843 : ℕ)^2)=true := by
    rw [divRes,hu,other_mod _ _ hv]
    refine ⟨Nat.dvd_iff_mod_eq_zero.mpr ((other_mod _ _ hu).trans hs),?_,hz,scan_ok⟩
    intro h
    rw [← hu,Nat.mod_mod_of_dvd A (by decide : (16843 : ℕ)^3 ∣ (16843 : ℕ)^4)] at hn
    exact hn (Nat.mod_eq_zero_of_dvd h)
  rcases which with rfl | rfl
  · have data : A%(16843 : ℕ)^4=31768904138875802 ∧ B%(16843 : ℕ)^4=2748410302846271 := by simpa [rootOK] using ok
    exact combine _ _ data.1 data.2 (by decide) (by decide) (by decide) first_child_table
  · have data : A%(16843 : ℕ)^4=381308047593933 ∧ B%(16843 : ℕ)^4=36328015273327429 := by simpa [rootOK] using ok
    exact combine _ _ data.1 data.2 (by decide) (by decide) (by decide) second_child_table

private theorem full_square : (16843 : ℕ)^2 ∣ (squareHarmonic ((16843 : ℕ)-1)).num.natAbs := by
  obtain ⟨A,B,hB,cop,eqn,sq,_⟩ := root_data (t:=16842) (Or.inr rfl)
  exact divisible_iff_witness hB cop eqn sq

private theorem no_square_child {t r : ℕ} (which : t=8421 ∨ t=16842) (hr : r < (16843 : ℕ)) :
    ¬ (16843 : ℕ)^2 ∣ (squareHarmonic (t*(16843 : ℕ)+r)).num.natAbs := by
  obtain ⟨A,B,bpos,cb,eqn,divA,_,zeroOK,table⟩ := root_data which
  let f (i : ℕ) := squareHarmonic t/((16843 : ℕ):ℚ)^2 + band (16843 : ℕ) t i
  have init : f 0 * B = ((A/(16843 : ℕ)^2:ℕ):ℚ) := by
    have a : (((A/(16843 : ℕ)^2 : ℕ):ℚ))*((16843 : ℕ):ℚ)^2=A := by exact_mod_cast Nat.div_mul_cancel divA
    simp [f,band]
    linarith only [eqn,a]
  have safe : ∃ a b : ℕ, 0 < b ∧ f r*b=a ∧ a%(16843 : ℕ)^2≠0 := by
    by_cases zero : r=0
    · subst r; exact ⟨A/(16843 : ℕ)^2,B,bpos,init,zeroOK⟩
    have cert := scan_sound (m:=(16843 : ℕ)^2) (offset:=t*(16843 : ℕ)) (fun _ a _ => a != 0) f
      16842 0 (A/(16843 : ℕ)^2) B bpos cb init (by
        intro n pos bound
        apply Nat.Coprime.symm
        apply (Fact.out : Nat.Prime (16843 : ℕ)).coprime_iff_not_dvd.mpr
        intro dv
        exact Nat.not_dvd_of_pos_of_lt pos (by omega : n < (16843 : ℕ))
          ((Nat.dvd_add_right (dvd_mul_left (16843 : ℕ) t)).mp dv)) (by
        intro n _ _
        simp only [f,band_succ,add_assoc]) table r (by omega) (by omega)
    obtain ⟨a,b,pos,_,rat,ok⟩ := cert
    exact ⟨a,b,pos,rat,by simpa using ok⟩
  intro sq
  have reg := no_shift_at_square (p:=(16843 : ℕ)) (by decide) full_square t
  have child := numerator_zero (Fact.out : Nat.Prime (16843 : ℕ)) (by decide : 2≠0) sq
  have transfer := repr_add child (repr_neg reg)
  rw [band_split (16843 : ℕ) t r] at transfer
  have simpl : squareHarmonic (t*(16843 : ℕ)) + band (16843 : ℕ) t r + -(squareHarmonic (t*(16843 : ℕ))-squareHarmonic t/((16843 : ℕ):ℚ)^2)
      = f r := by dsimp [f]; ring
  rw [simpl,neg_zero,add_zero] at transfer
  obtain ⟨a,b,pos,rat,nonzero⟩ := safe
  exact nonzero (Nat.mod_eq_zero_of_dvd (((repr_zero_iff transfer).mp rfl).trans
    (fraction_dvd _ _ _ pos rat)))

/-- At the first Wolstenholme prime, these are all positive indices whose
reduced reciprocal-square numerator is divisible by the prime squared. -/
theorem all_squares (n : ℕ) (hn : 0 < n) :
    (16843 : ℕ)^2 ∣ (squareHarmonic n).num.natAbs ↔ n=8421 ∨ n=16842 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro sq
      by_cases small : n < (16843 : ℕ)
      · exact only_roots hn small sq
      let t := n/(16843 : ℕ)
      let r := n%(16843 : ℕ)
      have e : t*(16843 : ℕ)+r = n := Nat.div_add_mod' n (16843 : ℕ)
      have hr : r < (16843 : ℕ) := Nat.mod_lt _ (by decide)
      have ht : 0 < t := Nat.div_pos (by omega) (by decide)
      have prior := square_parent (p:=(16843 : ℕ)) (by decide) t r hr (e ▸ sq)
      have roots := ih t (Nat.div_lt_self hn (by decide)) ht prior
      exact False.elim (no_square_child roots hr (e ▸ sq))
  · intro roots
    obtain ⟨A,B,pos,cop,rat,sq,_⟩ := root_data roots
    exact divisible_iff_witness pos cop rat sq

/-- No positive index has numerator divisible by the cube of 16843. -/
theorem no_cube (n : ℕ) (hn : 0 < n) : ¬(16843 : ℕ)^3 ∣ (squareHarmonic n).num.natAbs := by
  intro cube
  have roots := (all_squares n hn).mp ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans cube)
  obtain ⟨A,B,pos,_,rat,_,nc,_⟩ := root_data roots
  exact nc (cube.trans (fraction_dvd _ _ _ pos rat))

end OMA.Wolstenholme16843

namespace OMA.Wolstenholme16843
open OMA.CubicHarmonic Finset
local instance : Fact (Nat.Prime 16843) := ⟨by norm_num⟩

private theorem decode {a : ℕ} {P : Prop} [Decidable P] (h : ((a == 0) == decide P)=true) : a=0 ↔ P := by
  by_cases zero : a=0 <;> by_cases prop : P <;> simp_all

private theorem witness_iff {q : ℚ} {a b : ℕ} (pos : 0 < b) (cop : b.Coprime 16843)
    (eqn : q*b=a) : 16843 ∣ q.num.natAbs ↔ a%16843=0 := by
  constructor
  · intro h
    exact Nat.mod_eq_zero_of_dvd (h.trans (fraction_dvd _ _ _ pos eqn))
  · intro h
    apply (repr_zero_iff (z:=(0 : ZMod 16843)) (x:=q) ?_).mp rfl
    exact ⟨a,b,pos.ne',cop,by exact_mod_cast eqn,by
      rw [zero_mul,Int.cast_natCast,eq_comm,ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero.mpr h⟩

private def firstHits (r : ℕ) : Prop := r=6998 ∨ r=8421 ∨ r=9844 ∨ r=16842
private def childHits (t r : ℕ) : Prop :=
  (t=8421 ∧ (r=6685 ∨ r=13177)) ∨ (t=16842 ∧ r=3390)

private instance (r : ℕ) : Decidable (firstHits r) := by unfold firstHits; infer_instance
private instance (t r : ℕ) : Decidable (childHits t r) := by unfold childHits; infer_instance

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
private theorem hits0 : scan 16843 0 (fun i a _ => (a == 0) == decide (firstHits i)) 16842 0 0 1
  = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
private theorem hits1 : scan 16843 (8421*16843) (fun i a _ => (a == 0) == decide (childHits 8421 i)) 16842 0
    (31768904138875802/16843^2%16843) (2748410302846271%16843)=true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
private theorem hits2 : scan 16843 (16842*16843) (fun i a _ => (a == 0) == decide (childHits 16842 i)) 16842 0
    (381308047593933/16843^2%16843) (36328015273327429%16843)=true := by decide +kernel

private theorem root_hits {n : ℕ} (hn : 0 < n) (range : n < 16843) :
    16843 ∣ (squareHarmonic n).num.natAbs ↔ firstHits n := by
  have h := scan_sound (m:=16843) (offset:=0) _ squareHarmonic 16842 0 0 1 (by decide)
    (by simp) (by simp [squareHarmonic]) (by
      intro i pos hi
      exact ((Fact.out : Nat.Prime 16843).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm) (by
        intro i _ _; simpa using CubicHarmonic.harmonic_succ i) hits0 n hn (by omega)
  obtain ⟨a,b,pos,cop,rat,hit⟩ := h
  rw [witness_iff pos cop rat]
  exact decode hit

private theorem child_hits {t r : ℕ} (which : t=8421 ∨ t=16842) (hr : r < 16843) :
    16843 ∣ (squareHarmonic (t*16843+r)).num.natAbs ↔ childHits t r := by
  obtain ⟨A,B,bpos,cb,eqn,data⟩ := root_witness t (by omega) (by omega)
  have samp :
      16843^2 ∣ A ∧ ((A/16843^2)%16843=0 ↔ childHits t 0) ∧
      scan 16843 (t*16843) (fun i a _ => (a == 0) == decide (childHits t i)) 16842 0
        ((A/16843^2)%16843) (B%16843)=true := by
    have f (u v : ℕ) (a : A%16843^4=u) (b : B%16843^4=v) :
        (A/16843^2)%16843 = u/16843^2%16843 ∧ B%16843=v%16843 := by
      rw [← a,← b,Nat.mod_mod_of_dvd B (by decide : 16843 ∣ 16843^4)]
      rw [← Nat.mod_mod_of_dvd (A/16843^2) (by decide : 16843 ∣ 16843^2),
        ← Nat.mod_mul_right_div_self A (16843^2) (16843^2)]
      constructor <;> rfl
    rcases which with rfl | rfl
    · have ⟨a,b⟩ : A%16843^4=31768904138875802 ∧ B%16843^4=2748410302846271 := by simpa [rootOK] using data
      rw [(f _ _ a b).1,(f _ _ a b).2]
      exact ⟨Nat.dvd_iff_mod_eq_zero.mpr ((other_mod _ _ a).trans (by decide)),by decide,hits1⟩
    · have ⟨a,b⟩ : A%16843^4=381308047593933 ∧ B%16843^4=36328015273327429 := by simpa [rootOK] using data
      rw [(f _ _ a b).1,(f _ _ a b).2]
      exact ⟨Nat.dvd_iff_mod_eq_zero.mpr ((other_mod _ _ a).trans (by decide)),by decide,hits2⟩
  let f (i : ℕ) := squareHarmonic t/(16843:ℚ)^2 + band 16843 t i
  have init : f 0 * B = ((A/16843^2:ℕ):ℚ) := by
    have a : (((A/16843^2 : ℕ):ℚ))*(16843:ℚ)^2=A := by exact_mod_cast Nat.div_mul_cancel samp.1
    simp [f,band]; linarith only [eqn,a]
  have result : 16843 ∣ (f r).num.natAbs ↔ childHits t r := by
    by_cases zero : r=0
    · subst r; exact (witness_iff bpos cb init).trans samp.2.1
    have cert := scan_sound (m:=16843) (offset:=t*16843) _ f 16842 0 (A/16843^2) B bpos cb init
      (by intro n pos bound
          apply Nat.Coprime.symm
          apply (Fact.out : Nat.Prime 16843).coprime_iff_not_dvd.mpr
          intro dv
          exact Nat.not_dvd_of_pos_of_lt pos (by omega : n < 16843)
            ((Nat.dvd_add_right (dvd_mul_left 16843 t)).mp dv))
      (by intro n _ _; simp only [f,band_succ,add_assoc]) samp.2.2 r (by omega) (by omega)
    obtain ⟨a,b,pos,cop,rat,hit⟩ := cert
    rw [witness_iff pos cop rat]
    exact decode hit
  have reg := repr_lower (show 16843 ∣ 16843^2 by decide) (no_shift_at_square (p:=16843) (by decide) full_square t)
  rw [map_zero] at reg
  have diff : squareHarmonic (t*16843+r)-f r = squareHarmonic (t*16843)-squareHarmonic t/(16843:ℚ)^2 := by
    rw [band_split]; dsimp [f]; ring
  change represents 16843 (squareHarmonic (t*16843)-squareHarmonic t/(16843:ℚ)^2) 0 at reg
  rw [← diff] at reg
  have zeroForm {q : ℚ} (h : 16843 ∣ q.num.natAbs) : represents 16843 q 0 := by
    simpa using numerator_zero (Fact.out : Nat.Prime 16843) (e:=1) (by decide) (by simpa using h)
  rw [← result]
  constructor
  · intro h
    have id := repr_add (zeroForm h) (repr_neg reg)
    rw [show squareHarmonic (t*16843+r)+ -(squareHarmonic (t*16843+r)-f r)=f r by ring,
      neg_zero,add_zero] at id
    exact (repr_zero_iff id).mp rfl
  · intro h
    have id := repr_add reg (zeroForm h)
    rw [sub_add_cancel,add_zero] at id
    exact (repr_zero_iff id).mp rfl

/-- The complete exceptional index set at the first Wolstenholme prime.
The first four indices are single digits and the last three have two digits. -/
theorem all_multiples (n : ℕ) (hn : 0 < n) :
    16843 ∣ (squareHarmonic n).num.natAbs ↔
      n ∈ ({6998,8421,9844,16842,141841588,141848080,283673196} : Finset ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases small : n < 16843
  · rw [root_hits hn small]
    unfold firstHits
    omega
  let t := n/16843
  let r := n%16843
  have eqn : t*16843+r=n := Nat.div_add_mod' n 16843
  have hr : r < 16843 := Nat.mod_lt _ (by decide)
  have ht : 0 < t := Nat.div_pos (by omega) (by decide)
  constructor
  · intro h
    have hpar := parent_of_single (p:=16843) (by decide) t r hr (eqn ▸ h)
    have roots := (all_squares t ht).mp hpar
    have hits := (child_hits roots hr).mp (eqn ▸ h)
    unfold childHits at hits
    omega
  · intro candidate
    have hits : childHits t r := by unfold childHits; omega
    have roots : t=8421 ∨ t=16842 := by unfold childHits at hits; omega
    rw [← eqn]
    exact (child_hits roots hr).mpr hits

end OMA.Wolstenholme16843

namespace OMA.R_OeisA7406_conjecture_R2_H2_R1_H3_R1
open OMA.CubicHarmonic Finset

/-- Translating a complete block by any multiple of p preserves its second
inverse-power sum to precision p³. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 < p → ∀ j : ℕ,
    (∑ k ∈ Icc 1 (p-1), ((j*p+k:ZMod (p^3))⁻¹)^2) =
      ∑ k ∈ Icc 1 (p-1), ((k:ZMod (p^3))⁻¹)^2

/-- Nonvanishing on the lower reflected digit after carrying the exact
parent numerator down two p-adic places. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t s : ℕ), 2047 < p → p ≠ 16843 → 12 ≤ t →
    p^2 ∣ OeisA7406.a t → ¬p^3 ∣ OeisA7406.a t → p^2 < 2*t.factorial^2 →
    1 ≤ s → s < (p-1)/2 → ¬p ∣ OeisA7406.a s → ¬p ∣ OeisA7406.a (p-1-s) →
    let x := ∑ k ∈ Icc 1 t, (1:ℚ)/(k:ℚ)^2
    ((x/(p:ℚ)^2 : ℚ) : ZMod p) = ∑ k ∈ Icc 1 s, ((k:ZMod p)⁻¹)^2 →
    ∀ c : ℤ, x.num = (p:ℤ)^2*c →
    (c:ZMod (p^3)) + (x.den:ZMod (p^3)) *
      (((t+1:ℕ):ZMod (p^3)) * (∑ k ∈ Icc 1 (p-1), ((k:ZMod (p^3))⁻¹)^2) -
        ∑ k ∈ Icc 1 s, (((k:ZMod (p^3))⁻¹)^2 +
          2*((t+1:ℕ):ZMod (p^3))*p*((k:ZMod (p^3))⁻¹)^3 +
          3*(((t+1:ℕ):ZMod (p^3))*p)^2*((k:ZMod (p^3))⁻¹)^4)) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H2_R1.H3 := by
  intro blocks residual p inst t r hp ht sqpar exactSq size upper cap nr ns cancel
  by_cases exceptional : p = 16843
  · subst p
    exact OMA.Wolstenholme16843.no_cube (t*16843+r) (by omega)
  let s := p-1-r
  have recover : p-1-s=r := by dsimp [s]; omega
  have odd : p % 2 = 1 := by have := (Fact.out : p.Prime).eq_two_or_odd; omega
  have hpos : 1 ≤ s := by dsimp [s]; omega
  have hsmall : s < (p-1)/2 := by dsimp [s]; omega
  have reflect := reflection_sum_add (p:=p) (by omega) (show r ≤ p-1 by omega)
  have matchLow : ((squareHarmonic t/(p:ℚ)^2 : ℚ) : ZMod p) = ∑ k ∈ Icc 1 s, ((k:ZMod p)⁻¹)^2 := by
    change _ = ∑ k ∈ Icc 1 (p-1-r), ((k:ZMod p)⁻¹)^2
    change ((squareHarmonic t/(p:ℚ)^2 : ℚ) : ZMod p) + _ = 0 at cancel
    linear_combination cancel - reflect
  have sqInt : (p:ℤ)^2 ∣ (squareHarmonic t).num := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd.mpr sqpar
  obtain ⟨c,hc⟩ := sqInt
  have nz := residual p t s hp exceptional ht sqpar exactSq size hpos hsmall ns (by rwa [recover]) matchLow c hc
  have criterion := cube_test_aux (p:=p) (by omega) (blocks p (by omega))
    (t:=t) (r:=r) (by omega) sqpar c hc
  intro cube
  apply nz
  simpa only [tailValue,blockValue,squareHarmonic,s,mul_assoc] using criterion.mp cube

/-- Exactly seven positive indices give a numerator divisible by 16843. -/
theorem wolstenholme_16843_multiples {n : ℕ} (hn : 0 < n) :
    16843 ∣ OeisA7406.a n ↔
      n ∈ ({6998,8421,9844,16842,141841588,141848080,283673196} : Finset ℕ) :=
  OMA.Wolstenholme16843.all_multiples n hn

/-- The complete square-divisibility set at the prime 16843. -/
theorem wolstenholme_16843_squares {n : ℕ} (hn : 0 < n) :
    16843^2 ∣ OeisA7406.a n ↔ n=8421 ∨ n=16842 := OMA.Wolstenholme16843.all_squares n hn

/-- The prime cube is excluded at every positive index. -/
theorem wolstenholme_16843_no_cube {n : ℕ} (hn : 0 < n) :
    ¬16843^3 ∣ OeisA7406.a n := OMA.Wolstenholme16843.no_cube n hn

/-- The entire translation hypothesis is unconditional. -/
theorem blocks_proved : H1 := fun _ _ hp j => complete_block hp j

end OMA.R_OeisA7406_conjecture_R2_H2_R1_H3_R1
