import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H3_R1

/-! A formula for removing a dependent pair from a sum of degree-two symbols.

Bilinearity gives the new slots directly. The diagonal terms vanish because −1
is a p-th power in every field containing ℂ. The Steinberg argument for
{a,−a}=0 also appears in the Matzri reduction degree_two.R1.H2.R1.H1.R1.
-/

-- Credit: @csjune
namespace OMA.MilnorSlotAbsorption

open MilnorK

variable {F : Type*} [Field F] (p : ℕ)

theorem neg_left (u v : MilnorK F p) : (-u) * v = -(u * v) := (AddMonoidHom.mulRight v).map_neg u
theorem neg_right (u v : MilnorK F p) : u * (-v) = -(u * v) := (AddMonoidHom.mulLeft u).map_neg v
theorem scale_left (u v : MilnorK F p) (k : ℕ) : (k • u) * v = k • (u * v) :=
  (AddMonoidHom.mulRight v).map_nsmul k u
theorem scale_right (u v : MilnorK F p) (k : ℕ) : u * (k • v) = k • (u * v) :=
  (AddMonoidHom.mulLeft u).map_nsmul k v

theorem scale_neg (u : MilnorK F p) (k : ℕ) : k • (-u) = -(k • u) :=
  (nsmulAddMonoidHom (α := MilnorK F p) k).map_neg u

/-- The Steinberg relations for a and its inverse give {a,−a}=0. -/
theorem steinberg_neg (a : Fˣ) : of p a * of p (-a) = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h₁ : (1 : F) - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (Units.ext h.symm))
  have h₂ : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h
    have h' : (a⁻¹ : Fˣ) = 1 := Units.ext (sub_eq_zero.mp h).symm
    exact ha (inv_eq_one.mp h')
  let u := Units.mk0 _ h₁
  let v := Units.mk0 _ h₂
  have hu : of p a * of p u = 0 := of_mul_of_eq_zero p a u (by simp [u])
  have hv := of_mul_of_eq_zero p a⁻¹ v (by simp [v])
  have hv' : of p a * of p v = 0 := by simpa only [of_inv, neg_left, neg_eq_zero] using hv
  have hneg : -a = u * v⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    apply Units.ext
    simp only [Units.val_mul, Units.val_neg, u, v, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ a.ne_zero, neg_sub]
  rw [hneg, of_mul, of_inv, mul_add, neg_right, hu, hv']
  simp

theorem minus_one [Algebra ℂ F] (hp : 0 < p) : of p (-1 : Fˣ) = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hp
  have nz : z ≠ 0 := by rintro rfl; simp [zero_pow hp.ne'] at hz
  let u : Fˣ := Units.map (algebraMap ℂ F).toMonoidHom (Units.mk0 z nz)
  have hu : u ^ p = -1 := by
    apply Units.ext
    change (algebraMap ℂ F z) ^ p = -(1 : F)
    rw [← map_pow, hz, map_neg, map_one]
  rw [← hu, of_pow, nsmul_eq_mul, natCast_eq_zero, zero_mul]

theorem alternating [Algebra ℂ F] (hp : 0 < p) (a : Fˣ) : of p a * of p a = 0 := by
  simpa only [show -a = (-1 : Fˣ) * a by simp, of_mul, minus_one p hp, zero_add] using steinberg_neg p a

theorem swap [Algebra ℂ F] (hp : 0 < p) (u v : Fˣ) :
    of p u * of p v = -(of p v * of p u) := by
  have h := alternating p hp (u * v)
  rw [of_mul, add_mul, mul_add, mul_add, alternating p hp, alternating p hp,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Absorb one dependent symbol into an arbitrary finite sum using explicit slots. -/
theorem absorb [Algebra ℂ F] (hp : 0 < p) {n : ℕ} (a b : Fin n → Fˣ)
    (y w : Fˣ) (d : ℕ) (r s : Fin n → ℕ) :
    (∑ i, of p (a i) * of p (b i)) +
        of p (w ^ p * y ^ d * ∏ i, (a i) ^ (r i) * (b i) ^ (s i)) * of p y =
      ∑ i, of p (a i * (y ^ (s i))⁻¹) * of p (b i * y ^ (r i)) := by
  have prod_class (t : Finset (Fin n)) :
      of p (∏ i ∈ t, (a i) ^ (r i) * (b i) ^ (s i)) =
        ∑ i ∈ t, ((r i) • of p (a i) + (s i) • of p (b i)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, ih]
  have py : of p y * of p y = 0 := alternating p hp y
  simp only [of_mul, of_pow, nsmul_eq_mul p (of p w), natCast_eq_zero, zero_mul, zero_add,
    prod_class, add_mul, scale_left, py, nsmul_zero, zero_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have sy := swap p hp y (b i)
  simp only [of_inv, of_pow, mul_add, neg_left, scale_left, scale_right,
    py, sy, scale_neg, neg_neg, nsmul_zero, neg_zero, add_zero]
  abel

/-- In a multiplicative relation modulo p-th powers, a pivot with exponent
coprime to p can be made to have exponent one. The new exponent is < p. -/
theorem normalize_relation {G : Type*} [CommGroup G] {p e : ℕ} (hp : 1 < p)
    (he : e.Coprime p) (x u v : G) (rel : x ^ e = u ^ p * v) :
    ∃ (w : G) (k : ℕ), k < p ∧ x = w ^ p * v ^ k := by
  obtain ⟨k, hk, inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime he hp
  let t := e * k / p
  have ek : e * k = 1 + p * t := by
    simpa only [t, inv] using (Nat.mod_add_div (e * k) p).symm
  have h : x * (x ^ t) ^ p = (u ^ k) ^ p * v ^ k := calc
    _ = x ^ (1 + p * t) := by rw [pow_add, pow_one, ← pow_mul, Nat.mul_comm t p]
    _ = x ^ (e * k) := by rw [ek]
    _ = (u ^ p * v) ^ k := by rw [pow_mul, rel]
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p k]
  refine ⟨u ^ k / x ^ t, k, hk, ?_⟩
  calc
    x = (x * (x ^ t) ^ p) / (x ^ t) ^ p := by simp
    _ = ((u ^ k) ^ p * v ^ k) / (x ^ t) ^ p := by rw [h]
    _ = (u ^ k / x ^ t) ^ p * v ^ k := by rw [div_pow, div_mul_eq_mul_div]

/-- Any relation with a coefficient invertible modulo p yields an explicit
shortening. All old slots are shifted by powers of the partner of the pivot. -/
theorem absorb_coprime [Algebra ℂ F] {e : ℕ} (hp : 1 < p) (he : e.Coprime p)
    {n : ℕ} (a b : Fin n → Fˣ) (x y w : Fˣ) (d : ℕ) (r s : Fin n → ℕ)
    (rel : x ^ e = w ^ p * (y ^ d * ∏ i, (a i) ^ r i * (b i) ^ s i)) :
    ∃ k < p, (∑ i, of p (a i) * of p (b i)) + of p x * of p y =
      ∑ i, of p (a i * (y ^ (s i * k))⁻¹) * of p (b i * y ^ (r i * k)) := by
  obtain ⟨w', k, hk, hx⟩ := normalize_relation hp he x w _ rel
  simp only [mul_pow, ← Finset.prod_pow, ← pow_mul] at hx
  refine ⟨k, hk, ?_⟩
  rw [hx, ← mul_assoc]
  exact absorb p (by omega) a b y w' (d * k) (fun i => r i * k) (fun i => s i * k)

end OMA.MilnorSlotAbsorption

theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H3_R1.H1 := by
  intro F _ _ p hp
  constructor
  · intro a b
    rw [MilnorK.of_inv, OMA.MilnorSlotAbsorption.neg_right]
    exact OMA.MilnorSlotAbsorption.swap p hp a b
  · intro n a b y w d r s
    exact OMA.MilnorSlotAbsorption.absorb p hp a b y w d r s
