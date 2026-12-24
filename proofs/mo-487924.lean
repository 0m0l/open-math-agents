import OMAStatements.S_mo_487924
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_487924 Finset

lemma sum_comp_surj {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (g : H → ℝ) :
    (∑ y, g (φ y)) / (Fintype.card G : ℝ) = (∑ x, g x) / (Fintype.card H : ℝ) := by
  classical
  have key : ∀ g : H → ℝ, ∑ y, g (φ y) = ((univ.filter fun y => φ y = 0).card : ℝ) * ∑ x, g x := by
    intro g
    rw [← Finset.sum_fiberwise univ φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g x) (fun y hy => by rw [(mem_filter.1 hy).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ x) (hφ 0)
  have h1 := key fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [key g, div_eq_div_iff hG hH, h1]
  ring

lemma ite_and_cast (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    ((if P ∧ Q then 1 else 0 : ℕ) : ℝ) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

section arith
variable {p n : ℕ} [Fact p.Prime]

lemma dvd_iff' {m M : ℕ} (hm : m ≤ M) (f : MvPolynomial (Fin n) ℤ) (y : Fin n → ZMod (p ^ M)) :
    ((p ^ m : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((y j).val : ℤ)) f ↔
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m)))
        (fun j => ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (y j)) f = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := MvPolynomial.eval₂_comp_left (Int.castRingHom (ZMod (p ^ m))) (RingHom.id ℤ)
    (fun j ↦ ((y j).val : ℤ)) f
  rw [MvPolynomial.eval₂_id, RingHom.comp_id] at h
  have h2 : (⇑(Int.castRingHom (ZMod (p ^ m))) ∘ fun j ↦ ((y j).val : ℤ)) =
      (fun j => ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (y j)) := by
    funext j; simp
  rw [h2] at h
  rw [← h]; simp

noncomputable def I (p m : ℕ) (u : ℤ) : ℝ := if ((p ^ m : ℕ) : ℤ) ∣ u then 1 else 0

noncomputable abbrev ev {M : ℕ} (f : MvPolynomial (Fin n) ℤ) (x : Fin n → ZMod (p ^ M)) : ℤ :=
  MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f

lemma card_fn (M : ℕ) : (Fintype.card (Fin n → ZMod (p ^ M)) : ℝ) = (p : ℝ) ^ (n * M) := by
  simp [ZMod.card, ← pow_mul, mul_comm]

lemma jd (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b M : ℕ) : jointDensity2 p n f₁ f₂ a b M =
    (∑ x : Fin n → ZMod (p ^ M), I p a (ev f₁ x) * I p b (ev f₂ x)) /
      (Fintype.card (Fin n → ZMod (p ^ M)) : ℝ) := by
  rw [jointDensity2, card_fn, Finset.card_filter, Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun x _ => ite_and_cast _ _

def red {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : (Fin n → ZMod (p ^ M₂)) →+ (Fin n → ZMod (p ^ M₁)) where
  toFun y j := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ M₁)) (y j)
  map_zero' := by funext j; exact map_zero _
  map_add' x y := by funext j; exact map_add _ _ _

lemma red_surj {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : Function.Surjective (red (p := p) (n := n) h) := by
  intro x
  choose y hy using fun j => ZMod.castHom_surjective (pow_dvd_pow p h) (x j)
  exact ⟨y, funext hy⟩

lemma I_red {m M₁ M₂ : ℕ} (hm : m ≤ M₁) (h : M₁ ≤ M₂) (f : MvPolynomial (Fin n) ℤ)
    (y : Fin n → ZMod (p ^ M₂)) : I p m (ev f (red h y)) = I p m (ev f y) := by
  have : ((p ^ m : ℕ) : ℤ) ∣ ev f (red h y) ↔ ((p ^ m : ℕ) : ℤ) ∣ ev f y := by
    rw [ev, ev, dvd_iff' hm, dvd_iff' (hm.trans h)]
    have : (fun j => ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (red h y j)) =
        (fun j => ZMod.castHom (pow_dvd_pow p (hm.trans h)) (ZMod (p ^ m)) (y j)) := by
      funext j
      exact congrArg (fun r : ZMod (p ^ M₂) →+* ZMod (p ^ m) => r (y j))
        (Subsingleton.elim ((ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))).comp
          (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ M₁)))) _)
    rw [this]
  simp only [I, this]

lemma lvl (f₁ f₂ : MvPolynomial (Fin n) ℤ) {a b M₁ M₂ : ℕ} (h : max a b ≤ M₁) (h' : M₁ ≤ M₂) :
    jointDensity2 p n f₁ f₂ a b M₁ = jointDensity2 p n f₁ f₂ a b M₂ := by
  rw [jd, jd, ← sum_comp_surj (red h') (red_surj h')]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [I_red (le_of_max_le_left h), I_red (le_of_max_le_right h)]

lemma dvd_self (m : ℕ) (f : MvPolynomial (Fin n) ℤ) (y : Fin n → ZMod (p ^ m)) :
    ((p ^ m : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((y j).val : ℤ)) f ↔
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m))) y f = 0 := by
  rw [dvd_iff' le_rfl]
  have : (fun j => ZMod.castHom (pow_dvd_pow p le_rfl) (ZMod (p ^ m)) (y j)) = y := by
    funext j; simp
  rw [this]

lemma cd1 (f g : MvPolynomial (Fin n) ℤ) (m : ℕ) :
    congDensity p n f m = jointDensity2 p n f g m 0 m := by
  rw [congDensity, jointDensity2]
  congr 3
  ext x
  simp only [mem_filter, dvd_self]
  simp

lemma cd2 (f g : MvPolynomial (Fin n) ℤ) (m : ℕ) :
    congDensity p n f m = jointDensity2 p n g f 0 m m := by
  rw [congDensity, jointDensity2]
  congr 3
  ext x
  simp only [mem_filter, dvd_self]
  simp

noncomputable def J (p m : ℕ) (u : ℤ) : ℝ := I p m u - I p (m + 1) u

lemma J_eq (m : ℕ) (u : ℤ) : J p m u =
    if ((p ^ m : ℕ) : ℤ) ∣ u ∧ ¬ ((p ^ (m + 1) : ℕ) : ℤ) ∣ u then 1 else 0 := by
  have : ((p ^ (m + 1) : ℕ) : ℤ) ∣ u → ((p ^ m : ℕ) : ℤ) ∣ u :=
    fun h => dvd_trans (by exact_mod_cast pow_dvd_pow p (Nat.le_succ m)) h
  unfold J I
  split_ifs <;> simp_all

lemma st (f₁ f₂ : MvPolynomial (Fin n) ℤ) {a b M : ℕ} (h : max a b + 1 ≤ M) :
    stratum2 p n f₁ f₂ a b = (∑ x : Fin n → ZMod (p ^ M), J p a (ev f₁ x) * J p b (ev f₂ x)) /
      (Fintype.card (Fin n → ZMod (p ^ M)) : ℝ) := by
  unfold stratum2
  simp only
  rw [lvl f₁ f₂ (by omega) h, lvl f₁ f₂ (by omega) h, lvl f₁ f₂ (by omega) h,
    lvl f₁ f₂ (by omega) h, jd, jd, jd, jd, ← sub_div, ← sub_div, ← add_div]
  congr 1
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold J; ring

lemma J_nonneg (m : ℕ) (u : ℤ) : 0 ≤ J p m u := by rw [J_eq]; split_ifs <;> norm_num
lemma J_le (m : ℕ) (u : ℤ) : J p m u ≤ 1 := by rw [J_eq]; split_ifs <;> norm_num
lemma I_nonneg (m : ℕ) (u : ℤ) : 0 ≤ I p m u := by unfold I; split_ifs <;> norm_num
lemma I_le (m : ℕ) (u : ℤ) : I p m u ≤ 1 := by unfold I; split_ifs <;> norm_num

lemma avg_nonneg {G : Type} [Fintype G] (g : G → ℝ) (h : ∀ x, 0 ≤ g x) :
    0 ≤ (∑ x, g x) / (Fintype.card G : ℝ) :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_mono {G : Type} [Fintype G] (g g' : G → ℝ) (h : ∀ x, g x ≤ g' x) :
    (∑ x, g x) / (Fintype.card G : ℝ) ≤ (∑ x, g' x) / (Fintype.card G : ℝ) :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_le_one {G : Type} [Fintype G] (g : G → ℝ) (h : ∀ x, g x ≤ 1) :
    (∑ x, g x) / (Fintype.card G : ℝ) ≤ 1 := by
  refine div_le_one_of_le₀ ((sum_le_sum fun x _ => h x).trans ?_) (Nat.cast_nonneg _)
  simp

lemma st_nonneg (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) : 0 ≤ stratum2 p n f₁ f₂ a b := by
  rw [st f₁ f₂ le_rfl]
  exact avg_nonneg _ fun x => mul_nonneg (J_nonneg _ _) (J_nonneg _ _)

lemma st_le (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) : stratum2 p n f₁ f₂ a b ≤ 1 := by
  rw [st f₁ f₂ le_rfl]
  exact avg_le_one _ fun x => mul_le_one₀ (J_le _ _) (J_nonneg _ _) (J_le _ _)

lemma st_comm (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) :
    stratum2 p n f₁ f₂ a b = stratum2 p n f₂ f₁ b a := by
  rw [st f₁ f₂ le_rfl, st f₂ f₁ (show max b a + 1 ≤ max a b + 1 by omega)]
  congr 1
  exact sum_congr rfl fun x _ => mul_comm _ _

lemma st_card (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m₁ m₂ : ℕ) : stratum2 p n f₁ f₂ m₁ m₂ =
          ((Finset.univ.filter fun x : Fin n → ZMod (p ^ (max m₁ m₂ + 1)) ↦
              ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
              ¬ ((p ^ (m₁ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
              ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
              ¬ ((p ^ (m₂ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card : ℝ) /
            ((p : ℝ) ^ (n * (max m₁ m₂ + 1))) := by
  rw [st f₁ f₂ le_rfl, card_fn, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [J_eq, J_eq, ← ite_and_cast]
  simp only [and_assoc]

noncomputable def C (p n : ℕ) [Fact p.Prime] (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) : ℝ :=
  jointDensity2 p n f₁ f₂ a b (max a b)

lemma st_C (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) : stratum2 p n f₁ f₂ a b =
    C p n f₁ f₂ a b - C p n f₁ f₂ (a + 1) b - C p n f₁ f₂ a (b + 1) + C p n f₁ f₂ (a + 1) (b + 1) := by
  unfold stratum2 C
  simp only
  rw [lvl f₁ f₂ le_rfl (show max a b ≤ max a b + 1 by omega),
    lvl f₁ f₂ le_rfl (show max (a + 1) b ≤ max a b + 1 by omega),
    lvl f₁ f₂ le_rfl (show max a (b + 1) ≤ max a b + 1 by omega),
    lvl f₁ f₂ le_rfl (show max (a + 1) (b + 1) ≤ max a b + 1 by omega)]

lemma C_nonneg (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) : 0 ≤ C p n f₁ f₂ a b := by
  rw [C, jd]
  exact avg_nonneg _ fun x => mul_nonneg (I_nonneg _ _) (I_nonneg _ _)

lemma C_le (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) : C p n f₁ f₂ a b ≤ 1 := by
  rw [C, jd]
  exact avg_le_one _ fun x => mul_le_one₀ (I_le _ _) (I_nonneg _ _) (I_le _ _)

lemma I_zero (u : ℤ) : I p 0 u = 1 := by simp [I]

lemma C_le_right (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a b : ℕ) :
    C p n f₁ f₂ a b ≤ congDensity p n f₂ b := by
  rw [cd2 f₂ f₁, lvl f₁ f₂ (by omega) (show b ≤ max a b by omega), C, jd, jd]
  refine avg_mono _ _ fun x => ?_
  rw [I_zero]
  exact mul_le_mul_of_nonneg_right (I_le _ _) (I_nonneg _ _)

lemma C_zero (f₁ f₂ : MvPolynomial (Fin n) ℤ) : C p n f₁ f₂ 0 0 = 1 := by
  rw [C, jd]
  simp [I]

lemma C_left (f₁ f₂ : MvPolynomial (Fin n) ℤ) (a : ℕ) : C p n f₁ f₂ a 0 = congDensity p n f₁ a := by
  rw [C, max_eq_left (Nat.zero_le _), ← cd1]

lemma cd_nonneg (f : MvPolynomial (Fin n) ℤ) (m : ℕ) : 0 ≤ congDensity p n f m :=
  C_left (p := p) f f m ▸ C_nonneg f f m 0

lemma cd_le (f : MvPolynomial (Fin n) ℤ) (m : ℕ) : congDensity p n f m ≤ 1 :=
  C_left (p := p) f f m ▸ C_le f f m 0

lemma cd_zero (f : MvPolynomial (Fin n) ℤ) : congDensity p n f 0 = 1 :=
  C_left (p := p) f f 0 ▸ C_zero f f

lemma I_pow (a i : ℕ) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    I p a ((p : ℤ) ^ i * u) = if a ≤ i then 1 else 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : ((p ^ a : ℕ) : ℤ) ∣ (p : ℤ) ^ i * u ↔ a ≤ i := by
    push_cast
    constructor
    · intro h
      by_contra hlt
      apply hu
      have h2 : (p : ℤ) ^ i * p ∣ (p : ℤ) ^ i * u := by
        rw [← pow_succ]; exact (pow_dvd_pow _ (by omega)).trans h
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 h2
    · intro h; exact (pow_dvd_pow _ h).mul_right _
  simp only [I, this]

lemma J_pow (a i : ℕ) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    J p a ((p : ℤ) ^ i * u) = if a = i then 1 else 0 := by
  rw [J, I_pow _ _ _ hu, I_pow _ _ _ hu]
  split_ifs <;> first | omega | norm_num

lemma J_zero (a : ℕ) : J p a 0 = 0 := by simp [J, I]

lemma J_conv (m : ℕ) (u v : ℤ) :
    ∑ x ∈ HasAntidiagonal.antidiagonal m, J p x.1 u * J p x.2 v = J p m (u * v) := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  by_cases hu : u = 0
  · simp [hu, J_zero]
  by_cases hv : v = 0
  · simp [hv, J_zero]
  have ex : ∀ u : ℤ, u ≠ 0 → ∃ i u', ¬ (p : ℤ) ∣ u' ∧ u = (p : ℤ) ^ i * u' := by
    intro u hu
    obtain ⟨c, h1, h2⟩ := (FiniteMultiplicity.of_prime_left hp hu).exists_eq_pow_mul_and_not_dvd
    exact ⟨_, c, h2, h1⟩
  obtain ⟨i, u', hu', rfl⟩ := ex u hu
  obtain ⟨j, v', hv', rfl⟩ := ex v hv
  have : (p : ℤ) ^ i * u' * ((p : ℤ) ^ j * v') = (p : ℤ) ^ (i + j) * (u' * v') := by ring
  rw [this, J_pow _ _ _ (fun h => (hp.dvd_or_dvd h).elim hu' hv')]
  simp only [J_pow _ _ _ hu', J_pow _ _ _ hv']
  have : ∀ x : ℕ × ℕ, ((if x.1 = i then (1:ℝ) else 0) * if x.2 = j then 1 else 0) =
      if x = (i, j) then 1 else 0 := by
    intro x
    by_cases h1 : x.1 = i <;> by_cases h2 : x.2 = j <;> simp [h1, h2, Prod.ext_iff]
  simp only [this, Finset.sum_ite_eq', HasAntidiagonal.mem_antidiagonal]
  simp only [eq_comm]

lemma st_conv (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m : ℕ) :
    ∑ x ∈ HasAntidiagonal.antidiagonal m, stratum2 p n f₁ f₂ x.1 x.2 =
      congDensity p n (f₁ * f₂) m - congDensity p n (f₁ * f₂) (m + 1) := by
  rw [cd1 _ 0 m, cd1 _ 0 (m + 1), lvl _ _ (show max m 0 ≤ m by omega) (Nat.le_succ m), jd, jd,
    ← sub_div, ← sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun x hx => st f₁ f₂ (M := m + 1) (by
    have := HasAntidiagonal.mem_antidiagonal.1 hx; omega)), ← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [J_conv, I_zero, mul_one, mul_one, ← J, ev, ev, ev, map_mul]

def two {a b M : ℕ} (i j : Fin n) (ha : a ≤ M) (hb : b ≤ M) :
    (Fin n → ZMod (p ^ M)) →+ ZMod (p ^ a) × ZMod (p ^ b) where
  toFun y := (ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a)) (y i),
    ZMod.castHom (pow_dvd_pow p hb) (ZMod (p ^ b)) (y j))
  map_zero' := by ext <;> exact map_zero _
  map_add' x y := by ext <;> exact map_add _ _ _

lemma two_surj {a b M : ℕ} {i j : Fin n} (hij : i ≠ j) (ha : a ≤ M) (hb : b ≤ M) :
    Function.Surjective (two (p := p) i j ha hb) := by
  rintro ⟨u, v⟩
  obtain ⟨u', hu⟩ := ZMod.castHom_surjective (pow_dvd_pow p ha) u
  obtain ⟨v', hv⟩ := ZMod.castHom_surjective (pow_dvd_pow p hb) v
  refine ⟨fun k => if k = i then u' else v', Prod.ext ?_ ?_⟩
  · change ZMod.castHom _ _ (if i = i then u' else v') = u
    rw [if_pos rfl, hu]
  · change ZMod.castHom _ _ (if j = i then u' else v') = v
    rw [if_neg hij.symm, hv]

lemma C_coord {i j : Fin n} (hij : i ≠ j) (a b : ℕ) :
    C p n (MvPolynomial.X i) (MvPolynomial.X j) a b = ((p : ℝ)⁻¹) ^ a * ((p : ℝ)⁻¹) ^ b := by
  have ha : a ≤ max a b := le_max_left _ _
  have hb : b ≤ max a b := le_max_right _ _
  have h := sum_comp_surj (two (p := p) i j ha hb) (two_surj hij ha hb)
    (fun x => if x = 0 then 1 else 0)
  rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _), Fintype.card_prod, ZMod.card, ZMod.card] at h
  rw [C, jd]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [I, ev, dvd_iff' ha, dvd_iff' hb, MvPolynomial.eval₂_X]
    have : two (p := p) i j ha hb x = 0 ↔
      ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a)) (x i) = 0 ∧
      ZMod.castHom (pow_dvd_pow p hb) (ZMod (p ^ b)) (x j) = 0 := Prod.ext_iff
    simp only [this, ite_and, ite_mul, one_mul, zero_mul]
  · push_cast
    rw [one_div, mul_inv, inv_pow, inv_pow]

lemma st_coord {i j : Fin n} (hij : i ≠ j) (a b : ℕ) :
    stratum2 p n (MvPolynomial.X i) (MvPolynomial.X j) a b =
      ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ a) * ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ b) := by
  rw [st_C, C_coord hij, C_coord hij, C_coord hij, C_coord hij]
  ring

end arith

lemma bs1 (c : ℕ → ℝ) (h0 : ∀ m, 0 ≤ c m) (h1 : ∀ m, c m ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun m => (c m : ℂ) * t ^ m := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg t) ht) fun m => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0 m)]
  exact mul_le_of_le_one_left (by positivity) (h1 m)

lemma bs2 (c : ℕ → ℕ → ℝ) (h0 : ∀ a b, 0 ≤ c a b) (h1 : ∀ a b, c a b ≤ 1) {t u : ℂ}
    (ht : ‖t‖ < 1) (hu : ‖u‖ < 1) :
    Summable fun m : ℕ × ℕ => (c m.1 m.2 : ℂ) * (t ^ m.1 * u ^ m.2) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg u) hu) (fun _ => by positivity)
    (fun _ => by positivity)) fun m => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0 _ _)]
  exact mul_le_of_le_one_left (by positivity) (h1 _ _)

lemma abel1 (c : ℕ → ℝ) (h0 : ∀ m, 0 ≤ c m) (h1 : ∀ m, c m ≤ 1) (hc : c 0 = 1) {t : ℂ}
    (ht : ‖t‖ < 1) : (Summable fun m => ((c m - c (m + 1) : ℝ) : ℂ) * t ^ m) ∧
    ∑' m, ((c m - c (m + 1) : ℝ) : ℂ) * t ^ m = 1 - (1 - t) * ∑' m, (c (m + 1) : ℂ) * t ^ m := by
  have s0 := bs1 c h0 h1 ht
  have s1 := bs1 (fun m => c (m + 1)) (fun m => h0 _) (fun m => h1 _) ht
  have e : (fun m => ((c m - c (m + 1) : ℝ) : ℂ) * t ^ m) =
      fun m => (c m : ℂ) * t ^ m - (c (m + 1) : ℂ) * t ^ m := by
    funext m; push_cast; ring
  rw [e]
  refine ⟨s0.sub s1, ?_⟩
  rw [s0.tsum_sub s1, s0.tsum_eq_zero_add, hc]
  have : ∑' m, (c (m + 1) : ℂ) * t ^ (m + 1) = t * ∑' m, (c (m + 1) : ℂ) * t ^ m := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  rw [this]; push_cast; ring

lemma split_r {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' m, F m = ∑' a, F (a, 0) + ∑' m : ℕ × ℕ, F (m.1, m.2 + 1) := by
  have h' : Summable fun m : ℕ × ℕ => F (m.1, m.2 + 1) :=
    hF.comp_injective (i := fun m : ℕ × ℕ => (m.1, m.2 + 1)) (by
      intro x y h; simp only [Prod.mk.injEq] at h; ext <;> omega)
  have h0 : Summable fun a : ℕ => F (a, 0) :=
    hF.comp_injective (i := fun a : ℕ => (a, 0)) (by
      intro x y h; simpa using h)
  rw [hF.tsum_prod, h'.tsum_prod, ← h0.tsum_add h'.prod]
  congr 1; funext a
  exact (hF.prod_factor a).tsum_eq_zero_add

lemma split_l {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' m, F m = ∑' b, F (0, b) + ∑' m : ℕ × ℕ, F (m.1 + 1, m.2) := by
  have := split_r (F := fun m => F m.swap) ((Equiv.prodComm ℕ ℕ).summable_iff.2 hF)
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq F, ← (Equiv.prodComm ℕ ℕ).tsum_eq fun m : ℕ × ℕ => F (m.1 + 1, m.2)]
  exact this

lemma abel2 (c : ℕ → ℕ → ℝ) (h0 : ∀ a b, 0 ≤ c a b) (h1 : ∀ a b, c a b ≤ 1) (hc : c 0 0 = 1)
    {t u : ℂ} (ht : ‖t‖ < 1) (hu : ‖u‖ < 1) :
    (Summable fun m : ℕ × ℕ => ((c m.1 m.2 - c (m.1 + 1) m.2 - c m.1 (m.2 + 1)
      + c (m.1 + 1) (m.2 + 1) : ℝ) : ℂ) * (t ^ m.1 * u ^ m.2)) ∧
    ∑' m : ℕ × ℕ, ((c m.1 m.2 - c (m.1 + 1) m.2 - c m.1 (m.2 + 1)
      + c (m.1 + 1) (m.2 + 1) : ℝ) : ℂ) * (t ^ m.1 * u ^ m.2) =
    1 - (1 - t) * (∑' a, (c (a + 1) 0 : ℂ) * t ^ a) - (1 - u) * (∑' b, (c 0 (b + 1) : ℂ) * u ^ b)
      + (1 - t) * (1 - u) * ∑' m : ℕ × ℕ, (c (m.1 + 1) (m.2 + 1) : ℂ) * (t ^ m.1 * u ^ m.2) := by
  have s00 := bs2 c h0 h1 ht hu
  have s10 := bs2 (fun a b => c (a + 1) b) (fun _ _ => h0 _ _) (fun _ _ => h1 _ _) ht hu
  have s01 := bs2 (fun a b => c a (b + 1)) (fun _ _ => h0 _ _) (fun _ _ => h1 _ _) ht hu
  have s11 := bs2 (fun a b => c (a + 1) (b + 1)) (fun _ _ => h0 _ _) (fun _ _ => h1 _ _) ht hu
  have e : (fun m : ℕ × ℕ => ((c m.1 m.2 - c (m.1 + 1) m.2 - c m.1 (m.2 + 1)
      + c (m.1 + 1) (m.2 + 1) : ℝ) : ℂ) * (t ^ m.1 * u ^ m.2)) =
      fun m => (c m.1 m.2 : ℂ) * (t ^ m.1 * u ^ m.2) - (c (m.1 + 1) m.2 : ℂ) * (t ^ m.1 * u ^ m.2)
        - (c m.1 (m.2 + 1) : ℂ) * (t ^ m.1 * u ^ m.2)
        + (c (m.1 + 1) (m.2 + 1) : ℂ) * (t ^ m.1 * u ^ m.2) := by
    funext m; push_cast; ring
  rw [e]
  refine ⟨((s00.sub s10).sub s01).add s11, ?_⟩
  rw [((s00.sub s10).sub s01).tsum_add s11, (s00.sub s10).tsum_sub s01, s00.tsum_sub s10]
  have s0b := bs1 (fun b => c 0 b) (fun _ => h0 _ _) (fun _ => h1 _ _) hu
  have e1 : ∑' b, (c 0 b : ℂ) * u ^ b = 1 + u * ∑' b, (c 0 (b + 1) : ℂ) * u ^ b := by
    rw [s0b.tsum_eq_zero_add, hc, ← tsum_mul_left]
    congr 1
    · simp
    · congr 1; funext m; ring
  have e2 := split_l s00
  have e3 := split_r s10
  have e4 := split_l s01
  have r1 : ∑' m : ℕ × ℕ, (c (m.1 + 1) m.2 : ℂ) * (t ^ (m.1 + 1) * u ^ m.2) =
      t * ∑' m : ℕ × ℕ, (c (m.1 + 1) m.2 : ℂ) * (t ^ m.1 * u ^ m.2) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  have r2 : ∑' m : ℕ × ℕ, (c (m.1 + 1) (m.2 + 1) : ℂ) * (t ^ m.1 * u ^ (m.2 + 1)) =
      u * ∑' m : ℕ × ℕ, (c (m.1 + 1) (m.2 + 1) : ℂ) * (t ^ m.1 * u ^ m.2) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  have r3 : ∑' m : ℕ × ℕ, (c (m.1 + 1) (m.2 + 1) : ℂ) * (t ^ (m.1 + 1) * u ^ m.2) =
      t * ∑' m : ℕ × ℕ, (c (m.1 + 1) (m.2 + 1) : ℂ) * (t ^ m.1 * u ^ m.2) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  simp only [pow_zero, one_mul, mul_one] at e2 e3 e4
  rw [r1, e1] at e2
  rw [r2] at e3
  rw [r3] at e4
  rw [e2, e4, e3]
  ring

lemma marg (μ : ℕ → ℕ → ℝ) (ν : ℕ → ℝ) (h0 : ∀ a b, 0 ≤ μ a b) (h : ∀ a, HasSum (μ a) (ν a))
    (h1 : ∀ a, ν a ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) :
    ∑' m : ℕ × ℕ, (μ m.1 m.2 : ℂ) * (t ^ m.1 * 1) = ∑' a, (ν a : ℂ) * t ^ a := by
  have hν : ∀ a, 0 ≤ ν a := fun a => (h a).nonneg (h0 a)
  have hr : Summable fun m : ℕ × ℕ => μ m.1 m.2 * ‖t‖ ^ m.1 := by
    have hn : (0 : ℕ × ℕ → ℝ) ≤ fun m : ℕ × ℕ => μ m.1 m.2 * ‖t‖ ^ m.1 :=
      fun m => mul_nonneg (h0 _ _) (pow_nonneg (norm_nonneg _) _)
    have hf : ∀ a, HasSum (fun b => μ a b * ‖t‖ ^ a) (ν a * ‖t‖ ^ a) :=
      fun a => (h a).mul_right (‖t‖ ^ a)
    have e2 : (fun a => ∑' b, μ a b * ‖t‖ ^ a) = fun a => ν a * ‖t‖ ^ a :=
      funext fun a => (hf a).tsum_eq
    have h3 : Summable fun a => ν a * ‖t‖ ^ a :=
      Summable.of_nonneg_of_le (fun a => mul_nonneg (hν a) (pow_nonneg (norm_nonneg _) _))
        (fun a => mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (h1 a))
        (summable_geometric_of_lt_one (norm_nonneg t) ht)
    rw [← e2] at h3
    exact (summable_prod_of_nonneg hn).2 ⟨fun a => (hf a).summable, h3⟩
  have hs : Summable fun m : ℕ × ℕ => (μ m.1 m.2 : ℂ) * (t ^ m.1 * 1) := by
    refine Summable.of_norm_bounded hr fun m => le_of_eq ?_
    rw [mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0 _ _)]
  rw [hs.tsum_prod]
  congr 1; funext a
  have hc : HasSum (fun b => (μ a b : ℂ)) (ν a : ℂ) := Complex.hasSum_ofReal.2 (h a)
  simpa only [mul_one] using (hc.mul_right (t ^ a)).tsum_eq

lemma antidiag {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' m, F m = ∑' m, ∑ x ∈ HasAntidiagonal.antidiagonal m, F x := by
  have hs := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 hF
  rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
  refine (hs.tsum_sigma' fun m => (hasSum_fintype _).summable).trans ?_
  congr 1; funext m
  exact Finset.tsum_subtype (HasAntidiagonal.antidiagonal m) F

lemma tele (g : ℕ → ℝ) (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (h0 : ∀ b, 0 ≤ g b - g (b + 1)) : HasSum (fun b => g b - g (b + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  simp only [Finset.sum_range_sub']
  simpa using hg.const_sub (g 0)

lemma pw {p : ℕ} (s : ℂ) (m : ℕ) : (p : ℂ) ^ (-(m : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ m := by
  rw [← Complex.cpow_nat_mul]; congr 1; ring

lemma pn {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa using hs)

lemma geom {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun a : ℕ => (1 - (p : ℂ)⁻¹) * ((p : ℂ)⁻¹ * (p : ℂ) ^ (-s)) ^ a)
      ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hn : ‖(p : ℂ)⁻¹ * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp1).trans_lt (pn hp hs)
  have e : (p : ℂ) ^ (-(1 : ℂ) - s) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  rw [e, div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hn).mul_left _

lemma tsum_prod_mul {f g : ℕ → ℂ} (hf : Summable f) (hg : Summable g) :
    ∑' m : ℕ × ℕ, f m.1 * g m.2 = (∑' a, f a) * ∑' b, g b :=
  (tsum_mul_tsum_of_summable_norm hf.norm hg.norm).symm

section final
variable {p n : ℕ} [hp : Fact p.Prime]

lemma ig (f : MvPolynomial (Fin n) ℤ) (s : ℂ) : igusaZeta p n f s =
    ∑' m : ℕ, ((congDensity p n f m - congDensity p n f (m + 1) : ℝ) : ℂ) *
      ((p : ℂ) ^ (-s)) ^ m := by
  simp only [igusaZeta, pw]

lemma mu (f₁ f₂ : MvPolynomial (Fin n) ℤ) (s₁ s₂ : ℂ) : multiIgusaZeta2 p n f₁ f₂ s₁ s₂ =
    ∑' m : ℕ × ℕ, (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) *
      (((p : ℂ) ^ (-s₁)) ^ m.1 * ((p : ℂ) ^ (-s₂)) ^ m.2) := by
  simp only [multiIgusaZeta2, pw]

lemma mu_comm (f₁ f₂ : MvPolynomial (Fin n) ℤ) (s₁ s₂ : ℂ) :
    multiIgusaZeta2 p n f₁ f₂ s₁ s₂ = multiIgusaZeta2 p n f₂ f₁ s₂ s₁ := by
  rw [mu, mu, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  congr 1; funext m
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [st_comm, mul_comm (_ ^ m.2)]

lemma part6 (f₁ f₂ : MvPolynomial (Fin n) ℤ)
    (h : Filter.Tendsto (congDensity p n f₂) Filter.atTop (nhds 0)) {s : ℂ} (hs : 0 < s.re) :
    multiIgusaZeta2 p n f₁ f₂ s 0 = igusaZeta p n f₁ s := by
  rw [mu, ig]
  simp only [neg_zero, Complex.cpow_zero, one_pow]
  refine marg (stratum2 p n f₁ f₂) _ (st_nonneg f₁ f₂) (fun a => ?_) (fun a => ?_) (pn hp.out hs)
  · have hC : ∀ a, Filter.Tendsto (C p n f₁ f₂ a) Filter.atTop (nhds 0) := fun a =>
      squeeze_zero (C_nonneg f₁ f₂ a) (C_le_right f₁ f₂ a) h
    have e : ∀ b, stratum2 p n f₁ f₂ a b = (C p n f₁ f₂ a b - C p n f₁ f₂ (a + 1) b) -
        (C p n f₁ f₂ a (b + 1) - C p n f₁ f₂ (a + 1) (b + 1)) := fun b => by rw [st_C]; ring
    have := tele (fun b => C p n f₁ f₂ a b - C p n f₁ f₂ (a + 1) b)
      (by simpa using (hC a).sub (hC (a + 1))) (fun b => by
        have := st_nonneg (p := p) f₁ f₂ a b
        rwa [e] at this)
    simp only [C_left, ← e] at this
    exact this
  · linarith [cd_le (p := p) f₁ a, cd_nonneg (p := p) f₁ (a + 1)]

lemma part8 (f₁ f₂ : MvPolynomial (Fin n) ℤ) {s : ℂ} (hs : 0 < s.re) :
    multiIgusaZeta2 p n f₁ f₂ s s = igusaZeta p n (f₁ * f₂) s := by
  have h := bs2 (stratum2 p n f₁ f₂) (st_nonneg f₁ f₂) (st_le f₁ f₂) (pn hp.out hs) (pn hp.out hs)
  rw [mu, ig, antidiag h]
  congr 1; funext m
  rw [← st_conv, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← pow_add, HasAntidiagonal.mem_antidiagonal.1 hx]

lemma part9 {i j : Fin n} (hij : i ≠ j) {s₁ s₂ : ℂ} (h₁ : 0 < s₁.re) (h₂ : 0 < s₂.re) :
    multiIgusaZeta2 p n (MvPolynomial.X i) (MvPolynomial.X j) s₁ s₂ =
      ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s₁))) *
      ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s₂))) := by
  have g1 := geom hp.out h₁
  have g2 := geom hp.out h₂
  rw [mu, ← g1.tsum_eq, ← g2.tsum_eq, ← tsum_prod_mul g1.summable g2.summable]
  congr 1; funext m
  rw [st_coord hij]
  push_cast
  rw [mul_pow, mul_pow]
  ring

end final

end OMA_Helpers

open OMA_Helpers OMA.S_mo_487924 in
theorem OMA.solution : type_of% @OMA.S_mo_487924.main := by
  intro p n hp f₁ f₂
  refine ⟨fun m₁ m₂ M₁ M₂ h h' => lvl f₁ f₂ h h', fun m => ?_,
    fun m₁ m₂ => ⟨st_card f₁ f₂ m₁ m₂, st_nonneg f₁ f₂ m₁ m₂, st_le f₁ f₂ m₁ m₂⟩,
    fun s hs => ?_, fun s₁ s₂ h₁ h₂ => ?_, fun h s hs => part6 f₁ f₂ h hs,
    fun h s hs => (mu_comm f₁ f₂ 0 s).trans (part6 f₂ f₁ h hs), fun s hs => part8 f₁ f₂ hs,
    fun hn s₁ s₂ h₁ h₂ => part9 (by simp) h₁ h₂⟩
  · rw [jointDensity2]
    simp only [dvd_self]
  · rw [ig]
    simp only [pw]
    exact abel1 _ (cd_nonneg f₁) (cd_le f₁) (cd_zero f₁) (pn hp.out hs)
  · have h := abel2 (C p n f₁ f₂) (C_nonneg f₁ f₂) (C_le f₁ f₂) (C_zero f₁ f₂)
      (pn hp.out h₁) (pn hp.out h₂)
    simp only [← st_C] at h
    rw [mu]
    simp only [pw]
    have e1 : ∀ a, jointDensity2 p n f₁ f₂ (a + 1) 0 (a + 1) = C p n f₁ f₂ (a + 1) 0 :=
      fun a => (lvl f₁ f₂ le_rfl (by omega)).symm
    have e2 : ∀ a, jointDensity2 p n f₁ f₂ 0 (a + 1) (a + 1) = C p n f₁ f₂ 0 (a + 1) :=
      fun a => (lvl f₁ f₂ le_rfl (by omega)).symm
    have e3 : ∀ a b, jointDensity2 p n f₁ f₂ (a + 1) (b + 1) (max a b + 1) =
        C p n f₁ f₂ (a + 1) (b + 1) :=
      fun a b => (lvl f₁ f₂ le_rfl (by omega)).symm
    simp only [e1, e2, e3]
    exact h
