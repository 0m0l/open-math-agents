import OMAStatements.S_mo_158629
import Mathlib
-- Credit: @pankajarm

open PowerSeries OMA.S_mo_158629

namespace OMA.P158629

variable {R : Type} [CommRing R]

theorem ops_ext {A B : OnePlusSeries R} (h : ∀ n, coeff n A.1 = coeff n B.1) : A = B :=
  Subtype.ext (PowerSeries.ext h)

theorem ops_coeff0 (A : OnePlusSeries R) : coeff 0 A.1 = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]; exact A.2

theorem ops_isUnit (A : OnePlusSeries R) : IsUnit A.1 := by
  rw [isUnit_iff_constantCoeff, A.2]; exact isUnit_one

def Agree (N : ℕ) (F G : PowerSeries R) : Prop := (X : PowerSeries R) ^ N ∣ F - G

theorem agree_iff (N : ℕ) (F G : PowerSeries R) :
    Agree N F G ↔ ∀ j < N, coeff j F = coeff j G := by
  unfold Agree; rw [X_pow_dvd_iff]
  constructor
  · intro h j hj; have := h j hj; rw [map_sub] at this; exact sub_eq_zero.mp this
  · intro h j hj; rw [map_sub, h j hj, sub_self]

theorem agree_mul (N : ℕ) (F G D : PowerSeries R) (h : Agree N F G) :
    Agree N (F * D) (G * D) := by
  unfold Agree at *; rw [← sub_mul]; exact Dvd.dvd.mul_right h D

theorem agree_cancel (N : ℕ) (F G D : PowerSeries R) (hD : IsUnit D)
    (h : Agree N (F * D) (G * D)) : Agree N F G := by
  unfold Agree at *
  obtain ⟨u, rfl⟩ := hD
  have : F - G = (F * u - G * u) * ↑u⁻¹ := by
    rw [sub_mul, mul_assoc, mul_assoc, Units.mul_inv, mul_one, mul_one]
  rw [this]; exact Dvd.dvd.mul_right h _

theorem agree_succ (k : ℕ) (F G : PowerSeries R) (h : Agree k F G)
    (hk : coeff k F = coeff k G) : Agree (k + 1) F G := by
  rw [agree_iff] at *
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
  · exact h j h'
  · subst h'; exact hk

theorem coeff_substPow (k n : ℕ) (A : OnePlusSeries R) :
    coeff n (substPow k A).1 = if k ∣ n then coeff (n / k) A.1 else 0 := by
  simp [substPow, substPowRaw, coeff_mk]

/-- Euler factor `(1 - t^k)^(-c)`. -/
noncomputable def E (P : PowerStructure R) (k : ℕ) (c : R) : OnePlusSeries R :=
  P.pow (substPow k (oneSubX R)) (-c)

theorem E_eq (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) :
    E P k c = substPow k (P.pow (oneSubX R) (-c)) :=
  P.pow_substPow k hk (oneSubX R) (-c)

theorem E_coeff_lt (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) (i : ℕ)
    (hi0 : 0 < i) (hik : i < k) : coeff i (E P k c).1 = 0 := by
  rw [E_eq P k hk, coeff_substPow, if_neg]
  intro hd; exact absurd (Nat.le_of_dvd hi0 hd) (not_le.mpr hik)

theorem E_coeff_self (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) :
    coeff k (E P k c).1 = c := by
  rw [E_eq P k hk, coeff_substPow, if_pos (dvd_refl k), Nat.div_self hk,
    P.oneSubX_neg_coeff1]

/-- Multiplying by a series `1 + c t^k + O(t^(k+1))`. -/
theorem mul_near_one (k : ℕ) (hk : 1 ≤ k) (F Y : PowerSeries R) (hF : coeff 0 F = 1)
    (hY0 : coeff 0 Y = 1) (hY : ∀ i, 0 < i → i < k → coeff i Y = 0) :
    (∀ j < k, coeff j (F * Y) = coeff j F) ∧ coeff k (F * Y) = coeff k F + coeff k Y := by
  have hZ : (X : PowerSeries R) ^ k ∣ Y - 1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [map_sub, hY0, coeff_one, if_pos rfl, sub_self]
    · rw [map_sub, hY i h hi, coeff_one, if_neg (by omega), sub_zero]
  obtain ⟨W, hW⟩ := hZ
  have hYe : Y = 1 + X ^ k * W := by rw [← hW]; ring
  have hFY : F * Y = F + X ^ k * (F * W) := by rw [hYe]; ring
  have hYk : coeff k Y = coeff 0 W := by
    rw [hYe, map_add, coeff_one, if_neg (by omega), zero_add, coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hFY, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  · rw [hFY, map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hYk, coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hF, one_mul]

theorem mul_E (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) (F : OnePlusSeries R) :
    (∀ j < k, coeff j (mulSeries F (E P k c)).1 = coeff j F.1) ∧
      coeff k (mulSeries F (E P k c)).1 = coeff k F.1 + c := by
  have := mul_near_one k hk F.1 (E P k c).1 (ops_coeff0 F) (ops_coeff0 _)
    (fun i h0 h1 => E_coeff_lt P k hk c i h0 h1)
  rw [E_coeff_self P k hk] at this
  exact this

theorem prodSeries_congr (N : ℕ) (f g : ℕ → OnePlusSeries R)
    (h : ∀ k, 1 ≤ k → k ≤ N → f k = g k) : prodSeries N f = prodSeries N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show mulSeries (prodSeries n f) (f (n + 1)) = mulSeries (prodSeries n g) (g (n + 1))
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (n + 1) (by omega) le_rfl]

theorem prodSeries_succ (N : ℕ) (f : ℕ → OnePlusSeries R) :
    prodSeries (N + 1) f = mulSeries (prodSeries N f) (f (N + 1)) := rfl

/-- Recursive construction of the Euler exponents. -/
noncomputable def gseq (P : PowerStructure R) (A : OnePlusSeries R) : ℕ → ℕ → R
  | 0 => fun _ => 0
  | N + 1 => Function.update (gseq P A N) (N + 1)
      (coeff (N + 1) A.1 - coeff (N + 1) (prodSeries N (fun k => E P k (gseq P A N k))).1)

theorem gseq_stable (P : PowerStructure R) (A : OnePlusSeries R) (N : ℕ) :
    ∀ j ≤ N, gseq P A N j = gseq P A j j := by
  induction N with
  | zero => intro j hj; rw [Nat.le_zero.mp hj]
  | succ n ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with h | h
    · have hne : j ≠ n + 1 := by omega
      show Function.update (gseq P A n) (n + 1) _ j = _
      rw [Function.update_of_ne hne]; exact ih j (by omega)
    · subst h; rfl

theorem euler_exists (P : PowerStructure R) (A : OnePlusSeries R) :
    ∃ b : ℕ → R, ∀ N : ℕ, ∀ j ≤ N,
      coeff j (prodSeries N (fun k => E P k (b k))).1 = coeff j A.1 := by
  refine ⟨fun k => gseq P A k k, fun N => ?_⟩
  induction N with
  | zero =>
    intro j hj; rw [Nat.le_zero.mp hj, ops_coeff0, ops_coeff0]
  | succ n ih =>
    intro j hj
    rw [prodSeries_succ]
    obtain ⟨h1, h2⟩ := mul_E P (n + 1) (by omega) (gseq P A (n + 1) (n + 1))
      (prodSeries n (fun k => E P k (gseq P A k k)))
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with h | h
    · rw [h1 j (by omega)]; exact ih j (by omega)
    · subst h
      rw [h2]
      have hc : gseq P A (n + 1) (n + 1) = coeff (n + 1) A.1 -
          coeff (n + 1) (prodSeries n (fun k => E P k (gseq P A n k))).1 := by
        show Function.update (gseq P A n) (n + 1) _ (n + 1) = _
        rw [Function.update_self]
      rw [hc, prodSeries_congr n (fun k => E P k (gseq P A n k)) (fun k => E P k (gseq P A k k))
        (fun k _ h2 => by rw [gseq_stable P A n k h2])]
      ring

theorem euler_unique (P : PowerStructure R) (A : OnePlusSeries R) (b b' : ℕ → R)
    (hb : ∀ N : ℕ, ∀ j ≤ N, coeff j (prodSeries N (fun k => E P k (b k))).1 = coeff j A.1)
    (hb' : ∀ N : ℕ, ∀ j ≤ N, coeff j (prodSeries N (fun k => E P k (b' k))).1 = coeff j A.1) :
    ∀ k ≥ 1, b' k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have e1 := hb (n + 1) (n + 1) le_rfl
    have e2 := hb' (n + 1) (n + 1) le_rfl
    rw [prodSeries_succ, (mul_E P (n + 1) (by omega) _ _).2] at e1 e2
    rw [prodSeries_congr n (fun k => E P k (b' k)) (fun k => E P k (b k))
      (fun k h1 h2 => by rw [ih k (by omega) h1])] at e2
    linear_combination e2 - e1

theorem pow_oneSeries (P : PowerStructure R) (m : R) : P.pow (oneSeries R) m = oneSeries R := by
  have h := P.mul_pow (oneSeries R) (oneSeries R) m
  have h1 : mulSeries (oneSeries R) (oneSeries R) = oneSeries R :=
    Subtype.ext (mul_one (1 : PowerSeries R))
  rw [h1] at h
  have h2 := congrArg Subtype.val h
  apply Subtype.ext
  have hu := ops_isUnit (P.pow (oneSeries R) m)
  apply hu.mul_left_cancel
  show _ = (P.pow (oneSeries R) m).1 * 1
  rw [mul_one]; exact h2.symm

theorem pow_prod (P : PowerStructure R) (N : ℕ) (f : ℕ → OnePlusSeries R) (m : R) :
    P.pow (prodSeries N f) m = prodSeries N (fun k => P.pow (f k) m) := by
  induction N with
  | zero => exact pow_oneSeries P m
  | succ n ih => rw [prodSeries_succ, prodSeries_succ, P.mul_pow, ih]

theorem pow_E (P : PowerStructure R) (k : ℕ) (c m : R) :
    P.pow (E P k c) m = E P k (c * m) := by
  unfold E; rw [← P.pow_mul, neg_mul]

theorem pow_coeff_eq (P : PowerStructure R) (A : OnePlusSeries R) (b : ℕ → R)
    (hb : ∀ N : ℕ, ∀ j ≤ N, coeff j (prodSeries N (fun k => E P k (b k))).1 = coeff j A.1)
    (m : R) (n : ℕ) :
    coeff n (P.pow A m).1 = coeff n (prodSeries n (fun k => E P k (b k * m))).1 := by
  have h := P.pow_congr (n + 1) A (prodSeries n (fun k => E P k (b k))) m
    (fun j hj => (hb n j (by omega)).symm) n (by omega)
  rw [h, pow_prod]
  simp only [pow_E]

theorem part1a : ∀ (R : Type) [CommRing R] (P : PowerStructure R) (A : OnePlusSeries R),
      ∃ b : ℕ → R,
        (∀ N : ℕ, ∀ j ≤ N,
          PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b k))).1 =
            PowerSeries.coeff j A.1) ∧
        (∀ b' : ℕ → R,
          (∀ N : ℕ, ∀ j ≤ N,
            PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b' k))).1 =
              PowerSeries.coeff j A.1) →
          ∀ k ≥ 1, b' k = b k) := by
  intro R _ P A
  obtain ⟨b, hb⟩ := euler_exists P A
  exact ⟨b, hb, fun b' hb' => euler_unique P A b b' hb hb'⟩

theorem part1b : ∀ (R : Type) [CommRing R] (P₁ P₂ : PowerStructure R),
      (∀ m : R, P₁.pow (oneSubX R) (-m) = P₂.pow (oneSubX R) (-m)) →
      ∀ A m, P₁.pow A m = P₂.pow A m := by
  intro R _ P₁ P₂ h A m
  have hE : ∀ k, 1 ≤ k → ∀ c, E P₁ k c = E P₂ k c := by
    intro k hk c; rw [E_eq P₁ k hk, E_eq P₂ k hk, h]
  obtain ⟨b, hb⟩ := euler_exists P₁ A
  have hb2 : ∀ N : ℕ, ∀ j ≤ N,
      coeff j (prodSeries N (fun k => E P₂ k (b k))).1 = coeff j A.1 := by
    intro N j hj
    rw [← prodSeries_congr N _ _ (fun k h1 _ => hE k h1 (b k))]; exact hb N j hj
  apply ops_ext; intro n
  rw [pow_coeff_eq P₁ A b hb, pow_coeff_eq P₂ A b hb2,
    prodSeries_congr n _ _ (fun k h1 _ => hE k h1 (b k * m))]

end OMA.P158629

namespace OMA.P158629

variable {R : Type} [CommRing R]

theorem mulSeries_val (A B : OnePlusSeries R) : (mulSeries A B).1 = A.1 * B.1 := rfl

theorem core (P : PowerStructure R) (B : OnePlusSeries R) (k : ℕ) (hk : 1 ≤ k) (m : R) :
    coeff k (mulSeries (P.pow B m)
      (P.pow (truncSeries k (fun n => coeff n B.1)) (-m))).1 = m * coeff k B.1 := by
  set T := truncSeries k (fun n => coeff n B.1) with hTdef
  have hT : ∀ j, coeff j T.1 = if j = 0 then 1 else if j < k then coeff j B.1 else 0 := by
    intro j; simp [hTdef, truncSeries, coeff_mk]
  have hag : Agree (k + 1) B.1 (mulSeries T (E P k (coeff k B.1))).1 := by
    rw [agree_iff]; intro j hj
    obtain ⟨h1, h2⟩ := mul_E P k hk (coeff k B.1) T
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [h1 j h, hT]
      split_ifs with h0
      · subst h0; exact ops_coeff0 B
      · rfl
    · subst h; rw [h2, hT, if_neg (by omega), if_neg (lt_irrefl _), zero_add]
  have hp : Agree (k + 1) (P.pow B m).1 (P.pow (mulSeries T (E P k (coeff k B.1))) m).1 :=
    (agree_iff _ _ _).mpr (P.pow_congr (k + 1) _ _ m ((agree_iff _ _ _).mp hag))
  rw [P.mul_pow, pow_E] at hp
  have hD := agree_mul (k + 1) _ _ (P.pow T (-m)).1 hp
  have hinv : (P.pow T m).1 * (P.pow T (-m)).1 = 1 := by
    have := congrArg Subtype.val (P.pow_add T m (-m))
    rw [add_neg_cancel, P.pow_zero] at this
    exact this.symm
  have he : (mulSeries (P.pow T m) (E P k (coeff k B.1 * m))).1 * (P.pow T (-m)).1 =
      (E P k (coeff k B.1 * m)).1 := by
    rw [mulSeries_val, mul_comm (P.pow T m).1, mul_assoc, hinv, mul_one]
  rw [he, agree_iff] at hD
  rw [mulSeries_val, hD k (by omega), E_coeff_self P k hk, mul_comm]

theorem part2a : ∀ (R : Type) [CommRing R] (P : PowerStructure R) (m : R),
      IsUnit m → Function.Bijective (fun B : OnePlusSeries R => P.pow B m) := by
  intro R _ P m hm
  obtain ⟨u, rfl⟩ := hm
  constructor
  · intro B C h
    simp only at h
    have hB : B = P.pow (P.pow B ↑u) ↑u⁻¹ := by rw [← P.pow_mul, Units.mul_inv, P.pow_one]
    have hC : C = P.pow (P.pow C ↑u) ↑u⁻¹ := by rw [← P.pow_mul, Units.mul_inv, P.pow_one]
    rw [hB, hC, h]
  · intro A
    exact ⟨P.pow A ↑u⁻¹, by simp only; rw [← P.pow_mul, Units.inv_mul, P.pow_one]⟩

theorem part2b : ∀ (R : Type) [CommRing R] (P : PowerStructure R) (m : R),
      (∀ x : R, m * x = 0 → x = 0) →
      Function.Injective (fun B : OnePlusSeries R => P.pow B m) ∧
      ∀ A : OnePlusSeries R,
        ((∃ B : OnePlusSeries R, P.pow B m = A) → m ∣ PowerSeries.coeff 1 A.1) ∧
        ((∃ B : OnePlusSeries R, P.pow B m = A) ↔
          ∃ b : ℕ → R, b 0 = 1 ∧
            ∀ k ≥ 1,
              PowerSeries.coeff k (mulSeries A (P.pow (truncSeries k b) (-m))).1 = m * b k) := by
  intro R _ P m hm
  have hinj : Function.Injective (fun B : OnePlusSeries R => P.pow B m) := by
    intro B C h
    simp only at h
    suffices H : ∀ n, ∀ j ≤ n, coeff j B.1 = coeff j C.1 from
      ops_ext (fun n => H n n le_rfl)
    intro n
    induction n with
    | zero => intro j hj; rw [Nat.le_zero.mp hj, ops_coeff0, ops_coeff0]
    | succ n ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with h' | h'
      · exact ih j (by omega)
      · subst h'
        have hT : truncSeries (n + 1) (fun i => coeff i B.1) =
            truncSeries (n + 1) (fun i => coeff i C.1) := by
          apply Subtype.ext; ext i
          simp only [truncSeries, coeff_mk]
          split_ifs with h1 h2
          · rfl
          · exact ih i (by omega)
          · rfl
        have e1 := core P B (n + 1) (by omega) m
        have e2 := core P C (n + 1) (by omega) m
        rw [h, hT, e2] at e1
        have : m * (coeff (n + 1) B.1 - coeff (n + 1) C.1) = 0 := by
          rw [mul_sub, e1, sub_self]
        exact sub_eq_zero.mp (hm _ this)
  refine ⟨hinj, fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨B, rfl⟩
    have e := core P B 1 le_rfl m
    have h1 : truncSeries 1 (fun n => coeff n B.1) = oneSeries R := by
      apply Subtype.ext; ext i
      simp only [truncSeries, coeff_mk, oneSeries, coeff_one]
      split_ifs <;> first | rfl | omega
    rw [h1, pow_oneSeries, mulSeries_val] at e
    have h2 : (oneSeries R).1 = 1 := rfl
    rw [h2, mul_one] at e
    exact Dvd.intro _ e.symm
  · constructor
    · rintro ⟨B, rfl⟩
      exact ⟨fun n => coeff n B.1, ops_coeff0 B, fun k hk => core P B k hk m⟩
    · rintro ⟨b, hb0, hb⟩
      let B : OnePlusSeries R := ⟨mk b, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hb0]⟩
      have hBc : (fun n => coeff n B.1) = b := funext (fun n => coeff_mk n b)
      refine ⟨B, ops_ext (fun n => ?_)⟩
      suffices H : ∀ n, Agree (n + 1) (P.pow B m).1 A.1 from
        (agree_iff _ _ _).mp (H n) n (by omega)
      intro n
      induction n with
      | zero =>
        rw [agree_iff]; intro j hj
        rw [Nat.lt_one_iff.mp hj, ops_coeff0, ops_coeff0]
      | succ n ih =>
        apply agree_cancel (n + 1 + 1) _ _ (P.pow (truncSeries (n + 1) b) (-m)).1
          (ops_isUnit _)
        apply agree_succ (n + 1) _ _ (agree_mul _ _ _ _ ih)
        have e := core P B (n + 1) (by omega) m
        rw [hBc, mulSeries_val] at e
        have f := hb (n + 1) (by omega)
        rw [mulSeries_val] at f
        rw [e, f, show coeff (n + 1) B.1 = b (n + 1) from coeff_mk _ _]

/-! Part 3: the ordinary power structure on `ℤ`. -/

noncomputable def uu (A : OnePlusSeries ℤ) : (PowerSeries ℤ)ˣ := (ops_isUnit A).unit

theorem uu_val (A : OnePlusSeries ℤ) : ((uu A : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = A.1 :=
  IsUnit.unit_spec _

theorem uu_of_val (A : OnePlusSeries ℤ) (v : (PowerSeries ℤ)ˣ) (h : A.1 = ↑v) : uu A = v :=
  Units.ext (by rw [uu_val]; exact h)

theorem const_units (v : (PowerSeries ℤ)ˣ) (hv : constantCoeff (v : PowerSeries ℤ) = 1)
    (m : ℤ) : constantCoeff ((v ^ m : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h1 : Units.map (constantCoeff : PowerSeries ℤ →+* ℤ).toMonoidHom v = 1 :=
    Units.ext (by rw [Units.coe_map]; exact hv)
  have h2 := congrArg Units.val (map_zpow (Units.map (constantCoeff : PowerSeries ℤ →+* ℤ).toMonoidHom) v m)
  rw [h1, one_zpow, Units.coe_map] at h2
  exact h2

noncomputable def zp (A : OnePlusSeries ℤ) (m : ℤ) : OnePlusSeries ℤ :=
  ⟨↑(uu A ^ m), const_units _ (by rw [uu_val]; exact A.2) m⟩

theorem zp_val (A : OnePlusSeries ℤ) (m : ℤ) : (zp A m).1 = ↑(uu A ^ m) := rfl

theorem c1mul (a b : PowerSeries ℤ) (ha : coeff 0 a = 1) (hb : coeff 0 b = 1) :
    coeff 1 (a * b) = coeff 1 a + coeff 1 b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp [ha, hb]; ring

theorem c1zpow (v : (PowerSeries ℤ)ˣ) (hv : constantCoeff (v : PowerSeries ℤ) = 1) (n : ℤ) :
    coeff 1 ((v ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = n * coeff 1 (v : PowerSeries ℤ) := by
  have c0 : ∀ m : ℤ, coeff 0 ((v ^ m : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := fun m => by
    rw [coeff_zero_eq_constantCoeff_apply]; exact const_units v hv m
  have hinv : coeff 1 ((v⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = - coeff 1 (v : PowerSeries ℤ) := by
    have h := c1mul (v : PowerSeries ℤ) ((v⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      (by have := c0 1; rwa [zpow_one] at this) (by have := c0 (-1); rwa [zpow_neg_one] at this)
    rw [Units.mul_inv, coeff_one, if_neg (by norm_num)] at h
    linear_combination -h
  induction n using Int.induction_on with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, c1mul _ _ (c0 n) (by have := c0 1; rwa [zpow_one] at this), ih]
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, c1mul _ _ (c0 _) (by have := c0 (-1); rwa [zpow_neg_one] at this),
      ih, hinv]
    ring

theorem substPowRaw_eq (k : ℕ) (hk : k ≠ 0) (A : PowerSeries ℤ) :
    substPowRaw k A = expand k hk A := by
  ext n; rw [expand_apply, coeff_subst_X_pow hk]; simp [substPowRaw, coeff_mk]

theorem agree_of_quot (N : ℕ) (F G : PowerSeries ℤ)
    (h : Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℤ) ^ N}) F =
      Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℤ) ^ N}) G) : Agree N F G := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h; exact h

theorem quot_of_agree (N : ℕ) (F G : PowerSeries ℤ) (h : Agree N F G) :
    Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℤ) ^ N}) F =
      Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℤ) ^ N}) G := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h

noncomputable def Pz : PowerStructure ℤ where
  pow := zp
  pow_zero := fun A => Subtype.ext (by rw [zp_val, zpow_zero, Units.val_one]; rfl)
  pow_one := fun A => Subtype.ext (by rw [zp_val, zpow_one, uu_val])
  mul_pow := fun A B m => by
    have h : uu (mulSeries A B) = uu A * uu B :=
      uu_of_val _ _ (by rw [Units.val_mul, uu_val, uu_val]; rfl)
    apply Subtype.ext
    rw [zp_val, h, mul_zpow, Units.val_mul]; rfl
  pow_add := fun A m n => Subtype.ext (by rw [zp_val, zpow_add, Units.val_mul]; rfl)
  pow_mul := fun A m n => by
    have h : uu (zp A m) = uu A ^ m := uu_of_val _ _ rfl
    apply Subtype.ext
    rw [zp_val, zp_val, h, zpow_mul]
  oneSubX_neg_coeff1 := fun m => by
    rw [zp_val, c1zpow _ (by rw [uu_val]; exact (oneSubX ℤ).2), uu_val]
    show -m * coeff 1 (1 - X : PowerSeries ℤ) = m
    simp [coeff_one]
  pow_substPow := fun k hk A m => by
    have hk' : k ≠ 0 := by omega
    have hS : ∀ F, substPowRaw k F = (expand k hk' : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ) F :=
      substPowRaw_eq k hk'
    have h : uu (substPow k A) = Units.map
        ((expand k hk' : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ) : PowerSeries ℤ →* PowerSeries ℤ)
        (uu A) := uu_of_val _ _ (by rw [Units.coe_map, uu_val]; exact hS A.1)
    apply Subtype.ext
    rw [zp_val, h, ← map_zpow, Units.coe_map]
    show _ = substPowRaw k _
    rw [hS, zp_val]; rfl
  pow_congr := fun N A B m h => by
    have hq := quot_of_agree N A.1 B.1 ((agree_iff _ _ _).mpr h)
    let q : PowerSeries ℤ →* PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ N} :=
      (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℤ) ^ N})).toMonoidHom
    have h1 : Units.map q (uu A) = Units.map q (uu B) := by
      apply Units.ext; rw [Units.coe_map, Units.coe_map, uu_val, uu_val]; exact hq
    have h2 : Units.map q (uu A ^ m) = Units.map q (uu B ^ m) := by
      rw [map_zpow, map_zpow, h1]
    have h3 := congrArg Units.val h2
    rw [Units.coe_map, Units.coe_map] at h3
    exact (agree_iff _ _ _).mp (agree_of_quot N _ _ h3)

theorem part3 : ∃ P : PowerStructure ℤ,
      (∀ (m : ℤ), 2 ≤ |m| → ¬ ∃ B : OnePlusSeries ℤ, P.pow B m = oneAddX ℤ) ∧
      (∀ A : OnePlusSeries ℤ, ∃! B : OnePlusSeries ℤ, P.pow B 1 = A) ∧
      (∀ A : OnePlusSeries ℤ, ∃! B : OnePlusSeries ℤ, P.pow B (-1) = A) := by
  refine ⟨Pz, ?_, ?_, ?_⟩
  · rintro m hm ⟨B, hB⟩
    have h : coeff 1 (Pz.pow B m).1 = coeff 1 (oneAddX ℤ).1 := by rw [hB]
    have h' : (Pz.pow B m).1 = ↑(uu B ^ m) := rfl
    rw [h', c1zpow _ (by rw [uu_val]; exact B.2), uu_val] at h
    have h3 : coeff 1 (oneAddX ℤ).1 = 1 := by
      show coeff 1 (1 + X : PowerSeries ℤ) = 1
      simp [coeff_one]
    rw [h3] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h4 | h4 <;> subst h4 <;> norm_num at hm
  · intro A
    refine ⟨A, Pz.pow_one A, fun B hB => ?_⟩
    have hB' : Pz.pow B 1 = A := hB
    rw [Pz.pow_one] at hB'; exact hB'
  · intro A
    refine ⟨Pz.pow A (-1), ?_, fun B hB => ?_⟩
    · show Pz.pow (Pz.pow A (-1)) (-1) = A
      rw [← Pz.pow_mul]; norm_num; exact Pz.pow_one A
    · have hB' : Pz.pow B (-1) = A := hB
      rw [← hB', ← Pz.pow_mul]; norm_num; exact (Pz.pow_one B).symm

end OMA.P158629

theorem OMA.solution : type_of% @OMA.S_mo_158629.main :=
  ⟨OMA.P158629.part1a, OMA.P158629.part1b, OMA.P158629.part2a, OMA.P158629.part2b,
    OMA.P158629.part3⟩
