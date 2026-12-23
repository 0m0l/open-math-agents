import OMAStatements.S_mo_263173
import Mathlib
-- Credit: @pankajarm

namespace X269w2A

def IsSteinbergSymbol (F : Type) [Field F] (A : Type) [AddCommGroup A] (s : F → F → A) : Prop :=
  (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → s (a * b) c = s a c + s b c) ∧
  (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → s a (b * c) = s a b + s a c) ∧
  (∀ a : F, a ≠ 0 → a ≠ 1 → s a (1 - a) = 0)

def IsZ2Char (G : Type) [Group G] (χ : G → Bool) : Prop :=
  ∀ g h : G, χ (g * h) = xor (χ g) (χ h)

def grpCup2 {G : Type} (χ₁ χ₂ : G → Bool) (g h : G) : Bool :=
  χ₁ g && χ₂ h

def IsGrp2Cocycle2 (G : Type) [Group G] (ω : G → G → Bool) : Prop :=
  ∀ x y z : G, xor (xor (ω y z) (ω (x * y) z)) (xor (ω x (y * z)) (ω x y)) = false

def grpDelta2 (G : Type) [Group G] (η : G → Bool) (x y : G) : Bool :=
  xor (xor (η y) (η (x * y))) (η x)

def IsGrp2Coboundary2 (G : Type) [Group G] (ω : G → G → Bool) : Prop :=
  ∃ η : G → Bool, ∀ x y : G, ω x y = grpDelta2 G η x y

def Grp2Cohomologous2 (G : Type) [Group G] (ω ω' : G → G → Bool) : Prop :=
  IsGrp2Coboundary2 G (fun x y => xor (ω x y) (ω' x y))

def realSignChar (a : ℤ) (σ : Multiplicative (ZMod 2)) : Bool :=
  decide (Multiplicative.toAdd σ = 1) && decide (a < 0)

inductive Place where
  | inf
  | fin (p : ℕ)

def pFreePart (p : ℕ) (a : ℤ) : ℤ :=
  a / ((p : ℤ) ^ (a.natAbs.factorization p))

noncomputable def hilbertSymZ (v : Place) (a b : ℤ) : ℤ :=
  match v with
  | Place.inf => if a < 0 ∧ b < 0 then -1 else 1
  | Place.fin p =>
    if hp : Nat.Prime p then
      if p = 2 then
        let m := a.natAbs.factorization 2
        let n := b.natAbs.factorization 2
        let u := pFreePart 2 a
        let w := pFreePart 2 b
        (if ZMod.χ₄ (u : ZMod 4) = -1 ∧ ZMod.χ₄ (w : ZMod 4) = -1 then -1 else 1) *
          (ZMod.χ₈ (w : ZMod 8)) ^ m * (ZMod.χ₈ (u : ZMod 8)) ^ n
      else
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let m := a.natAbs.factorization p
        let n := b.natAbs.factorization p
        let u := pFreePart p a
        let w := pFreePart p b
        ((-1 : ℤ) ^ (m * n * (p / 2))) * (legendreSym p u) ^ n * (legendreSym p w) ^ m
    else 1


theorem stein_part1 (F : Type) [Field F] (A : Type) [AddCommGroup A] (s : F → F → A)
    (hs : IsSteinbergSymbol F A s) :
    (∀ a : F, a ≠ 0 → s a (-a) = 0) ∧
    (∀ a b : F, a ≠ 0 → b ≠ 0 → s a b + s b a = 0) ∧
    (∀ a : F, a ≠ 0 → s a a = s a (-1)) ∧
    ((∀ x : A, x + x = 0) →
      ∀ a b x y : F, a ≠ 0 → b ≠ 0 → a * x ^ 2 + b * y ^ 2 = 1 → s a b = 0) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have r1 : ∀ c : F, c ≠ 0 → s 1 c = 0 := by
    intro c hc
    have := h1 1 1 c one_ne_zero one_ne_zero hc
    simp only [mul_one] at this
    have : s 1 c + s 1 c - s 1 c = s 1 c - s 1 c := by rw [← this]
    simpa using this
  have r2 : ∀ c : F, c ≠ 0 → s c 1 = 0 := by
    intro c hc
    have := h2 c 1 1 hc one_ne_zero one_ne_zero
    simp only [mul_one] at this
    have : s c 1 + s c 1 - s c 1 = s c 1 - s c 1 := by rw [← this]
    simpa using this
  have inv1 : ∀ a c : F, a ≠ 0 → c ≠ 0 → s a⁻¹ c = - s a c := by
    intro a c ha hc
    have := h1 a a⁻¹ c ha (inv_ne_zero ha) hc
    rw [mul_inv_cancel₀ ha, r1 c hc] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have inv2 : ∀ a c : F, a ≠ 0 → c ≠ 0 → s c a⁻¹ = - s c a := by
    intro a c ha hc
    have := h2 c a a⁻¹ hc ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, r2 c hc] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have sneg : ∀ a : F, a ≠ 0 → s a (-a) = 0 := by
    intro a ha
    by_cases ha1 : a = 1
    · subst ha1; exact r1 _ (by norm_num)
    have hb : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hc : (1 - a⁻¹) ≠ 0 := by
      intro h; apply ha1; have : a⁻¹ = 1 := (sub_eq_zero.mp h).symm; exact inv_eq_one.mp this
    have he : -a = (1 - a) * (1 - a⁻¹)⁻¹ := by
      field_simp
      ring
    rw [he, h2 a _ _ ha hb (inv_ne_zero hc), h3 a ha ha1, inv2 _ _ hc ha]
    have hai : a⁻¹ ≠ 1 := fun h => ha1 (inv_eq_one.mp h)
    have := h3 a⁻¹ (inv_ne_zero ha) hai
    rw [inv1 _ _ ha hc] at this
    rw [neg_eq_zero.mp this]; simp
  have skew : ∀ a b : F, a ≠ 0 → b ≠ 0 → s a b + s b a = 0 := by
    intro a b ha hb
    have hab := mul_ne_zero ha hb
    have k0 := sneg (a * b) hab
    have k1 : s (a * b) (-(a * b)) = s a (-(a * b)) + s b (-(a * b)) :=
      h1 a b _ ha hb (neg_ne_zero.mpr hab)
    have k2 : s a (-(a * b)) = s a (-a) + s a b := by
      rw [show -(a * b) = (-a) * b by ring]; exact h2 a _ _ ha (neg_ne_zero.mpr ha) hb
    have k3 : s b (-(a * b)) = s b a + s b (-b) := by
      rw [show -(a * b) = a * (-b) by ring]; exact h2 b _ _ hb ha (neg_ne_zero.mpr hb)
    rw [k1, k2, k3, sneg a ha, sneg b hb] at k0
    rw [← k0]; abel
  refine ⟨sneg, skew, ?_, ?_⟩
  · intro a ha
    have : a = (-1) * (-a) := by ring
    conv_lhs => rw [show s a a = s a ((-1) * (-a)) by rw [← this]]
    rw [h2 a _ _ ha (by norm_num) (neg_ne_zero.mpr ha), sneg a ha, add_zero]
  · intro h2t a b x y ha hb hxy
    have sq : ∀ c t : F, c ≠ 0 → t ≠ 0 → s c (t ^ 2) = 0 := by
      intro c t hc ht
      rw [pow_two, h2 c t t hc ht ht, h2t]
    have sq' : ∀ c t : F, c ≠ 0 → t ≠ 0 → s (t ^ 2) c = 0 := by
      intro c t hc ht
      rw [pow_two, h1 t t c ht ht hc, h2t]
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := by rintro rfl; simp at hxy
      have : b = (y⁻¹) ^ 2 := by
        field_simp; simpa using hxy
      rw [this]; exact sq a _ ha (inv_ne_zero hy)
    by_cases hy : y = 0
    · subst hy
      have : a = (x⁻¹) ^ 2 := by
        field_simp; simpa using hxy
      rw [this]; exact sq' b _ hb (inv_ne_zero hx)
    have hby : b * y ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 hy)
    have hax : a * x ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hx)
    have hby1 : b * y ^ 2 ≠ 1 := by
      intro h; apply hax; linear_combination hxy - h
    have := h3 _ hby hby1
    rw [show 1 - b * y ^ 2 = a * x ^ 2 by linear_combination (-1 : F) * hxy] at this
    rw [h1 _ _ _ hb (pow_ne_zero 2 hy) hax, sq' _ _ hax hy, add_zero,
      h2 _ _ _ hb ha (pow_ne_zero 2 hx), sq _ _ hb hx, add_zero] at this
    have hk := skew a b ha hb
    rw [this, add_zero] at hk
    exact hk



theorem cup_part2 (G : Type) [Group G] (χ₁ χ₁' χ₂ χ₂' : G → Bool)
    (h1 : IsZ2Char G χ₁) (h1' : IsZ2Char G χ₁') (h2 : IsZ2Char G χ₂) (h2' : IsZ2Char G χ₂') :
        IsGrp2Cocycle2 G (grpCup2 χ₁ χ₂) ∧
        (∀ g h, grpCup2 (fun t => xor (χ₁ t) (χ₁' t)) χ₂ g h =
          xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁' χ₂ g h)) ∧
        (∀ g h, grpCup2 χ₁ (fun t => xor (χ₂ t) (χ₂' t)) g h =
          xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁ χ₂' g h)) ∧
        Grp2Cohomologous2 G (grpCup2 χ₁ χ₂) (grpCup2 χ₂ χ₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [grpCup2, h1 x y, h2 y z]
    cases χ₁ x <;> cases χ₁ y <;> cases χ₂ y <;> cases χ₂ z <;> rfl
  · intro g h
    simp only [grpCup2]
    cases χ₁ g <;> cases χ₁' g <;> cases χ₂ h <;> rfl
  · intro g h
    simp only [grpCup2]
    cases χ₁ g <;> cases χ₂ h <;> cases χ₂' h <;> rfl
  · refine ⟨fun t => χ₁ t && χ₂ t, ?_⟩
    intro x y
    simp only [grpCup2, grpDelta2, h1 x y, h2 x y]
    cases χ₁ x <;> cases χ₁ y <;> cases χ₂ x <;> cases χ₂ y <;> rfl

theorem real_part2 (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (IsGrp2Coboundary2 (Multiplicative (ZMod 2)) (grpCup2 (realSignChar a) (realSignChar b)) ↔
        hilbertSymZ Place.inf a b = 1) := by
  simp only [hilbertSymZ]
  constructor
  · rintro ⟨η, hη⟩
    have e1 := hη (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    have e0 := hη 1 1
    have hσ : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    simp only [grpDelta2, hσ, mul_one] at e1 e0
    simp only [grpCup2, realSignChar] at e1 e0
    have : decide ((Multiplicative.toAdd (1 : Multiplicative (ZMod 2))) = 1) = false := by decide
    rw [this] at e0
    have h11 : decide (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1) = true := by decide
    rw [h11] at e1
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2⟩ := h
      simp [h1, h2] at e1
      cases hh : η 1 <;> cases hs : η (Multiplicative.ofAdd 1) <;> simp_all
    · rfl
  · intro h
    refine ⟨fun _ => false, ?_⟩
    intro x y
    simp only [grpDelta2, grpCup2, realSignChar]
    have hh : ¬(a < 0 ∧ b < 0) := by
      intro c; rw [if_pos c] at h; norm_num at h
    by_cases ha' : a < 0
    · have : ¬ b < 0 := fun hb' => hh ⟨ha', hb'⟩
      simp [this]
    · simp [ha']



theorem decomp_unique {p : ℕ} (hp : p.Prime) {a u : ℤ} {k : ℕ} (ha : a = (p:ℤ)^k * u)
    (hu : ¬ (p:ℤ) ∣ u) : a.natAbs.factorization p = k ∧ pFreePart p a = u := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hnat : a.natAbs = p^k * u.natAbs := by
    rw [ha, Int.natAbs_mul, Int.natAbs_pow]; simp
  have hun : ¬ p ∣ u.natAbs := by rwa [← Int.natCast_dvd]
  have hf : a.natAbs.factorization p = k := by
    rw [hnat, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Int.natAbs_ne_zero.mpr hu0),
      Finsupp.add_apply, hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hun]
    simp
  refine ⟨hf, ?_⟩
  unfold pFreePart
  rw [hf, ha, Int.mul_ediv_cancel_left]
  exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)

theorem decomp_exists {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    a = (p:ℤ)^(a.natAbs.factorization p) * pFreePart p a ∧ ¬ (p:ℤ) ∣ pFreePart p a := by
  have hd : (p:ℤ)^(a.natAbs.factorization p) ∣ a := by
    have := Nat.ordProj_dvd a.natAbs p
    rw [← Int.natCast_dvd] at this
    simpa using this
  have e : a = (p:ℤ)^(a.natAbs.factorization p) * pFreePart p a := by
    unfold pFreePart; exact (Int.mul_ediv_cancel' hd).symm
  refine ⟨e, ?_⟩
  rintro ⟨t, ht⟩
  apply Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr ha) hp
  rw [← Int.natCast_dvd]
  refine ⟨t, ?_⟩
  push_cast
  rw [pow_succ, mul_assoc, ← ht]
  exact e

theorem sym_odd {p : ℕ} [hF : Fact p.Prime] (h2 : p ≠ 2) {a b u w : ℤ} {m n : ℕ}
    (ha : a = (p:ℤ)^m * u) (hu : ¬ (p:ℤ) ∣ u) (hb : b = (p:ℤ)^n * w) (hw : ¬ (p:ℤ) ∣ w) :
    hilbertSymZ (Place.fin p) a b =
      (-1)^(m*n*(p/2)) * legendreSym p u ^ n * legendreSym p w ^ m := by
  obtain ⟨h1, h1'⟩ := decomp_unique hF.out ha hu
  obtain ⟨h3, h3'⟩ := decomp_unique hF.out hb hw
  simp only [hilbertSymZ, dif_pos hF.out, if_neg h2, h1, h1', h3, h3']

theorem sym_two {a b u w : ℤ} {m n : ℕ}
    (ha : a = 2^m * u) (hu : ¬ (2:ℤ) ∣ u) (hb : b = 2^n * w) (hw : ¬ (2:ℤ) ∣ w) :
    hilbertSymZ (Place.fin 2) a b =
      (if ZMod.χ₄ (u : ZMod 4) = -1 ∧ ZMod.χ₄ (w : ZMod 4) = -1 then -1 else 1) *
          (ZMod.χ₈ (w : ZMod 8)) ^ m * (ZMod.χ₈ (u : ZMod 8)) ^ n := by
  obtain ⟨h1, h1'⟩ := decomp_unique (p := 2) Nat.prime_two (by simpa using ha) (by simpa using hu)
  obtain ⟨h3, h3'⟩ := decomp_unique (p := 2) Nat.prime_two (by simpa using hb) (by simpa using hw)
  simp only [hilbertSymZ, dif_pos Nat.prime_two, ↓reduceIte, h1, h1', h3, h3']

theorem sym_nonprime {p : ℕ} (hp : ¬ p.Prime) (a b : ℤ) : hilbertSymZ (Place.fin p) a b = 1 := by
  simp [hilbertSymZ, hp]

def PM (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem PM.mul {x y : ℤ} (hx : PM x) (hy : PM y) : PM (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [PM]

theorem PM.pow {x : ℤ} (hx : PM x) (k : ℕ) : PM (x ^ k) := by
  rcases hx with rfl | rfl
  · simp [PM]
  · rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> simp [PM]

theorem PM.sq {x : ℤ} (hx : PM x) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

theorem PM.negone_pow (k : ℕ) : PM ((-1 : ℤ) ^ k) := PM.pow (Or.inr rfl) k

theorem PM.ite (P : Prop) [Decidable P] : PM (if P then -1 else 1) := by
  split_ifs <;> simp [PM]

theorem PM_leg {p : ℕ} [Fact p.Prime] {u : ℤ} (hu : ¬ (p:ℤ) ∣ u) : PM (legendreSym p u) := by
  apply legendreSym.eq_one_or_neg_one
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem PM_chi4 {u : ℤ} (hu : ¬ (2:ℤ) ∣ u) : PM (ZMod.χ₄ (u : ZMod 4)) := by
  rw [ZMod.χ₄_int_eq_if_mod_four]
  have : u % 2 ≠ 0 := fun h => hu (Int.dvd_of_emod_eq_zero h)
  rw [if_neg this]; split_ifs <;> simp [PM]

theorem PM_chi8 {u : ℤ} (hu : ¬ (2:ℤ) ∣ u) : PM (ZMod.χ₈ (u : ZMod 8)) := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  have : u % 2 ≠ 0 := fun h => hu (Int.dvd_of_emod_eq_zero h)
  rw [if_neg this]; split_ifs <;> simp [PM]

theorem PM_sym (v : Place) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : PM (hilbertSymZ v a b) := by
  cases v with
  | inf => simp only [hilbertSymZ]; exact PM.ite _
  | fin p =>
    by_cases hp : p.Prime
    · by_cases h2 : p = 2
      · subst h2
        obtain ⟨ea, ua⟩ := decomp_exists Nat.prime_two ha
        obtain ⟨eb, ub⟩ := decomp_exists Nat.prime_two hb
        push_cast at ea eb ua ub
        rw [sym_two ea ua eb ub]
        exact ((PM.ite _).mul ((PM_chi8 ub).pow _)).mul ((PM_chi8 ua).pow _)
      · have := Fact.mk hp
        obtain ⟨ea, ua⟩ := decomp_exists hp ha
        obtain ⟨eb, ub⟩ := decomp_exists hp hb
        rw [sym_odd h2 ea ua eb ub]
        exact ((PM.negone_pow _).mul ((PM_leg ua).pow _)).mul ((PM_leg ub).pow _)
    · rw [sym_nonprime hp]; left; rfl

theorem sym_comm (v : Place) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSymZ v a b = hilbertSymZ v b a := by
  cases v with
  | inf => simp only [hilbertSymZ, and_comm]
  | fin p =>
    by_cases hp : p.Prime
    · by_cases h2 : p = 2
      · subst h2
        obtain ⟨ea, ua⟩ := decomp_exists Nat.prime_two ha
        obtain ⟨eb, ub⟩ := decomp_exists Nat.prime_two hb
        push_cast at ea eb ua ub
        rw [sym_two ea ua eb ub, sym_two eb ub ea ua]
        simp only [and_comm]; ring
      · have := Fact.mk hp
        obtain ⟨ea, ua⟩ := decomp_exists hp ha
        obtain ⟨eb, ub⟩ := decomp_exists hp hb
        rw [sym_odd h2 ea ua eb ub, sym_odd h2 eb ub ea ua, mul_comm (a.natAbs.factorization p)]
        ring
    · rw [sym_nonprime hp, sym_nonprime hp]

theorem ite4_mul {c1 c2 d : ℤ} (h1 : PM c1) (h2 : PM c2) (hd : PM d) :
    (if c1 * c2 = -1 ∧ d = -1 then (-1:ℤ) else 1) =
      (if c1 = -1 ∧ d = -1 then -1 else 1) * (if c2 = -1 ∧ d = -1 then -1 else 1) := by
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num

theorem not_dvd_mul {p : ℕ} (hp : p.Prime) {u1 u2 : ℤ} (h1 : ¬ (p:ℤ) ∣ u1) (h2 : ¬ (p:ℤ) ∣ u2) :
    ¬ (p:ℤ) ∣ u1 * u2 := by
  intro h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
  · exact h1 h
  · exact h2 h

theorem sym_mul_left (v : Place) {a₁ a₂ b : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) :
    hilbertSymZ v (a₁ * a₂) b = hilbertSymZ v a₁ b * hilbertSymZ v a₂ b := by
  cases v with
  | inf =>
    simp only [hilbertSymZ]
    rcases lt_or_gt_of_ne ha₁ with h1 | h1 <;> rcases lt_or_gt_of_ne ha₂ with h2 | h2 <;>
      rcases lt_or_gt_of_ne hb with h3 | h3 <;>
      simp [h1, h2, h3, mul_neg_iff, not_lt_of_gt, h1.le, h2.le, h3.le, not_lt.mpr]
  | fin p =>
    by_cases hp : p.Prime
    · by_cases h2 : p = 2
      · subst h2
        obtain ⟨e1, u1⟩ := decomp_exists Nat.prime_two ha₁
        obtain ⟨e2, u2⟩ := decomp_exists Nat.prime_two ha₂
        obtain ⟨eb, ub⟩ := decomp_exists Nat.prime_two hb
        have e12 : a₁ * a₂ = (2:ℤ) ^ (a₁.natAbs.factorization 2 + a₂.natAbs.factorization 2) *
            (pFreePart 2 a₁ * pFreePart 2 a₂) := by
          rw [pow_add]; nth_rewrite 1 [e1, e2]; push_cast; ring
        have u12 := not_dvd_mul Nat.prime_two u1 u2
        push_cast at e1 e2 eb u1 u2 ub u12
        rw [sym_two e12 u12 eb ub, sym_two e1 u1 eb ub, sym_two e2 u2 eb ub]
        push_cast
        rw [map_mul, map_mul, ite4_mul (PM_chi4 u1) (PM_chi4 u2) (PM_chi4 ub)]
        ring
      · have := Fact.mk hp
        obtain ⟨e1, u1⟩ := decomp_exists hp ha₁
        obtain ⟨e2, u2⟩ := decomp_exists hp ha₂
        obtain ⟨eb, ub⟩ := decomp_exists hp hb
        have e12 : a₁ * a₂ = (p:ℤ) ^ (a₁.natAbs.factorization p + a₂.natAbs.factorization p) *
            (pFreePart p a₁ * pFreePart p a₂) := by
          rw [pow_add]; nth_rewrite 1 [e1, e2]; ring
        have u12 := not_dvd_mul hp u1 u2
        rw [sym_odd h2 e12 u12 eb ub, sym_odd h2 e1 u1 eb ub, sym_odd h2 e2 u2 eb ub,
          legendreSym.mul]
        ring
    · simp [sym_nonprime hp]

theorem sym_mul_right (v : Place) {a b₁ b₂ : ℤ} (ha : a ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hilbertSymZ v a (b₁ * b₂) = hilbertSymZ v a b₁ * hilbertSymZ v a b₂ := by
  rw [sym_comm v ha (mul_ne_zero hb₁ hb₂), sym_mul_left v hb₁ hb₂ ha, sym_comm v hb₁ ha,
    sym_comm v hb₂ ha]

theorem sym_sq_left (v : Place) {g b : ℤ} (hg : g ≠ 0) (hb : b ≠ 0) :
    hilbertSymZ v (g * g) b = 1 := by
  rw [sym_mul_left v hg hg hb]; exact (PM_sym v hg hb).sq

theorem leg_congr {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

theorem chi4_pow {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ZMod.χ₄ (p : ZMod 4) = (-1) ^ (p / 2) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · exact Nat.odd_iff.mp h
  rw [if_neg (by omega)]
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h
  · rw [if_pos h, show p / 2 = 2 * (p / 4) by omega, pow_mul]; norm_num
  · rw [if_neg (by omega), show p / 2 = 2 * (p / 4) + 1 by omega, pow_succ, pow_mul]; norm_num

theorem negone_kkc (k c : ℕ) : (-1 : ℤ) ^ (k * k * c) = (-1) ^ (k * c) := by
  rw [show k * k * c = k * (k * c) by ring]
  rcases Nat.even_or_odd k with hk | hk
  · rw [(hk.mul_right _).neg_one_pow, (hk.mul_right _).neg_one_pow]
  · rw [pow_mul, hk.neg_one_pow]

theorem stein_odd_x {p : ℕ} [hF : Fact p.Prime] (h2 : p ≠ 2) {x y z : ℤ} (hxyz : x + y = z)
    (hx0 : x ≠ 0) (hx : (p:ℤ) ∣ x) (hy : ¬ (p:ℤ) ∣ y) (hz : ¬ (p:ℤ) ∣ z) :
    hilbertSymZ (Place.fin p) (x * z) (y * z) = 1 := by
  obtain ⟨e, hu⟩ := decomp_exists hF.out hx0
  have e1 : x * z = (p:ℤ) ^ (x.natAbs.factorization p) * (pFreePart p x * z) := by
    nth_rewrite 1 [e]; ring
  have e2 : y * z = (p:ℤ) ^ 0 * (y * z) := by ring
  rw [sym_odd h2 e1 (not_dvd_mul hF.out hu hz) e2 (not_dvd_mul hF.out hy hz)]
  simp only [mul_zero, zero_mul, pow_zero, one_mul]
  have : legendreSym p (y * z) = legendreSym p (y * y) := by
    apply leg_congr
    have hx' : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx
    rw [← hxyz]; push_cast; rw [hx']; ring
  rw [this, legendreSym.mul, (PM_leg hy).sq, one_pow]

theorem stein_odd_z {p : ℕ} [hF : Fact p.Prime] (h2 : p ≠ 2) {x y z : ℤ} (hxyz : x + y = z)
    (hz0 : z ≠ 0) (hx : ¬ (p:ℤ) ∣ x) (hy : ¬ (p:ℤ) ∣ y) (hz : (p:ℤ) ∣ z) :
    hilbertSymZ (Place.fin p) (x * z) (y * z) = 1 := by
  obtain ⟨e, hw⟩ := decomp_exists hF.out hz0
  set k := z.natAbs.factorization p
  set w := pFreePart p z
  have e1 : x * z = (p:ℤ) ^ k * (x * w) := by nth_rewrite 1 [e]; ring
  have e2 : y * z = (p:ℤ) ^ k * (y * w) := by nth_rewrite 1 [e]; ring
  rw [sym_odd h2 e1 (not_dvd_mul hF.out hx hw) e2 (not_dvd_mul hF.out hy hw), negone_kkc,
    pow_mul', mul_assoc, ← mul_pow, ← mul_pow]
  suffices hh : (-1) ^ (p / 2) * (legendreSym p (x * w) * legendreSym p (y * w)) = 1 by
    rw [hh, one_pow]
  have hyx : legendreSym p (y * w) = legendreSym p (-1 * (x * w)) := by
    apply leg_congr
    have hz' : (z : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hz
    have : (y : ZMod p) = - x := by
      rw [show y = z - x by omega]; push_cast; rw [hz']; ring
    push_cast; rw [this]; ring
  rw [hyx, legendreSym.mul p (-1) (x * w), legendreSym.at_neg_one h2, chi4_pow hF.out h2]
  have := (PM_leg (p := p) (not_dvd_mul hF.out hx hw)).sq
  have h1 : (-1 : ℤ) ^ (p / 2) * (legendreSym p (x * w) * ((-1) ^ (p / 2) * legendreSym p (x * w)))
      = ((-1) ^ (p / 2) * (-1) ^ (p / 2)) * (legendreSym p (x * w) * legendreSym p (x * w)) := by ring
  rw [h1, this, (PM.negone_pow _).sq]; simp

theorem stein_odd {p : ℕ} [hF : Fact p.Prime] (h2 : p ≠ 2) {x y z : ℤ} (hxyz : x + y = z)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hc : IsCoprime x y) :
    hilbertSymZ (Place.fin p) (x * z) (y * z) = 1 := by
  have hpu : ¬ IsUnit (p:ℤ) := by
    rw [Int.isUnit_iff]; have := hF.out.two_le; omega
  by_cases hx : (p:ℤ) ∣ x
  · have hy : ¬ (p:ℤ) ∣ y := fun h => hpu (hc.isUnit_of_dvd' hx h)
    have hz : ¬ (p:ℤ) ∣ z := fun h => hy (by rw [show y = z - x by omega]; exact dvd_sub h hx)
    exact stein_odd_x h2 hxyz hx0 hx hy hz
  by_cases hy : (p:ℤ) ∣ y
  · have hz : ¬ (p:ℤ) ∣ z := fun h => hx (by rw [show x = z - y by omega]; exact dvd_sub h hy)
    rw [sym_comm _ (mul_ne_zero hx0 hz0) (mul_ne_zero hy0 hz0)]
    exact stein_odd_x h2 (by rw [← hxyz]; ring) hy0 hy hx hz
  by_cases hz : (p:ℤ) ∣ z
  · exact stein_odd_z h2 hxyz hz0 hx hy hz
  have e1 : x * z = (p:ℤ) ^ 0 * (x * z) := by ring
  have e2 : y * z = (p:ℤ) ^ 0 * (y * z) := by ring
  rw [sym_odd h2 e1 (not_dvd_mul hF.out hx hz) e2 (not_dvd_mul hF.out hy hz)]
  simp

theorem cast48 (t : ℤ) : (t : ZMod 4) = ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) (t : ZMod 8) :=
  (map_intCast _ t).symm

theorem chi8_ne {u : ℤ} (hu : ¬ (2:ℤ) ∣ u) : ZMod.χ₈ (u : ZMod 8) ≠ 0 := by
  rcases PM_chi8 hu with h | h <;> rw [h] <;> norm_num

theorem stein_two_x {x y z : ℤ} (hxyz : x + y = z)
    (hx0 : x ≠ 0) (hx : (2:ℤ) ∣ x) (hy : ¬ (2:ℤ) ∣ y) :
    hilbertSymZ (Place.fin 2) (x * z) (y * z) = 1 := by
  have hz : ¬ (2:ℤ) ∣ z := by omega
  obtain ⟨e, hu⟩ := decomp_exists Nat.prime_two hx0
  push_cast at e hu
  set k := x.natAbs.factorization 2
  set u := pFreePart 2 x
  have e1 : x * z = 2 ^ k * (u * z) := by nth_rewrite 1 [e]; ring
  have e2 : y * z = 2 ^ 0 * (y * z) := by ring
  rw [sym_two e1 (not_dvd_mul Nat.prime_two hu hz) e2 (not_dvd_mul Nat.prime_two hy hz)]
  simp only [pow_zero, mul_one]
  rw [cast48 (u * z), cast48 (y * z), ← hxyz, e]
  push_cast
  have hU := chi8_ne hu
  have hY := chi8_ne hy
  generalize (u : ZMod 8) = U at hU ⊢
  generalize (y : ZMod 8) = Y at hY ⊢
  rcases k with _ | _ | _ | j
  · exfalso; apply hu; rw [e] at hx; simpa using hx
  · revert U Y; decide
  · revert U Y; decide
  · have h8 : (2 : ZMod 8) ^ (j + 3) = 0 := by rw [pow_add]; simp [show (2 : ZMod 8) ^ 3 = 0 by decide]
    have hYY : ∀ U Y : ZMod 8, ZMod.χ₈ Y ≠ 0 → ZMod.χ₈ (Y * (0 * U + Y)) = 1 := by decide
    rw [h8, hYY U Y hY, one_pow, mul_one]
    revert U Y; decide

theorem stein_two_z {x y z : ℤ} (hxyz : x + y = z)
    (hz0 : z ≠ 0) (hx : ¬ (2:ℤ) ∣ x) (hy : ¬ (2:ℤ) ∣ y) :
    hilbertSymZ (Place.fin 2) (x * z) (y * z) = 1 := by
  obtain ⟨e, hw⟩ := decomp_exists Nat.prime_two hz0
  push_cast at e hw
  set k := z.natAbs.factorization 2
  set w := pFreePart 2 z
  have e1 : x * z = 2 ^ k * (x * w) := by nth_rewrite 1 [e]; ring
  have e2 : y * z = 2 ^ k * (y * w) := by nth_rewrite 1 [e]; ring
  rw [sym_two e1 (not_dvd_mul Nat.prime_two hx hw) e2 (not_dvd_mul Nat.prime_two hy hw)]
  have hyv : y = 2 ^ k * w - x := by rw [← e]; omega
  rw [cast48 (x * w), cast48 (y * w), hyv]
  push_cast
  have hX := chi8_ne hx
  have hW := chi8_ne hw
  generalize (x : ZMod 8) = X at hX ⊢
  generalize (w : ZMod 8) = W at hW ⊢
  rcases k with _ | _ | _ | j
  · exfalso; rw [pow_zero, one_mul] at e; rw [e] at hxyz; omega
  · revert X W; decide
  · revert X W; decide
  · have h8 : (2 : ZMod 8) ^ (j + 3) = 0 := by rw [pow_add]; simp [show (2 : ZMod 8) ^ 3 = 0 by decide]
    rw [h8, mul_assoc, ← mul_pow, ← map_mul]
    have hXW : ∀ X W : ZMod 8, ZMod.χ₈ X ≠ 0 → ZMod.χ₈ W ≠ 0 →
        ZMod.χ₈ ((0 * W - X) * W * (X * W)) = 1 := by decide
    rw [hXW X W hX hW, one_pow, mul_one]
    revert X W; decide

theorem stein_two {x y z : ℤ} (hxyz : x + y = z)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hc : IsCoprime x y) :
    hilbertSymZ (Place.fin 2) (x * z) (y * z) = 1 := by
  have hpu : ¬ IsUnit (2:ℤ) := by rw [Int.isUnit_iff]; omega
  by_cases hx : (2:ℤ) ∣ x
  · have hy : ¬ (2:ℤ) ∣ y := fun h => hpu (hc.isUnit_of_dvd' hx h)
    exact stein_two_x hxyz hx0 hx hy
  by_cases hy : (2:ℤ) ∣ y
  · rw [sym_comm _ (mul_ne_zero hx0 hz0) (mul_ne_zero hy0 hz0)]
    exact stein_two_x (by rw [← hxyz]; ring) hy0 hy hx
  exact stein_two_z hxyz hz0 hx hy

theorem sq_cancel (v : Place) {G A B : ℤ} (hG : G ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    hilbertSymZ v (G * G * A) (G * G * B) = hilbertSymZ v A B := by
  have hGG := mul_ne_zero hG hG
  rw [sym_mul_left v hGG hA (mul_ne_zero hGG hB), sym_sq_left v hG (mul_ne_zero hGG hB), one_mul,
    sym_mul_right v hA hGG hB, sym_comm v hA hGG, sym_sq_left v hG hA, one_mul]

theorem stein_all (v : Place) {x y z : ℤ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxyz : x + y = z) : hilbertSymZ v (x * z) (y * z) = 1 := by
  cases v with
  | inf =>
    simp only [hilbertSymZ]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rw [mul_neg_iff] at h1 h2
    omega
  | fin p =>
    by_cases hp : p.Prime
    · obtain ⟨g, x', y', hg, hgcd, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx0)
      have hG : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
      have hx' : x' ≠ 0 := by rintro rfl; simp at hx0
      have hy' : y' ≠ 0 := by rintro rfl; simp at hy0
      have hz : z = (x' + y') * g := by rw [← hxyz]; ring
      have hz' : x' + y' ≠ 0 := by rintro h; rw [h] at hz; simp at hz; exact hz0 hz
      subst hz
      have hc : IsCoprime x' y' := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      rw [show x' * (g:ℤ) * ((x' + y') * g) = g * g * (x' * (x' + y')) by ring,
        show y' * (g:ℤ) * ((x' + y') * g) = g * g * (y' * (x' + y')) by ring,
        sq_cancel _ hG (mul_ne_zero hx' hz') (mul_ne_zero hy' hz')]
      by_cases h2 : p = 2
      · subst h2; exact stein_two rfl hx' hy' hz' hc
      · have := Fact.mk hp
        exact stein_odd h2 rfl hx' hy' hz' hc
    · exact sym_nonprime hp _ _

theorem not_dvd_pm1 {q : ℕ} (hq : q.Prime) : ¬ (q:ℤ) ∣ 1 ∧ ¬ (q:ℤ) ∣ -1 := by
  constructor <;> intro h <;> rw [Int.natCast_dvd] at h <;> simp at h <;> exact hq.ne_one h

theorem not_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) : ¬ (q:ℤ) ∣ r := by
  intro h; rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq hr] at h; exact hqr h

theorem sym_units_odd {p : ℕ} [hF : Fact p.Prime] (h2 : p ≠ 2) {a b : ℤ} (ha : ¬ (p:ℤ) ∣ a)
    (hb : ¬ (p:ℤ) ∣ b) : hilbertSymZ (Place.fin p) a b = 1 := by
  rw [sym_odd h2 (show a = (p:ℤ)^0 * a by ring) ha (show b = (p:ℤ)^0 * b by ring) hb]; simp

theorem PM_ite_eq {c : ℤ} (hc : PM c) : (if c = -1 then (-1 : ℤ) else 1) = c := by
  rcases hc with rfl | rfl <;> norm_num

theorem chi4_q_pm {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : PM (ZMod.χ₄ ((q:ℤ) : ZMod 4)) := by
  apply PM_chi4
  intro h
  have := not_dvd_prime Nat.prime_two hq (Ne.symm h2)
  exact this (by exact_mod_cast h)

noncomputable def Rf (P : Finset ℕ) (a b : ℤ) : ℤ :=
  hilbertSymZ Place.inf a b * ∏ p ∈ P, hilbertSymZ (Place.fin p) a b

theorem Rf_mul_left (P : Finset ℕ) {a₁ a₂ b : ℤ} (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hb : b ≠ 0) :
    Rf P (a₁ * a₂) b = Rf P a₁ b * Rf P a₂ b := by
  unfold Rf
  rw [sym_mul_left _ h1 h2 hb, Finset.prod_congr rfl (fun p _ => sym_mul_left (Place.fin p) h1 h2 hb),
    Finset.prod_mul_distrib]
  ring

theorem Rf_comm (P : Finset ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : Rf P a b = Rf P b a := by
  unfold Rf
  rw [sym_comm _ ha hb, Finset.prod_congr rfl (fun p _ => sym_comm (Place.fin p) ha hb)]

theorem Rf_mul_right (P : Finset ℕ) {a b₁ b₂ : ℤ} (ha : a ≠ 0) (h1 : b₁ ≠ 0) (h2 : b₂ ≠ 0) :
    Rf P a (b₁ * b₂) = Rf P a b₁ * Rf P a b₂ := by
  rw [Rf_comm P ha (mul_ne_zero h1 h2), Rf_mul_left P h1 h2 ha, Rf_comm P h1 ha, Rf_comm P h2 ha]

theorem Rf_one (P : Finset ℕ) {a : ℤ} (ha : a ≠ 0) : Rf P a 1 = 1 := by
  have h := Rf_mul_right P ha one_ne_zero one_ne_zero
  rw [mul_one] at h
  have hpm : PM (Rf P a 1) := by
    clear h
    unfold Rf
    refine (PM_sym _ ha one_ne_zero).mul ?_
    induction P using Finset.induction_on with
    | empty => simp [PM]
    | insert q P hq ih => rw [Finset.prod_insert hq]; exact (PM_sym _ ha one_ne_zero).mul ih
  rcases hpm with h' | h'
  · exact h'
  · rw [h'] at h; norm_num at h

theorem good_ind (P : Finset ℕ) (S : ℤ → Prop) (h1 : S 1)
    (hp : ∀ (q : ℕ) (a : ℤ), q.Prime → q ∈ P → a ≠ 0 → S a → S (q * a))
    (hn : ∀ a : ℤ, a ≠ 0 → S a → S (-1 * a)) :
    ∀ a : ℤ, a ≠ 0 → (∀ q ∈ a.natAbs.primeFactors, q ∈ P) → S a := by
  have key : ∀ n : ℕ, n ≠ 0 → (∀ q ∈ n.primeFactors, q ∈ P) → S n := by
    intro n
    induction n using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _ _; simpa using h1
    | prime_mul q a hq ih =>
      intro hqa hP
      have ha : a ≠ 0 := by rintro rfl; simp at hqa
      rw [Nat.primeFactors_mul hq.ne_zero ha, hq.primeFactors] at hP
      push_cast
      exact hp q a hq (hP q (by simp)) (by exact_mod_cast ha)
        (ih ha (fun r hr => hP r (Finset.mem_union_right _ hr)))
  intro a ha hP
  have hn0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rcases Int.natAbs_eq a with h | h
  · rw [h]; exact key _ hn0 hP
  · rw [h, show -(a.natAbs : ℤ) = -1 * a.natAbs by ring]
    exact hn _ (by exact_mod_cast hn0) (key _ hn0 hP)

/-- generators -/
def IsGen (P : Finset ℕ) (g : ℤ) : Prop := g = -1 ∨ ∃ q : ℕ, q.Prime ∧ q ∈ P ∧ g = q

theorem recip_of_gens (P : Finset ℕ) (hgen : ∀ g₁ g₂, IsGen P g₁ → IsGen P g₂ → Rf P g₁ g₂ = 1) :
    ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (∀ q ∈ a.natAbs.primeFactors, q ∈ P) →
      (∀ q ∈ b.natAbs.primeFactors, q ∈ P) → Rf P a b = 1 := by
  have gne : ∀ g, IsGen P g → g ≠ 0 := by
    rintro g (rfl | ⟨q, hq, -, rfl⟩)
    · norm_num
    · exact_mod_cast hq.ne_zero
  have C1 : ∀ g, IsGen P g → ∀ b : ℤ, b ≠ 0 → (∀ q ∈ b.natAbs.primeFactors, q ∈ P) → Rf P g b = 1 := by
    intro g hg
    apply good_ind P (fun b => Rf P g b = 1) (Rf_one P (gne g hg))
    · intro q b hq hqP hb hS
      rw [Rf_mul_right P (gne g hg) (by exact_mod_cast hq.ne_zero) hb, hS, mul_one]
      exact hgen g q hg (Or.inr ⟨q, hq, hqP, rfl⟩)
    · intro b hb hS
      rw [Rf_mul_right P (gne g hg) (by norm_num) hb, hS, mul_one]
      exact hgen g (-1) hg (Or.inl rfl)
  intro a b ha hb hPa hPb
  revert b
  apply good_ind P (fun a => ∀ b : ℤ, b ≠ 0 → (∀ q ∈ b.natAbs.primeFactors, q ∈ P) → Rf P a b = 1)
    _ _ _ a ha hPa
  · intro b hb _
    rw [Rf_comm P one_ne_zero hb, Rf_one P hb]
  · intro q a hq hqP ha hS b hb hPb
    rw [Rf_mul_left P (by exact_mod_cast hq.ne_zero) ha hb, hS b hb hPb, mul_one]
    exact C1 q (Or.inr ⟨q, hq, hqP, rfl⟩) b hb hPb
  · intro a ha hS b hb hPb
    rw [Rf_mul_left P (by norm_num) ha hb, hS b hb hPb, mul_one]
    exact C1 (-1) (Or.inl rfl) b hb hPb

theorem prod_reduce (P T : Finset ℕ) (hT : T ⊆ P) (f : ℕ → ℤ) (hf : ∀ p ∈ P, p ∉ T → f p = 1) :
    ∏ p ∈ P, f p = ∏ p ∈ T, f p :=
  (Finset.prod_subset hT (fun p hp hpt => hf p hp hpt)).symm

theorem c4m1 : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := by rw [ZMod.χ₄_int_eq_if_mod_four]; norm_num
theorem c41 : ZMod.χ₄ ((1 : ℤ) : ZMod 4) = 1 := by rw [ZMod.χ₄_int_eq_if_mod_four]; norm_num
theorem c8m1 : ZMod.χ₈ ((-1 : ℤ) : ZMod 8) = 1 := by rw [ZMod.χ₈_int_eq_if_mod_eight]; norm_num
theorem c81 : ZMod.χ₈ ((1 : ℤ) : ZMod 8) = 1 := by rw [ZMod.χ₈_int_eq_if_mod_eight]; norm_num

theorem other_one {P T : Finset ℕ} {a b : ℤ} (h2T : 2 ∈ T)
    (ha : ∀ p, p.Prime → p ∉ T → ¬ (p:ℤ) ∣ a) (hb : ∀ p, p.Prime → p ∉ T → ¬ (p:ℤ) ∣ b) :
    ∀ p ∈ P, p ∉ T → hilbertSymZ (Place.fin p) a b = 1 := by
  intro p _ hpT
  by_cases hp : p.Prime
  · have := Fact.mk hp
    have h2 : p ≠ 2 := by rintro rfl; exact hpT h2T
    exact sym_units_odd h2 (ha p hp hpT) (hb p hp hpT)
  · exact sym_nonprime hp _ _

theorem nd_m1 : ∀ p : ℕ, p.Prime → p ∉ ({2} : Finset ℕ) → ¬ (p:ℤ) ∣ -1 :=
  fun p hp _ => (not_dvd_pm1 hp).2

theorem two_ndvd_odd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : ¬ (2:ℤ) ∣ (q:ℤ) := by
  have := not_dvd_prime Nat.prime_two hq (Ne.symm h2); exact_mod_cast this

theorem R_m1_m1 (P : Finset ℕ) (h2P : 2 ∈ P) : Rf P (-1) (-1) = 1 := by
  unfold Rf
  rw [prod_reduce P {2} (by simpa) _ (other_one (by simp) (fun p hp _ => (not_dvd_pm1 hp).2)
    (fun p hp _ => (not_dvd_pm1 hp).2))]
  rw [Finset.prod_singleton, sym_two (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num)
    (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num), c4m1]
  simp [hilbertSymZ]

theorem R_m1_2 (P : Finset ℕ) (h2P : 2 ∈ P) : Rf P (-1) 2 = 1 := by
  unfold Rf
  rw [prod_reduce P {2} (by simpa) _ (other_one (by simp) (fun p hp _ => (not_dvd_pm1 hp).2)
    (fun p hp hpT => by
      have := not_dvd_prime hp Nat.prime_two (by simpa using hpT); exact_mod_cast this))]
  rw [Finset.prod_singleton, sym_two (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num)
    (show (2:ℤ) = 2^1 * 1 by ring) (by norm_num), c4m1, c41, c81, c8m1]
  simp [hilbertSymZ]

theorem R_2_2 (P : Finset ℕ) (h2P : 2 ∈ P) : Rf P 2 2 = 1 := by
  unfold Rf
  have nd : ∀ p : ℕ, p.Prime → p ∉ ({2} : Finset ℕ) → ¬ (p:ℤ) ∣ 2 := fun p hp hpT => by
      have := not_dvd_prime hp Nat.prime_two (by simpa using hpT); exact_mod_cast this
  rw [prod_reduce P {2} (by simpa) _ (other_one (by simp) nd nd)]
  rw [Finset.prod_singleton, sym_two (show (2:ℤ) = 2^1 * 1 by ring) (by norm_num)
    (show (2:ℤ) = 2^1 * 1 by ring) (by norm_num), c41, c81]
  simp [hilbertSymZ]

theorem nd_two_q {q : ℕ} : ∀ p : ℕ, p.Prime → p ∉ ({2, q} : Finset ℕ) → ¬ (p:ℤ) ∣ 2 :=
  fun p hp hpT => by
    have := not_dvd_prime hp Nat.prime_two (by intro h; apply hpT; simp [h]); exact_mod_cast this

theorem nd_q_q {q : ℕ} (hq : q.Prime) : ∀ p : ℕ, p.Prime → p ∉ ({2, q} : Finset ℕ) → ¬ (p:ℤ) ∣ q :=
  fun p hp hpT => not_dvd_prime hp hq (by intro h; apply hpT; simp [h])

theorem R_m1_q (P : Finset ℕ) (h2P : 2 ∈ P) {q : ℕ} (hq : q.Prime) (hqP : q ∈ P) (h2 : q ≠ 2) :
    Rf P (-1) q = 1 := by
  have := Fact.mk hq
  unfold Rf
  rw [prod_reduce P {2, q} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) _
    (other_one (by simp) (fun p hp _ => (not_dvd_pm1 hp).2) (nd_q_q hq))]
  rw [Finset.prod_pair (Ne.symm h2), sym_two (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num)
    (show (q:ℤ) = 2^0 * q by ring) (two_ndvd_odd hq h2),
    sym_odd h2 (show (-1:ℤ) = (q:ℤ)^0 * (-1) by ring) (not_dvd_pm1 hq).2
      (show (q:ℤ) = (q:ℤ)^1 * 1 by ring) (not_dvd_pm1 hq).1, c4m1, legendreSym.at_neg_one h2]
  simp only [hilbertSymZ]
  have hpm := chi4_q_pm hq h2
  simp only [Int.cast_natCast] at hpm ⊢
  rw [if_neg (by omega)]
  simp only [true_and, pow_zero, mul_one, pow_one, mul_zero, zero_mul, one_mul]
  rw [PM_ite_eq hpm, hpm.sq]

theorem R_2_q (P : Finset ℕ) (h2P : 2 ∈ P) {q : ℕ} (hq : q.Prime) (hqP : q ∈ P) (h2 : q ≠ 2) :
    Rf P 2 q = 1 := by
  have := Fact.mk hq
  unfold Rf
  rw [prod_reduce P {2, q} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) _
    (other_one (by simp) nd_two_q (nd_q_q hq))]
  rw [Finset.prod_pair (Ne.symm h2), sym_two (show (2:ℤ) = 2^1 * 1 by ring) (by norm_num)
    (show (q:ℤ) = 2^0 * q by ring) (two_ndvd_odd hq h2),
    sym_odd h2 (show (2:ℤ) = (q:ℤ)^0 * 2 by ring)
      (by have := not_dvd_prime hq Nat.prime_two h2; exact_mod_cast this)
      (show (q:ℤ) = (q:ℤ)^1 * 1 by ring) (not_dvd_pm1 hq).1, c41, legendreSym.at_two h2]
  simp only [hilbertSymZ]
  have hpm := PM_chi8 (two_ndvd_odd hq h2)
  simp only [Int.cast_natCast] at hpm ⊢
  rw [if_neg (by omega), if_neg (by norm_num)]
  simp only [pow_zero, mul_one, pow_one, mul_zero, zero_mul, one_mul]
  exact hpm.sq

theorem R_q_q (P : Finset ℕ) (h2P : 2 ∈ P) {q : ℕ} (hq : q.Prime) (hqP : q ∈ P) (h2 : q ≠ 2) :
    Rf P q q = 1 := by
  have := Fact.mk hq
  unfold Rf
  rw [prod_reduce P {2, q} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) _
    (other_one (by simp) (nd_q_q hq) (nd_q_q hq))]
  rw [Finset.prod_pair (Ne.symm h2), sym_two (show (q:ℤ) = 2^0 * q by ring) (two_ndvd_odd hq h2)
    (show (q:ℤ) = 2^0 * q by ring) (two_ndvd_odd hq h2),
    sym_odd h2 (show (q:ℤ) = (q:ℤ)^1 * 1 by ring) (not_dvd_pm1 hq).1
      (show (q:ℤ) = (q:ℤ)^1 * 1 by ring) (not_dvd_pm1 hq).1]
  simp only [hilbertSymZ]
  have hpm := chi4_q_pm hq h2
  have hc := chi4_pow hq h2
  simp only [Int.cast_natCast] at hpm ⊢
  rw [if_neg (by omega)]
  simp only [and_self, pow_zero, mul_one, one_mul, legendreSym.at_one, one_pow]
  rw [PM_ite_eq hpm, ← hc, hpm.sq]

theorem ite_par (c d : ℕ) :
    (if (-1 : ℤ) ^ c = -1 ∧ (-1 : ℤ) ^ d = -1 then (-1 : ℤ) else 1) * (-1) ^ (d * c) = 1 := by
  rcases Nat.even_or_odd c with hc | hc <;> rcases Nat.even_or_odd d with hd | hd
  · rw [hc.neg_one_pow, hd.neg_one_pow, (hd.mul_right _).neg_one_pow]; norm_num
  · rw [hc.neg_one_pow, hd.neg_one_pow, (hc.mul_left _).neg_one_pow]; norm_num
  · rw [hc.neg_one_pow, hd.neg_one_pow, (hd.mul_right _).neg_one_pow]; norm_num
  · rw [hc.neg_one_pow, hd.neg_one_pow, (hd.mul hc).neg_one_pow]; norm_num

theorem R_q_r (P : Finset ℕ) (h2P : 2 ∈ P) {q r : ℕ} (hq : q.Prime) (hqP : q ∈ P) (h2 : q ≠ 2)
    (hr : r.Prime) (hrP : r ∈ P) (h2' : r ≠ 2) (hqr : q ≠ r) :
    Rf P q r = 1 := by
  have := Fact.mk hq
  have := Fact.mk hr
  unfold Rf
  have nd : ∀ s : ℕ, s.Prime → (s = 2 ∨ s = q ∨ s = r) → ∀ p : ℕ, p.Prime → p ∉ ({2, q, r} : Finset ℕ) →
      ¬ (p:ℤ) ∣ s := fun s hs hsT p hp hpT =>
    not_dvd_prime hp hs (by rintro rfl; apply hpT; simpa using hsT)
  rw [prod_reduce P {2, q, r}
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) _
    (other_one (by simp) (nd q hq (by simp)) (nd r hr (by simp)))]
  rw [Finset.prod_insert (by simp [Ne.symm h2, Ne.symm h2']), Finset.prod_pair hqr,
    sym_two (show (q:ℤ) = 2^0 * q by ring) (two_ndvd_odd hq h2)
    (show (r:ℤ) = 2^0 * r by ring) (two_ndvd_odd hr h2'),
    sym_odd h2 (show (q:ℤ) = (q:ℤ)^1 * 1 by ring) (not_dvd_pm1 hq).1
      (show (r:ℤ) = (q:ℤ)^0 * r by ring) (not_dvd_prime hq hr hqr),
    sym_odd h2' (show (q:ℤ) = (r:ℤ)^0 * q by ring) (not_dvd_prime hr hq (Ne.symm hqr))
      (show (r:ℤ) = (r:ℤ)^1 * 1 by ring) (not_dvd_pm1 hr).1]
  simp only [hilbertSymZ]
  have hcq := chi4_pow hq h2
  have hcr := chi4_pow hr h2'
  simp only [Int.cast_natCast] at hcq hcr ⊢
  rw [if_neg (by omega), hcq, hcr]
  simp only [pow_zero, mul_one, one_mul, legendreSym.at_one, one_pow, pow_one, mul_zero, zero_mul]
  have qr := legendreSym.quadratic_reciprocity h2' h2 (Ne.symm hqr)
  rw [qr]
  exact ite_par _ _

theorem gen_table (P : Finset ℕ) (h2P : 2 ∈ P) :
    ∀ g₁ g₂, IsGen P g₁ → IsGen P g₂ → Rf P g₁ g₂ = 1 := by
  have key2 : ∀ q : ℕ, q.Prime → q ∈ P → Rf P (-1) q = 1 := by
    intro q hq hqP
    by_cases h2 : q = 2
    · subst h2; simpa using R_m1_2 P h2P
    · exact R_m1_q P h2P hq hqP h2
  rintro g₁ g₂ (rfl | ⟨q, hq, hqP, rfl⟩) (rfl | ⟨r, hr, hrP, rfl⟩)
  · exact R_m1_m1 P h2P
  · exact key2 r hr hrP
  · rw [Rf_comm P (by exact_mod_cast hq.ne_zero) (by norm_num)]; exact key2 q hq hqP
  · by_cases hq2 : q = 2
    · subst hq2
      by_cases hr2 : r = 2
      · subst hr2; simpa using R_2_2 P h2P
      · simpa using R_2_q P h2P hr hrP hr2
    · by_cases hr2 : r = 2
      · subst hr2
        rw [Rf_comm P (by exact_mod_cast hq.ne_zero) (by norm_num)]
        simpa using R_2_q P h2P hq hqP hq2
      · by_cases hqr : q = r
        · subst hqr; exact R_q_q P h2P hq hqP hq2
        · exact R_q_r P h2P hq hqP hq2 hr hrP hr2 hqr

theorem c4nat {r : ℕ} (h : r % 4 = 3) : ZMod.χ₄ ((r:ℤ) : ZMod 4) = -1 := by
  rw [Int.cast_natCast, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_neg (by omega)]
theorem c4nat1 {r : ℕ} (h : r % 4 = 1) : ZMod.χ₄ ((r:ℤ) : ZMod 4) = 1 := by
  rw [Int.cast_natCast, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_pos h]
theorem c8nat5 {r : ℕ} (h : r % 8 = 5) : ZMod.χ₈ ((r:ℤ) : ZMod 8) = -1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]

theorem pair_r_m1 {r : ℕ} (hr : r.Prime) (h3 : r % 4 = 3) (p : ℕ) (hp : p.Prime) :
    hilbertSymZ (Place.fin p) r (-1) = if p = r ∨ p = 2 then -1 else 1 := by
  have hr2 : r ≠ 2 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos (Or.inr rfl), sym_two (show (r:ℤ) = 2^0 * r by ring) (two_ndvd_odd hr hr2)
      (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num), c4nat h3, c4m1]
    simp
  by_cases hpr : p = r
  · subst hpr
    have := Fact.mk hp
    rw [if_pos (Or.inl rfl), sym_odd hp2 (show (p:ℤ) = (p:ℤ)^1 * 1 by ring) (not_dvd_pm1 hp).1
      (show (-1:ℤ) = (p:ℤ)^0 * (-1) by ring) (not_dvd_pm1 hp).2, legendreSym.at_neg_one hp2,
      ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_neg (by omega)]
    simp
  · have := Fact.mk hp
    rw [if_neg (by tauto), sym_units_odd hp2 (not_dvd_prime hp hr hpr) (not_dvd_pm1 hp).2]

theorem pair_r_2 {r : ℕ} (hr : r.Prime) (h5 : r % 8 = 5) (p : ℕ) (hp : p.Prime) :
    hilbertSymZ (Place.fin p) r 2 = if p = r ∨ p = 2 then -1 else 1 := by
  have hr2 : r ≠ 2 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos (Or.inr rfl), sym_two (show (r:ℤ) = 2^0 * r by ring) (two_ndvd_odd hr hr2)
      (show (2:ℤ) = 2^1 * 1 by ring) (by norm_num), c41, c8nat5 h5]
    simp
  by_cases hpr : p = r
  · subst hpr
    have := Fact.mk hp
    rw [if_pos (Or.inl rfl), sym_odd hp2 (show (p:ℤ) = (p:ℤ)^1 * 1 by ring) (not_dvd_pm1 hp).1
      (show (2:ℤ) = (p:ℤ)^0 * 2 by ring)
      (by have := not_dvd_prime hp Nat.prime_two hp2; exact_mod_cast this), legendreSym.at_two hp2,
      ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]
    simp
  · have := Fact.mk hp
    rw [if_neg (by tauto), sym_units_odd hp2 (not_dvd_prime hp hr hpr)
      (by have := not_dvd_prime hp Nat.prime_two hp2; exact_mod_cast this)]

theorem pair_r_q {r q : ℕ} (hr : r.Prime) (h1 : r % 4 = 1) (hq : q.Prime) (hq2 : q ≠ 2) (hqr : q ≠ r)
    (hleg : @legendreSym r ⟨hr⟩ q = -1) (p : ℕ) (hp : p.Prime) :
    hilbertSymZ (Place.fin p) r q = if p = r ∨ p = q then -1 else 1 := by
  have hr2 : r ≠ 2 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_neg (by omega), sym_two (show (r:ℤ) = 2^0 * r by ring) (two_ndvd_odd hr hr2)
      (show (q:ℤ) = 2^0 * q by ring) (two_ndvd_odd hq hq2), c4nat1 h1]
    simp
  by_cases hpr : p = r
  · subst hpr
    have := Fact.mk hp
    rw [if_pos (Or.inl rfl), sym_odd hp2 (show (p:ℤ) = (p:ℤ)^1 * 1 by ring) (not_dvd_pm1 hp).1
      (show (q:ℤ) = (p:ℤ)^0 * q by ring) (not_dvd_prime hp hq (Ne.symm hqr))]
    simpa using hleg
  by_cases hpq : p = q
  · subst hpq
    have := Fact.mk hp
    have := Fact.mk hr
    rw [if_pos (Or.inr rfl), sym_odd hp2 (show (r:ℤ) = (p:ℤ)^0 * r by ring) (not_dvd_prime hp hr hpr)
      (show (p:ℤ) = (p:ℤ)^1 * 1 by ring) (not_dvd_pm1 hp).1,
      legendreSym.quadratic_reciprocity_one_mod_four h1 hp2]
    simpa using hleg
  · have := Fact.mk hp
    rw [if_neg (by tauto), sym_units_odd hp2 (not_dvd_prime hp hr hpr) (not_dvd_prime hp hq hpq)]

def Sig (L : List (ℤ × ℤ)) (fi : ℤ) (f : ℕ → ℤ) : Prop :=
  (∀ ab ∈ L, ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧ (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = fi ∧
    ∀ p : ℕ, p.Prime → (L.map fun ab => hilbertSymZ (Place.fin p) ab.1 ab.2).prod = f p

theorem Sig_append {L₁ L₂ : List (ℤ × ℤ)} {f₁ f₂ : ℕ → ℤ} {i₁ i₂ : ℤ} (h₁ : Sig L₁ i₁ f₁)
    (h₂ : Sig L₂ i₂ f₂) : Sig (L₁ ++ L₂) (i₁ * i₂) (fun p => f₁ p * f₂ p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ab hab; rcases List.mem_append.mp hab with h | h
    · exact h₁.1 ab h
    · exact h₂.1 ab h
  · rw [List.map_append, List.prod_append, h₁.2.1, h₂.2.1]
  · intro p hp; rw [List.map_append, List.prod_append, h₁.2.2 p hp, h₂.2.2 p hp]

theorem Sig_single {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (fi : ℤ) (f : ℕ → ℤ)
    (hi : hilbertSymZ Place.inf a b = fi) (hf : ∀ p : ℕ, p.Prime → hilbertSymZ (Place.fin p) a b = f p) :
    Sig [(a, b)] fi f := by
  refine ⟨?_, ?_, ?_⟩
  · intro ab hab; simp at hab; subst hab; exact ⟨ha, hb⟩
  · simpa using hi
  · intro p hp; simpa using hf p hp

theorem Sig_congr {L : List (ℤ × ℤ)} {i : ℤ} {f g : ℕ → ℤ} (h : Sig L i f)
    (hfg : ∀ p : ℕ, p.Prime → f p = g p) : Sig L i g :=
  ⟨h.1, h.2.1, fun p hp => (h.2.2 p hp).trans (hfg p hp)⟩

theorem exists_aux_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ≠ r ∧ @legendreSym r ⟨hr⟩ q = -1 := by
  have := Fact.mk hr
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod r) (by rw [ZMod.ringChar_zmod_n]; exact hr2)
  have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
  have hcop : Nat.Coprime 4 r := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
    intro h
    have : r ∣ 2 ^ 2 := by simpa using h
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow this)
    exact hr2 this
  set e := ZMod.chineseRemainder hcop
  have hne : NeZero (4 * r) := ⟨by have := hr.ne_zero; omega⟩
  have hu : IsUnit (e.symm ((3 : ZMod 4), c)) := by
    apply IsUnit.map e.symm
    rw [Prod.isUnit_iff]
    exact ⟨show IsUnit (3 : ZMod 4) by decide, hc0.isUnit⟩
  obtain ⟨q, hqr, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu r
  have hmap : e (q : ZMod (4 * r)) = ((q : ZMod 4), (q : ZMod r)) := by
    rw [map_natCast]; ext <;> simp
  rw [hqa, RingEquiv.apply_symm_apply] at hmap
  have h4 : (q : ZMod 4) = 3 := (congrArg Prod.fst hmap).symm
  have hcr : (q : ZMod r) = c := (congrArg Prod.snd hmap).symm
  refine ⟨q, hq, ?_, by omega, ?_⟩
  · have := congrArg ZMod.val h4
    rw [ZMod.val_natCast] at this
    rw [this]; rfl
  · rw [legendreSym.eq_neg_one_iff, Int.cast_natCast, hcr]; exact hc

theorem Lr_exists {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ L, Sig L 1 (fun p => if p = r ∨ p = 2 then -1 else 1) := by
  have hr0 : (r:ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hrpos : (0:ℤ) < r := by exact_mod_cast hr.pos
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd' with h | h
    · exact absurd h hr2
    · exact Nat.odd_iff.mp h
  have : r % 4 = 3 ∨ r % 8 = 5 ∨ r % 8 = 1 := by omega
  rcases this with h3 | h5 | h1
  · refine ⟨[(r, -1)], Sig_single hr0 (by norm_num) _ _ ?_ (pair_r_m1 hr h3)⟩
    simp [hilbertSymZ]
  · refine ⟨[(r, 2)], Sig_single hr0 (by norm_num) _ _ ?_ (pair_r_2 hr h5)⟩
    simp [hilbertSymZ]
  · obtain ⟨q, hq, hq3, hqr, hleg⟩ := exists_aux_prime hr hr2
    have hq0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hq2 : q ≠ 2 := by omega
    have A := Sig_single hr0 hq0 1 _ (by simp [hilbertSymZ])
      (pair_r_q hr (by omega) hq hq2 hqr hleg)
    have B := Sig_single hq0 (by norm_num) 1 _ (by simp [hilbertSymZ]) (pair_r_m1 hq hq3)
    have C := Sig_append A B
    rw [mul_one] at C
    refine ⟨[((r:ℤ), (q:ℤ))] ++ [((q:ℤ), -1)], Sig_congr C ?_⟩
    intro p _
    by_cases hpr : p = r
    · subst hpr; simp [hqr.symm, show p ≠ 2 from hr2]
    by_cases hpq : p = q
    · subst hpq; simp [hpr, hq2]
    by_cases hp2 : p = 2
    · subst hp2; simp [hpr, hpq]
    · simp [hpr, hpq, hp2]

theorem LT_exists (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    ∃ L, Sig L 1 (fun p => if p = 2 then (-1) ^ T.card else if p ∈ T then -1 else 1) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[], ⟨by simp, by simp, ?_⟩⟩
    intro p _; simp
  | insert r T hr ih =>
    obtain ⟨L, hL⟩ := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    obtain ⟨hrp, hr2⟩ := hT r (Finset.mem_insert_self _ _)
    obtain ⟨L', hL'⟩ := Lr_exists hrp hr2
    refine ⟨L' ++ L, ?_⟩
    have C := Sig_append hL' hL
    rw [mul_one] at C
    refine Sig_congr C ?_
    intro p _
    rw [Finset.card_insert_of_notMem hr]
    by_cases hp2 : p = 2
    · subst hp2; simp [pow_succ]
    · by_cases hpr : p = r
      · subst hpr; simp [hp2, hr]
      · simp [hp2, hpr]

theorem moore_exact (s_inf : Bool) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hpar : (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = 1) :
    ∃ L : List (ℤ × ℤ), (∀ ab ∈ L, ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧
        (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = (if s_inf then -1 else 1) ∧
        (∀ p : ℕ, Nat.Prime p →
          (L.map fun ab => hilbertSymZ (Place.fin p) ab.1 ab.2).prod =
            if p ∈ S then -1 else 1) := by
  obtain ⟨L, hL⟩ := LT_exists (S.erase 2) (fun p hp => ⟨hS p (Finset.mem_of_mem_erase hp),
    Finset.ne_of_mem_erase hp⟩)
  have hB : Sig (if s_inf then [((-1 : ℤ), (-1 : ℤ))] else []) (if s_inf then -1 else 1)
      (fun p => if s_inf ∧ p = 2 then -1 else 1) := by
    cases s_inf
    · exact ⟨by simp, by simp, by intro p _; simp⟩
    · refine Sig_single (by norm_num) (by norm_num) _ _ (by simp [hilbertSymZ]) ?_
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2
        rw [sym_two (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num)
          (show (-1:ℤ) = 2^0 * (-1) by ring) (by norm_num), c4m1]
        simp
      · have := Fact.mk hp
        rw [sym_units_odd hp2 (not_dvd_pm1 hp).2 (not_dvd_pm1 hp).2]; simp [hp2]
  have C := Sig_append hL hB
  rw [one_mul] at C
  refine ⟨_, C.1, C.2.1, fun p hp => (C.2.2 p hp).trans ?_⟩
  by_cases hp2 : p = 2
  · subst hp2
    simp only [if_true, and_true]
    by_cases h2S : 2 ∈ S
    · rw [if_pos h2S]
      have hc := Finset.card_erase_add_one h2S
      rw [← hc, pow_succ] at hpar
      cases s_inf <;> simp at hpar ⊢ <;> first | linear_combination hpar | linear_combination -hpar
    · rw [if_neg h2S, Finset.erase_eq_of_notMem h2S]
      cases s_inf <;> simp at hpar ⊢ <;> first | linear_combination hpar | linear_combination -hpar
  · simp [hp2]



theorem bridge_real (a b : ℤ) : OMA.S_mo_263173.hilb .real a b = hilbertSymZ Place.inf a b := rfl

theorem bridge_prime (p : ℕ) (a b : ℤ) :
    OMA.S_mo_263173.hilb (.prime p) a b = hilbertSymZ (Place.fin p) a b := rfl

/-- the place of the helper development matching a place of the statement -/
def toPlace : OMA.S_mo_263173.QPlace → Place
  | .real => Place.inf
  | .prime p => Place.fin p

theorem bridge (v : OMA.S_mo_263173.QPlace) (a b : ℤ) :
    OMA.S_mo_263173.hilb v a b = hilbertSymZ (toPlace v) a b := by
  cases v <;> rfl

theorem xor4 (a b c d : Bool) : (a ^^ b ^^ c ^^ d) = xor (xor a b) (xor c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor3 (a b c : Bool) : (a ^^ b ^^ c) = xor (xor b c) a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem cob_iff {G : Type} [Group G] (ω : G → G → Bool) :
    OMA.S_mo_263173.IsCoboundary2 ω ↔ IsGrp2Coboundary2 G ω := by
  unfold OMA.S_mo_263173.IsCoboundary2 IsGrp2Coboundary2 grpDelta2
  refine exists_congr fun η => forall₂_congr fun x y => ?_
  rw [xor3]

theorem kummer_eq (a : ℤ) : OMA.S_mo_263173.kummerSign a = realSignChar a := by
  funext σ
  unfold OMA.S_mo_263173.kummerSign realSignChar
  have : decide (σ ≠ 1) = decide (Multiplicative.toAdd σ = 1) := by revert σ; decide
  rw [this, Bool.and_comm]

theorem moore_bridge (ε : ℤ) (S : Finset ℕ) (hε : ε = 1 ∨ ε = -1) (hS : ∀ p ∈ S, p.Prime)
    (hpar : ε * (-1) ^ S.card = 1) :
    ∃ L : List (ℤ × ℤ), (∀ q ∈ L, q.1 ≠ 0 ∧ q.2 ≠ 0) ∧
      (L.map fun q => OMA.S_mo_263173.hilb .real q.1 q.2).prod = ε ∧
      ∀ p : ℕ, p.Prime →
        (L.map fun q => OMA.S_mo_263173.hilb (.prime p) q.1 q.2).prod =
          if p ∈ S then -1 else 1 := by
  have key : ∀ s : Bool, ε = (if s = true then -1 else 1) → ∃ L : List (ℤ × ℤ),
      (∀ q ∈ L, q.1 ≠ 0 ∧ q.2 ≠ 0) ∧
      (L.map fun q => OMA.S_mo_263173.hilb .real q.1 q.2).prod = ε ∧
      ∀ p : ℕ, p.Prime →
        (L.map fun q => OMA.S_mo_263173.hilb (.prime p) q.1 q.2).prod =
          if p ∈ S then -1 else 1 := by
    intro s hs
    subst hs
    obtain ⟨L, h1, h2, h3⟩ := moore_exact s S hS hpar
    exact ⟨L, h1, h2, h3⟩
  rcases hε with rfl | rfl
  · exact key false rfl
  · exact key true rfl

end X269w2A

open X269w2A in
theorem OMA.solution : type_of% @OMA.S_mo_263173.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F A _ _ s hs
    obtain ⟨h1, h2, h3, h4⟩ := stein_part1 F A s hs
    refine ⟨h1, fun a b ha hb => ?_, h3, h4⟩
    have := h2 a b ha hb
    rw [add_comm] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro G _ χ χ' ψ ψ' h1 h1' h2 h2'
    have hc : ∀ φ : G → Bool, OMA.S_mo_263173.IsHomToTwo φ → IsZ2Char G φ := fun φ h => h
    obtain ⟨c1, c2, c3, c4⟩ := cup_part2 G χ χ' ψ ψ' (hc _ h1) (hc _ h1') (hc _ h2) (hc _ h2')
    refine ⟨fun g h k => ?_, funext fun g => funext fun h => c2 g h,
      funext fun g => funext fun h => c3 g h, (cob_iff _).mpr c4⟩
    have := c1 g h k
    unfold grpCup2 at this
    unfold OMA.S_mo_263173.cup
    rw [xor4]; exact this
  · intro a b ha hb
    rw [cob_iff, kummer_eq, kummer_eq, bridge_real]
    exact real_part2 a b ha hb
  · intro v a b ha hb
    simp only [bridge]
    exact ⟨PM_sym _ ha hb, (sym_comm _ ha hb).symm⟩
  · intro v a a' b ha ha' hb
    simp only [bridge]
    exact sym_mul_left _ ha ha' hb
  · intro v x y hx hy hxy
    simp only [bridge]
    exact stein_all _ hx hy hxy rfl
  · intro a b P ha hb hP
    simp only [bridge_real, bridge_prime]
    have hsub : ∀ c : ℤ, c ∣ a ∨ c ∣ b → ∀ q ∈ c.natAbs.primeFactors, q ∈ P := by
      intro c hc q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqc := Nat.dvd_of_mem_primeFactors hq
      refine hP q hq' ?_
      rcases hc with hc | hc
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hqc.trans (Int.natAbs_dvd_natAbs.mpr hc)) _) _
      · exact Dvd.dvd.mul_left (hqc.trans (Int.natAbs_dvd_natAbs.mpr hc)) _
    exact recip_of_gens P (gen_table P (hP 2 Nat.prime_two (by
      rw [mul_assoc]; exact Dvd.intro _ rfl))) a b ha hb
      (hsub a (Or.inl dvd_rfl)) (hsub b (Or.inr dvd_rfl))
  · intro ε S hε hS hpar
    exact moore_bridge ε S hε hS hpar
