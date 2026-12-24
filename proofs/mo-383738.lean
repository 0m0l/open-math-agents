import OMAStatements.S_mo_383738
import Mathlib

namespace OMA.S_mo_383738

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

/-! ### Section 1: Basic lemmas, `IsAwayMap`, `DividedPowers` localization, and `BasicCover` -/

private lemma CrisHomOver.ext {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T : CrisObj k X sX} {T' : CrisObj k Y sY}
    {φ₁ φ₂ : CrisHomOver f T T'} (h : φ₁.ringHom = φ₂.ringHom) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; simp only at h; subst h; rfl

private lemma CrisPModHom.ext {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {E F : CrisPMod k X sX}
    {α β : CrisPModHom E F} (h : ∀ T x, α.app T x = β.app T x) : α = β := by
  cases α; cases β
  simp only [CrisPModHom.mk.injEq]
  funext T
  exact LinearMap.ext (h T)

private lemma CrisHom.id_comp {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) :
    (CrisHom.id T₁).comp φ = φ :=
  CrisHomOver.ext (RingHom.id_comp _)

private lemma CrisHom.comp_id {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) :
    φ.comp (CrisHom.id T₂) = φ :=
  CrisHomOver.ext (RingHom.comp_id _)

private lemma CrisHom.comp_assoc {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T₂ T₃ T₄ : CrisObj k X sX}
    (φ₁ : CrisHom T₁ T₂) (φ₂ : CrisHom T₂ T₃) (φ₃ : CrisHom T₃ T₄) :
    (φ₁.comp φ₂).comp φ₃ = φ₁.comp (φ₂.comp φ₃) :=
  CrisHomOver.ext rfl

private lemma CrisHomOver.compLeft_id {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T : CrisObj k X sX} {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') :
    (CrisHom.id T).compLeft φ = φ :=
  CrisHomOver.ext (RingHom.id_comp _)

private lemma CrisHomOver.compRight_id {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T : CrisObj k X sX} {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') :
    φ.compRight (CrisHom.id T') = φ :=
  CrisHomOver.ext (RingHom.comp_id _)

private lemma CrisHomOver.compLeft_assoc {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T₁ T₂ T₃ : CrisObj k X sX} {T' : CrisObj k Y sY}
    (ψ₁ : CrisHom T₁ T₂) (ψ₂ : CrisHom T₂ T₃) (φ : CrisHomOver f T₃ T') :
    (ψ₁.comp ψ₂).compLeft φ = ψ₁.compLeft (ψ₂.compLeft φ) :=
  CrisHomOver.ext rfl

private lemma CrisHomOver.compRight_assoc {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T : CrisObj k X sX} {T'₁ T'₂ T'₃ : CrisObj k Y sY}
    (φ : CrisHomOver f T T'₁) (θ₁ : CrisHom T'₁ T'₂) (θ₂ : CrisHom T'₂ T'₃) :
    (φ.compRight θ₁).compRight θ₂ = φ.compRight (θ₁.comp θ₂) :=
  CrisHomOver.ext rfl

private lemma CrisHomOver.compLeft_compRight {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T₁ T₂ : CrisObj k X sX} {T'₁ T'₂ : CrisObj k Y sY}
    (ψ : CrisHom T₁ T₂) (φ : CrisHomOver f T₂ T'₁) (θ : CrisHom T'₁ T'₂) :
    (ψ.compLeft φ).compRight θ = ψ.compLeft (φ.compRight θ) :=
  CrisHomOver.ext rfl

/-- Over a ring `k` of prime characteristic `p`, every element of a PD-ideal in any `k`-algebra
satisfies `a ^ p = 0`. -/
private lemma dpow_pow_prime_eq_zero {p : ℕ} [Fact p.Prime] {k A : Type} [CommRing k] [CharP k p]
    [CommRing A] [Algebra k A] {I : Ideal A} (dp : DividedPowers I) {a : A} (ha : a ∈ I) :
    a ^ p = 0 := by
  have hmul : ∀ n : ℕ, a ^ n = (n.factorial : A) * dp.dpow n a := by
    intro n
    induction n with
    | zero => simp [dp.dpow_zero ha]
    | succ n ih =>
      rw [pow_succ, ih, mul_assoc]
      have h := dp.mul_dpow (m := n) (n := 1) ha
      rw [dp.dpow_one ha] at h
      rw [h]
      have hch : (n + 1).choose n = n + 1 := by
        rw [Nat.choose_symm_add, Nat.choose_one_right]
      rw [hch, Nat.factorial_succ]
      push_cast
      ring
  rw [hmul p]
  have hp_k : (p.factorial : k) = 0 := by
    rw [CharP.cast_eq_zero_iff k p]
    exact Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl
  have hp : (p.factorial : A) = 0 := by
    rw [← map_natCast (algebraMap k A), hp_k, map_zero]
  rw [hp, zero_mul]

/-- Any `IsAwayMap g φ` gives a genuine `IsLocalization.Away g B` instance. -/
private lemma IsAwayMap.toIsLocalization {A B : Type} [CommRing A] [CommRing B]
    {g : A} {φ : A →+* B} (h : IsAwayMap g φ) :
    let _ : Algebra A B := φ.toAlgebra
    IsLocalization.Away g B := by
  let _ : Algebra A B := φ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (φ (g ^ n))
    rw [map_pow]
    exact h.1.pow n
  · intro b
    obtain ⟨a, n, hn⟩ := h.2.1 b
    exact ⟨(a, ⟨g ^ n, ⟨n, rfl⟩⟩), hn⟩
  · intro x y hxy
    have hxy' : φ x = φ y := hxy
    have h0 : φ (x - y) = 0 := by rw [map_sub, hxy', sub_self]
    obtain ⟨n, hn⟩ := h.2.2 (x - y) h0
    refine ⟨⟨g ^ n, ⟨n, rfl⟩⟩, ?_⟩
    dsimp only
    have : g ^ n * (x - y) = 0 := by rw [mul_comm]; exact hn
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact this)

/-- `algebraMap A (Localization.Away g)` satisfies `IsAwayMap g`. -/
private lemma isAwayMap_localizationAway {A : Type} [CommRing A] (g : A) :
    IsAwayMap g (algebraMap A (Localization.Away g)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact IsLocalization.Away.algebraMap_isUnit g
  · intro b
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hn⟩ := IsLocalization.surj (Submonoid.powers g) b
    exact ⟨a, n, hn⟩
  · intro a ha
    rw [show (0 : Localization.Away g) = algebraMap A _ 0 from (map_zero _).symm] at ha
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) ha
    refine ⟨n, ?_⟩
    simpa [mul_comm] using hn

/-- Membership in `I.map (algebraMap A (Localization.Away g))` as a fraction with numerator
in `I`. -/
private lemma mem_ideal_map_localizationAway {A : Type} [CommRing A] (I : Ideal A) (g : A)
    {x : Localization.Away g} (hx : x ∈ I.map (algebraMap A (Localization.Away g))) :
    ∃ (a : A) (r : ℕ), a ∈ I ∧ x * algebraMap A (Localization.Away g) (g ^ r) =
      algebraMap A (Localization.Away g) a := by
  let S := Localization.Away g
  let ι := algebraMap A S
  let J : Ideal S :=
    { carrier := {y : S | ∃ (a : A) (r : ℕ), a ∈ I ∧ y * ι (g ^ r) = ι a}
      add_mem' := by
        rintro y₁ y₂ ⟨a₁, r₁, ha₁, h₁⟩ ⟨a₂, r₂, ha₂, h₂⟩
        refine ⟨a₁ * g ^ r₂ + a₂ * g ^ r₁, r₁ + r₂,
          I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_right _ ha₂), ?_⟩
        rw [pow_add, map_mul, add_mul, map_add, map_mul, map_mul]
        calc y₁ * (ι (g ^ r₁) * ι (g ^ r₂)) + y₂ * (ι (g ^ r₁) * ι (g ^ r₂))
            = (y₁ * ι (g ^ r₁)) * ι (g ^ r₂) + (y₂ * ι (g ^ r₂)) * ι (g ^ r₁) := by ring
          _ = ι a₁ * ι (g ^ r₂) + ι a₂ * ι (g ^ r₁) := by rw [h₁, h₂]
      zero_mem' := ⟨0, 0, I.zero_mem, by simp⟩
      smul_mem' := by
        rintro c y ⟨a, r, ha, hy⟩
        obtain ⟨⟨b, ⟨_, s, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers g) c
        refine ⟨b * a, s + r, I.mul_mem_left _ ha, ?_⟩
        change (c * y) * ι (g ^ (s + r)) = ι (b * a)
        rw [pow_add, map_mul, map_mul]
        calc c * y * (ι (g ^ s) * ι (g ^ r))
            = (c * ι (g ^ s)) * (y * ι (g ^ r)) := by ring
          _ = ι b * ι a := by rw [hc, hy] }
  have hle : I.map ι ≤ J := Ideal.map_le_iff_le_comap.mpr fun a ha =>
    ⟨a, 0, ha, by simp⟩
  exact hle hx

/-- Divided-power structure localized away from `g`. -/
private noncomputable def dpLocalization {A : Type} [CommRing A] {I : Ideal A}
    (dp : DividedPowers I) (g : A) :
    DividedPowers (I.map (algebraMap A (Localization.Away g))) := by
  classical
  let S := Localization.Away g
  let ι := algebraMap A S
  let IS := I.map ι
  let mkFrac : ℕ → A → ℕ → S := fun n a r =>
    IsLocalization.mk' S (dp.dpow n a) (⟨g ^ (n * r), n * r, rfl⟩ : Submonoid.powers g)
  have hmk_eq : ∀ (n : ℕ) {a b : A} {r s : ℕ}, a ∈ I → b ∈ I →
      ∀ (x : S), x * ι (g ^ r) = ι a → x * ι (g ^ s) = ι b →
      mkFrac n a r = mkFrac n b s := by
    intro n a b r s ha hb x hxr hxs
    have hab : ι (a * g ^ s) = ι (b * g ^ r) := by
      rw [map_mul, map_mul, ← hxr, ← hxs]; ring
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) hab
    have hmul : g ^ (s + k) * a = g ^ (r + k) * b := by
      dsimp only at hk
      calc g ^ (s + k) * a = g ^ k * (a * g ^ s) := by rw [pow_add]; ring
        _ = g ^ k * (b * g ^ r) := hk
        _ = g ^ (r + k) * b := by rw [pow_add]; ring
    have hdp : dp.dpow n (g ^ (s + k) * a) = dp.dpow n (g ^ (r + k) * b) :=
      congrArg (dp.dpow n) hmul
    rw [dp.dpow_mul ha, dp.dpow_mul hb] at hdp
    rw [IsLocalization.mk'_eq_iff_eq]
    dsimp only
    rw [show (g ^ (s + k)) ^ n = g ^ (n * k) * g ^ (n * s) by rw [← pow_mul, ← pow_add]; ring_nf,
        show (g ^ (r + k)) ^ n = g ^ (n * k) * g ^ (n * r) by rw [← pow_mul, ← pow_add]; ring_nf]
      at hdp
    have hu : IsUnit (ι (g ^ (n * k))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
    apply hu.mul_left_cancel
    rw [← map_mul, ← map_mul, ← mul_assoc, hdp, mul_assoc]
  let dpowLoc : ℕ → S → S := fun n x =>
    if hx : x ∈ IS then
      let h := mem_ideal_map_localizationAway I g hx
      mkFrac n h.choose h.choose_spec.choose
    else 0
  have hdpowLoc_eq : ∀ (n : ℕ) {x : S} {a : A} {r : ℕ}, a ∈ I → x * ι (g ^ r) = ι a →
      dpowLoc n x = mkFrac n a r := by
    intro n x a r ha hxr
    have hx : x ∈ IS := by
      have hu : IsUnit (ι (g ^ r)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
      have hx' : x = ↑hu.unit⁻¹ * ι a := by
        apply hu.mul_right_cancel
        rw [hxr, mul_assoc, mul_comm (ι a), ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [hx']
      exact IS.mul_mem_left _ (Ideal.mem_map_of_mem ι ha)
    simp only [dpowLoc, dif_pos hx]
    have h := mem_ideal_map_localizationAway I g hx
    exact hmk_eq n h.choose_spec.choose_spec.1 ha x h.choose_spec.choose_spec.2 hxr
  have hdpowLoc_mul : ∀ (n : ℕ) {x : S} {a : A} {r : ℕ}, a ∈ I → x * ι (g ^ r) = ι a →
      dpowLoc n x * ι (g ^ (n * r)) = ι (dp.dpow n a) := by
    intro n x a r ha hxr
    rw [hdpowLoc_eq n ha hxr]
    exact IsLocalization.mk'_spec S (dp.dpow n a) (⟨g ^ (n * r), n * r, rfl⟩ : Submonoid.powers g)
  refine
    { dpow := dpowLoc
      dpow_null := fun hx => dif_neg hx
      dpow_zero := fun {x} hx => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        rw [hdpowLoc_eq 0 ha hxr]
        simp [mkFrac, dp.dpow_zero ha]
      dpow_one := fun {x} hx => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        have hu : IsUnit (ι (g ^ r)) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
        apply hu.mul_right_cancel
        have h1 := hdpowLoc_mul 1 ha hxr
        rw [one_mul, dp.dpow_one ha] at h1
        rw [h1, hxr]
      dpow_mem := fun {n x} hn hx => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        have h1 := hdpowLoc_mul n ha hxr
        have hu : IsUnit (ι (g ^ (n * r))) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
        have h2 : dpowLoc n x = ↑hu.unit⁻¹ * ι (dp.dpow n a) := by
          apply hu.mul_right_cancel
          rw [h1, mul_assoc, mul_comm (ι _), ← mul_assoc, IsUnit.val_inv_mul, one_mul]
        rw [h2]
        exact IS.mul_mem_left _ (Ideal.mem_map_of_mem ι (dp.dpow_mem hn ha))
      dpow_add := fun {n x y} hx hy => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        obtain ⟨b, s, hb, hys⟩ := mem_ideal_map_localizationAway I g hy
        have hsum : (x + y) * ι (g ^ (r + s)) = ι (a * g ^ s + b * g ^ r) := by
          rw [pow_add, map_mul, add_mul, map_add, map_mul, map_mul]
          calc x * (ι (g ^ r) * ι (g ^ s)) + y * (ι (g ^ r) * ι (g ^ s))
              = (x * ι (g ^ r)) * ι (g ^ s) + (y * ι (g ^ s)) * ι (g ^ r) := by ring
            _ = ι a * ι (g ^ s) + ι b * ι (g ^ r) := by rw [hxr, hys]
        have hu : IsUnit (ι (g ^ (n * (r + s)))) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
        apply hu.mul_right_cancel
        rw [hdpowLoc_mul n (I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hb)) hsum,
            dp.dpow_add (I.mul_mem_right _ ha) (I.mul_mem_right _ hb), map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k.1 + k.2 = n := by simpa using hk
        rw [mul_comm a (g ^ s), mul_comm b (g ^ r), dp.dpow_mul ha, dp.dpow_mul hb]
        have hpow : g ^ (n * (r + s)) =
            (g ^ (k.1 * r) * (g ^ s) ^ k.1) * (g ^ (k.2 * s) * (g ^ r) ^ k.2) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1; rw [← hkn]; ring
        rw [hpow, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
        symm
        calc dpowLoc k.1 x * dpowLoc k.2 y *
              (ι (g ^ (k.1 * r)) * ι ((g ^ s) ^ k.1) * (ι (g ^ (k.2 * s)) * ι ((g ^ r) ^ k.2)))
            = (ι ((g ^ s) ^ k.1) * (dpowLoc k.1 x * ι (g ^ (k.1 * r)))) *
              (ι ((g ^ r) ^ k.2) * (dpowLoc k.2 y * ι (g ^ (k.2 * s)))) := by ring
          _ = ι ((g ^ s) ^ k.1) * ι (dp.dpow k.1 a) *
              (ι ((g ^ r) ^ k.2) * ι (dp.dpow k.2 b)) := by
              rw [hdpowLoc_mul k.1 ha hxr, hdpowLoc_mul k.2 hb hys]
      dpow_mul := fun {n c x} hx => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        obtain ⟨⟨b, ⟨_, s, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers g) c
        have hcx : (c * x) * ι (g ^ (s + r)) = ι (b * a) := by
          rw [pow_add, map_mul, map_mul]
          calc c * x * (ι (g ^ s) * ι (g ^ r))
              = (c * ι (g ^ s)) * (x * ι (g ^ r)) := by ring
            _ = ι b * ι a := by rw [hc, hxr]
        have hu : IsUnit (ι (g ^ (n * (s + r)))) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
        apply hu.mul_right_cancel
        rw [hdpowLoc_mul n (I.mul_mem_left _ ha) hcx, dp.dpow_mul ha, map_mul, map_pow]
        have hpow : ι (g ^ (n * (s + r))) = (ι (g ^ s)) ^ n * ι (g ^ (n * r)) := by
          rw [← map_pow, ← map_mul, ← pow_mul, ← pow_add]; congr 1; ring
        rw [hpow]
        symm
        calc c ^ n * dpowLoc n x * (ι (g ^ s) ^ n * ι (g ^ (n * r)))
            = (c * ι (g ^ s)) ^ n * (dpowLoc n x * ι (g ^ (n * r))) := by rw [mul_pow]; ring
          _ = ι b ^ n * ι (dp.dpow n a) := by rw [hc, hdpowLoc_mul n ha hxr]
      mul_dpow := fun {m n x} hx => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        have hu : IsUnit (ι (g ^ ((m + n) * r))) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
        apply hu.mul_right_cancel
        have hpow : ι (g ^ ((m + n) * r)) = ι (g ^ (m * r)) * ι (g ^ (n * r)) := by
          rw [← map_mul, ← pow_add, add_mul]
        calc dpowLoc m x * dpowLoc n x * ι (g ^ ((m + n) * r))
            = (dpowLoc m x * ι (g ^ (m * r))) * (dpowLoc n x * ι (g ^ (n * r))) := by
              rw [hpow]; ring
          _ = ι (dp.dpow m a) * ι (dp.dpow n a) := by
              rw [hdpowLoc_mul m ha hxr, hdpowLoc_mul n ha hxr]
          _ = ι (dp.dpow m a * dp.dpow n a) := (map_mul ι _ _).symm
          _ = ι (↑((m + n).choose m) * dp.dpow (m + n) a) := by rw [dp.mul_dpow ha]
          _ = ↑((m + n).choose m) * (dpowLoc (m + n) x * ι (g ^ ((m + n) * r))) := by
              rw [map_mul, map_natCast, hdpowLoc_mul (m + n) ha hxr]
          _ = ↑((m + n).choose m) * dpowLoc (m + n) x * ι (g ^ ((m + n) * r)) := by ring
      dpow_comp := fun {m n x} hn hx => by
        obtain ⟨a, r, ha, hxr⟩ := mem_ideal_map_localizationAway I g hx
        have hna : dp.dpow n a ∈ I := dp.dpow_mem hn ha
        have hnx : dpowLoc n x * ι (g ^ (n * r)) = ι (dp.dpow n a) := hdpowLoc_mul n ha hxr
        have hu : IsUnit (ι (g ^ (m * (n * r)))) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
        apply hu.mul_right_cancel
        rw [hdpowLoc_mul m hna hnx, dp.dpow_comp hn ha, map_mul, map_natCast]
        rw [show m * (n * r) = (m * n) * r from (mul_assoc m n r).symm]
        rw [← hdpowLoc_mul (m * n) ha hxr]
        ring }

private lemma dpLocalization_isDPMorphism {A : Type} [CommRing A] {I : Ideal A}
    (dp : DividedPowers I) (g : A) :
    dp.IsDPMorphism (dpLocalization dp g) (algebraMap A (Localization.Away g)) := by
  refine ⟨le_rfl, ?_⟩
  intro n a ha
  have h2 : (dpLocalization dp g).dpow n (algebraMap A (Localization.Away g) a) =
      IsLocalization.mk' (Localization.Away g) (dp.dpow n a)
        (⟨g ^ (n * 0), n * 0, rfl⟩ : Submonoid.powers g) := by
    classical
    have hx : algebraMap A (Localization.Away g) a ∈
        I.map (algebraMap A (Localization.Away g)) := Ideal.mem_map_of_mem _ ha
    simp only [dpLocalization, dif_pos hx]
    have h := mem_ideal_map_localizationAway I g hx
    set b := h.choose
    set r := h.choose_spec.choose
    have hb : b ∈ I := h.choose_spec.choose_spec.1
    have hbr : algebraMap A (Localization.Away g) a * algebraMap A (Localization.Away g) (g ^ r) =
        algebraMap A (Localization.Away g) b := h.choose_spec.choose_spec.2
    have hab : algebraMap A (Localization.Away g) (b * g ^ 0) =
        algebraMap A (Localization.Away g) (a * g ^ r) := by
      rw [pow_zero, mul_one, map_mul, hbr]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) hab
    have hmul : g ^ (0 + k) * b = g ^ (r + k) * a := by
      dsimp only at hk
      calc g ^ (0 + k) * b = g ^ k * (b * g ^ 0) := by simp
        _ = g ^ k * (a * g ^ r) := hk
        _ = g ^ (r + k) * a := by rw [pow_add]; ring
    have hdp := congrArg (dp.dpow n) hmul
    rw [dp.dpow_mul hb, dp.dpow_mul ha] at hdp
    rw [IsLocalization.mk'_eq_iff_eq]
    dsimp only
    have hu : IsUnit (algebraMap A (Localization.Away g) (g ^ (n * k))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
    apply hu.mul_left_cancel
    have hl : (g ^ (0 + k)) ^ n = g ^ (n * k) * g ^ (n * 0) := by
      rw [zero_add, ← pow_mul, mul_zero, pow_zero, mul_one, mul_comm]
    have hr : (g ^ (r + k)) ^ n = g ^ (n * k) * g ^ (n * r) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hl, hr] at hdp
    rw [← map_mul, ← map_mul, ← mul_assoc, hdp, mul_assoc]
  rw [h2]
  have h1 : (⟨g ^ (n * 0), n * 0, rfl⟩ : Submonoid.powers g) = 1 := by
    apply Subtype.ext; simp
  rw [h1]
  exact IsLocalization.mk'_one (Localization.Away g) (dp.dpow n a)

private lemma isUnit_res_basicOpen {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) :
    IsUnit (((Scheme.Hom.appLE (𝟙 X) T.U (X.basicOpen (T.q g))
      (X.basicOpen_le (T.q g))).hom.comp T.q) g) := by
  let _ : IsLocalization.Away (T.q g) Γ(X, X.basicOpen (T.q g)) :=
    T.hU.isLocalization_basicOpen (T.q g)
  exact IsLocalization.Away.algebraMap_isUnit (T.q g)

/-- Localization of an affine PD-thickening `T` away from `g : T.A`. -/
private noncomputable def CrisObj.localize {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) : CrisObj k X sX where
  U := X.basicOpen (T.q g)
  hU := T.hU.basicOpen (T.q g)
  A := Localization.Away g
  commRing := inferInstance
  algebra := inferInstance
  I := T.I.map (algebraMap T.A (Localization.Away g))
  dp := dpLocalization T.dp g
  q := IsLocalization.Away.lift g (isUnit_res_basicOpen T g)
  q_surj := fun y => by
    let U' := X.basicOpen (T.q g)
    let _ : IsLocalization.Away (T.q g) Γ(X, U') := T.hU.isLocalization_basicOpen (T.q g)
    let res : Γ(X, T.U) →+* Γ(X, U') := (Scheme.Hom.appLE (𝟙 X) T.U U' (X.basicOpen_le _)).hom
    have hunit : IsUnit (res (T.q g)) := isUnit_res_basicOpen T g
    let q' : Localization.Away g →+* Γ(X, U') :=
      IsLocalization.Away.lift g (isUnit_res_basicOpen T g)
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (T.q g)) y
    obtain ⟨a, rfl⟩ := T.q_surj r
    refine ⟨IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g), ?_⟩
    have hu : IsUnit (res (T.q g) ^ n) := hunit.pow n
    apply hu.mul_right_cancel
    have hmk := IsLocalization.mk'_spec (Localization.Away g) a
      (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    have hqmk := congrArg q' hmk
    have hl : ∀ b : T.A, q' (algebraMap T.A (Localization.Away g) b) = res (T.q b) := fun b =>
      IsLocalization.Away.lift_eq (x := g) (isUnit_res_basicOpen T g) b
    rw [map_mul, hl, hl, map_pow, map_pow] at hqmk
    change q' (IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)) *
        res (T.q g) ^ n = y * res (T.q g) ^ n
    rw [hqmk]
    have hres_eq : ∀ s : Γ(X, T.U), res s = algebraMap Γ(X, T.U) Γ(X, U') s := fun s => by
      simp [res, Scheme.Hom.appLE]; rfl
    simpa [hres_eq, map_pow] using hr.symm
  q_ker := by
    let U' := X.basicOpen (T.q g)
    let _ : IsLocalization.Away (T.q g) Γ(X, U') := T.hU.isLocalization_basicOpen (T.q g)
    let res : Γ(X, T.U) →+* Γ(X, U') := (Scheme.Hom.appLE (𝟙 X) T.U U' (X.basicOpen_le _)).hom
    have hunit : IsUnit (res (T.q g)) := isUnit_res_basicOpen T g
    let q' : Localization.Away g →+* Γ(X, U') :=
      IsLocalization.Away.lift g (isUnit_res_basicOpen T g)
    have hl : ∀ b : T.A, q' (algebraMap T.A (Localization.Away g) b) = res (T.q b) := fun b =>
      IsLocalization.Away.lift_eq (x := g) (isUnit_res_basicOpen T g) b
    ext x
    rw [RingHom.mem_ker]
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers g) x
    have huA : IsUnit (algebraMap T.A (Localization.Away g) (g ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow n
    constructor
    · intro hqx
      have hqa : res (T.q a) = 0 := by
        rw [← hl a, ← hx, map_mul, hqx, zero_mul]
      have hqa' : algebraMap Γ(X, T.U) Γ(X, U') (T.q a) =
          algebraMap Γ(X, T.U) Γ(X, U') 0 := by
        have hres_eq : ∀ s : Γ(X, T.U), res s = algebraMap Γ(X, T.U) Γ(X, U') s := fun s => by
          simp [res, Scheme.Hom.appLE]; rfl
        rw [← hres_eq, hqa, map_zero]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (T.q g)) hqa'
      have hmem : g ^ m * a ∈ T.I := by
        rw [← T.q_ker, RingHom.mem_ker, map_mul, map_pow]
        simpa using hm
      have hm_u : IsUnit (algebraMap T.A (Localization.Away g) (g ^ m)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow m
      have hx'' : x = ((↑huA.unit⁻¹ : Localization.Away g) * (↑hm_u.unit⁻¹ : Localization.Away g)) *
          algebraMap T.A (Localization.Away g) (g ^ m * a) := by
        apply (huA.mul hm_u).mul_right_cancel
        rw [map_mul]
        have h1 : (↑huA.unit⁻¹ : Localization.Away g) * algebraMap T.A _ (g ^ n) = 1 :=
          IsUnit.val_inv_mul huA
        have h2 : (↑hm_u.unit⁻¹ : Localization.Away g) * algebraMap T.A _ (g ^ m) = 1 :=
          IsUnit.val_inv_mul hm_u
        calc x * (algebraMap T.A _ (g ^ n) * algebraMap T.A _ (g ^ m))
            = (x * algebraMap T.A _ (g ^ n)) * algebraMap T.A _ (g ^ m) := by ring
          _ = algebraMap T.A _ a * algebraMap T.A _ (g ^ m) := by rw [hx]
          _ = 1 * 1 * (algebraMap T.A _ a * algebraMap T.A _ (g ^ m)) := by ring
          _ = ((↑huA.unit⁻¹ : Localization.Away g) * algebraMap T.A _ (g ^ n)) *
              ((↑hm_u.unit⁻¹ : Localization.Away g) * algebraMap T.A _ (g ^ m)) *
              (algebraMap T.A _ a * algebraMap T.A _ (g ^ m)) := by rw [h1, h2]
          _ = _ := by ring
      rw [hx'']
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)
    · intro hxI
      obtain ⟨b, m, hb, hxm⟩ := mem_ideal_map_localizationAway T.I g hxI
      have hqb : T.q b = 0 := by rw [← RingHom.mem_ker, T.q_ker]; exact hb
      have hm_u : IsUnit (res (T.q (g ^ m))) := by
        rw [map_pow, map_pow]; exact hunit.pow m
      apply hm_u.mul_right_cancel
      rw [zero_mul, ← hl (g ^ m), ← map_mul, hxm, hl, hqb, map_zero]
  q_comm := fun c => by
    change IsLocalization.Away.lift g (isUnit_res_basicOpen T g)
      (algebraMap T.A (Localization.Away g) (algebraMap k T.A c)) = _
    rw [IsLocalization.Away.lift_eq (x := g) (isUnit_res_basicOpen T g), RingHom.comp_apply,
        T.q_comm c]
    have hcomp := Scheme.Hom.appLE_comp_appLE (𝟙 X) sX ⊤ T.U (X.basicOpen (T.q g)) le_top
      (X.basicOpen_le (T.q g))
    have hcomp' : sX.appLE ⊤ T.U le_top ≫
        Scheme.Hom.appLE (𝟙 X) T.U (X.basicOpen (T.q g)) (X.basicOpen_le (T.q g)) =
        sX.appLE ⊤ (X.basicOpen (T.q g)) le_top := by
      simpa using hcomp
    change (sX.appLE ⊤ T.U le_top ≫
        Scheme.Hom.appLE (𝟙 X) T.U (X.basicOpen (T.q g)) (X.basicOpen_le (T.q g))).hom
        ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
      (sX.appLE ⊤ (X.basicOpen (T.q g)) le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
    rw [hcomp']

private noncomputable def CrisObj.localizeMor {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) :
    CrisHom (T.localize g) T where
  hU := X.basicOpen_le (T.q g)
  ringHom :=
    { toFun := algebraMap T.A (Localization.Away g)
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _ }
  ringHom_k := fun _ => rfl
  isDP := dpLocalization_isDPMorphism T.dp g
  comm := fun a =>
    IsLocalization.Away.lift_eq (S := Localization.Away g) (x := g) (isUnit_res_basicOpen T g) a

private lemma CrisObj.localizeMor_isAway {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) :
    IsAwayMap g (T.localizeMor g).ringHom := by
  exact isAwayMap_localizationAway g

/-! ### Section 2: `SqZero` divided powers (clean `B × M` without `Bᵐᵒᵖ` diamonds) -/

/-- Trivial square-zero extension `B ⊕ M` as a standalone commutative ring. -/
private structure SqZero (B M : Type) where
  fst : B
  snd : M

private lemma SqZero.ext {B M : Type} {x y : SqZero B M}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private instance {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] :
    CommRing (SqZero B M) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  one := ⟨1, 0⟩
  natCast n := ⟨(n : B), 0⟩
  intCast n := ⟨(n : B), 0⟩
  add_assoc a b c := SqZero.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := SqZero.ext (zero_add _) (zero_add _)
  add_zero a := SqZero.ext (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := SqZero.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n x := SqZero.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul_zero' x := SqZero.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n x := SqZero.ext
    (by change (↑n + 1 : ℤ) • x.fst = (↑n : ℤ) • x.fst + x.fst; rw [add_smul, one_smul])
    (by change (↑n + 1 : ℤ) • x.snd = (↑n : ℤ) • x.snd + x.snd; rw [add_smul, one_smul])
  zsmul_neg' n x := SqZero.ext
    (by change (Int.negSucc n : ℤ) • x.fst = -((↑n + 1 : ℤ) • x.fst); rw [negSucc_zsmul]; norm_cast)
    (by change (Int.negSucc n : ℤ) • x.snd = -((↑n + 1 : ℤ) • x.snd); rw [negSucc_zsmul]; norm_cast)
  neg_add_cancel a := SqZero.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := SqZero.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := SqZero.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib a b c := SqZero.ext (mul_add _ _ _) (by
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    rw [smul_add, add_smul]; abel)
  right_distrib a b c := SqZero.ext (add_mul _ _ _) (by
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    rw [add_smul, smul_add]; abel)
  zero_mul a := SqZero.ext (zero_mul _) (by
    change (0 : B) • a.snd + a.fst • (0 : M) = 0; simp)
  mul_zero a := SqZero.ext (mul_zero _) (by
    change a.fst • (0 : M) + (0 : B) • a.snd = 0; simp)
  mul_assoc a b c := SqZero.ext (mul_assoc _ _ _) (by
    change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
      a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
        mul_comm c.fst a.fst, mul_comm c.fst b.fst]
    abel)
  one_mul a := SqZero.ext (one_mul _) (by
    change (1 : B) • a.snd + a.fst • (0 : M) = a.snd; simp)
  mul_one a := SqZero.ext (mul_one _) (by
    change a.fst • (0 : M) + (1 : B) • a.snd = a.snd; simp)
  mul_comm a b := SqZero.ext (mul_comm _ _) (by
    change a.fst • b.snd + b.fst • a.snd = b.fst • a.snd + a.fst • b.snd
    exact add_comm _ _)
  natCast_zero := SqZero.ext (Nat.cast_zero) rfl
  natCast_succ n := SqZero.ext (Nat.cast_succ n) (by change (0 : M) = (0 : M) + 0; simp)
  intCast_ofNat n := SqZero.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := SqZero.ext (Int.cast_negSucc n) (by change (0 : M) = -(0 : M); simp)

private lemma SqZero.one_fst {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] :
    (1 : SqZero B M).fst = 1 := rfl

private lemma SqZero.one_snd {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] :
    (1 : SqZero B M).snd = 0 := rfl

private lemma SqZero.zero_fst {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] :
    (0 : SqZero B M).fst = 0 := rfl

private lemma SqZero.zero_snd {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] :
    (0 : SqZero B M).snd = 0 := rfl

private lemma SqZero.natCast_fst {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (n : ℕ) :
    ((n : SqZero B M)).fst = (n : B) := rfl

private lemma SqZero.natCast_snd {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (n : ℕ) :
    ((n : SqZero B M)).snd = 0 := rfl

private def SqZero.fstHom (B M : Type) [CommRing B] [AddCommGroup M] [Module B M] :
    SqZero B M →+* B where
  toFun := SqZero.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def SqZero.inlHom (B M : Type) [CommRing B] [AddCommGroup M] [Module B M] :
    B →+* SqZero B M where
  toFun b := ⟨b, 0⟩
  map_one' := rfl
  map_mul' a b := SqZero.ext rfl (by change (0 : M) = a • (0 : M) + b • (0 : M); simp)
  map_zero' := rfl
  map_add' _ _ := SqZero.ext rfl (by change (0 : M) = (0 : M) + 0; simp)

private lemma SqZero.fst_sum {B M ι : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (s : Finset ι) (f : ι → SqZero B M) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (SqZero.fstHom B M) f s

private lemma SqZero.snd_sum {B M ι : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (s : Finset ι) (f : ι → SqZero B M) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  let g : SqZero B M →+ M := ⟨⟨SqZero.snd, rfl⟩, fun _ _ => rfl⟩
  exact map_sum g f s

private lemma SqZero.fst_pow {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (x : SqZero B M) (n : ℕ) : (x ^ n).fst = x.fst ^ n :=
  map_pow (SqZero.fstHom B M) x n

private lemma SqZero.snd_pow_succ {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (c : SqZero B M) (m : ℕ) :
    (c ^ (m + 1)).snd = ((m + 1 : ℕ) : B) • c.fst ^ m • c.snd := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (c ^ (m + 1)).fst • c.snd + c.fst • (c ^ (m + 1)).snd = _
    rw [SqZero.fst_pow, ih, pow_succ, ← mul_smul, ← mul_smul, ← mul_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- Divided-power structure on `J ⊕ M` inside `SqZero B M`. -/
private noncomputable def dpSqZero {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {J : Ideal B} (dp : DividedPowers J) :
    DividedPowers (J.comap (SqZero.fstHom B M)) := by
  classical
  let K : Ideal (SqZero B M) := J.comap (SqZero.fstHom B M)
  let dpowK : ℕ → SqZero B M → SqZero B M := fun n x =>
    if x.fst ∈ J then
      match n with
      | 0 => 1
      | n + 1 => ⟨dp.dpow (n + 1) x.fst, dp.dpow n x.fst • x.snd⟩
    else 0
  have hfst : ∀ n x, x.fst ∈ J → (dpowK n x).fst = dp.dpow n x.fst := by
    intro n x hx
    cases n with
    | zero => simp [dpowK, hx, SqZero.one_fst, dp.dpow_zero hx]
    | succ n => simp [dpowK, hx]
  have hsnd : ∀ n x, x.fst ∈ J → (dpowK (n + 1) x).snd = dp.dpow n x.fst • x.snd := by
    intro n x hx; simp [dpowK, hx]
  have hzero_snd : ∀ x, x.fst ∈ J → (dpowK 0 x).snd = 0 := by
    intro x hx; simp [dpowK, hx, SqZero.one_snd]
  refine
    { dpow := dpowK
      dpow_null := fun hx => dif_neg hx
      dpow_zero := fun {x} hx => by
        change x.fst ∈ J at hx
        simp [dpowK, hx]
      dpow_one := fun {x} hx => by
        change x.fst ∈ J at hx
        apply SqZero.ext
        · rw [hfst 1 x hx, dp.dpow_one hx]
        · rw [hsnd 0 x hx, dp.dpow_zero hx, one_smul]
      dpow_mem := fun {n x} hn hx => by
        change x.fst ∈ J at hx
        change (dpowK n x).fst ∈ J
        rw [hfst n x hx]
        exact dp.dpow_mem hn hx
      dpow_add := fun {n x y} hx hy => by
        change x.fst ∈ J at hx
        change y.fst ∈ J at hy
        have hxy : (x + y).fst ∈ J := J.add_mem hx hy
        apply SqZero.ext
        · rw [hfst n (x + y) hxy]
          change dp.dpow n (x.fst + y.fst) =
            (∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, dpowK k.1 x * dpowK k.2 y).fst
          rw [dp.dpow_add hx hy, SqZero.fst_sum]
          apply Finset.sum_congr rfl
          intro ij _
          change dp.dpow ij.1 x.fst * dp.dpow ij.2 y.fst = (dpowK ij.1 x).fst * (dpowK ij.2 y).fst
          rw [hfst _ x hx, hfst _ y hy]
        · cases n with
          | zero =>
            rw [hzero_snd (x + y) hxy]
            simp [dpowK, hx, hy, SqZero.one_snd]
          | succ n =>
            rw [hsnd n (x + y) hxy, SqZero.snd_sum]
            change dp.dpow n (x.fst + y.fst) • (x.snd + y.snd) = _
            rw [dp.dpow_add hx hy, Finset.sum_smul]
            have hR : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
                  (dpowK ij.1 x * dpowK ij.2 y).snd =
                ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
                  ((dpowK ij.1 x).fst • (dpowK ij.2 y).snd +
                    (dpowK ij.2 y).fst • (dpowK ij.1 x).snd) := rfl
            rw [hR, Finset.sum_add_distrib]
            have h1 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
                  (dpowK ij.1 x).fst • (dpowK ij.2 y).snd =
                ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
                  (dp.dpow ij.1 x.fst * dp.dpow ij.2 y.fst) • y.snd := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
                (dpowK i x).fst • (dpowK j y).snd) (n + 1)]
              rw [Finset.sum_range_succ, Nat.sub_self, hzero_snd y hy, smul_zero, add_zero]
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => (dp.dpow i x.fst * dp.dpow j y.fst) • y.snd) n]
              apply Finset.sum_congr rfl
              intro i hi
              have hlt : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [show n + 1 - i = (n - i) + 1 by omega, hfst i x hx, hsnd (n - i) y hy, mul_smul]
            have h2 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
                  (dpowK ij.2 y).fst • (dpowK ij.1 x).snd =
                ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
                  (dp.dpow ij.1 x.fst * dp.dpow ij.2 y.fst) • x.snd := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
                (dpowK j y).fst • (dpowK i x).snd) (n + 1)]
              rw [Finset.sum_range_succ', Nat.sub_zero, hzero_snd x hx, smul_zero, add_zero]
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => (dp.dpow i x.fst * dp.dpow j y.fst) • x.snd) n]
              apply Finset.sum_congr rfl
              intro i hi
              have hlt : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [show n + 1 - (i + 1) = n - i by omega, hfst (n - i) y hy, hsnd i x hx,
                  mul_comm (dp.dpow i x.fst), mul_smul]
            rw [h1, h2, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro ij _
            rw [smul_add, add_comm]
      dpow_mul := fun {n c x} hx => by
        change x.fst ∈ J at hx
        have hcx : (c * x).fst ∈ J := J.mul_mem_left c.fst hx
        apply SqZero.ext
        · rw [hfst n (c * x) hcx]
          change dp.dpow n (c.fst * x.fst) = (c ^ n).fst * (dpowK n x).fst
          rw [dp.dpow_mul hx, SqZero.fst_pow, hfst n x hx]
        · cases n with
          | zero =>
            rw [hzero_snd (c * x) hcx]
            simp [dpowK, hx, SqZero.one_snd]
          | succ n =>
            rw [hsnd n (c * x) hcx]
            change dp.dpow n (c.fst * x.fst) • (c.fst • x.snd + x.fst • c.snd) =
              (c ^ (n + 1)).fst • (dpowK (n + 1) x).snd +
                (dpowK (n + 1) x).fst • (c ^ (n + 1)).snd
            rw [dp.dpow_mul hx, SqZero.fst_pow, SqZero.snd_pow_succ,
                hfst (n + 1) x hx, hsnd n x hx]
            have hmul_dp : x.fst * dp.dpow n x.fst = ((n + 1 : ℕ) : B) * dp.dpow (n + 1) x.fst := by
              have h := dp.mul_dpow (m := 1) (n := n) hx
              rw [dp.dpow_one hx, add_comm 1 n, Nat.choose_one_right] at h
              exact h
            rw [smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
            congr 1
            · congr 1; rw [pow_succ]; ring
            · congr 1
              calc c.fst ^ n * dp.dpow n x.fst * x.fst
                  = c.fst ^ n * (x.fst * dp.dpow n x.fst) := by ring
                _ = c.fst ^ n * (((n + 1 : ℕ) : B) * dp.dpow (n + 1) x.fst) := by rw [hmul_dp]
                _ = dp.dpow (n + 1) x.fst * ((n + 1 : ℕ) : B) * c.fst ^ n := by ring
      mul_dpow := fun {m n x} hx => by
        change x.fst ∈ J at hx
        apply SqZero.ext
        · change (dpowK m x).fst * (dpowK n x).fst =
            ((m + n).choose m : B) * (dpowK (m + n) x).fst
          rw [hfst m x hx, hfst n x hx, hfst (m + n) x hx, dp.mul_dpow hx]
        · cases m with
          | zero =>
            change (dpowK 0 x * dpowK n x).snd =
              ((0 + n).choose 0 : SqZero B M).fst • (dpowK (0 + n) x).snd +
              (dpowK (0 + n) x).fst • ((0 + n).choose 0 : SqZero B M).snd
            rw [show dpowK 0 x = 1 by simp [dpowK, hx], one_mul, zero_add,
                Nat.choose_zero_right, SqZero.natCast_fst, SqZero.natCast_snd,
                Nat.cast_one, one_smul, smul_zero, add_zero]
          | succ m =>
            cases n with
            | zero =>
              change (dpowK (m + 1) x * dpowK 0 x).snd =
                ((m + 1 + 0).choose (m + 1) : SqZero B M).fst • (dpowK (m + 1 + 0) x).snd +
                (dpowK (m + 1 + 0) x).fst • ((m + 1 + 0).choose (m + 1) : SqZero B M).snd
              rw [show dpowK 0 x = 1 by simp [dpowK, hx], mul_one, add_zero,
                  Nat.choose_self, SqZero.natCast_fst, SqZero.natCast_snd,
                  Nat.cast_one, one_smul, smul_zero, add_zero]
            | succ n =>
              change (dpowK (m + 1) x).fst • (dpowK (n + 1) x).snd +
                  (dpowK (n + 1) x).fst • (dpowK (m + 1) x).snd =
                ((m + 1 + (n + 1)).choose (m + 1) : B) • (dpowK (m + 1 + (n + 1)) x).snd +
                  (dpowK (m + 1 + (n + 1)) x).fst • (0 : M)
              rw [smul_zero, add_zero, hfst (m + 1) x hx, hfst (n + 1) x hx,
                  hsnd m x hx, hsnd n x hx,
                  show (m + 1) + (n + 1) = (m + n + 1) + 1 by omega, hsnd (m + n + 1) x hx,
                  ← mul_smul, ← mul_smul, ← mul_smul, ← add_smul,
                  dp.mul_dpow hx, dp.mul_dpow hx,
                  show (n + 1) + m = m + n + 1 by omega,
                  show (m + 1) + n = m + n + 1 by omega, ← add_mul]
              congr 1
              rw [show (m + n + 1).choose (n + 1) = (m + n + 1).choose m by
                    rw [show m + n + 1 = m + (n + 1) by omega, Nat.choose_symm_add]]
              have hch : (m + n + 1 + 1).choose (m + 1) =
                  (m + n + 1).choose m + (m + n + 1).choose (m + 1) :=
                Nat.choose_succ_succ (m + n + 1) m
              rw [hch, add_comm]
              push_cast
              ring
      dpow_comp := fun {m n x} hn hx => by
        change x.fst ∈ J at hx
        have hnx : (dpowK n x).fst ∈ J := by
          rw [hfst n x hx]; exact dp.dpow_mem hn hx
        apply SqZero.ext
        · change (dpowK m (dpowK n x)).fst = (m.uniformBell n : B) * (dpowK (m * n) x).fst
          rw [hfst m (dpowK n x) hnx, hfst n x hx, hfst (m * n) x hx, dp.dpow_comp hn hx]
        · cases m with
          | zero =>
            rw [hzero_snd (dpowK n x) hnx]
            change (0 : M) = ((Nat.uniformBell 0 n : ℕ) : B) • (dpowK (0 * n) x).snd +
              (dpowK (0 * n) x).fst • (0 : M)
            rw [zero_mul, hzero_snd x hx, smul_zero, smul_zero, add_zero]
          | succ m =>
            obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
            change (dpowK (m + 1) (dpowK (n' + 1) x)).snd =
              (((m + 1).uniformBell (n' + 1) : ℕ) : B) • (dpowK ((m + 1) * (n' + 1)) x).snd +
                (dpowK ((m + 1) * (n' + 1)) x).fst • (0 : M)
            rw [smul_zero, add_zero, hsnd m (dpowK (n' + 1) x) hnx, hfst (n' + 1) x hx,
                hsnd n' x hx,
                show (m + 1) * (n' + 1) = (m * (n' + 1) + n') + 1 by ring,
                hsnd (m * (n' + 1) + n') x hx,
                ← mul_smul, ← mul_smul, dp.dpow_comp (Nat.succ_ne_zero n') hx,
                mul_assoc, dp.mul_dpow hx]
            congr 1
            rw [Nat.uniformBell_succ_left m (n' + 1)]
            have h1 : m * n'.succ + n' = m + m * n' + n' := by rw [Nat.succ_eq_add_one]; ring
            have h2 : m * (n' + 1) + (n' + 1) - 1 = m * n'.succ + n' := by
              rw [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_sub_cancel]
            have h3 : (m * n'.succ + n').choose (m * n'.succ) = (m * n'.succ + n').choose n' := by
              rw [Nat.choose_symm_add]
            rw [h2, h3, h1]
            simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.succ_eq_add_one]
            ring }

private lemma dpSqZero_inl_isDPMorphism {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {J : Ideal B} (dp : DividedPowers J) :
    dp.IsDPMorphism (dpSqZero (M := M) dp) (SqZero.inlHom B M) := by
  classical
  refine ⟨Ideal.map_le_iff_le_comap.mpr fun a ha => ha, ?_⟩
  intro n a ha
  cases n with
  | zero =>
    apply SqZero.ext
    · change (if a ∈ J then (1 : SqZero B M) else 0).fst = dp.dpow 0 a
      rw [if_pos ha, SqZero.one_fst, dp.dpow_zero ha]
    · change (if a ∈ J then (1 : SqZero B M) else 0).snd = 0
      rw [if_pos ha, SqZero.one_snd]
  | succ n =>
    apply SqZero.ext
    · change (if a ∈ J then ({ fst := dp.dpow (n + 1) a, snd := dp.dpow n a • (0 : M) } :
          SqZero B M) else 0).fst = dp.dpow (n + 1) a
      rw [if_pos ha]
    · change (if a ∈ J then ({ fst := dp.dpow (n + 1) a, snd := dp.dpow n a • (0 : M) } :
          SqZero B M) else 0).snd = 0
      rw [if_pos ha, smul_zero]

/-- The trivial square-zero PD-thickening `T.sqZero M` of `T` by any `T.A`-module `M`. -/
private noncomputable def CrisObj.sqZero {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (M : Type) [AddCommGroup M] [Module T.A M] :
    CrisObj k X sX where
  U := T.U
  hU := T.hU
  A := SqZero T.A M
  commRing := inferInstance
  algebra := RingHom.toAlgebra ((SqZero.inlHom T.A M).comp (algebraMap k T.A))
  I := T.I.comap (SqZero.fstHom T.A M)
  dp := dpSqZero T.dp
  q := T.q.comp (SqZero.fstHom T.A M)
  q_surj := fun y => by
    obtain ⟨a, rfl⟩ := T.q_surj y
    exact ⟨⟨a, 0⟩, rfl⟩
  q_ker := by
    ext x
    simp [RingHom.mem_ker, ← T.q_ker, SqZero.fstHom]
  q_comm := fun c => T.q_comm c

private noncomputable def CrisObj.sqZeroMor {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (M : Type) [AddCommGroup M] [Module T.A M] :
    CrisHom (T.sqZero M) T where
  hU := le_rfl
  ringHom := SqZero.inlHom T.A M
  ringHom_k := fun _ => rfl
  isDP := dpSqZero_inl_isDPMorphism T.dp
  comm := fun a =>
    Eq.symm (congrArg (fun g => g.hom (T.q a))
      (Eq.trans (Scheme.Hom.appLE_eq_app (𝟙 X) (U := T.U)) (Scheme.Hom.id_app T.U)))

/-! ### Section 3: Universal fiber-product PD-thickening `B_V = Γ(Y, V) ×_{Γ(X, U)} A` -/

private def FiberRing {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (T : CrisObj k X sX) (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    Subring (Γ(Y, V) × T.A) where
  carrier := {p | (f.appLE V T.U hUV).hom p.1 = T.q p.2}
  mul_mem' := fun {a b} ha hb => by
    change (f.appLE V T.U hUV).hom (a.1 * b.1) = T.q (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change (f.appLE V T.U hUV).hom (a.1 + b.1) = T.q (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    change (f.appLE V T.U hUV).hom (-a.1) = T.q (-a.2)
    rw [map_neg, map_neg, ha]

private noncomputable def fiberRingAlgHom {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (T : CrisObj k X sX) (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    k →+* ↥(FiberRing f T V hUV) where
  toFun c :=
    ⟨(((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appLE ⊤ V le_top).hom c, algebraMap k T.A c), by
      change (f.appLE V T.U hUV).hom
          (((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appLE ⊤ V le_top).hom c) =
        T.q (algebraMap k T.A c)
      rw [T.q_comm c]
      have h1 := Scheme.Hom.appLE_comp_appLE f sY ⊤ V T.U le_top hUV
      change (sY.appLE ⊤ V le_top ≫ f.appLE V T.U hUV).hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
        (sX.appLE ⊤ T.U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
      rw [h1]
      subst hf
      rfl⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul _ x y) (map_mul _ x y))
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
  map_add' x y := Subtype.ext (Prod.ext (map_add _ x y) (map_add _ x y))

private def fiberQ {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (T : CrisObj k X sX) (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    ↥(FiberRing f T V hUV) →+* Γ(Y, V) where
  toFun p := p.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def dpFiber {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (T : CrisObj k X sX) (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    DividedPowers (RingHom.ker (fiberQ f T V hUV)) := by
  classical
  let B := ↥(FiberRing f T V hUV)
  let qB := fiberQ f T V hUV
  let JB : Ideal B := RingHom.ker qB
  have hmem : ∀ p : B, p ∈ JB → p.1.2 ∈ T.I := fun p hp => by
    rw [← T.q_ker, RingHom.mem_ker, ← p.2]
    have h0 : p.1.1 = 0 := RingHom.mem_ker.mp hp
    rw [h0, map_zero]
  let mk0 : (n : ℕ) → (p : B) → p ∈ JB → B := fun n p hp =>
    ⟨(0, T.dp.dpow (n + 1) p.1.2), by
      change (f.appLE V T.U hUV).hom 0 = T.q (T.dp.dpow (n + 1) p.1.2)
      rw [map_zero]
      symm
      rw [← RingHom.mem_ker, T.q_ker]
      exact T.dp.dpow_mem (Nat.succ_ne_zero n) (hmem p hp)⟩
  let dpowB : ℕ → B → B := fun n p =>
    if hp : p ∈ JB then
      match n with
      | 0 => 1
      | n + 1 => mk0 n p hp
    else 0
  have hfst : ∀ n p, p ∈ JB → (dpowB n p).1.1 = if n = 0 then 1 else 0 := by
    intro n p hp
    cases n with
    | zero => simp [dpowB, hp]
    | succ n => simp [dpowB, hp, mk0]
  have hsnd : ∀ n p, (hp : p ∈ JB) → (dpowB n p).1.2 = T.dp.dpow n p.1.2 := by
    intro n p hp
    cases n with
    | zero => simp [dpowB, hp, T.dp.dpow_zero (hmem p hp)]
    | succ n => simp [dpowB, hp, mk0]
  refine
    { dpow := dpowB
      dpow_null := fun hp => dif_neg hp
      dpow_zero := fun {p} hp => by
        change p ∈ JB at hp
        simp [dpowB, hp]
      dpow_one := fun {p} hp => by
        apply Subtype.ext; apply Prod.ext
        · rw [hfst 1 p hp]; exact (RingHom.mem_ker.mp hp).symm
        · rw [hsnd 1 p hp]; exact T.dp.dpow_one (hmem p hp)
      dpow_mem := fun {n p} hn hp => by
        rw [RingHom.mem_ker]; change (dpowB n p).1.1 = 0
        rw [hfst n p hp, if_neg hn]
      dpow_add := fun {n p₁ p₂} hp₁ hp₂ => by
        have hp12 : p₁ + p₂ ∈ JB := JB.add_mem hp₁ hp₂
        apply Subtype.ext; apply Prod.ext
        · change (dpowB n (p₁ + p₂)).1.1 = qB (∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, _)
          rw [map_sum, hfst n (p₁ + p₂) hp12]
          cases n with
          | zero =>
            simp [qB, fiberQ, hfst 0 p₁ hp₁, hfst 0 p₂ hp₂]
          | succ n =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            symm
            apply Finset.sum_eq_zero
            intro k hk
            have hkn : k.1 + k.2 = n + 1 := by simpa using hk
            change (dpowB k.1 p₁).1.1 * (dpowB k.2 p₂).1.1 = 0
            rw [hfst k.1 p₁ hp₁, hfst k.2 p₂ hp₂]
            by_cases h1 : k.1 = 0
            · have h2 : k.2 ≠ 0 := by omega
              simp [h1, h2]
            · simp [h1]
        · let pr2 : B →+* T.A := ⟨⟨⟨fun p => p.1.2, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
          change (dpowB n (p₁ + p₂)).1.2 = pr2 (∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, _)
          rw [hsnd n (p₁ + p₂) hp12, map_sum]
          change T.dp.dpow n (p₁.1.2 + p₂.1.2) = _
          rw [T.dp.dpow_add (hmem p₁ hp₁) (hmem p₂ hp₂)]
          apply Finset.sum_congr rfl
          intro k _
          change T.dp.dpow k.1 p₁.1.2 * T.dp.dpow k.2 p₂.1.2 =
            (dpowB k.1 p₁).1.2 * (dpowB k.2 p₂).1.2
          rw [hsnd k.1 p₁ hp₁, hsnd k.2 p₂ hp₂]
      dpow_mul := fun {n a p} hp => by
        have hap : a * p ∈ JB := JB.mul_mem_left a hp
        apply Subtype.ext; apply Prod.ext
        · change (dpowB n (a * p)).1.1 = (a ^ n).1.1 * (dpowB n p).1.1
          rw [hfst n (a * p) hap, hfst n p hp]
          cases n with
          | zero => simp
          | succ n => simp
        · change (dpowB n (a * p)).1.2 = (a ^ n).1.2 * (dpowB n p).1.2
          rw [hsnd n (a * p) hap, hsnd n p hp]
          let pr2 : B →+* T.A := ⟨⟨⟨fun p => p.1.2, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
          have hpow : (a ^ n).1.2 = a.1.2 ^ n := map_pow pr2 a n
          rw [hpow]
          exact T.dp.dpow_mul (hmem p hp)
      mul_dpow := fun {m n p} hp => by
        apply Subtype.ext; apply Prod.ext
        · change (dpowB m p).1.1 * (dpowB n p).1.1 =
            ((m + n).choose m : Γ(Y, V)) * (dpowB (m + n) p).1.1
          rw [hfst m p hp, hfst n p hp, hfst (m + n) p hp]
          cases m with
          | zero =>
            cases n with
            | zero => simp
            | succ n => simp
          | succ m =>
            simp
        · change (dpowB m p).1.2 * (dpowB n p).1.2 =
            ((m + n).choose m : T.A) * (dpowB (m + n) p).1.2
          rw [hsnd m p hp, hsnd n p hp, hsnd (m + n) p hp]
          exact T.dp.mul_dpow (hmem p hp)
      dpow_comp := fun {m n p} hn hp => by
        have hnp : dpowB n p ∈ JB := by
          rw [RingHom.mem_ker]; change (dpowB n p).1.1 = 0
          rw [hfst n p hp, if_neg hn]
        apply Subtype.ext; apply Prod.ext
        · change (dpowB m (dpowB n p)).1.1 =
            (m.uniformBell n : Γ(Y, V)) * (dpowB (m * n) p).1.1
          rw [hfst m (dpowB n p) hnp, hfst (m * n) p hp]
          cases m with
          | zero => simp [Nat.uniformBell]
          | succ m =>
            have hmn : (m + 1) * n ≠ 0 := mul_ne_zero (Nat.succ_ne_zero m) hn
            simp [hmn]
        · change (dpowB m (dpowB n p)).1.2 =
            (m.uniformBell n : T.A) * (dpowB (m * n) p).1.2
          rw [hsnd m (dpowB n p) hnp, hsnd n p hp, hsnd (m * n) p hp]
          exact T.dp.dpow_comp hn (hmem p hp) }

private lemma dpFiber_dpow_succ_fst {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (T : CrisObj k X sX) (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (n : ℕ) {p : ↥(FiberRing f T V hUV)} (hp : p ∈ RingHom.ker (fiberQ f T V hUV)) :
    ((dpFiber f T V hUV).dpow (n + 1) p).1.1 = 0 := by
  classical
  change (if h : p ∈ RingHom.ker (fiberQ f T V hUV) then _
    else (0 : ↥(FiberRing f T V hUV))).1.1 = 0
  rw [dif_pos hp]

private lemma dpFiber_dpow_succ_snd {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (T : CrisObj k X sX) (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (n : ℕ) {p : ↥(FiberRing f T V hUV)} (hp : p ∈ RingHom.ker (fiberQ f T V hUV)) :
    ((dpFiber f T V hUV).dpow (n + 1) p).1.2 = T.dp.dpow (n + 1) p.1.2 := by
  classical
  change (if h : p ∈ RingHom.ker (fiberQ f T V hUV) then _
    else (0 : ↥(FiberRing f T V hUV))).1.2 = _
  rw [dif_pos hp]

private noncomputable def fiberObj {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (T : CrisObj k X sX)
    (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) : CrisObj k Y sY where
  U := V
  hU := hV
  A := ↥(FiberRing f T V hUV)
  commRing := inferInstance
  algebra := RingHom.toAlgebra (fiberRingAlgHom f hf T V hUV)
  I := RingHom.ker (fiberQ f T V hUV)
  dp := dpFiber f T V hUV
  q := fiberQ f T V hUV
  q_surj := fun r => by
    obtain ⟨a, ha⟩ := T.q_surj ((f.appLE V T.U hUV).hom r)
    exact ⟨⟨(r, a), ha.symm⟩, rfl⟩
  q_ker := rfl
  q_comm := fun _ => rfl

private noncomputable def fiberMor {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (T : CrisObj k X sX)
    (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    CrisHomOver f T (fiberObj f hf T V hV hUV) where
  hU := hUV
  ringHom :=
    { toFun := fun p => p.1.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  ringHom_k := fun _ => rfl
  isDP := by
    refine ⟨?_, ?_⟩
    · refine Ideal.map_le_iff_le_comap.mpr fun p hp => ?_
      change p.1.2 ∈ T.I
      rw [← T.q_ker, RingHom.mem_ker, ← p.2]
      have h0 : p.1.1 = 0 := RingHom.mem_ker.mp hp
      rw [h0, map_zero]
    · intro n p hp
      have hpI : p.1.2 ∈ T.I := by
        rw [← T.q_ker, RingHom.mem_ker, ← p.2]
        have h0 : p.1.1 = 0 := RingHom.mem_ker.mp hp
        rw [h0, map_zero]
      cases n with
      | zero =>
        change T.dp.dpow 0 p.1.2 = ((dpFiber f T V hUV).dpow 0 p).1.2
        rw [T.dp.dpow_zero hpI, (dpFiber f T V hUV).dpow_zero hp]; rfl
      | succ n =>
        change p ∈ RingHom.ker (fiberQ f T V hUV) at hp
        change T.dp.dpow (n + 1) p.1.2 = ((dpFiber f T V hUV).dpow (n + 1) p).1.2
        exact (dpFiber_dpow_succ_snd f T V hUV n hp).symm
  comm := fun p => p.2.symm

private noncomputable def fiberLiftHom {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) {T : CrisObj k X sX} {T' : CrisObj k Y sY}
    (φ : CrisHomOver f T T') (V : Y.Opens) (hUV : T.U ≤ f ⁻¹ᵁ V) (hVV' : V ≤ T'.U) :
    T'.A →+* ↥(FiberRing f T V hUV) where
  toFun b :=
    ⟨((Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom (T'.q b), φ.ringHom b), by
      change (f.appLE V T.U hUV).hom ((Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom (T'.q b)) =
        T.q (φ.ringHom b)
      rw [φ.comm b]
      have h1 := Scheme.Hom.appLE_comp_appLE f (𝟙 Y) T'.U V T.U hVV' hUV
      change (Scheme.Hom.appLE (𝟙 Y) T'.U V hVV' ≫ f.appLE V T.U hUV).hom (T'.q b) =
        (f.appLE T'.U T.U φ.hU).hom (T'.q b)
      rw [h1]
      simp⟩
  map_one' := Subtype.ext (Prod.ext (by simp) (map_one _))
  map_mul' x y := Subtype.ext (Prod.ext (by simp [map_mul]) (map_mul _ x y))
  map_zero' := Subtype.ext (Prod.ext (by simp) (map_zero _))
  map_add' x y := Subtype.ext (Prod.ext (by simp [map_add]) (map_add _ x y))

private noncomputable def fiberLift {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T : CrisObj k X sX} {T' : CrisObj k Y sY}
    (φ : CrisHomOver f T T') (V : Y.Opens) (hV : IsAffineOpen V)
    (hUV : T.U ≤ f ⁻¹ᵁ V) (hVV' : V ≤ T'.U) :
    CrisHom (fiberObj f hf T V hV hUV) T' where
  hU := hVV'
  ringHom := fiberLiftHom f φ V hUV hVV'
  ringHom_k := fun c => by
    apply Subtype.ext; apply Prod.ext
    · change (Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom (T'.q (algebraMap k T'.A c)) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appLE ⊤ V le_top).hom c
      rw [T'.q_comm c]
      have h1 := Scheme.Hom.appLE_comp_appLE (𝟙 Y) sY ⊤ T'.U V le_top hVV'
      change (sY.appLE ⊤ T'.U le_top ≫ Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
        (sY.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
      rw [h1]; simp
    · exact φ.ringHom_k c
  isDP := by
    refine ⟨?_, ?_⟩
    · refine Ideal.map_le_iff_le_comap.mpr fun b hb => ?_
      change (Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom (T'.q b) = 0
      have h0 : T'.q b = 0 := by rw [← RingHom.mem_ker, T'.q_ker]; exact hb
      rw [h0, map_zero]
    · intro n b hb
      have hmem : fiberLiftHom f φ V hUV hVV' b ∈ RingHom.ker (fiberQ f T V hUV) := by
        change (Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom (T'.q b) = 0
        have h0 : T'.q b = 0 := by rw [← RingHom.mem_ker, T'.q_ker]; exact hb
        rw [h0, map_zero]
      cases n with
      | zero =>
        change (dpFiber f T V hUV).dpow 0 (fiberLiftHom f φ V hUV hVV' b) =
          fiberLiftHom f φ V hUV hVV' (T'.dp.dpow 0 b)
        rw [(dpFiber f T V hUV).dpow_zero hmem, T'.dp.dpow_zero hb]
        apply Subtype.ext; apply Prod.ext <;> simp [fiberLiftHom]
      | succ n =>
        change (dpFiber f T V hUV).dpow (n + 1) (fiberLiftHom f φ V hUV hVV' b) =
          fiberLiftHom f φ V hUV hVV' (T'.dp.dpow (n + 1) b)
        apply Subtype.ext; apply Prod.ext
        · have h0 : T'.q (T'.dp.dpow (n + 1) b) = 0 := by
            rw [← RingHom.mem_ker, T'.q_ker]
            exact T'.dp.dpow_mem (Nat.succ_ne_zero n) hb
          rw [dpFiber_dpow_succ_fst f T V hUV n hmem]
          change 0 = (Scheme.Hom.appLE (𝟙 Y) T'.U V hVV').hom (T'.q (T'.dp.dpow (n + 1) b))
          rw [h0, map_zero]
        · rw [dpFiber_dpow_succ_snd f T V hUV n hmem]
          exact φ.isDP.dpow_comp b hb
  comm := fun _ => rfl

private lemma fiberMor_compRight_fiberLift {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T : CrisObj k X sX} {T' : CrisObj k Y sY}
    (φ : CrisHomOver f T T') (V : Y.Opens) (hV : IsAffineOpen V)
    (hUV : T.U ≤ f ⁻¹ᵁ V) (hVV' : V ≤ T'.U) :
    (fiberMor f hf T V hV hUV).compRight (fiberLift f hf φ V hV hUV hVV') = φ := by
  apply CrisHomOver.ext
  apply RingHom.ext
  intro b
  rfl

/-! ### Section 1C: Localization uniqueness, `CanonCover`, and `BasicCover` calculus -/

private lemma appLE_id_eq_presheaf_map {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ 𝟙 X ⁻¹ᵁ U) :
    (Scheme.Hom.appLE (𝟙 X) U V h).hom = (X.presheaf.map (homOfLE h).op).hom := by
  apply RingHom.ext
  intro s
  change (Scheme.Hom.app (𝟙 X) U ≫ X.presheaf.map (homOfLE h).op).hom s = _
  rw [Scheme.Hom.id_app]
  rfl

private lemma appLE_id_eq_presheaf_map' {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) :
    (Scheme.Hom.appLE (𝟙 X) U V h).hom = (X.presheaf.map (homOfLE h).op).hom :=
  appLE_id_eq_presheaf_map h

private lemma CrisHom.hU' {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) : T₁.U ≤ T₂.U :=
  φ.hU

private lemma CrisHom.opens_le_basicOpen_of_isUnit {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T : CrisObj k X sX} (φ : CrisHom T₁ T) {g : T.A}
    (hu : IsUnit (φ.ringHom g)) :
    T₁.U ≤ X.basicOpen (T.q g) := by
  intro x hx
  have hxU : x ∈ T.U := φ.hU hx
  rw [X.mem_basicOpen (T.q g) x hxU]
  have hcomm := φ.comm g
  rw [appLE_id_eq_presheaf_map φ.hU] at hcomm
  have hgerm := TopCat.Presheaf.germ_res X.presheaf (homOfLE φ.hU) x hx
  have hEq : (X.presheaf.germ T.U x hxU).hom (T.q g) =
      (X.presheaf.germ T₁.U x hx).hom (T₁.q (φ.ringHom g)) := by
    change (X.presheaf.germ (𝟙 X ⁻¹ᵁ T.U) x hxU).hom (T.q g) = _
    rw [hcomm, ← hgerm]
    rfl
  rw [hEq]
  exact (hu.map T₁.q).map (X.presheaf.germ T₁.U x hx).hom

private lemma isUnit_of_one_sub_pow_eq_zero {R : Type} [CommRing R] {u : R} {p : ℕ}
    (hp : (1 - u) ^ p = 0) : IsUnit u := by
  let a := 1 - u
  have hsum : u * ∑ k ∈ Finset.range p, a ^ k = 1 := by
    have hg := geom_sum_mul a p
    have h1 : a - 1 = -u := by dsimp [a]; ring
    rw [hp, h1] at hg
    have h2 : (∑ k ∈ Finset.range p, a ^ k) * u = 1 := by
      have hneg := congrArg Neg.neg hg
      simp only [mul_neg, neg_neg, zero_sub] at hneg
      exact hneg
    rw [mul_comm]; exact h2
  exact ⟨⟨u, ∑ k ∈ Finset.range p, a ^ k, hsum, by rw [mul_comm]; exact hsum⟩, rfl⟩

private lemma CrisHom.opens_eq_basicOpen_of_isAway {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T : CrisObj k X sX} (φ : CrisHom T₁ T) {g : T.A}
    (hφ : IsAwayMap g φ.ringHom) :
    T₁.U = X.basicOpen (T.q g) := by
  have hle : T₁.U ≤ X.basicOpen (T.q g) := φ.opens_le_basicOpen_of_isUnit hφ.1
  apply le_antisymm hle
  let U' := X.basicOpen (T.q g)
  have hU' : IsAffineOpen U' := T.hU.basicOpen (T.q g)
  let _ : IsLocalization.Away (T.q g) Γ(X, U') := T.hU.isLocalization_basicOpen (T.q g)
  let res : Γ(X, T.U) →+* Γ(X, U') := (X.presheaf.map (homOfLE (X.basicOpen_le (T.q g))).op).hom
  let r : Γ(X, U') →+* Γ(X, T₁.U) := (X.presheaf.map (homOfLE hle).op).hom
  have hr_comp : ∀ a : T.A, r (res (T.q a)) = T₁.q (φ.ringHom a) := fun a => by
    have h1 := φ.comm a
    rw [appLE_id_eq_presheaf_map φ.hU] at h1
    rw [h1]
    have hcomp : X.presheaf.map (homOfLE (X.basicOpen_le (T.q g))).op ≫
        X.presheaf.map (homOfLE hle).op = X.presheaf.map (homOfLE φ.hU).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun m => m.hom (T.q a)) hcomp
  have hres_eq : ∀ s : Γ(X, T.U), res s = algebraMap Γ(X, T.U) Γ(X, U') s := fun _ => rfl
  have hr_surj : Function.Surjective r := by
    intro y
    obtain ⟨b, rfl⟩ := T₁.q_surj y
    obtain ⟨a, n, hn⟩ := hφ.2.1 b
    refine ⟨IsLocalization.mk' Γ(X, U') (T.q a)
      (⟨(T.q g) ^ n, n, rfl⟩ : Submonoid.powers (T.q g)), ?_⟩
    have hu : IsUnit (r (res (T.q g ^ n))) := by
      rw [← map_pow T.q g n, hr_comp (g ^ n), map_pow]
      exact (hφ.1.pow n).map T₁.q
    apply hu.mul_right_cancel
    have hmk := IsLocalization.mk'_spec Γ(X, U') (T.q a)
      (⟨(T.q g) ^ n, n, rfl⟩ : Submonoid.powers (T.q g))
    have hrmk := congrArg r hmk
    rw [map_mul, ← hres_eq, ← hres_eq] at hrmk
    dsimp only at hrmk
    rw [hrmk, hr_comp a, ← map_pow T.q g n, hr_comp (g ^ n), ← map_mul, hn]
  have hr_ker_nil : ∀ s : Γ(X, U'), r s = 0 → s ^ p = 0 := by
    intro s hs
    obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, ht⟩ := IsLocalization.surj (Submonoid.powers (T.q g)) s
    obtain ⟨a, rfl⟩ := T.q_surj t
    have hst : s * res (T.q (g ^ n)) = res (T.q a) := by
      rw [map_pow]; simpa [hres_eq] using ht
    have hqa : T₁.q (φ.ringHom a) = 0 := by
      rw [← hr_comp a, ← hst, map_mul, hs, zero_mul]
    have haI : φ.ringHom a ∈ T₁.I := by rw [← T₁.q_ker, RingHom.mem_ker]; exact hqa
    have hap : φ.ringHom (a ^ p) = 0 := by
      rw [map_pow]; exact dpow_pow_prime_eq_zero (k := k) T₁.dp haI
    obtain ⟨m, hm⟩ := hφ.2.2 (a ^ p) hap
    have hu : IsUnit (res (T.q (g ^ (p * n + m)))) := by
      rw [map_pow, map_pow, hres_eq]
      exact (IsLocalization.Away.algebraMap_isUnit (T.q g)).pow _
    apply hu.mul_right_cancel
    rw [zero_mul]
    have hpow : res (T.q (g ^ (p * n + m))) = res (T.q (g ^ n)) ^ p * res (T.q (g ^ m)) := by
      rw [pow_add, mul_comm p n, pow_mul, map_mul, map_mul, map_pow, map_pow]
    rw [hpow]
    calc s ^ p * (res (T.q (g ^ n)) ^ p * res (T.q (g ^ m)))
        = (s * res (T.q (g ^ n))) ^ p * res (T.q (g ^ m)) := by rw [mul_pow]; ring
      _ = res (T.q a) ^ p * res (T.q (g ^ m)) := by rw [hst]
      _ = res (T.q (a ^ p * g ^ m)) := by
          rw [map_mul T.q, map_mul res, map_pow T.q a p, map_pow res (T.q a) p]
      _ = 0 := by rw [hm, map_zero, map_zero]
  let S : Set Γ(X, U') := {f | X.basicOpen f ≤ T₁.U}
  have hcov : ⨆ f : r '' S, X.basicOpen (f : Γ(X, T₁.U)) = T₁.U := by
    apply le_antisymm
    · refine iSup_le fun f => X.basicOpen_le _
    · intro x hx
      obtain ⟨f, hf, hxf⟩ := hU'.exists_basicOpen_le ⟨x, hx⟩ (hle hx)
      have hrf : X.basicOpen (r f) = X.basicOpen f := by
        rw [X.basicOpen_res f (homOfLE hle).op, inf_eq_right.mpr hf]
      have hmem : x ∈ X.basicOpen (r f) := by rw [hrf]; exact hxf
      exact le_iSup (fun y : r '' S => X.basicOpen (y : Γ(X, T₁.U))) ⟨r f, f, hf, rfl⟩ hmem
  have hspan_r : Ideal.span (r '' S) = ⊤ :=
    (T₁.hU.iSup_basicOpen_eq_self_iff (s := r '' S)).mp hcov
  have h1_mem : (1 : Γ(X, T₁.U)) ∈ Ideal.span (r '' S) := by rw [hspan_r]; trivial
  have hspan_eq : Ideal.span (r '' S) = (Ideal.span S).map r := (Ideal.map_span r S).symm
  rw [hspan_eq] at h1_mem
  have hmap_eq : ∀ y ∈ (Ideal.span S).map r, ∃ u ∈ Ideal.span S, r u = y := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    · exact ⟨0, (Ideal.span S).zero_mem, map_zero r⟩
    · rintro _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ + u₂, (Ideal.span S).add_mem hu₁ hu₂, map_add r _ _⟩
    · rintro c _ _ ⟨u, hu, rfl⟩
      obtain ⟨d, rfl⟩ := hr_surj c
      exact ⟨d * u, (Ideal.span S).mul_mem_left d hu, map_mul r _ _⟩
  obtain ⟨u, huS, hru⟩ := hmap_eq 1 h1_mem
  have h1u : r (1 - u) = 0 := by rw [map_sub, map_one, hru, sub_self]
  have hu_unit : IsUnit u := isUnit_of_one_sub_pow_eq_zero (hr_ker_nil (1 - u) h1u)
  have hspan_S : Ideal.span S = ⊤ := (Ideal.eq_top_iff_one _).mpr <| by
    rw [← hu_unit.val_inv_mul]
    exact (Ideal.span S).mul_mem_left _ huS
  have hcov' : ⨆ f : S, X.basicOpen (f : Γ(X, U')) = U' :=
    (hU'.iSup_basicOpen_eq_self_iff (s := S)).mpr hspan_S
  change U' ≤ T₁.U
  rw [← hcov']
  exact iSup_le fun f => f.2

/-- Universal property of localization in `CrisAff(X/k)`: any `ψ : T₂ → T` inverting `g` factors
uniquely through any `φ : T₁ → T` satisfying `IsAwayMap g φ.ringHom`. -/
private noncomputable def CrisHom.liftOfIsAway {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T₂ T : CrisObj k X sX} (φ : CrisHom T₁ T) {g : T.A}
    (hφ : IsAwayMap g φ.ringHom) (ψ : CrisHom T₂ T) (hunit : IsUnit (ψ.ringHom g)) :
    CrisHom T₂ T₁ := by
  let _ : Algebra T.A T₁.A := φ.ringHom.toAlgebra
  let _ : IsLocalization.Away g T₁.A := hφ.toIsLocalization
  let ρ : T₁.A →+* T₂.A := IsLocalization.Away.lift g hunit
  have hρ : ∀ a : T.A, ρ (φ.ringHom a) = ψ.ringHom a := fun a =>
    IsLocalization.Away.lift_eq (x := g) hunit a
  have hU_eq : T₁.U = X.basicOpen (T.q g) := φ.opens_eq_basicOpen_of_isAway hφ
  have hU_le : T₂.U ≤ T₁.U := by
    rw [hU_eq]; exact ψ.opens_le_basicOpen_of_isUnit hunit
  have hcomm : ∀ x : T₁.A, T₂.q (ρ x) = (Scheme.Hom.appLE (𝟙 X) T₁.U T₂.U hU_le).hom (T₁.q x) := by
    intro x
    obtain ⟨a, n, hn⟩ := hφ.2.1 x
    have hu : IsUnit (T₂.q (ψ.ringHom (g ^ n))) := by
      rw [map_pow]; exact (hunit.pow n).map T₂.q
    apply hu.mul_right_cancel
    rw [← map_mul, ← hρ (g ^ n), ← map_mul, hn, hρ a, ψ.comm a]
    have hcomp := Scheme.Hom.appLE_comp_appLE (𝟙 X) (𝟙 X) T.U T₁.U T₂.U φ.hU hU_le
    have hcomp' : Scheme.Hom.appLE (𝟙 X) T.U T₁.U φ.hU ≫
        Scheme.Hom.appLE (𝟙 X) T₁.U T₂.U hU_le =
        Scheme.Hom.appLE (𝟙 X) T.U T₂.U ψ.hU := by simpa using hcomp
    have hRHS : (Scheme.Hom.appLE (𝟙 X) T₁.U T₂.U hU_le).hom (T₁.q x) *
        T₂.q (ψ.ringHom (g ^ n)) =
        (Scheme.Hom.appLE (𝟙 X) T₁.U T₂.U hU_le).hom (T₁.q (x * φ.ringHom (g ^ n))) := by
      rw [map_mul, map_mul]
      congr 1
      rw [ψ.comm (g ^ n), φ.comm (g ^ n)]
      exact (congrArg (fun m => m.hom (T.q (g ^ n))) hcomp').symm
    rw [hρ (g ^ n), hRHS, hn, φ.comm a]
    exact (congrArg (fun m => m.hom (T.q a)) hcomp').symm
  have hI_le : T₁.I.map ρ ≤ T₂.I := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    change ρ x ∈ T₂.I
    rw [← T₂.q_ker, RingHom.mem_ker, hcomm x]
    have h0 : T₁.q x = 0 := by rw [← RingHom.mem_ker, T₁.q_ker]; exact hx
    rw [h0, map_zero]
  refine
    { hU := hU_le
      ringHom := ρ
      ringHom_k := fun c => by rw [← φ.ringHom_k c, hρ, ψ.ringHom_k c]
      isDP := ⟨hI_le, fun {n} x hx => by
        obtain ⟨a, r, hr⟩ := hφ.2.1 x
        have hqa : (Scheme.Hom.appLE (𝟙 X) T.U T₁.U φ.hU).hom (T.q a) = 0 := by
          rw [← φ.comm a, ← hr, map_mul]
          have h0 : T₁.q x = 0 := by rw [← RingHom.mem_ker, T₁.q_ker]; exact hx
          rw [h0, zero_mul]
        have hqa' : (X.presheaf.map (homOfLE (X.basicOpen_le (T.q g))).op).hom (T.q a) = 0 := by
          rw [appLE_id_eq_presheaf_map φ.hU] at hqa
          have hTransport : ∀ (V : X.Opens) (hV : V = X.basicOpen (T.q g)) (hle : V ≤ T.U),
              (X.presheaf.map (homOfLE hle).op).hom (T.q a) = 0 →
              (X.presheaf.map (homOfLE (X.basicOpen_le (T.q g))).op).hom (T.q a) = 0 := by
            rintro _ rfl _ h; exact h
          exact hTransport T₁.U hU_eq φ.hU hqa
        let _ : IsLocalization.Away (T.q g) Γ(X, X.basicOpen (T.q g)) :=
          T.hU.isLocalization_basicOpen (T.q g)
        have hqa'' : algebraMap Γ(X, T.U) Γ(X, X.basicOpen (T.q g)) (T.q a) =
            algebraMap Γ(X, T.U) Γ(X, X.basicOpen (T.q g)) 0 := by
          rw [map_zero]; exact hqa'
        obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
          IsLocalization.exists_of_eq (M := Submonoid.powers (T.q g)) hqa''
        have hbI : g ^ m * a ∈ T.I := by
          rw [← T.q_ker, RingHom.mem_ker, map_mul, map_pow]
          simpa using hm
        have hxb : φ.ringHom (g ^ (m + r)) * x = φ.ringHom (g ^ m * a) := by
          rw [pow_add, map_mul, map_mul]
          calc φ.ringHom (g ^ m) * φ.ringHom (g ^ r) * x
              = φ.ringHom (g ^ m) * (x * φ.ringHom (g ^ r)) := by ring
            _ = φ.ringHom (g ^ m) * φ.ringHom a := by rw [hr]
        have hu : IsUnit (ψ.ringHom (g ^ (m + r)) ^ n) := by
          rw [map_pow]; exact ((hunit.pow (m + r)).pow n)
        apply hu.mul_left_cancel
        have hρx : ρ x ∈ T₂.I := hI_le (Ideal.mem_map_of_mem ρ hx)
        rw [← T₂.dp.dpow_mul hρx, ← hρ (g ^ (m + r)), ← map_mul, hxb, hρ,
            ψ.isDP.dpow_comp (g ^ m * a) hbI,
            ← map_pow, ← map_mul, ← T₁.dp.dpow_mul hx, hxb,
            φ.isDP.dpow_comp (g ^ m * a) hbI, hρ]⟩
      comm := hcomm }

private lemma CrisHom.liftOfIsAway_comp {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T₂ T : CrisObj k X sX} (φ : CrisHom T₁ T) {g : T.A}
    (hφ : IsAwayMap g φ.ringHom) (ψ : CrisHom T₂ T) (hunit : IsUnit (ψ.ringHom g)) :
    (CrisHom.liftOfIsAway φ hφ ψ hunit).comp φ = ψ := by
  apply CrisHomOver.ext
  apply RingHom.ext
  intro a
  let _ : Algebra T.A T₁.A := φ.ringHom.toAlgebra
  let _ : IsLocalization.Away g T₁.A := hφ.toIsLocalization
  exact IsLocalization.Away.lift_eq (x := g) hunit a

private lemma CrisHom.eq_of_comp_isAway {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T₂ T : CrisObj k X sX}
    (φ : CrisHom T₁ T) {g : T.A} (hφ : IsAwayMap g φ.ringHom)
    {χ₁ χ₂ : CrisHom T₂ T₁} (h : χ₁.comp φ = χ₂.comp φ) :
    χ₁ = χ₂ := by
  apply CrisHomOver.ext
  apply RingHom.ext
  intro x
  obtain ⟨a, n, hn⟩ := hφ.2.1 x
  have hcomp : ∀ b : T.A, χ₁.ringHom (φ.ringHom b) = χ₂.ringHom (φ.ringHom b) := fun b =>
    congrArg (fun m => m.ringHom b) h
  have hu : IsUnit (χ₁.ringHom (φ.ringHom (g ^ n))) := by
    rw [map_pow]; exact (hφ.1.pow n).map χ₁.ringHom
  apply hu.mul_right_cancel
  rw [← map_mul, hn, hcomp a, ← hn, map_mul, hcomp (g ^ n)]

/-- Canonical basic open cover data `(m, g)` with `∑ c_i g_i = 1`. -/
private structure CanonCover {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) : Type where
  m : ℕ
  g : Fin m → T.A
  span_top : ∃ c : Fin m → T.A, ∑ i, c i * g i = 1

private noncomputable abbrev CanonCover.toBasicCover {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T : CrisObj k X sX} (C : CanonCover T) : BasicCover T where
  m := C.m
  g := C.g
  span_top := C.span_top
  obj i := T.localize (C.g i)
  mor i := T.localizeMor (C.g i)
  isAway i := T.localizeMor_isAway (C.g i)

private abbrev CanonCover.ofBasicCover {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T : CrisObj k X sX} (C : BasicCover T) : CanonCover T where
  m := C.m
  g := C.g
  span_top := C.span_top

private abbrev CanonCover.pullback {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) (C : CanonCover T₂) :
    CanonCover T₁ where
  m := C.m
  g i := φ.ringHom (C.g i)
  span_top := by
    obtain ⟨c, hc⟩ := C.span_top
    refine ⟨fun i => φ.ringHom (c i), ?_⟩
    have h := congrArg φ.ringHom hc
    rw [map_sum, map_one] at h
    simpa [map_mul] using h

private abbrev CanonCover.refine {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {T : CrisObj k X sX} (C₁ C₂ : CanonCover T) :
    CanonCover T where
  m := C₁.m * C₂.m
  g k := C₁.g (finProdFinEquiv.symm k).1 * C₂.g (finProdFinEquiv.symm k).2
  span_top := by
    obtain ⟨c₁, hc₁⟩ := C₁.span_top
    obtain ⟨c₂, hc₂⟩ := C₂.span_top
    refine ⟨fun k => c₁ (finProdFinEquiv.symm k).1 * c₂ (finProdFinEquiv.symm k).2, ?_⟩
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin C₁.m × Fin C₂.m => (c₁ p.1 * c₂ p.2) * (C₁.g p.1 * C₂.g p.2)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin C₁.m, ∑ j : Fin C₂.m, (c₁ i * c₂ j) * (C₁.g i * C₂.g j)
        = ∑ i : Fin C₁.m, (c₁ i * C₁.g i) * ∑ j : Fin C₂.m, c₂ j * C₂.g j := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = 1 := by rw [hc₂, ← Finset.sum_mul, hc₁, one_mul]

private noncomputable def CrisObj.localizeStep {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g h : T.A) :
    CrisHom (T.localize (g * h)) (T.localize g) :=
  CrisHom.liftOfIsAway (T.localizeMor g) (T.localizeMor_isAway g) (T.localizeMor (g * h)) <| by
    have hu : IsUnit ((T.localizeMor (g * h)).ringHom (g * h)) :=
      (T.localizeMor_isAway (g * h)).1
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu

private lemma CrisObj.localizeStep_comp {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g h : T.A) :
    (T.localizeStep g h).comp (T.localizeMor g) = T.localizeMor (g * h) :=
  CrisHom.liftOfIsAway_comp _ _ _ _

private noncomputable def CrisObj.localizeStepRight {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g h : T.A) :
    CrisHom (T.localize (g * h)) (T.localize h) :=
  CrisHom.liftOfIsAway (T.localizeMor h) (T.localizeMor_isAway h) (T.localizeMor (g * h)) <| by
    have hu : IsUnit ((T.localizeMor (g * h)).ringHom (g * h)) :=
      (T.localizeMor_isAway (g * h)).1
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

private lemma CrisObj.localizeStepRight_comp {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g h : T.A) :
    (T.localizeStepRight g h).comp (T.localizeMor h) = T.localizeMor (g * h) :=
  CrisHom.liftOfIsAway_comp _ _ _ _

private noncomputable def CrisHom.localizeMap {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) (g : T₂.A) :
    CrisHom (T₁.localize (φ.ringHom g)) (T₂.localize g) :=
  CrisHom.liftOfIsAway (T₂.localizeMor g) (T₂.localizeMor_isAway g)
    ((T₁.localizeMor (φ.ringHom g)).comp φ) <| by
    exact (T₁.localizeMor_isAway (φ.ringHom g)).1

private lemma CrisHom.localizeMap_comp {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) (g : T₂.A) :
    (φ.localizeMap g).comp (T₂.localizeMor g) = (T₁.localizeMor (φ.ringHom g)).comp φ :=
  CrisHom.liftOfIsAway_comp _ _ _ _

private noncomputable def CanonCover.overlap {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T : CrisObj k X sX} (C : CanonCover T) (i j : Fin C.m) :
    BasicOverlap C.toBasicCover i j where
  obj := T.localize (C.g i * C.g j)
  p₁ := T.localizeStep (C.g i) (C.g j)
  p₂ := T.localizeStepRight (C.g i) (C.g j)
  comm := by
    change ((T.localizeStep (C.g i) (C.g j)).comp (T.localizeMor (C.g i))).ringHom =
      ((T.localizeStepRight (C.g i) (C.g j)).comp (T.localizeMor (C.g j))).ringHom
    rw [T.localizeStep_comp, T.localizeStepRight_comp]
  isAway := by
    change IsAwayMap (C.g i * C.g j)
      ((T.localizeStep (C.g i) (C.g j)).comp (T.localizeMor (C.g i))).ringHom
    rw [T.localizeStep_comp]
    exact T.localizeMor_isAway (C.g i * C.g j)

/-- Local refinement of `T` into affine opens contained in `W` whenever `T.U ≤ f ⁻¹ᵁ W`. -/
private lemma exists_canonCover_maps_into_affine_le {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (f : X ⟶ Y) (T : CrisObj k X sX) (W : Y.Opens)
    (hUW : T.U ≤ f ⁻¹ᵁ W) :
    ∃ (C : CanonCover T) (V : Fin C.m → Y.Opens),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ W) ∧ (∀ i, (T.localize (C.g i)).U ≤ f ⁻¹ᵁ (V i)) := by
  classical
  let S : Set Γ(X, T.U) :=
    {r | ∃ V : Y.Opens, IsAffineOpen V ∧ V ≤ W ∧ X.basicOpen r ≤ f ⁻¹ᵁ V}
  have hcov : ⨆ r : S, X.basicOpen (r : Γ(X, T.U)) = T.U := by
    apply le_antisymm
    · exact iSup_le fun r => X.basicOpen_le _
    · intro x hx
      have hfx : f.base x ∈ W := hUW hx
      obtain ⟨_, ⟨V, hV_aff, rfl⟩, hfxV, hVW⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hfx W.isOpen
      obtain ⟨r, hrV, hxr⟩ := T.hU.exists_basicOpen_le (V := f ⁻¹ᵁ V) ⟨x, hfxV⟩ hx
      exact le_iSup (fun y : S => X.basicOpen (y : Γ(X, T.U))) ⟨r, V, hV_aff, hVW, hrV⟩ hxr
  have hspan : Ideal.span S = ⊤ := (T.hU.iSup_basicOpen_eq_self_iff (s := S)).mp hcov
  have h1 : (1 : Γ(X, T.U)) ∈ Ideal.span S := by rw [hspan]; trivial
  rw [Submodule.mem_span_set] at h1
  obtain ⟨d, hd_supp, hd_sum⟩ := h1
  let e : d.support ≃ Fin d.support.card := d.support.equivFin
  let m : ℕ := d.support.card
  let r : Fin m → Γ(X, T.U) := fun i => (e.symm i).1
  have hr_mem : ∀ i : Fin m, r i ∈ S := fun i => hd_supp (e.symm i).2
  have hr_sum : ∑ i : Fin m, d (r i) * r i = 1 := by
    rw [← hd_sum, Finsupp.sum, ← Finset.sum_attach d.support]
    exact Fintype.sum_equiv e.symm (fun i : Fin m => d (r i) * r i)
      (fun x : d.support => d x.1 * x.1) (fun _ => rfl)
  let g : Fin m → T.A := fun i => (T.q_surj (r i)).choose
  have hqg : ∀ i, T.q (g i) = r i := fun i => (T.q_surj (r i)).choose_spec
  let c₀ : Fin m → T.A := fun i => (T.q_surj (d (r i))).choose
  have hqc : ∀ i, T.q (c₀ i) = d (r i) := fun i => (T.q_surj (d (r i))).choose_spec
  let u : T.A := ∑ i : Fin m, c₀ i * g i
  have hqu : T.q u = 1 := by
    rw [map_sum]
    simpa [map_mul, hqc, hqg] using hr_sum
  have h1u_mem : 1 - u ∈ T.I := by
    rw [← T.q_ker, RingHom.mem_ker, map_sub, map_one, hqu, sub_self]
  have hu_unit : IsUnit u :=
    isUnit_of_one_sub_pow_eq_zero (dpow_pow_prime_eq_zero (k := k) T.dp h1u_mem)
  let C : CanonCover T :=
    { m := m
      g := g
      span_top := ⟨fun i => (↑hu_unit.unit⁻¹ : T.A) * c₀ i, by
        have : ∑ i : Fin m, ((↑hu_unit.unit⁻¹ : T.A) * c₀ i) * g i =
            (↑hu_unit.unit⁻¹ : T.A) * u := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [this, IsUnit.val_inv_mul]⟩ }
  refine ⟨C, fun i => (hr_mem i).choose, fun i => (hr_mem i).choose_spec.1,
    fun i => (hr_mem i).choose_spec.2.1, fun i => ?_⟩
  change X.basicOpen (T.q (g i)) ≤ f ⁻¹ᵁ (hr_mem i).choose
  rw [hqg i]
  exact (hr_mem i).choose_spec.2.2

/-- Every `T : CrisObj k X sX` admits a `CanonCover` whose pieces map into affine opens of `Y`. -/
private lemma exists_canonCover_maps_into_affine {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (f : X ⟶ Y) (T : CrisObj k X sX) :
    ∃ (C : CanonCover T) (V : Fin C.m → Y.Opens),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, (T.localize (C.g i)).U ≤ f ⁻¹ᵁ (V i)) := by
  obtain ⟨C, V, hV, _, hUV⟩ :=
    exists_canonCover_maps_into_affine_le f T ⊤ (fun _ _ => trivial)
  exact ⟨C, V, hV, hUV⟩

/-! ### Section 2B: Global exactness and pure-exactness of quasi-coherent crystals -/

private lemma crystalTransition_tmul {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (E : CrisPMod k X sX) {T₁ T₂ : CrisObj k X sX}
    (φ : CrisHom T₁ T₂) (a : T₁.A) (x : E.val T₂) :
    let _ : Algebra T₂.A T₁.A := φ.ringHom.toAlgebra
    crystalTransition E φ (a ⊗ₜ[T₂.A] x) = a • E.map φ x := rfl

private lemma crystalTransition_naturality {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {E F : CrisPMod k X sX} (α : CrisPModHom E F)
    {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) :
    let _ : Algebra T₂.A T₁.A := φ.ringHom.toAlgebra
    ∀ t : T₁.A ⊗[T₂.A] E.val T₂,
      α.app T₁ (crystalTransition E φ t) =
        crystalTransition F φ (LinearMap.lTensor T₁.A (α.app T₂) t) := by
  let _ : Algebra T₂.A T₁.A := φ.ringHom.toAlgebra
  dsimp only
  intro t
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp
  · intro a x
    change α.app T₁ (a • E.map φ x) = a • F.map φ (α.app T₂ x)
    rw [map_smul, α.naturality]
  · intro t₁ t₂ h₁ h₂
    simp only [map_add, h₁, h₂]

private lemma exists_pow_smul_eq_map_of_isAway {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {E : CrisPMod k X sX} (hE : IsQuasiCoherentCrystal E)
    {T₁ T : CrisObj k X sX} (φ : CrisHom T₁ T) {g : T.A} (hφ : IsAwayMap g φ.ringHom)
    (y : E.val T₁) :
    ∃ (N : ℕ) (w : E.val T), φ.ringHom (g ^ N) • y = E.map φ w := by
  let _ : Algebra T.A T₁.A := φ.ringHom.toAlgebra
  obtain ⟨t, ht⟩ := (hE φ).2 y
  rw [← ht]
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · exact ⟨0, 0, by simp⟩
  · intro a u
    obtain ⟨b, n, hn⟩ := hφ.2.1 a
    refine ⟨n, b • u, ?_⟩
    rw [crystalTransition_tmul, ← mul_smul, mul_comm, hn, E.map_smul]
  · rintro t₁ t₂ ⟨n₁, w₁, h₁⟩ ⟨n₂, w₂, h₂⟩
    refine ⟨n₁ + n₂, g ^ n₂ • w₁ + g ^ n₁ • w₂, ?_⟩
    rw [map_add, map_add, smul_add, E.map_smul, E.map_smul, ← h₁, ← h₂, pow_add, map_mul]
    rw [← mul_smul, ← mul_smul, mul_comm (φ.ringHom (g ^ n₁)) (φ.ringHom (g ^ n₂)), mul_smul]

private lemma exists_pow_smul_eq_zero_of_tmul_eq_zero {A B : Type} [CommRing A] [CommRing B]
    {g : A} {φ : A →+* B} (hφ : IsAwayMap g φ) {V : Type 1} [AddCommGroup V] [Module A V]
    (u : V)
    (hu : let _ : Algebra A B := φ.toAlgebra; (1 : B) ⊗ₜ[A] u = 0) :
    ∃ M : ℕ, g ^ M • u = 0 := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : IsLocalization.Away g B := hφ.toIsLocalization
  let L := LocalizedModule (Submonoid.powers g) V
  let mkB : B → V → L := fun b v =>
    let h := hφ.2.1 b
    LocalizedModule.mk (h.choose • v) (⟨g ^ h.choose_spec.choose, h.choose_spec.choose, rfl⟩ :
      Submonoid.powers g)
  have hmkB_eq : ∀ {b : B} {a : A} {n : ℕ} (v : V), b * φ (g ^ n) = φ a →
      mkB b v = LocalizedModule.mk (a • v) (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) := by
    intro b a n v hbn
    dsimp [mkB]
    have h := hφ.2.1 b
    set a' := h.choose
    set n' := h.choose_spec.choose
    have hbn' : b * φ (g ^ n') = φ a' := h.choose_spec.choose_spec
    have hdiff : φ (a' * g ^ n - a * g ^ n') = 0 := by
      rw [map_sub, map_mul, map_mul, ← hbn, ← hbn']; ring
    obtain ⟨k, hk⟩ := hφ.2.2 _ hdiff
    rw [LocalizedModule.mk_eq]
    refine ⟨(⟨g ^ k, k, rfl⟩ : Submonoid.powers g), ?_⟩
    change g ^ k • (g ^ n • (a' • v)) = g ^ k • (g ^ n' • (a • v))
    rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    have hEq : g ^ k * g ^ n * a' = g ^ k * g ^ n' * a := by
      have h0 : (a' * g ^ n - a * g ^ n') * g ^ k = 0 := hk
      have h1 : g ^ k * g ^ n * a' - g ^ k * g ^ n' * a = 0 := by
        calc g ^ k * g ^ n * a' - g ^ k * g ^ n' * a
            = (a' * g ^ n - a * g ^ n') * g ^ k := by ring
          _ = 0 := h0
      exact sub_eq_zero.mp h1
    rw [hEq]
  let bilin : B →ₗ[A] V →ₗ[A] L :=
    { toFun := fun b =>
        { toFun := fun v => mkB b v
          map_add' := fun v₁ v₂ => by
            obtain ⟨a, n, hbn⟩ := hφ.2.1 b
            rw [hmkB_eq _ hbn, hmkB_eq _ hbn, hmkB_eq _ hbn, smul_add, LocalizedModule.mk_add_mk]
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            change (1 : A) • ((g ^ n * g ^ n) • (a • v₁ + a • v₂)) =
              (1 : A) • (g ^ n • (g ^ n • (a • v₁) + g ^ n • (a • v₂)))
            rw [one_smul, one_smul, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul,
                ← mul_smul, ← mul_smul, ← mul_smul]
          map_smul' := fun r v => by
            obtain ⟨a, n, hbn⟩ := hφ.2.1 b
            rw [hmkB_eq _ hbn, hmkB_eq _ hbn]
            dsimp only [RingHom.id_apply]
            rw [LocalizedModule.smul'_mk, ← mul_smul, ← mul_smul, mul_comm a r] }
      map_add' := fun b₁ b₂ => LinearMap.ext fun v => by
        change mkB (b₁ + b₂) v = mkB b₁ v + mkB b₂ v
        obtain ⟨a₁, n₁, h₁⟩ := hφ.2.1 b₁
        obtain ⟨a₂, n₂, h₂⟩ := hφ.2.1 b₂
        have h12 : (b₁ + b₂) * φ (g ^ (n₁ + n₂)) = φ (a₁ * g ^ n₂ + a₂ * g ^ n₁) := by
          rw [pow_add, map_mul, add_mul, map_add, map_mul, map_mul]
          calc b₁ * (φ (g ^ n₁) * φ (g ^ n₂)) + b₂ * (φ (g ^ n₁) * φ (g ^ n₂))
              = (b₁ * φ (g ^ n₁)) * φ (g ^ n₂) + (b₂ * φ (g ^ n₂)) * φ (g ^ n₁) := by ring
            _ = φ a₁ * φ (g ^ n₂) + φ a₂ * φ (g ^ n₁) := by rw [h₁, h₂]
        rw [hmkB_eq v h12, hmkB_eq v h₁, hmkB_eq v h₂, LocalizedModule.mk_add_mk]
        rw [LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        change (1 : A) • ((g ^ n₁ * g ^ n₂) • ((a₁ * g ^ n₂ + a₂ * g ^ n₁) • v)) =
          (1 : A) • (g ^ (n₁ + n₂) • (g ^ n₂ • (a₁ • v) + g ^ n₁ • (a₂ • v)))
        rw [one_smul, one_smul, add_smul, smul_add, smul_add,
            ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, pow_add]
        congr 1
        · congr 1; ring
        · congr 1; ring
      map_smul' := fun r b => LinearMap.ext fun v => by
        change mkB (r • b) v = r • mkB b v
        obtain ⟨a, n, hbn⟩ := hφ.2.1 b
        have hrb : (r • b) * φ (g ^ n) = φ (r * a) := by
          change (φ r * b) * φ (g ^ n) = φ (r * a)
          rw [mul_assoc, hbn, map_mul]
        rw [hmkB_eq v hrb, hmkB_eq v hbn]
        rw [LocalizedModule.smul'_mk, mul_smul] }
  let liftL : B ⊗[A] V →ₗ[A] L := TensorProduct.lift bilin
  have hzero : liftL ((1 : B) ⊗ₜ[A] u) = 0 := by rw [hu, map_zero]
  have hone : liftL ((1 : B) ⊗ₜ[A] u) = LocalizedModule.mk u 1 := by
    change mkB 1 u = _
    have h1 : (1 : B) * φ (g ^ 0) = φ 1 := by simp
    rw [hmkB_eq u h1, one_smul]
    congr 1
    apply Subtype.ext
    exact pow_zero g
  rw [hone] at hzero
  have hzero' : LocalizedModule.mk u (1 : Submonoid.powers g) = LocalizedModule.mk 0 1 := by
    rw [hzero, LocalizedModule.zero_mk]
  rw [LocalizedModule.mk_eq] at hzero'
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := hzero'
  refine ⟨M, ?_⟩
  change g ^ M • ((1 : A) • u) = g ^ M • ((1 : A) • (0 : V)) at hM
  rw [one_smul, one_smul, smul_zero] at hM
  exact hM

private lemma exists_pow_smul_eq_zero_of_map_eq_zero {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {E : CrisPMod k X sX} (hE : IsQuasiCoherentCrystal E)
    {T₁ T : CrisObj k X sX} (φ : CrisHom T₁ T) {g : T.A} (hφ : IsAwayMap g φ.ringHom)
    {u : E.val T} (hu : E.map φ u = 0) :
    ∃ M : ℕ, g ^ M • u = 0 := by
  let _ : Algebra T.A T₁.A := φ.ringHom.toAlgebra
  have ht : crystalTransition E φ ((1 : T₁.A) ⊗ₜ[T.A] u) = 0 := by
    rw [crystalTransition_tmul, hu, smul_zero]
  have h0 : (1 : T₁.A) ⊗ₜ[T.A] u = 0 :=
    (hE φ).1 (by rw [ht, map_zero])
  exact exists_pow_smul_eq_zero_of_tmul_eq_zero hφ u h0

private lemma exists_pow_span_top {A : Type} [CommRing A] {m : ℕ} {g : Fin m → A}
    (hspan : ∃ c : Fin m → A, ∑ i, c i * g i = 1) (K : ℕ) :
    ∃ d : Fin m → A, ∑ i, d i * g i ^ K = 1 := by
  let J : Ideal A := Ideal.span (Set.range (fun i => g i ^ K))
  have hrad : (1 : A) ∈ J.radical := by
    obtain ⟨c, hc⟩ := hspan
    rw [← hc]
    refine J.radical.sum_mem fun i _ => J.radical.mul_mem_left (c i) ?_
    exact ⟨K, Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨r, hr⟩ := hrad
  rw [one_pow] at hr
  rw [Ideal.mem_span_range_iff_exists_fun] at hr
  exact hr

/-- Any `Mod(O_{Y/k})`-short exact sequence of quasi-coherent crystals is globally exact on every
affine PD-thickening `T`. -/
private lemma crystal_shortExact_global {k : Type} [CommRing k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} {E₁ E₂ E₃ : CrisPMod k Y sY}
    {α : CrisPModHom E₁ E₂} {β : CrisPModHom E₂ E₃}
    (hS₁ : IsZariskiSheaf E₁) (hS₂ : IsZariskiSheaf E₂)
    (hC₂ : IsQuasiCoherentCrystal E₂) (hC₃ : IsQuasiCoherentCrystal E₃)
    (hSE : IsShortExact α β) (T : CrisObj k Y sY) :
    Function.Injective (α.app T) ∧
      (∀ x, β.app T (α.app T x) = 0) ∧
      (∀ y, β.app T y = 0 → ∃ x, α.app T x = y) ∧
      Function.Surjective (β.app T) := by
  refine ⟨hSE.1 T, hSE.2.1 T, ?_, ?_⟩
  · intro y hy
    obtain ⟨C, hC⟩ := hSE.2.2.1 T y hy
    let s : ∀ i : Fin C.m, E₁.val (C.obj i) := fun i => (hC i).choose
    have hs : ∀ i, α.app (C.obj i) (s i) = E₂.map (C.mor i) y := fun i => (hC i).choose_spec
    have hcompat : ∀ (i j : Fin C.m) (O : BasicOverlap C i j),
        E₁.map O.p₁ (s i) = E₁.map O.p₂ (s j) := fun i j O => by
      apply hSE.1 O.obj
      rw [α.naturality, α.naturality, hs i, hs j, ← E₂.map_comp, ← E₂.map_comp]
      rw [CrisHomOver.ext O.comm]
    obtain ⟨x, hx⟩ := (hS₁ T C).2 s hcompat
    refine ⟨x, ?_⟩
    apply sub_eq_zero.mp
    apply (hS₂ T C).1
    intro i
    rw [map_sub, ← α.naturality, hx i, hs i, sub_self]
  · intro z
    obtain ⟨C, hC⟩ := hSE.2.2.2 T z
    let y : ∀ i : Fin C.m, E₂.val (C.obj i) := fun i => (hC i).choose
    have hy : ∀ i, β.app (C.obj i) (y i) = E₃.map (C.mor i) z := fun i => (hC i).choose_spec
    have hlift : ∀ i : Fin C.m, ∃ (N : ℕ) (w : E₂.val T),
        (C.mor i).ringHom (C.g i ^ N) • y i = E₂.map (C.mor i) w := fun i =>
      exists_pow_smul_eq_map_of_isAway hC₂ (C.mor i) (C.isAway i) (y i)
    let Nᵢ : Fin C.m → ℕ := fun i => (hlift i).choose
    let N : ℕ := ∑ i : Fin C.m, Nᵢ i
    let w : Fin C.m → E₂.val T := fun i => C.g i ^ (N - Nᵢ i) • (hlift i).choose_spec.choose
    have hw : ∀ i, (C.mor i).ringHom (C.g i ^ N) • y i = E₂.map (C.mor i) (w i) := fun i => by
      have hle : Nᵢ i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [w]
      rw [E₂.map_smul, ← (hlift i).choose_spec.choose_spec, ← mul_smul, ← map_mul, ← pow_add,
          Nat.sub_add_cancel hle]
    have hkill : ∀ i : Fin C.m, ∃ M : ℕ, C.g i ^ M • (β.app T (w i) - C.g i ^ N • z) = 0 :=
      fun i => by
        apply exists_pow_smul_eq_zero_of_map_eq_zero hC₃ (C.mor i) (C.isAway i)
        rw [map_sub, ← β.naturality, ← hw i, map_smul, hy i, E₃.map_smul, sub_self]
    let Mᵢ : Fin C.m → ℕ := fun i => (hkill i).choose
    let M : ℕ := ∑ i : Fin C.m, Mᵢ i
    let K : ℕ := M + N
    let w' : Fin C.m → E₂.val T := fun i => C.g i ^ M • w i
    have hw' : ∀ i, β.app T (w' i) = C.g i ^ K • z := fun i => by
      have hle : Mᵢ i ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h0 : C.g i ^ M • (β.app T (w i) - C.g i ^ N • z) = 0 := by
        rw [show M = (M - Mᵢ i) + Mᵢ i from (Nat.sub_add_cancel hle).symm, pow_add, mul_smul,
            (hkill i).choose_spec, smul_zero]
      rw [smul_sub, sub_eq_zero] at h0
      dsimp [w', K]
      rw [map_smul, h0, ← mul_smul, ← pow_add]
    obtain ⟨d, hd⟩ := exists_pow_span_top C.span_top K
    refine ⟨∑ i : Fin C.m, d i • w' i, ?_⟩
    rw [map_sum]
    calc ∑ i : Fin C.m, β.app T (d i • w' i)
        = ∑ i : Fin C.m, (d i * C.g i ^ K) • z := by
          apply Finset.sum_congr rfl; intro i _
          rw [map_smul, hw' i, ← mul_smul]
      _ = (∑ i : Fin C.m, d i * C.g i ^ K) • z := by rw [Finset.sum_smul]
      _ = z := by rw [hd, one_smul]

/-- Pure-exactness of quasi-coherent crystals: for every `T` and every `T.A`-module `M : Type`,
tensoring `0 → E₁(T) → E₂(T) → E₃(T) → 0` with `M` remains short exact. -/
private lemma crystal_shortExact_pure {k : Type} [CommRing k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} {E₁ E₂ E₃ : CrisPMod k Y sY}
    {α : CrisPModHom E₁ E₂} {β : CrisPModHom E₂ E₃}
    (hS₁ : IsZariskiSheaf E₁) (hS₂ : IsZariskiSheaf E₂)
    (hC₁ : IsQuasiCoherentCrystal E₁) (hC₂ : IsQuasiCoherentCrystal E₂)
    (hC₃ : IsQuasiCoherentCrystal E₃)
    (hSE : IsShortExact α β) (T : CrisObj k Y sY) (M : Type) [AddCommGroup M] [Module T.A M] :
    Function.Injective (LinearMap.lTensor M (α.app T)) ∧
      (∀ x, LinearMap.lTensor M (β.app T) (LinearMap.lTensor M (α.app T) x) = 0) ∧
      (∀ y, LinearMap.lTensor M (β.app T) y = 0 →
        ∃ x, LinearMap.lTensor M (α.app T) x = y) ∧
      Function.Surjective (LinearMap.lTensor M (β.app T)) := by
  let Ts := T.sqZero M
  let φ := T.sqZeroMor M
  let _ : Algebra T.A Ts.A := φ.ringHom.toAlgebra
  have hG := crystal_shortExact_global hS₁ hS₂ hC₂ hC₃ hSE Ts
  let inrA : M →ₗ[T.A] Ts.A :=
    { toFun := fun m => (⟨0, m⟩ : SqZero T.A M)
      map_add' := fun _ _ => SqZero.ext (by change (0 : T.A) = 0 + 0; simp) rfl
      map_smul' := fun r m => SqZero.ext
        (by change (0 : T.A) = r * 0; simp)
        (by change r • m = r • m + (0 : T.A) • (0 : M); simp) }
  let sndA : Ts.A →ₗ[T.A] M :=
    { toFun := fun p => p.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun r p => by change r • p.snd + p.fst • (0 : M) = r • p.snd; simp }
  have hsnd_inr : sndA.comp inrA = LinearMap.id := LinearMap.ext fun _ => rfl
  let inrT (V : Type 1) [AddCommGroup V] [Module T.A V] :
      M ⊗[T.A] V →ₗ[T.A] Ts.A ⊗[T.A] V := LinearMap.rTensor V inrA
  let sndT (V : Type 1) [AddCommGroup V] [Module T.A V] :
      Ts.A ⊗[T.A] V →ₗ[T.A] M ⊗[T.A] V := LinearMap.rTensor V sndA
  have hret : ∀ (V : Type 1) [AddCommGroup V] [Module T.A V] (x : M ⊗[T.A] V),
      sndT V (inrT V x) = x := fun V _ _ x => by
    change (LinearMap.rTensor V sndA).comp (LinearMap.rTensor V inrA) x = x
    rw [← LinearMap.rTensor_comp, hsnd_inr, LinearMap.rTensor_id, LinearMap.id_apply]
  have hnat_inr : ∀ {V W : Type 1} [AddCommGroup V] [Module T.A V]
      [AddCommGroup W] [Module T.A W] (f : V →ₗ[T.A] W) (x : M ⊗[T.A] V),
      LinearMap.lTensor Ts.A f (inrT V x) = inrT W (LinearMap.lTensor M f x) := fun f x => by
    refine TensorProduct.induction_on x (by simp) (fun m v => rfl) (fun x₁ x₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
  have hnat_snd : ∀ {V W : Type 1} [AddCommGroup V] [Module T.A V]
      [AddCommGroup W] [Module T.A W] (f : V →ₗ[T.A] W) (x : Ts.A ⊗[T.A] V),
      LinearMap.lTensor M f (sndT V x) = sndT W (LinearMap.lTensor Ts.A f x) := fun f x => by
    refine TensorProduct.induction_on x (by simp) (fun p v => rfl) (fun x₁ x₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
  have hα_inj : Function.Injective (LinearMap.lTensor Ts.A (α.app T)) := by
    intro t₁ t₂ ht
    apply (hC₁ φ).1
    apply hG.1
    rw [crystalTransition_naturality α φ, crystalTransition_naturality α φ, ht]
  have hβα : ∀ t, LinearMap.lTensor Ts.A (β.app T) (LinearMap.lTensor Ts.A (α.app T) t) = 0 := by
    intro t
    apply (hC₃ φ).1
    rw [map_zero, ← crystalTransition_naturality β φ, ← crystalTransition_naturality α φ]
    exact hG.2.1 _
  have hex : ∀ t, LinearMap.lTensor Ts.A (β.app T) t = 0 →
      ∃ s, LinearMap.lTensor Ts.A (α.app T) s = t := by
    intro t ht
    have h0 : β.app Ts (crystalTransition E₂ φ t) = 0 := by
      rw [crystalTransition_naturality β φ, ht, map_zero]
    obtain ⟨u, hu⟩ := hG.2.2.1 _ h0
    obtain ⟨s, rfl⟩ := (hC₁ φ).2 u
    refine ⟨s, (hC₂ φ).1 ?_⟩
    rw [← crystalTransition_naturality α φ, hu]
  have hβ_surj : Function.Surjective (LinearMap.lTensor Ts.A (β.app T)) := by
    intro t
    obtain ⟨u, hu⟩ := hG.2.2.2 (crystalTransition E₃ φ t)
    obtain ⟨s, rfl⟩ := (hC₂ φ).2 u
    refine ⟨s, (hC₃ φ).1 ?_⟩
    rw [← crystalTransition_naturality β φ, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ hx
    have h1 : inrT (E₁.val T) x₁ = inrT (E₁.val T) x₂ := by
      apply hα_inj
      rw [hnat_inr, hnat_inr, hx]
    rw [← hret _ x₁, ← hret _ x₂, h1]
  · intro x
    rw [← hret _ (LinearMap.lTensor M (β.app T) (LinearMap.lTensor M (α.app T) x))]
    rw [← hnat_inr, ← hnat_inr, hβα, map_zero]
  · intro y hy
    have h0 : LinearMap.lTensor Ts.A (β.app T) (inrT _ y) = 0 := by
      rw [hnat_inr, hy, map_zero]
    obtain ⟨s, hs⟩ := hex _ h0
    refine ⟨sndT _ s, ?_⟩
    rw [hnat_snd, hs, hret]
  · intro z
    obtain ⟨s, hs⟩ := hβ_surj (inrT _ z)
    refine ⟨sndT _ s, ?_⟩
    rw [hnat_snd, hs, hret]

/-! ### Section 4: General crystalline pullback `f^* E = plusPMod (sepPMod (prePullback f E))` -/

private noncomputable def CrisObj.localizeDiv {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) {g h : T.A} (hdvd : g ∣ h) :
    CrisHom (T.localize h) (T.localize g) :=
  CrisHom.liftOfIsAway (T.localizeMor g) (T.localizeMor_isAway g) (T.localizeMor h) <| by
    obtain ⟨c, rfl⟩ := hdvd
    have hu : IsUnit ((T.localizeMor (g * c)).ringHom (g * c)) :=
      (T.localizeMor_isAway (g * c)).1
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu

private lemma CrisObj.localizeDiv_comp {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) {g h : T.A} (hdvd : g ∣ h) :
    (T.localizeDiv hdvd).comp (T.localizeMor g) = T.localizeMor h :=
  CrisHom.liftOfIsAway_comp _ _ _ _

private lemma CrisObj.localizeDiv_comp_localizeDiv {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) {g₁ g₂ g₃ : T.A} (h₁₂ : g₁ ∣ g₂) (h₂₃ : g₂ ∣ g₃) :
    (T.localizeDiv h₂₃).comp (T.localizeDiv h₁₂) = T.localizeDiv (dvd_trans h₁₂ h₂₃) := by
  apply CrisHom.eq_of_comp_isAway (T.localizeMor g₁) (T.localizeMor_isAway g₁)
  rw [CrisHom.comp_assoc, T.localizeDiv_comp, T.localizeDiv_comp, T.localizeDiv_comp]

private lemma CrisObj.localizeDiv_self {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g : T.A) :
    T.localizeDiv (dvd_refl g) = CrisHom.id (T.localize g) := by
  apply CrisHom.eq_of_comp_isAway (T.localizeMor g) (T.localizeMor_isAway g)
  rw [T.localizeDiv_comp, CrisHom.id_comp]

private lemma CrisObj.localizeDiv_ringHom_localizeMor {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) {g h : T.A} (hdvd : g ∣ h) (a : T.A) :
    (T.localizeDiv hdvd).ringHom ((T.localizeMor g).ringHom a) =
      (T.localizeMor h).ringHom a :=
  congrArg (fun m => m.ringHom a) (T.localizeDiv_comp hdvd)

private noncomputable def CrisObj.localizeSqInv {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (h : T.A) :
    CrisHom (T.localize h) (T.localize (h * h)) :=
  CrisHom.liftOfIsAway (T.localizeMor (h * h)) (T.localizeMor_isAway (h * h))
    (T.localizeMor h) <| by
    rw [map_mul]
    exact (T.localizeMor_isAway h).1.mul (T.localizeMor_isAway h).1

private lemma CrisObj.localizeSqInv_comp {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (h : T.A) :
    (T.localizeSqInv h).comp (T.localizeMor (h * h)) = T.localizeMor h :=
  CrisHom.liftOfIsAway_comp _ _ _ _

private lemma CrisObj.localizeSqInv_comp_localizeDiv {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) {g h : T.A} (hdvd : g ∣ h) :
    (T.localizeSqInv h).comp (T.localizeDiv (dvd_mul_of_dvd_left hdvd h)) = T.localizeDiv hdvd := by
  apply CrisHom.eq_of_comp_isAway (T.localizeMor g) (T.localizeMor_isAway g)
  rw [CrisHom.comp_assoc, T.localizeDiv_comp, T.localizeSqInv_comp, T.localizeDiv_comp]

private lemma CrisHom.localizeMap_id {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g : T.A) :
    (CrisHom.id T).localizeMap g = CrisHom.id (T.localize g) := by
  apply CrisHom.eq_of_comp_isAway (T.localizeMor g) (T.localizeMor_isAway g)
  rw [CrisHom.localizeMap_comp, CrisHom.comp_id]
  change T.localizeMor g = (CrisHom.id (T.localize g)).comp (T.localizeMor g)
  rw [CrisHom.id_comp]

private lemma CrisHom.localizeMap_comp_map {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T₂ T₃ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) (φ : CrisHom T₂ T₃) (g : T₃.A) :
    (ψ.comp φ).localizeMap g = (ψ.localizeMap (φ.ringHom g)).comp (φ.localizeMap g) := by
  apply CrisHom.eq_of_comp_isAway (T₃.localizeMor g) (T₃.localizeMor_isAway g)
  rw [CrisHom.localizeMap_comp]
  change (T₁.localizeMor (ψ.ringHom (φ.ringHom g))).comp (ψ.comp φ) =
    ((ψ.localizeMap (φ.ringHom g)).comp (φ.localizeMap g)).comp (T₃.localizeMor g)
  rw [CrisHom.comp_assoc, φ.localizeMap_comp, ← CrisHom.comp_assoc (ψ.localizeMap _),
      ψ.localizeMap_comp, CrisHom.comp_assoc]

/-- Composing a canonical basic open cover `C` of `T` with canonical covers `D i` of each
`T.localize (C.g i)` yields a single canonical basic open cover `E` of `T`. -/
private lemma CanonCover.compose {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T : CrisObj k X sX} (C : CanonCover T)
    (D : ∀ i : Fin C.m, CanonCover (T.localize (C.g i))) :
    ∃ (E : CanonCover T)
      (idxI : Fin E.m → Fin C.m)
      (idxJ : ∀ l : Fin E.m, Fin (D (idxI l)).m)
      (ρ : ∀ l : Fin E.m,
        CrisHom (T.localize (E.g l))
          ((T.localize (C.g (idxI l))).localize ((D (idxI l)).g (idxJ l)))),
      ∀ l, (ρ l).comp (((T.localize (C.g (idxI l))).localizeMor ((D (idxI l)).g (idxJ l))).comp
        (T.localizeMor (C.g (idxI l)))) = T.localizeMor (E.g l) := by
  classical
  let ι (i : Fin C.m) := (T.localizeMor (C.g i)).ringHom
  have hAway (i : Fin C.m) := T.localizeMor_isAway (C.g i)
  let hLift (i : Fin C.m) (j : Fin (D i).m) := (hAway i).2.1 ((D i).g j)
  let hA (i : Fin C.m) (j : Fin (D i).m) : T.A := (hLift i j).choose
  let rA (i : Fin C.m) (j : Fin (D i).m) : ℕ := (hLift i j).choose_spec.choose
  have hhA (i : Fin C.m) (j : Fin (D i).m) :
      (D i).g j * ι i (C.g i ^ rA i j) = ι i (hA i j) :=
    (hLift i j).choose_spec.choose_spec
  let cLoc (i : Fin C.m) : Fin (D i).m → (T.localize (C.g i)).A := (D i).span_top.choose
  have hcLoc (i : Fin C.m) : ∑ j, cLoc i j * (D i).g j = 1 := (D i).span_top.choose_spec
  let cLift (i : Fin C.m) (j : Fin (D i).m) := (hAway i).2.1 (cLoc i j)
  let aA (i : Fin C.m) (j : Fin (D i).m) : T.A := (cLift i j).choose
  let sA (i : Fin C.m) (j : Fin (D i).m) : ℕ := (cLift i j).choose_spec.choose
  have haA (i : Fin C.m) (j : Fin (D i).m) :
      cLoc i j * ι i (C.g i ^ sA i j) = ι i (aA i j) :=
    (cLift i j).choose_spec.choose_spec
  let R (i : Fin C.m) : ℕ := ∑ j : Fin (D i).m, (rA i j + sA i j)
  have hsum_loc (i : Fin C.m) :
      ι i (∑ j : Fin (D i).m, (aA i j * C.g i ^ (R i - (rA i j + sA i j))) * hA i j -
        C.g i ^ R i) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    have h1 : ι i (C.g i ^ R i) =
        (∑ j : Fin (D i).m, cLoc i j * (D i).g j) * ι i (C.g i ^ R i) := by
      rw [hcLoc i, one_mul]
    rw [h1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hle : rA i j + sA i j ≤ R i := by
      dsimp only [R]
      exact Finset.single_le_sum (f := fun k => rA i k + sA i k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have hpow : C.g i ^ R i =
        C.g i ^ (R i - (rA i j + sA i j)) * (C.g i ^ sA i j * C.g i ^ rA i j) := by
      rw [← pow_add, ← pow_add, add_comm (sA i j), Nat.sub_add_cancel hle]
    rw [hpow, map_mul, map_mul, map_mul, map_mul]
    calc ι i (aA i j) * ι i (C.g i ^ (R i - (rA i j + sA i j))) * ι i (hA i j)
        = (cLoc i j * ι i (C.g i ^ sA i j)) * ι i (C.g i ^ (R i - (rA i j + sA i j))) *
            ((D i).g j * ι i (C.g i ^ rA i j)) := by rw [haA i j, hhA i j]
      _ = cLoc i j * (D i).g j *
            (ι i (C.g i ^ (R i - (rA i j + sA i j))) *
              (ι i (C.g i ^ sA i j) * ι i (C.g i ^ rA i j))) := by ring
  let tA (i : Fin C.m) : ℕ := ((hAway i).2.2 _ (hsum_loc i)).choose
  have htA (i : Fin C.m) :
      (∑ j : Fin (D i).m, (aA i j * C.g i ^ (R i - (rA i j + sA i j))) * hA i j - C.g i ^ R i) *
        C.g i ^ tA i = 0 := ((hAway i).2.2 _ (hsum_loc i)).choose_spec
  let dA (i : Fin C.m) (j : Fin (D i).m) : T.A :=
    aA i j * C.g i ^ (R i - (rA i j + sA i j)) * C.g i ^ tA i
  have hdA (i : Fin C.m) :
      ∑ j : Fin (D i).m, dA i j * (C.g i * hA i j) = C.g i ^ (R i + tA i + 1) := by
    have hsub := sub_eq_zero.mp (by simpa [sub_mul, Finset.sum_mul] using htA i)
    have hmul := congrArg (· * C.g i) hsub
    rw [Finset.sum_mul] at hmul
    calc ∑ j : Fin (D i).m, dA i j * (C.g i * hA i j)
        = ∑ j : Fin (D i).m, aA i j * C.g i ^ (R i - (rA i j + sA i j)) * hA i j * C.g i ^ tA i *
            C.g i := by
          apply Finset.sum_congr rfl; intro j _; dsimp [dA]; ring
      _ = C.g i ^ R i * C.g i ^ tA i * C.g i := hmul
      _ = C.g i ^ (R i + tA i + 1) := by rw [pow_succ, pow_add]
  let K : ℕ := ∑ i : Fin C.m, (R i + tA i + 1)
  obtain ⟨e, he⟩ := exists_pow_span_top C.span_top K
  let P := Σ i : Fin C.m, Fin (D i).m
  let eqv : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let E : CanonCover T :=
    { m := Fintype.card P
      g := fun l => C.g (eqv.symm l).1 * hA (eqv.symm l).1 (eqv.symm l).2
      span_top := ⟨fun l =>
        e (eqv.symm l).1 * C.g (eqv.symm l).1 ^ (K - (R (eqv.symm l).1 + tA (eqv.symm l).1 + 1)) *
          dA (eqv.symm l).1 (eqv.symm l).2, by
        rw [Fintype.sum_equiv eqv.symm _ (fun p : P =>
          (e p.1 * C.g p.1 ^ (K - (R p.1 + tA p.1 + 1)) * dA p.1 p.2) * (C.g p.1 * hA p.1 p.2))
          (fun _ => rfl)]
        rw [Fintype.sum_sigma]
        calc ∑ i : Fin C.m, ∑ j : Fin (D i).m,
              (e i * C.g i ^ (K - (R i + tA i + 1)) * dA i j) * (C.g i * hA i j)
            = ∑ i : Fin C.m, (e i * C.g i ^ (K - (R i + tA i + 1))) *
                ∑ j : Fin (D i).m, dA i j * (C.g i * hA i j) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ i : Fin C.m, e i * C.g i ^ K := by
              apply Finset.sum_congr rfl; intro i _
              have hle : R i + tA i + 1 ≤ K := by
                dsimp only [K]
                exact Finset.single_le_sum (f := fun k => R k + tA k + 1) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ i)
              rw [hdA i, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          _ = 1 := he⟩ }
  let idxI : Fin E.m → Fin C.m := fun l => (eqv.symm l).1
  let idxJ : ∀ l : Fin E.m, Fin (D (idxI l)).m := fun l => (eqv.symm l).2
  let ρ : ∀ l : Fin E.m,
      CrisHom (T.localize (E.g l))
        ((T.localize (C.g (idxI l))).localize ((D (idxI l)).g (idxJ l))) := fun l =>
    let i := idxI l
    let j := idxJ l
    let ρ₀ : CrisHom (T.localize (C.g i * hA i j)) (T.localize (C.g i)) :=
      T.localizeDiv ⟨hA i j, rfl⟩
    CrisHom.liftOfIsAway ((T.localize (C.g i)).localizeMor ((D i).g j))
      ((T.localize (C.g i)).localizeMor_isAway ((D i).g j)) ρ₀ <| by
      have hu_prod : IsUnit ((T.localizeMor (C.g i * hA i j)).ringHom (C.g i * hA i j)) :=
        (T.localizeMor_isAway (C.g i * hA i j)).1
      rw [map_mul] at hu_prod
      have hu_h : IsUnit ((T.localizeMor (C.g i * hA i j)).ringHom (hA i j)) :=
        isUnit_of_mul_isUnit_right hu_prod
      have hcomp := congrArg (fun m => m.ringHom)
        (T.localizeDiv_comp (g := C.g i) (h := C.g i * hA i j) ⟨hA i j, rfl⟩)
      have heq : ρ₀.ringHom ((D i).g j) *
          (T.localizeMor (C.g i * hA i j)).ringHom (C.g i ^ rA i j) =
          (T.localizeMor (C.g i * hA i j)).ringHom (hA i j) := by
        have h1 := congrArg ρ₀.ringHom (hhA i j)
        rw [map_mul] at h1
        change ρ₀.ringHom ((D i).g j) * (ρ₀.comp (T.localizeMor (C.g i))).ringHom (C.g i ^ rA i j) =
          (ρ₀.comp (T.localizeMor (C.g i))).ringHom (hA i j) at h1
        rw [hcomp] at h1
        exact h1
      rw [← heq] at hu_h
      exact isUnit_of_mul_isUnit_left hu_h
  refine ⟨E, idxI, idxJ, ρ, fun l => ?_⟩
  rw [← CrisHom.comp_assoc, CrisHom.liftOfIsAway_comp, T.localizeDiv_comp]

/-! #### 4A: `prePullback` via free `T.A`-modules (`Finsupp`) -/

private abbrev PreGen {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (T : CrisObj k X sX) : Type 1 :=
  Σ (T' : CrisObj k Y sY) (_ : CrisHomOver f T T'), E.val T'

private abbrev PreRaw {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (T : CrisObj k X sX) : Type 1 :=
  PreGen f E T →₀ T.A

private noncomputable def preSingle {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (T : CrisObj k X sX) {T' : CrisObj k Y sY}
    (φ : CrisHomOver f T T') (a : T.A) (x : E.val T') : PreRaw f E T :=
  Finsupp.single ⟨T', φ, x⟩ a

private noncomputable def PreRel {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (T : CrisObj k X sX) : Submodule T.A (PreRaw f E T) :=
  Submodule.span T.A
    ({z | ∃ (T' : CrisObj k Y sY) (φ : CrisHomOver f T T') (x₁ x₂ : E.val T'),
        z = preSingle f E T φ 1 (x₁ + x₂) - (preSingle f E T φ 1 x₁ + preSingle f E T φ 1 x₂)} ∪
     {z | ∃ (T' : CrisObj k Y sY) (φ : CrisHomOver f T T') (b : T'.A) (x : E.val T'),
        z = preSingle f E T φ 1 (b • x) - preSingle f E T φ (φ.ringHom b) x} ∪
     {z | ∃ (T'₁ T'₂ : CrisObj k Y sY) (φ : CrisHomOver f T T'₁) (θ : CrisHom T'₁ T'₂)
        (x : E.val T'₂),
        z = preSingle f E T φ 1 (E.map θ x) - preSingle f E T (φ.compRight θ) 1 x})

private noncomputable def preRawMap {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) :
    PreRaw f E T₂ →+ PreRaw f E T₁ :=
  Finsupp.liftAddHom fun g : PreGen f E T₂ =>
    { toFun := fun a => preSingle f E T₁ (ψ.compLeft g.2.1) (ψ.ringHom a) g.2.2
      map_zero' := by simp [preSingle]
      map_add' := fun a₁ a₂ => by simp [preSingle, map_add, Finsupp.single_add] }

private lemma preRawMap_single {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T₂ T') (a : T₂.A) (x : E.val T') :
    preRawMap f E ψ (preSingle f E T₂ φ a x) =
      preSingle f E T₁ (ψ.compLeft φ) (ψ.ringHom a) x := by
  simp [preRawMap, preSingle]

private lemma preRawMap_smul {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    (a : T₂.A) (z : PreRaw f E T₂) :
    preRawMap f E ψ (a • z) = ψ.ringHom a • preRawMap f E ψ z := by
  refine Finsupp.induction z (by simp) ?_
  intro g b z' _ _ ih
  rw [smul_add, map_add, map_add, smul_add, ih]
  congr 1
  rw [Finsupp.smul_single, smul_eq_mul]
  change preRawMap f E ψ (preSingle f E T₂ g.2.1 (a * b) g.2.2) =
    ψ.ringHom a • preRawMap f E ψ (preSingle f E T₂ g.2.1 b g.2.2)
  rw [preRawMap_single, preRawMap_single, map_mul]
  simp [preSingle, Finsupp.smul_single]

private lemma preRawMap_mem_preRel {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {z : PreRaw f E T₂} (hz : z ∈ PreRel f E T₂) :
    preRawMap f E ψ z ∈ PreRel f E T₁ := by
  change z ∈ Submodule.span T₂.A _ at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ((⟨T', φ, x₁, x₂, rfl⟩ | ⟨T', φ, b, x, rfl⟩) | ⟨T'₁, T'₂, φ, θ, x, rfl⟩)
    · rw [map_sub, map_add, preRawMap_single, preRawMap_single, preRawMap_single, map_one]
      exact Submodule.subset_span (Or.inl (Or.inl ⟨T', ψ.compLeft φ, x₁, x₂, rfl⟩))
    · rw [map_sub, preRawMap_single, preRawMap_single, map_one]
      exact Submodule.subset_span (Or.inl (Or.inr ⟨T', ψ.compLeft φ, b, x, rfl⟩))
    · rw [map_sub, preRawMap_single, preRawMap_single, map_one, ← CrisHomOver.compLeft_compRight]
      exact Submodule.subset_span (Or.inr ⟨T'₁, T'₂, ψ.compLeft φ, θ, x, rfl⟩)
  · rw [map_zero]; exact (PreRel f E T₁).zero_mem
  · intro z₁ z₂ _ _ h₁ h₂; rw [map_add]; exact (PreRel f E T₁).add_mem h₁ h₂
  · intro a z _ h; rw [preRawMap_smul]; exact (PreRel f E T₁).smul_mem _ h

private noncomputable def prePullback {k : Type} [CommRing k] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) : CrisPMod k X sX where
  val T := PreRaw f E T ⧸ PreRel f E T
  addCommGroup _ := inferInstance
  module _ := inferInstance
  map {T₁ T₂} ψ :=
    QuotientAddGroup.lift (PreRel f E T₂).toAddSubgroup
      ((Submodule.mkQ (PreRel f E T₁)).toAddMonoidHom.comp (preRawMap f E ψ))
      (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr (preRawMap_mem_preRel f E ψ hz))
  map_smul ψ a x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (preRawMap f E ψ (a • z)) =
      ψ.ringHom a • Submodule.Quotient.mk (preRawMap f E ψ z)
    rw [preRawMap_smul]; rfl
  map_id T x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (preRawMap f E (CrisHom.id T) z) = Submodule.Quotient.mk z
    congr 1
    refine Finsupp.induction z (by simp) ?_
    intro g b z' _ _ ih
    rw [map_add, ih]
    congr 1
    rcases g with ⟨T', φ, u⟩
    change preRawMap f E (CrisHom.id T) (preSingle f E T φ b u) = preSingle f E T φ b u
    rw [preRawMap_single, CrisHomOver.compLeft_id]; rfl
  map_comp ψ φ x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (preRawMap f E (ψ.comp φ) z) =
      Submodule.Quotient.mk (preRawMap f E ψ (preRawMap f E φ z))
    congr 1
    refine Finsupp.induction z (by simp) ?_
    intro g b z' _ _ ih
    rw [map_add, map_add, map_add, ih]
    congr 1
    rcases g with ⟨T', χ, u⟩
    change preRawMap f E (ψ.comp φ) (preSingle f E _ χ b u) =
      preRawMap f E ψ (preRawMap f E φ (preSingle f E _ χ b u))
    rw [preRawMap_single, preRawMap_single, preRawMap_single, CrisHomOver.compLeft_assoc]; rfl

private noncomputable def prePullbackMk {k : Type} [CommRing k] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (T : CrisObj k X sX) {T' : CrisObj k Y sY}
    (φ : CrisHomOver f T T') (a : T.A) (x : E.val T') : (prePullback sX f E).val T :=
  Submodule.Quotient.mk (preSingle f E T φ a x)

private noncomputable def prePullbackUnit {k : Type} [CommRing k] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) :
    CrisPModHom E (pushforward sY f (prePullback sX f E)) where
  app T' :=
    { toFun := fun x =>
        ⟨fun T φ => prePullbackMk sX f E T φ 1 x,
         fun {_ _} ψ φ => by
          change Submodule.Quotient.mk (preRawMap f E ψ (preSingle f E _ φ 1 x)) = _
          rw [preRawMap_single, map_one]; rfl⟩
      map_add' := fun x₁ x₂ => Subtype.ext <| funext fun T => funext fun φ => by
        change prePullbackMk sX f E T φ 1 (x₁ + x₂) =
          prePullbackMk sX f E T φ 1 x₁ + prePullbackMk sX f E T φ 1 x₂
        rw [← sub_eq_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.subset_span (Or.inl (Or.inl ⟨T', φ, x₁, x₂, rfl⟩)))
      map_smul' := fun b x => Subtype.ext <| funext fun T => funext fun φ => by
        change prePullbackMk sX f E T φ 1 (b • x) = φ.ringHom b • prePullbackMk sX f E T φ 1 x
        have hsm : φ.ringHom b • prePullbackMk sX f E T φ 1 x =
            prePullbackMk sX f E T φ (φ.ringHom b) x := by
          change Submodule.Quotient.mk (φ.ringHom b • Finsupp.single _ (1 : T.A)) = _
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
        rw [hsm, ← sub_eq_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.subset_span (Or.inl (Or.inr ⟨T', φ, b, x, rfl⟩))) }
  naturality θ x := Subtype.ext <| funext fun T => funext fun φ => by
    change prePullbackMk sX f E T φ 1 (E.map θ x) = prePullbackMk sX f E T (φ.compRight θ) 1 x
    rw [← sub_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inr ⟨_, _, φ, θ, x, rfl⟩))

private lemma prePullback_universal {k : Type} [CommRing k] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (G : CrisPMod k X sX) :
    Function.Bijective
      (fun χ : CrisPModHom (prePullback sX f E) G =>
        (prePullbackUnit sX f E).comp (pushforwardMap sY f χ)) := by
  constructor
  · intro χ₁ χ₂ h
    apply CrisPModHom.ext
    intro T x
    let mkT : PreRaw f E T →ₗ[T.A] (prePullback sX f E).val T := Submodule.mkQ (PreRel f E T)
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (PreRel f E T) x
    have hxz : x = mkT z := hz.symm
    rw [hxz]
    refine Finsupp.induction z (by rw [map_zero, map_zero, map_zero]) ?_
    intro g b z' _ _ ih
    rw [map_add, map_add, map_add, ih]
    congr 1
    rcases g with ⟨T', φ, u⟩
    have hsm : mkT (Finsupp.single (⟨T', φ, u⟩ : PreGen f E T) b) =
        b • prePullbackMk sX f E T φ 1 u := by
      change Submodule.Quotient.mk (Finsupp.single (⟨T', φ, u⟩ : PreGen f E T) b) =
        Submodule.Quotient.mk (b • Finsupp.single (⟨T', φ, u⟩ : PreGen f E T) (1 : T.A))
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul]
    congr 1
    exact congrArg (fun m => (m.app T' u).1 T φ) h
  · intro η
    let rawLift (T : CrisObj k X sX) : PreRaw f E T →ₗ[T.A] G.val T :=
      Finsupp.linearCombination T.A (fun g : PreGen f E T => (η.app g.1 g.2.2).1 T g.2.1)
    have hraw_single : ∀ (T : CrisObj k X sX) {T' : CrisObj k Y sY} (φ : CrisHomOver f T T')
        (a : T.A) (u : E.val T'),
        rawLift T (preSingle f E T φ a u) = a • (η.app T' u).1 T φ :=
      fun T {_} φ a u => Finsupp.linearCombination_single T.A a (⟨_, φ, u⟩ : PreGen f E T)
    have hker : ∀ T, PreRel f E T ≤ LinearMap.ker (rawLift T) := fun T => by
      refine Submodule.span_le.mpr ?_
      rintro _ ((⟨T', φ, x₁, x₂, rfl⟩ | ⟨T', φ, b, x, rfl⟩) | ⟨T'₁, T'₂, φ, θ, x, rfl⟩)
      · change rawLift T _ = 0
        rw [map_sub, map_add, hraw_single, hraw_single, hraw_single, one_smul, one_smul, one_smul,
            map_add]
        exact sub_self _
      · change rawLift T _ = 0
        rw [map_sub, hraw_single, hraw_single, one_smul, map_smul]
        exact sub_self _
      · change rawLift T _ = 0
        rw [map_sub, hraw_single, hraw_single, one_smul, one_smul]
        have hnat : (η.app T'₁ (E.map θ x)).1 T φ = (η.app T'₂ x).1 T (φ.compRight θ) :=
          congrArg (fun s => s.1 T φ) (η.naturality θ x)
        rw [hnat, sub_self]
    let χ : CrisPModHom (prePullback sX f E) G :=
      { app := fun T => (PreRel f E T).liftQ (rawLift T) (hker T)
        naturality := fun {T₁ T₂} ψ x => by
          let mkT₂ : PreRaw f E T₂ →ₗ[T₂.A] (prePullback sX f E).val T₂ :=
            Submodule.mkQ (PreRel f E T₂)
          let liftT₁ : (prePullback sX f E).val T₁ →ₗ[T₁.A] G.val T₁ :=
            (PreRel f E T₁).liftQ (rawLift T₁) (hker T₁)
          let liftT₂ : (prePullback sX f E).val T₂ →ₗ[T₂.A] G.val T₂ :=
            (PreRel f E T₂).liftQ (rawLift T₂) (hker T₂)
          change liftT₁ ((prePullback sX f E).map ψ x) = G.map ψ (liftT₂ x)
          obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (PreRel f E T₂) x
          have hxz : x = mkT₂ z := hz.symm
          rw [hxz]
          refine Finsupp.induction z (by rw [map_zero, map_zero, map_zero, map_zero, map_zero]) ?_
          intro g b z' _ _ ih
          rw [map_add, map_add, map_add, map_add, map_add, ih]
          congr 1
          rcases g with ⟨T', φ, u⟩
          change rawLift T₁ (preRawMap f E ψ (preSingle f E T₂ φ b u)) =
            G.map ψ (rawLift T₂ (preSingle f E T₂ φ b u))
          rw [preRawMap_single, hraw_single, hraw_single, G.map_smul, (η.app T' u).2 ψ φ] }
    refine ⟨χ, ?_⟩
    apply CrisPModHom.ext
    intro T' u
    apply Subtype.ext; funext T; funext φ
    change rawLift T (preSingle f E T φ 1 u) = (η.app T' u).1 T φ
    rw [hraw_single, one_smul]

/-! #### 4B: `sepPMod` and `plusPMod` (2-step Zariski sheafification) -/

private def IsCanonSeparated {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (Q : CrisPMod k X sX) : Prop :=
  ∀ (T : CrisObj k X sX) (C : CanonCover T) (x : Q.val T),
    (∀ i, Q.map (T.localizeMor (C.g i)) x = 0) → x = 0

private def sepSubmodule {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (P : CrisPMod k X sX) (T : CrisObj k X sX) : Submodule T.A (P.val T) where
  carrier := {x | ∃ C : CanonCover T, ∀ i, P.map (T.localizeMor (C.g i)) x = 0}
  zero_mem' := ⟨⟨1, fun _ => 1, ⟨fun _ => 1, by simp⟩⟩, fun _ => map_zero _⟩
  add_mem' := by
    rintro x₁ x₂ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨C₁.refine C₂, fun l => ?_⟩
    rw [map_add]
    have hL : T.localizeMor ((C₁.refine C₂).g l) =
        (T.localizeDiv ⟨C₂.g (finProdFinEquiv.symm l).2, rfl⟩).comp
          (T.localizeMor (C₁.g (finProdFinEquiv.symm l).1)) :=
      (T.localizeDiv_comp _).symm
    have hR : T.localizeMor ((C₁.refine C₂).g l) =
        (T.localizeDiv ⟨C₁.g (finProdFinEquiv.symm l).1, mul_comm _ _⟩).comp
          (T.localizeMor (C₂.g (finProdFinEquiv.symm l).2)) :=
      (T.localizeDiv_comp _).symm
    rw [hL, P.map_comp, h₁, map_zero, zero_add]
    rw [← hL, hR, P.map_comp, h₂, map_zero]
  smul_mem' := by
    rintro a x ⟨C, hC⟩
    refine ⟨C, fun i => ?_⟩
    rw [P.map_smul, hC i, smul_zero]

private noncomputable def sepPMod {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX) : CrisPMod k X sX where
  val T := P.val T ⧸ sepSubmodule P T
  addCommGroup _ := inferInstance
  module _ := inferInstance
  map ψ :=
    QuotientAddGroup.lift (sepSubmodule P _).toAddSubgroup
      ((Submodule.mkQ (sepSubmodule P _)).toAddMonoidHom.comp (P.map ψ))
      (fun x ⟨C, hC⟩ => (Submodule.Quotient.mk_eq_zero _).mpr <|
        ⟨C.pullback ψ, fun i => by
          rw [← P.map_comp, ← ψ.localizeMap_comp, P.map_comp, hC i, map_zero]⟩)
  map_smul ψ a x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (P.map ψ (a • y)) =
      ψ.ringHom a • Submodule.Quotient.mk (P.map ψ y)
    rw [P.map_smul]; rfl
  map_id T x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (P.map (CrisHom.id T) y) = Submodule.Quotient.mk y
    rw [P.map_id]
  map_comp ψ φ x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (P.map (ψ.comp φ) y) = Submodule.Quotient.mk (P.map ψ (P.map φ y))
    rw [P.map_comp]

private noncomputable def sepPModUnit {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX) :
    CrisPModHom P (sepPMod P) where
  app T := Submodule.mkQ (sepSubmodule P T)
  naturality _ _ := rfl

private lemma sepPMod_isSeparated {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX) :
    IsCanonSeparated (sepPMod P) := by
  intro T C x hx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hD : ∀ i : Fin C.m, ∃ D : CanonCover (T.localize (C.g i)),
      ∀ j, P.map ((T.localize (C.g i)).localizeMor (D.g j)) (P.map (T.localizeMor (C.g i)) y) = 0 :=
    fun i => (Submodule.Quotient.mk_eq_zero _).mp (hx i)
  let D : ∀ i : Fin C.m, CanonCover (T.localize (C.g i)) := fun i => (hD i).choose
  obtain ⟨E, idxI, idxJ, ρ, hρ⟩ := C.compose D
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨E, fun l => by
    rw [← hρ l, P.map_comp, P.map_comp, (hD (idxI l)).choose_spec (idxJ l), map_zero]⟩

private structure CompatFam {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (T : CrisObj k X sX) : Type 1 where
  C : CanonCover T
  s : ∀ i : Fin C.m, Q.val (T.localize (C.g i))
  compat : ∀ i j,
    Q.map (T.localizeDiv ⟨C.g j, rfl⟩) (s i) =
      Q.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) (s j)

private def compatRel {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (T : CrisObj k X sX) (f₁ f₂ : CompatFam Q T) : Prop :=
  ∀ (i : Fin f₁.C.m) (j : Fin f₂.C.m),
    Q.map (T.localizeDiv ⟨f₂.C.g j, rfl⟩) (f₁.s i) =
      Q.map (T.localizeDiv ⟨f₁.C.g i, mul_comm _ _⟩) (f₂.s j)

private lemma compatRel_map_eq {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} {f₁ f₂ : CompatFam Q T}
    (hrel : compatRel Q T f₁ f₂) (i : Fin f₁.C.m) (j : Fin f₂.C.m)
    {h : T.A} (hi : f₁.C.g i ∣ h) (hj : f₂.C.g j ∣ h) :
    Q.map (T.localizeDiv hi) (f₁.s i) = Q.map (T.localizeDiv hj) (f₂.s j) := by
  have hij : f₁.C.g i * f₂.C.g j ∣ h * h := mul_dvd_mul hi hj
  have hL : T.localizeDiv hi = (T.localizeSqInv h).comp
      ((T.localizeDiv hij).comp (T.localizeDiv ⟨f₂.C.g j, rfl⟩)) := by
    rw [T.localizeDiv_comp_localizeDiv, T.localizeSqInv_comp_localizeDiv]
  have hR : T.localizeDiv hj = (T.localizeSqInv h).comp
      ((T.localizeDiv hij).comp (T.localizeDiv ⟨f₁.C.g i, mul_comm _ _⟩)) := by
    rw [T.localizeDiv_comp_localizeDiv]
    have hsq : (T.localizeSqInv h).comp (T.localizeDiv (dvd_mul_of_dvd_right hj h)) =
        T.localizeDiv hj := by
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (f₂.C.g j)) (T.localizeMor_isAway (f₂.C.g j))
      rw [CrisHom.comp_assoc, T.localizeDiv_comp, T.localizeSqInv_comp, T.localizeDiv_comp]
    exact hsq.symm
  rw [hL, hR, Q.map_comp, Q.map_comp, Q.map_comp, Q.map_comp, hrel i j]

private lemma CompatFam.map_eq {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} (f : CompatFam Q T)
    (i j : Fin f.C.m) {h : T.A} (hi : f.C.g i ∣ h) (hj : f.C.g j ∣ h) :
    Q.map (T.localizeDiv hi) (f.s i) = Q.map (T.localizeDiv hj) (f.s j) :=
  compatRel_map_eq f.compat i j hi hj

private lemma compatRel_equivalence {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} (hQ : IsCanonSeparated Q) (T : CrisObj k X sX) :
    Equivalence (compatRel Q T) where
  refl f := f.compat
  symm := fun {f₁ f₂} h j i =>
    (compatRel_map_eq h i j ⟨f₂.C.g j, mul_comm _ _⟩ ⟨f₁.C.g i, rfl⟩).symm
  trans := fun {f₁ f₂ f₃} h₁₂ h₂₃ i l => by
    apply sub_eq_zero.mp
    let T₁₃ := T.localize (f₁.C.g i * f₃.C.g l)
    let C₂ := f₂.C.pullback (T.localizeMor (f₁.C.g i * f₃.C.g l))
    apply hQ T₁₃ C₂
    intro j
    let T₁₂₃ := T.localize (f₁.C.g i * f₃.C.g l * f₂.C.g j)
    let iso : CrisHom (T₁₃.localize (C₂.g j)) T₁₂₃ :=
      CrisHom.liftOfIsAway (T.localizeMor _) (T.localizeMor_isAway _)
        ((T₁₃.localizeMor (C₂.g j)).comp (T.localizeMor (f₁.C.g i * f₃.C.g l))) <| by
        rw [map_mul]
        exact ((T.localizeMor_isAway (f₁.C.g i * f₃.C.g l)).1.map
          (T₁₃.localizeMor (C₂.g j)).ringHom).mul (T₁₃.localizeMor_isAway (C₂.g j)).1
    let inv : CrisHom T₁₂₃ (T₁₃.localize (C₂.g j)) :=
      CrisHom.liftOfIsAway (T₁₃.localizeMor (C₂.g j)) (T₁₃.localizeMor_isAway (C₂.g j))
        (T.localizeDiv ⟨f₂.C.g j, rfl⟩) <| by
        have hcomp := congrArg (fun m => m.ringHom (f₂.C.g j))
          (T.localizeDiv_comp (g := f₁.C.g i * f₃.C.g l) (h := f₁.C.g i * f₃.C.g l * f₂.C.g j)
            ⟨f₂.C.g j, rfl⟩)
        change IsUnit (((T.localizeDiv ⟨f₂.C.g j, rfl⟩).comp
          (T.localizeMor (f₁.C.g i * f₃.C.g l))).ringHom (f₂.C.g j))
        rw [hcomp]
        have hu := (T.localizeMor_isAway (f₁.C.g i * f₃.C.g l * f₂.C.g j)).1
        rw [map_mul] at hu
        exact isUnit_of_mul_isUnit_right hu
    have hiso_c : iso.comp (T.localizeMor (f₁.C.g i * f₃.C.g l * f₂.C.g j)) =
        (T₁₃.localizeMor (C₂.g j)).comp (T.localizeMor (f₁.C.g i * f₃.C.g l)) :=
      CrisHom.liftOfIsAway_comp _ _ _ _
    have hinv_c : inv.comp (T₁₃.localizeMor (C₂.g j)) = T.localizeDiv ⟨f₂.C.g j, rfl⟩ :=
      CrisHom.liftOfIsAway_comp _ _ _ _
    have hiso_inv : iso.comp inv = CrisHom.id (T₁₃.localize (C₂.g j)) := by
      apply CrisHom.eq_of_comp_isAway (T₁₃.localizeMor (C₂.g j)) (T₁₃.localizeMor_isAway (C₂.g j))
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (f₁.C.g i * f₃.C.g l))
        (T.localizeMor_isAway (f₁.C.g i * f₃.C.g l))
      rw [CrisHom.comp_assoc, CrisHom.comp_assoc, ← CrisHom.comp_assoc inv, hinv_c,
          T.localizeDiv_comp, hiso_c, CrisHom.id_comp]
    have hmap_eq : ∀ u : Q.val T₁₃, Q.map (T.localizeDiv ⟨f₂.C.g j, rfl⟩) u = 0 →
        Q.map (T₁₃.localizeMor (C₂.g j)) u = 0 := fun u hu => by
      have h1 : Q.map inv (Q.map (T₁₃.localizeMor (C₂.g j)) u) = 0 := by
        rw [← Q.map_comp, hinv_c]; exact hu
      have h2 := congrArg (Q.map iso) h1
      rw [map_zero, ← Q.map_comp, hiso_inv, Q.map_id] at h2
      exact h2
    apply hmap_eq
    rw [map_sub, ← Q.map_comp, ← Q.map_comp, T.localizeDiv_comp_localizeDiv,
        T.localizeDiv_comp_localizeDiv]
    have h1 := compatRel_map_eq h₁₂ i j (h := f₁.C.g i * f₃.C.g l * f₂.C.g j)
      ⟨f₃.C.g l * f₂.C.g j, by ring⟩ ⟨f₁.C.g i * f₃.C.g l, by ring⟩
    have h2 := compatRel_map_eq h₂₃ j l (h := f₁.C.g i * f₃.C.g l * f₂.C.g j)
      ⟨f₁.C.g i * f₃.C.g l, by ring⟩ ⟨f₁.C.g i * f₂.C.g j, by ring⟩
    rw [h1, h2, sub_self]

private def compatSetoid {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} (hQ : IsCanonSeparated Q) (T : CrisObj k X sX) :
    Setoid (CompatFam Q T) :=
  ⟨compatRel Q T, compatRel_equivalence hQ T⟩

private noncomputable abbrev compatZero {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (T : CrisObj k X sX) : CompatFam Q T where
  C := ⟨1, fun _ => 1, ⟨fun _ => 1, by simp⟩⟩
  s _ := 0
  compat _ _ := by simp

private noncomputable abbrev compatAdd {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} (f₁ f₂ : CompatFam Q T) : CompatFam Q T where
  C := f₁.C.refine f₂.C
  s l :=
    Q.map (T.localizeDiv ⟨f₂.C.g (finProdFinEquiv.symm l).2, rfl⟩)
      (f₁.s (finProdFinEquiv.symm l).1) +
    Q.map (T.localizeDiv ⟨f₁.C.g (finProdFinEquiv.symm l).1, mul_comm _ _⟩)
      (f₂.s (finProdFinEquiv.symm l).2)
  compat l₁ l₂ := by
    let p₁ := finProdFinEquiv.symm l₁
    let p₂ := finProdFinEquiv.symm l₂
    rw [map_add, map_add, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
        T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
        T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv]
    exact congrArg₂ (· + ·) (f₁.map_eq p₁.1 p₂.1 _ _) (f₂.map_eq p₁.2 p₂.2 _ _)

private noncomputable abbrev compatNeg {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} (f : CompatFam Q T) : CompatFam Q T where
  C := f.C
  s i := -(f.s i)
  compat i j := by rw [map_neg, map_neg, f.compat i j]

private noncomputable abbrev compatSmul {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} (a : T.A) (f : CompatFam Q T) :
    CompatFam Q T where
  C := f.C
  s i := (T.localizeMor (f.C.g i)).ringHom a • f.s i
  compat i j := by
    rw [Q.map_smul, Q.map_smul, f.compat i j, T.localizeDiv_ringHom_localizeMor,
        T.localizeDiv_ringHom_localizeMor]

private lemma compatZero_s {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (Q : CrisPMod k X sX) (T : CrisObj k X sX)
    (i : Fin (compatZero Q T).C.m) : (compatZero Q T).s i = 0 := rfl

private lemma compatNeg_s {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {Q : CrisPMod k X sX} {T : CrisObj k X sX}
    (f : CompatFam Q T) (i : Fin f.C.m) : (compatNeg f).s i = -(f.s i) := rfl

private lemma compatSmul_s {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {Q : CrisPMod k X sX} {T : CrisObj k X sX}
    (a : T.A) (f : CompatFam Q T) (i : Fin f.C.m) :
    (compatSmul a f).s i = (T.localizeMor (f.C.g i)).ringHom a • f.s i := rfl

private lemma compatAdd_s {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {Q : CrisPMod k X sX} {T : CrisObj k X sX}
    (f₁ f₂ : CompatFam Q T) (l : Fin (compatAdd f₁ f₂).C.m) :
    (compatAdd f₁ f₂).s l =
      Q.map (T.localizeDiv ⟨f₂.C.g (finProdFinEquiv.symm l).2, rfl⟩)
        (f₁.s (finProdFinEquiv.symm l).1) +
      Q.map (T.localizeDiv ⟨f₁.C.g (finProdFinEquiv.symm l).1, mul_comm _ _⟩)
        (f₂.s (finProdFinEquiv.symm l).2) := rfl

private noncomputable def constCompatFam {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (T : CrisObj k X sX) (x : Q.val T) : CompatFam Q T where
  C := ⟨1, fun _ => 1, ⟨fun _ => 1, by simp⟩⟩
  s := fun _ => Q.map (T.localizeMor 1) x
  compat := fun _ _ => by rw [← Q.map_comp, T.localizeDiv_comp]

private noncomputable abbrev compatPullback {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂)
    (f : CompatFam Q T₂) : CompatFam Q T₁ where
  C := f.C.pullback φ
  s i := Q.map (φ.localizeMap (f.C.g i)) (f.s i)
  compat i j := by
    rw [← Q.map_comp, ← Q.map_comp]
    have hm : φ.ringHom (f.C.g i * f.C.g j) = φ.ringHom (f.C.g i) * φ.ringHom (f.C.g j) :=
      map_mul φ.ringHom _ _
    have hL : (T₁.localizeDiv ⟨φ.ringHom (f.C.g j), rfl⟩).comp (φ.localizeMap (f.C.g i)) =
        (T₁.localizeDiv ⟨1, by rw [mul_one, hm]⟩).comp
          ((φ.localizeMap (f.C.g i * f.C.g j)).comp (T₂.localizeDiv ⟨f.C.g j, rfl⟩)) := by
      apply CrisHom.eq_of_comp_isAway (T₂.localizeMor (f.C.g i)) (T₂.localizeMor_isAway (f.C.g i))
      rw [CrisHom.comp_assoc, φ.localizeMap_comp, ← CrisHom.comp_assoc, T₁.localizeDiv_comp,
          CrisHom.comp_assoc, CrisHom.comp_assoc, T₂.localizeDiv_comp, φ.localizeMap_comp,
          ← CrisHom.comp_assoc, T₁.localizeDiv_comp]
    have hR : (T₁.localizeDiv ⟨φ.ringHom (f.C.g i), mul_comm _ _⟩).comp (φ.localizeMap (f.C.g j)) =
        (T₁.localizeDiv ⟨1, by rw [mul_one, hm]⟩).comp
          ((φ.localizeMap (f.C.g i * f.C.g j)).comp (T₂.localizeDiv ⟨f.C.g i, mul_comm _ _⟩)) := by
      apply CrisHom.eq_of_comp_isAway (T₂.localizeMor (f.C.g j)) (T₂.localizeMor_isAway (f.C.g j))
      rw [CrisHom.comp_assoc, φ.localizeMap_comp, ← CrisHom.comp_assoc, T₁.localizeDiv_comp,
          CrisHom.comp_assoc, CrisHom.comp_assoc, T₂.localizeDiv_comp, φ.localizeMap_comp,
          ← CrisHom.comp_assoc, T₁.localizeDiv_comp]
    rw [hL, hR, Q.map_comp, Q.map_comp, Q.map_comp, Q.map_comp, f.compat i j]

private noncomputable abbrev plusVal {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} (hQ : IsCanonSeparated Q) (T : CrisObj k X sX) : Type 1 :=
  Quotient (compatSetoid hQ T)

private lemma compatAdd_rel {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX}
    {f₁ g₁ f₂ g₂ : CompatFam Q T}
    (h₁ : compatRel Q T f₁ g₁) (h₂ : compatRel Q T f₂ g₂) :
    compatRel Q T (compatAdd f₁ f₂) (compatAdd g₁ g₂) := by
  change ∀ (l₁ : Fin (f₁.C.m * f₂.C.m)) (l₂ : Fin (g₁.C.m * g₂.C.m)), _
  intro l₁ l₂
  let p₁ := finProdFinEquiv.symm l₁
  let p₂ := finProdFinEquiv.symm l₂
  change Q.map (T.localizeDiv _) (Q.map _ (f₁.s p₁.1) + Q.map _ (f₂.s p₁.2)) =
    Q.map (T.localizeDiv _) (Q.map _ (g₁.s p₂.1) + Q.map _ (g₂.s p₂.2))
  rw [map_add, map_add, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
      T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
      T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv]
  exact congrArg₂ (· + ·) (compatRel_map_eq h₁ p₁.1 p₂.1 _ _) (compatRel_map_eq h₂ p₁.2 p₂.2 _ _)

private lemma compatNeg_rel {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} {f₁ f₂ : CompatFam Q T}
    (h : compatRel Q T f₁ f₂) : compatRel Q T (compatNeg f₁) (compatNeg f₂) := by
  change ∀ (i : Fin f₁.C.m) (j : Fin f₂.C.m),
    Q.map (T.localizeDiv ⟨f₂.C.g j, rfl⟩) (-(f₁.s i)) =
      Q.map (T.localizeDiv ⟨f₁.C.g i, mul_comm _ _⟩) (-(f₂.s j))
  intro i j
  rw [map_neg, map_neg, h i j]

private lemma compatSmul_rel {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T : CrisObj k X sX} (a : T.A) {f₁ f₂ : CompatFam Q T}
    (h : compatRel Q T f₁ f₂) : compatRel Q T (compatSmul a f₁) (compatSmul a f₂) := by
  change ∀ (i : Fin f₁.C.m) (j : Fin f₂.C.m),
    Q.map (T.localizeDiv ⟨f₂.C.g j, rfl⟩) ((T.localizeMor (f₁.C.g i)).ringHom a • f₁.s i) =
      Q.map (T.localizeDiv ⟨f₁.C.g i, mul_comm _ _⟩) ((T.localizeMor (f₂.C.g j)).ringHom a • f₂.s j)
  intro i j
  rw [Q.map_smul, Q.map_smul, h i j, T.localizeDiv_ringHom_localizeMor,
      T.localizeDiv_ringHom_localizeMor]

private lemma compatPullback_rel {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂)
    {f₁ f₂ : CompatFam Q T₂} (h : compatRel Q T₂ f₁ f₂) :
    compatRel Q T₁ (compatPullback φ f₁) (compatPullback φ f₂) := by
  change ∀ (i : Fin f₁.C.m) (j : Fin f₂.C.m),
    Q.map (T₁.localizeDiv ⟨φ.ringHom (f₂.C.g j), rfl⟩) (Q.map (φ.localizeMap (f₁.C.g i)) (f₁.s i)) =
      Q.map (T₁.localizeDiv ⟨φ.ringHom (f₁.C.g i), mul_comm _ _⟩)
        (Q.map (φ.localizeMap (f₂.C.g j)) (f₂.s j))
  intro i j
  rw [← Q.map_comp, ← Q.map_comp]
  have hm : φ.ringHom (f₁.C.g i * f₂.C.g j) = φ.ringHom (f₁.C.g i) * φ.ringHom (f₂.C.g j) :=
    map_mul φ.ringHom _ _
  have hL : (T₁.localizeDiv ⟨φ.ringHom (f₂.C.g j), rfl⟩).comp (φ.localizeMap (f₁.C.g i)) =
      (T₁.localizeDiv ⟨1, by rw [mul_one, hm]⟩).comp
        ((φ.localizeMap (f₁.C.g i * f₂.C.g j)).comp (T₂.localizeDiv ⟨f₂.C.g j, rfl⟩)) := by
    apply CrisHom.eq_of_comp_isAway (T₂.localizeMor (f₁.C.g i)) (T₂.localizeMor_isAway (f₁.C.g i))
    rw [CrisHom.comp_assoc, φ.localizeMap_comp, ← CrisHom.comp_assoc, T₁.localizeDiv_comp,
        CrisHom.comp_assoc, CrisHom.comp_assoc, T₂.localizeDiv_comp, φ.localizeMap_comp,
        ← CrisHom.comp_assoc, T₁.localizeDiv_comp]
  have hR : (T₁.localizeDiv ⟨φ.ringHom (f₁.C.g i), mul_comm _ _⟩).comp (φ.localizeMap (f₂.C.g j)) =
      (T₁.localizeDiv ⟨1, by rw [mul_one, hm]⟩).comp
        ((φ.localizeMap (f₁.C.g i * f₂.C.g j)).comp (T₂.localizeDiv ⟨f₁.C.g i, mul_comm _ _⟩)) := by
    apply CrisHom.eq_of_comp_isAway (T₂.localizeMor (f₂.C.g j)) (T₂.localizeMor_isAway (f₂.C.g j))
    rw [CrisHom.comp_assoc, φ.localizeMap_comp, ← CrisHom.comp_assoc, T₁.localizeDiv_comp,
        CrisHom.comp_assoc, CrisHom.comp_assoc, T₂.localizeDiv_comp, φ.localizeMap_comp,
        ← CrisHom.comp_assoc, T₁.localizeDiv_comp]
  rw [hL, hR, Q.map_comp, Q.map_comp, Q.map_comp, Q.map_comp, h i j]

private noncomputable instance plusValAddCommGroup {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} (hQ : IsCanonSeparated Q) (T : CrisObj k X sX) :
    AddCommGroup (plusVal hQ T) := by
  let _ : Zero (plusVal hQ T) := ⟨Quotient.mk (compatSetoid hQ T) (compatZero Q T)⟩
  let _ : Add (plusVal hQ T) :=
    ⟨Quotient.lift₂ (fun f₁ f₂ => Quotient.mk (compatSetoid hQ T) (compatAdd f₁ f₂))
      (fun _ _ _ _ h₁ h₂ => Quotient.sound (compatAdd_rel h₁ h₂))⟩
  let _ : Neg (plusVal hQ T) :=
    ⟨Quotient.lift (fun f => Quotient.mk (compatSetoid hQ T) (compatNeg f))
      (fun _ _ h => Quotient.sound (compatNeg_rel h))⟩
  refine
    { add := (· + ·)
      zero := 0
      neg := (- ·)
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun f₁ f₂ f₃ => Quotient.sound <| by
        intro l₁ l₂
        let p₁ := finProdFinEquiv.symm l₁
        let q₁ := finProdFinEquiv.symm p₁.1
        let p₂ := finProdFinEquiv.symm l₂
        let q₂ := finProdFinEquiv.symm p₂.2
        rw [compatAdd_s, compatAdd_s, compatAdd_s, compatAdd_s,
            map_add, map_add, map_add, map_add, map_add, map_add,
            ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
            ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
            T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
            T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
            T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
            T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv, add_assoc]
        exact congrArg₂ (· + ·) (f₁.map_eq q₁.1 p₂.1 _ _)
          (congrArg₂ (· + ·) (f₂.map_eq q₁.2 q₂.1 _ _) (f₃.map_eq p₁.2 q₂.2 _ _))
      zero_add := fun x => Quotient.inductionOn x fun f => Quotient.sound <| by
        intro l j
        let p := finProdFinEquiv.symm l
        rw [compatAdd_s, compatZero_s, map_add, map_zero, map_zero, zero_add, ← Q.map_comp,
            T.localizeDiv_comp_localizeDiv]
        exact f.map_eq p.2 j _ _
      add_zero := fun x => Quotient.inductionOn x fun f => Quotient.sound <| by
        intro l j
        let p := finProdFinEquiv.symm l
        rw [compatAdd_s, compatZero_s, map_add, map_zero, map_zero, add_zero, ← Q.map_comp,
            T.localizeDiv_comp_localizeDiv]
        exact f.map_eq p.1 j _ _
      neg_add_cancel := fun x => Quotient.inductionOn x fun f => Quotient.sound <| by
        intro l _
        let p := finProdFinEquiv.symm l
        rw [compatAdd_s, compatNeg_s, compatZero_s, map_add, map_neg, map_neg, map_zero,
            ← Q.map_comp, ← Q.map_comp, T.localizeDiv_comp_localizeDiv,
            T.localizeDiv_comp_localizeDiv, neg_add_eq_sub, sub_eq_zero]
        exact f.map_eq p.2 p.1 _ _
      add_comm := fun x y => Quotient.inductionOn₂ x y fun f₁ f₂ => Quotient.sound <| by
        intro l₁ l₂
        let p₁ := finProdFinEquiv.symm l₁
        let p₂ := finProdFinEquiv.symm l₂
        rw [compatAdd_s, compatAdd_s, map_add, map_add, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
            ← Q.map_comp, T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
            T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv, add_comm]
        exact congrArg₂ (· + ·) (f₂.map_eq p₁.2 p₂.1 _ _) (f₁.map_eq p₁.1 p₂.2 _ _) }

private noncomputable instance plusValModule {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {Q : CrisPMod k X sX} (hQ : IsCanonSeparated Q) (T : CrisObj k X sX) :
    Module T.A (plusVal hQ T) where
  smul a := Quotient.lift (fun f => Quotient.mk (compatSetoid hQ T) (compatSmul a f))
    (fun _ _ h => Quotient.sound (compatSmul_rel a h))
  one_smul x := Quotient.inductionOn x fun f => Quotient.sound <| by
    change ∀ (i j : Fin f.C.m),
      Q.map (T.localizeDiv ⟨f.C.g j, rfl⟩) ((T.localizeMor (f.C.g i)).ringHom 1 • f.s i) = _
    intro i j; rw [map_one, one_smul]; exact f.compat i j
  mul_smul a b x := Quotient.inductionOn x fun f => Quotient.sound <| by
    change ∀ (i j : Fin f.C.m),
      Q.map (T.localizeDiv ⟨f.C.g j, rfl⟩) ((T.localizeMor (f.C.g i)).ringHom (a * b) • f.s i) =
      Q.map (T.localizeDiv ⟨f.C.g i, mul_comm _ _⟩)
        ((T.localizeMor (f.C.g j)).ringHom a • ((T.localizeMor (f.C.g j)).ringHom b • f.s j))
    intro i j; rw [← mul_smul, ← map_mul]; exact (compatSmul (a * b) f).compat i j
  smul_zero a := Quotient.sound <| by
    change ∀ (_ _ : Fin 1), Q.map _ ((T.localizeMor 1).ringHom a • (0 : Q.val (T.localize 1))) =
      Q.map _ 0
    intro _ _; rw [smul_zero, map_zero]
  smul_add a x y := Quotient.inductionOn₂ x y fun f₁ f₂ => Quotient.sound <| by
    intro l₁ l₂
    let p₁ := finProdFinEquiv.symm l₁
    let p₂ := finProdFinEquiv.symm l₂
    rw [Q.map_smul, map_add, map_add, Q.map_smul, Q.map_smul, Q.map_smul, Q.map_smul,
        ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
        T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
        T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv, smul_add,
        T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor,
        T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor,
        T.localizeDiv_ringHom_localizeMor, f₁.map_eq p₁.1 p₂.1 _ _, f₂.map_eq p₁.2 p₂.2 _ _]
  add_smul a b x := Quotient.inductionOn x fun f => Quotient.sound <| by
    intro i l
    let p := finProdFinEquiv.symm l
    rw [compatSmul_s, compatAdd_s, compatSmul_s, compatSmul_s,
        map_add, add_smul, map_add, map_add, Q.map_smul, Q.map_smul, Q.map_smul, Q.map_smul,
        Q.map_smul, Q.map_smul, ← Q.map_comp, ← Q.map_comp,
        T.localizeDiv_comp_localizeDiv, T.localizeDiv_comp_localizeDiv,
        T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor,
        T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor,
        T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor]
    exact congrArg₂ (· + ·) (congrArg (_ • ·) (f.map_eq i p.1 _ _))
      (congrArg (_ • ·) (f.map_eq i p.2 _ _))
  zero_smul x := Quotient.inductionOn x fun f => Quotient.sound <| by
    change ∀ (i : Fin f.C.m) (_ : Fin 1),
      Q.map _ ((T.localizeMor (f.C.g i)).ringHom 0 • f.s i) = Q.map _ 0
    intro _ _; rw [map_zero, zero_smul, map_zero, map_zero]

private noncomputable def plusPMod {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (hQ : IsCanonSeparated Q) : CrisPMod k X sX where
  val T := plusVal hQ T
  addCommGroup T := plusValAddCommGroup hQ T
  module T := plusValModule hQ T
  map {T₁ T₂} ψ :=
    { toFun := Quotient.lift (fun f => Quotient.mk (compatSetoid hQ T₁) (compatPullback ψ f))
        (fun _ _ h => Quotient.sound (compatPullback_rel ψ h))
      map_zero' := Quotient.sound <| by
        change ∀ (_ _ : Fin 1), Q.map _ (Q.map _ 0) = Q.map _ 0
        intro _ _; rw [map_zero, map_zero, map_zero]
      map_add' := fun x y => Quotient.inductionOn₂ x y fun f₁ f₂ => Quotient.sound <| by
        change ∀ (l₁ l₂ : Fin (f₁.C.m * f₂.C.m)), _
        intro l₁ l₂
        let p₁ := finProdFinEquiv.symm l₁
        let p₂ := finProdFinEquiv.symm l₂
        change Q.map (T₁.localizeDiv _) (Q.map (ψ.localizeMap (f₁.C.g p₁.1 * f₂.C.g p₁.2))
            (Q.map _ (f₁.s p₁.1) + Q.map _ (f₂.s p₁.2))) =
          Q.map (T₁.localizeDiv _) (Q.map _ (Q.map (ψ.localizeMap (f₁.C.g p₂.1)) (f₁.s p₂.1)) +
            Q.map _ (Q.map (ψ.localizeMap (f₂.C.g p₂.2)) (f₂.s p₂.2)))
        rw [map_add, map_add, map_add, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
            ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp]
        have hEq1 : ((T₁.localizeDiv ⟨ψ.ringHom (f₁.C.g p₂.1) * ψ.ringHom (f₂.C.g p₂.2), rfl⟩).comp
              (ψ.localizeMap (f₁.C.g p₁.1 * f₂.C.g p₁.2))).comp
                (T₂.localizeDiv ⟨f₂.C.g p₁.2, rfl⟩) =
            (T₁.localizeDiv ⟨ψ.ringHom (f₂.C.g p₁.2) *
                (ψ.ringHom (f₁.C.g p₂.1) * ψ.ringHom (f₂.C.g p₂.2)), by
              rw [map_mul]; ring⟩).comp (ψ.localizeMap (f₁.C.g p₁.1)) := by
          apply CrisHom.eq_of_comp_isAway (T₂.localizeMor (f₁.C.g p₁.1))
            (T₂.localizeMor_isAway (f₁.C.g p₁.1))
          rw [CrisHom.comp_assoc, CrisHom.comp_assoc, T₂.localizeDiv_comp, ψ.localizeMap_comp,
              ← CrisHom.comp_assoc, T₁.localizeDiv_comp, CrisHom.comp_assoc, ψ.localizeMap_comp,
              ← CrisHom.comp_assoc, T₁.localizeDiv_comp]
        have hEq2 : ((T₁.localizeDiv ⟨ψ.ringHom (f₁.C.g p₂.1) * ψ.ringHom (f₂.C.g p₂.2), rfl⟩).comp
              (ψ.localizeMap (f₁.C.g p₁.1 * f₂.C.g p₁.2))).comp
                (T₂.localizeDiv ⟨f₁.C.g p₁.1, mul_comm _ _⟩) =
            (T₁.localizeDiv ⟨ψ.ringHom (f₁.C.g p₁.1) *
                (ψ.ringHom (f₁.C.g p₂.1) * ψ.ringHom (f₂.C.g p₂.2)), by
              rw [map_mul]; ring⟩).comp (ψ.localizeMap (f₂.C.g p₁.2)) := by
          apply CrisHom.eq_of_comp_isAway (T₂.localizeMor (f₂.C.g p₁.2))
            (T₂.localizeMor_isAway (f₂.C.g p₁.2))
          rw [CrisHom.comp_assoc, CrisHom.comp_assoc, T₂.localizeDiv_comp, ψ.localizeMap_comp,
              ← CrisHom.comp_assoc, T₁.localizeDiv_comp, CrisHom.comp_assoc, ψ.localizeMap_comp,
              ← CrisHom.comp_assoc, T₁.localizeDiv_comp]
        rw [hEq1, hEq2, T₁.localizeDiv_comp_localizeDiv, T₁.localizeDiv_comp_localizeDiv,
            Q.map_comp, Q.map_comp, Q.map_comp, Q.map_comp]
        exact congrArg₂ (· + ·) ((compatPullback ψ f₁).map_eq p₁.1 p₂.1 _ _)
          ((compatPullback ψ f₂).map_eq p₁.2 p₂.2 _ _) }
  map_smul {T₁ T₂} ψ a x := Quotient.inductionOn x fun f => Quotient.sound <| by
    change ∀ (i j : Fin f.C.m),
      Q.map (T₁.localizeDiv ⟨ψ.ringHom (f.C.g j), rfl⟩)
        (Q.map (ψ.localizeMap (f.C.g i)) ((T₂.localizeMor (f.C.g i)).ringHom a • f.s i)) =
      Q.map (T₁.localizeDiv ⟨ψ.ringHom (f.C.g i), mul_comm _ _⟩)
        ((T₁.localizeMor (ψ.ringHom (f.C.g j))).ringHom (ψ.ringHom a) •
          Q.map (ψ.localizeMap (f.C.g j)) (f.s j))
    intro i j
    rw [Q.map_smul]
    have hcomp := congrArg (fun m => m.ringHom a) (ψ.localizeMap_comp (f.C.g i))
    change Q.map _ (((ψ.localizeMap (f.C.g i)).comp (T₂.localizeMor (f.C.g i))).ringHom a • _) = _
    rw [hcomp]
    exact (compatSmul (ψ.ringHom a) (compatPullback ψ f)).compat i j
  map_id T x := Quotient.inductionOn x fun f => Quotient.sound <| by
    change ∀ (i j : Fin f.C.m),
      Q.map (T.localizeDiv (g := f.C.g i) ⟨f.C.g j, rfl⟩)
        (Q.map ((CrisHom.id T).localizeMap (f.C.g i)) (f.s i)) =
      Q.map (T.localizeDiv (g := f.C.g j) ⟨f.C.g i, mul_comm _ _⟩) (f.s j)
    intro i j
    have hid : Q.map ((CrisHom.id T).localizeMap (f.C.g i)) (f.s i) = f.s i := by
      have h1 : (CrisHom.id T).localizeMap (f.C.g i) = CrisHom.id (T.localize (f.C.g i)) :=
        CrisHom.localizeMap_id T (f.C.g i)
      exact Eq.trans (congrArg (fun m => Q.map m (f.s i)) h1) (Q.map_id _ (f.s i))
    rw [hid]
    exact f.compat i j
  map_comp {T₁ T₂ T₃} ψ φ x := Quotient.inductionOn x fun f => Quotient.sound <| by
    change ∀ (i j : Fin f.C.m),
      Q.map (T₁.localizeDiv (g := ψ.ringHom (φ.ringHom (f.C.g i)))
          ⟨ψ.ringHom (φ.ringHom (f.C.g j)), rfl⟩)
        (Q.map ((ψ.comp φ).localizeMap (f.C.g i)) (f.s i)) =
      Q.map (T₁.localizeDiv (g := ψ.ringHom (φ.ringHom (f.C.g j)))
          ⟨ψ.ringHom (φ.ringHom (f.C.g i)), mul_comm _ _⟩)
        (Q.map (ψ.localizeMap (φ.ringHom (f.C.g j))) (Q.map (φ.localizeMap (f.C.g j)) (f.s j)))
    intro i j
    have hmc : Q.map ((ψ.comp φ).localizeMap (f.C.g i)) (f.s i) =
        Q.map (ψ.localizeMap (φ.ringHom (f.C.g i))) (Q.map (φ.localizeMap (f.C.g i)) (f.s i)) := by
      have h1 : (ψ.comp φ).localizeMap (f.C.g i) =
          (ψ.localizeMap (φ.ringHom (f.C.g i))).comp (φ.localizeMap (f.C.g i)) :=
        CrisHom.localizeMap_comp_map ψ φ (f.C.g i)
      exact Eq.trans (congrArg (fun m => Q.map m (f.s i)) h1) (Q.map_comp _ _ (f.s i))
    rw [hmc]
    exact (compatPullback ψ (compatPullback φ f)).compat i j

private noncomputable def plusPModUnit {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (hQ : IsCanonSeparated Q) :
    CrisPModHom Q (plusPMod Q hQ) where
  app T :=
    { toFun := fun x => Quotient.mk (compatSetoid hQ T) (constCompatFam Q T x)
      map_add' := fun x₁ x₂ => Quotient.sound <| by
        intro _ _
        change Q.map (T.localizeDiv ⟨1 * 1, rfl⟩) (Q.map (T.localizeMor 1) (x₁ + x₂)) =
          Q.map (T.localizeDiv ⟨1, mul_comm _ _⟩)
            (Q.map (T.localizeDiv ⟨1, rfl⟩) (Q.map (T.localizeMor 1) x₁) +
              Q.map (T.localizeDiv ⟨1, mul_comm _ _⟩) (Q.map (T.localizeMor 1) x₂))
        rw [map_add, map_add, map_add, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp,
            ← Q.map_comp, ← Q.map_comp, T.localizeDiv_comp, T.localizeDiv_comp_localizeDiv,
            T.localizeDiv_comp]
      map_smul' := fun a x => Quotient.sound <| by
        intro _ _
        change Q.map (T.localizeDiv ⟨1, rfl⟩) (Q.map (T.localizeMor 1) (a • x)) =
          Q.map (T.localizeDiv ⟨1, mul_comm _ _⟩)
            ((T.localizeMor 1).ringHom a • Q.map (T.localizeMor 1) x)
        rw [Q.map_smul, Q.map_smul] }
  naturality {T₁ T₂} ψ x := Quotient.sound <| by
    intro _ _
    change Q.map (T₁.localizeDiv ⟨ψ.ringHom 1, rfl⟩) (Q.map (T₁.localizeMor 1) (Q.map ψ x)) =
      Q.map (T₁.localizeDiv ⟨1, mul_comm _ _⟩)
        (Q.map (ψ.localizeMap 1) (Q.map (T₂.localizeMor 1) x))
    rw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, T₁.localizeDiv_comp]
    conv_rhs =>
      rw [CrisHom.comp_assoc, ψ.localizeMap_comp, ← CrisHom.comp_assoc, T₁.localizeDiv_comp]

/-- If `E` satisfies the sheaf condition for all `CanonCover`s, then `IsZariskiSheaf E`. -/
private lemma isZariskiSheaf_of_canon {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (E : CrisPMod k X sX)
    (hSep : IsCanonSeparated E)
    (hGlue : ∀ (T : CrisObj k X sX) (C : CanonCover T)
      (s : ∀ i : Fin C.m, E.val (T.localize (C.g i))),
      (∀ i j, E.map (T.localizeDiv ⟨C.g j, rfl⟩) (s i) =
        E.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) (s j)) →
      ∃ x : E.val T, ∀ i, E.map (T.localizeMor (C.g i)) x = s i) :
    IsZariskiSheaf E := by
  intro T C
  let CC : CanonCover T := CanonCover.ofBasicCover C
  let isoI (i : Fin C.m) : CrisHom (T.localize (C.g i)) (C.obj i) :=
    CrisHom.liftOfIsAway (C.mor i) (C.isAway i) (T.localizeMor (C.g i))
      (T.localizeMor_isAway (C.g i)).1
  let invI (i : Fin C.m) : CrisHom (C.obj i) (T.localize (C.g i)) :=
    CrisHom.liftOfIsAway (T.localizeMor (C.g i)) (T.localizeMor_isAway (C.g i)) (C.mor i)
      (C.isAway i).1
  have hiso_inv (i : Fin C.m) : (invI i).comp (isoI i) = CrisHom.id (C.obj i) := by
    apply CrisHom.eq_of_comp_isAway (C.mor i) (C.isAway i)
    rw [CrisHom.comp_assoc, CrisHom.liftOfIsAway_comp, CrisHom.liftOfIsAway_comp, CrisHom.id_comp]
  constructor
  · intro x hx
    apply hSep T CC
    intro i
    have hcomp : T.localizeMor (C.g i) = (isoI i).comp (C.mor i) :=
      (CrisHom.liftOfIsAway_comp _ _ _ _).symm
    rw [hcomp, E.map_comp, hx i, map_zero]
  · intro s hs
    let s' : ∀ i : Fin CC.m, E.val (T.localize (CC.g i)) := fun i => E.map (isoI i) (s i)
    have hs' : ∀ i j, E.map (T.localizeDiv ⟨CC.g j, rfl⟩) (s' i) =
        E.map (T.localizeDiv ⟨CC.g i, mul_comm _ _⟩) (s' j) := fun i j => by
      let O : BasicOverlap C i j :=
        { obj := T.localize (C.g i * C.g j)
          p₁ := (T.localizeDiv ⟨C.g j, rfl⟩).comp (isoI i)
          p₂ := (T.localizeDiv ⟨C.g i, mul_comm _ _⟩).comp (isoI j)
          comm := by
            change (((T.localizeDiv ⟨C.g j, rfl⟩).comp (isoI i)).comp (C.mor i)).ringHom =
              (((T.localizeDiv ⟨C.g i, mul_comm _ _⟩).comp (isoI j)).comp (C.mor j)).ringHom
            rw [CrisHom.comp_assoc, CrisHom.comp_assoc, CrisHom.liftOfIsAway_comp,
                CrisHom.liftOfIsAway_comp, T.localizeDiv_comp, T.localizeDiv_comp]
          isAway := by
            change IsAwayMap (C.g i * C.g j)
              (((T.localizeDiv ⟨C.g j, rfl⟩).comp (isoI i)).comp (C.mor i)).ringHom
            rw [CrisHom.comp_assoc, CrisHom.liftOfIsAway_comp, T.localizeDiv_comp]
            exact T.localizeMor_isAway (C.g i * C.g j) }
      have hO := hs i j O
      dsimp [O, s'] at hO ⊢
      rw [← E.map_comp, ← E.map_comp]
      exact hO
    obtain ⟨x, hx⟩ := hGlue T CC s' hs'
    refine ⟨x, fun i => ?_⟩
    have hcomp : C.mor i = (invI i).comp (T.localizeMor (C.g i)) :=
      (CrisHom.liftOfIsAway_comp _ _ _ _).symm
    rw [hcomp, E.map_comp, hx i]
    dsimp [s']
    rw [← E.map_comp, hiso_inv i, E.map_id]

private lemma plusPMod_isZariskiSheaf {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (Q : CrisPMod k X sX) (hQ : IsCanonSeparated Q) :
    IsZariskiSheaf (plusPMod Q hQ) := by
  apply isZariskiSheaf_of_canon (plusPMod Q hQ)
  · intro T C x hx
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    apply Quotient.sound
    change ∀ (j : Fin f.C.m) (_ : Fin 1), Q.map (T.localizeDiv ⟨1, rfl⟩) (f.s j) = Q.map _ 0
    intro j _
    rw [map_zero]
    let Tj := T.localize (f.C.g j * 1)
    let Cj := C.pullback (T.localizeMor (f.C.g j * 1))
    apply hQ Tj Cj
    intro i
    have hxi : compatRel Q (T.localize (C.g i)) (compatPullback (T.localizeMor (C.g i)) f)
        (compatZero Q (T.localize (C.g i))) := Quotient.exact (hx i)
    have hij := hxi j 0
    change Q.map ((T.localize (C.g i)).localizeDiv ⟨1, rfl⟩)
      (Q.map ((T.localizeMor (C.g i)).localizeMap (f.C.g j)) (f.s j)) = Q.map _ 0 at hij
    rw [map_zero] at hij
    let U₁ := (T.localize (C.g i)).localize ((T.localizeMor (C.g i)).ringHom (f.C.g j) * 1)
    let U₂ := Tj.localize (Cj.g i)
    let χ₀ : CrisHom U₂ (T.localize (C.g i)) :=
      CrisHom.liftOfIsAway (T.localizeMor (C.g i)) (T.localizeMor_isAway (C.g i))
        ((Tj.localizeMor (Cj.g i)).comp (T.localizeMor (f.C.g j * 1)))
        (Tj.localizeMor_isAway (Cj.g i)).1
    have hχ₀ : χ₀.comp (T.localizeMor (C.g i)) =
        (Tj.localizeMor (Cj.g i)).comp (T.localizeMor (f.C.g j * 1)) :=
      CrisHom.liftOfIsAway_comp _ _ _ _
    let χ : CrisHom U₂ U₁ :=
      CrisHom.liftOfIsAway ((T.localize (C.g i)).localizeMor _)
        ((T.localize (C.g i)).localizeMor_isAway _) χ₀ <| by
        rw [map_mul, map_one, mul_one]
        change IsUnit ((χ₀.comp (T.localizeMor (C.g i))).ringHom (f.C.g j))
        rw [hχ₀]
        have hu := (T.localizeMor_isAway (f.C.g j * 1)).1.map (Tj.localizeMor (Cj.g i)).ringHom
        rw [map_mul, map_mul] at hu
        exact isUnit_of_mul_isUnit_left hu
    have hχ : χ.comp ((T.localize (C.g i)).localizeMor _) = χ₀ :=
      CrisHom.liftOfIsAway_comp _ _ _ _
    have hchi_eq : (χ.comp ((T.localize (C.g i)).localizeDiv ⟨1, rfl⟩)).comp
          ((T.localizeMor (C.g i)).localizeMap (f.C.g j)) =
        (Tj.localizeMor (Cj.g i)).comp (T.localizeDiv ⟨1, rfl⟩) := by
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (f.C.g j)) (T.localizeMor_isAway (f.C.g j))
      rw [CrisHom.comp_assoc, CrisHom.localizeMap_comp, ← CrisHom.comp_assoc,
          CrisHom.comp_assoc χ, (T.localize (C.g i)).localizeDiv_comp, hχ, hχ₀,
          CrisHom.comp_assoc, T.localizeDiv_comp]
    have h0 := congrArg (Q.map χ) hij
    rw [map_zero, ← Q.map_comp, ← Q.map_comp, hchi_eq, Q.map_comp] at h0
    exact h0
  · intro T C s hs
    let fRep (i : Fin C.m) : CompatFam Q (T.localize (C.g i)) := (Quotient.exists_rep (s i)).choose
    have hfRep (i : Fin C.m) : Quotient.mk (compatSetoid hQ _) (fRep i) = s i :=
      (Quotient.exists_rep (s i)).choose_spec
    let D : ∀ i : Fin C.m, CanonCover (T.localize (C.g i)) := fun i => (fRep i).C
    obtain ⟨E, idxI, idxJ, ρ, hρ⟩ := C.compose D
    let u : ∀ l : Fin E.m, Q.val (T.localize (E.g l)) :=
      fun l => Q.map (ρ l) ((fRep (idxI l)).s (idxJ l))
    have hu_compat : ∀ l₁ l₂ : Fin E.m,
        Q.map (T.localizeDiv ⟨E.g l₂, rfl⟩) (u l₁) =
          Q.map (T.localizeDiv ⟨E.g l₁, mul_comm _ _⟩) (u l₂) := fun l₁ l₂ => by
      let i₁ := idxI l₁
      let i₂ := idxI l₂
      let j₁ := idxJ l₁
      let j₂ := idxJ l₂
      have hcompat_s : compatRel Q (T.localize (C.g i₁ * C.g i₂))
          (compatPullback (T.localizeDiv ⟨C.g i₂, rfl⟩) (fRep i₁))
          (compatPullback (T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩) (fRep i₂)) := by
        have h := hs i₁ i₂
        rw [← hfRep i₁, ← hfRep i₂] at h
        exact Quotient.exact h
      have h12 := hcompat_s j₁ j₂
      let T₁₂ := T.localize (C.g i₁ * C.g i₂)
      change Q.map (T₁₂.localizeDiv _) (Q.map ((T.localizeDiv _).localizeMap _) ((fRep i₁).s j₁)) =
        Q.map (T₁₂.localizeDiv _) (Q.map ((T.localizeDiv _).localizeMap _) ((fRep i₂).s j₂)) at h12
      let W := T₁₂.localize ((T.localizeDiv ⟨C.g i₂, rfl⟩).ringHom ((D i₁).g j₁) *
        (T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩).ringHom ((D i₂).g j₂))
      have hunit1 : IsUnit ((T.localizeMor (E.g l₁ * E.g l₂)).ringHom (C.g i₁ * C.g i₂)) := by
        have hC1 : IsUnit ((T.localizeMor (E.g l₁ * E.g l₂)).ringHom (C.g i₁)) := by
          have h_u1 : IsUnit ((T.localizeMor (E.g l₁)).ringHom (C.g i₁)) := by
            rw [← hρ l₁]
            exact (((T.localizeMor_isAway (C.g i₁)).1.map
              ((T.localize (C.g i₁)).localizeMor ((D i₁).g j₁)).ringHom).map (ρ l₁).ringHom)
          have hcomp := congrArg (fun m => m.ringHom (C.g i₁))
            (T.localizeDiv_comp (g := E.g l₁) (h := E.g l₁ * E.g l₂) ⟨E.g l₂, rfl⟩)
          rw [← hcomp]
          exact h_u1.map (T.localizeDiv ⟨E.g l₂, rfl⟩).ringHom
        have hC2 : IsUnit ((T.localizeMor (E.g l₁ * E.g l₂)).ringHom (C.g i₂)) := by
          have h_u2 : IsUnit ((T.localizeMor (E.g l₂)).ringHom (C.g i₂)) := by
            rw [← hρ l₂]
            exact (((T.localizeMor_isAway (C.g i₂)).1.map
              ((T.localize (C.g i₂)).localizeMor ((D i₂).g j₂)).ringHom).map (ρ l₂).ringHom)
          have hcomp := congrArg (fun m => m.ringHom (C.g i₂))
            (T.localizeDiv_comp (g := E.g l₂) (h := E.g l₁ * E.g l₂) ⟨E.g l₁, mul_comm _ _⟩)
          rw [← hcomp]
          exact h_u2.map (T.localizeDiv ⟨E.g l₁, mul_comm _ _⟩).ringHom
        rw [map_mul]; exact hC1.mul hC2
      let χ₀ : CrisHom (T.localize (E.g l₁ * E.g l₂)) T₁₂ :=
        CrisHom.liftOfIsAway (T.localizeMor (C.g i₁ * C.g i₂))
          (T.localizeMor_isAway (C.g i₁ * C.g i₂)) (T.localizeMor (E.g l₁ * E.g l₂)) hunit1
      have hχ₀ : χ₀.comp (T.localizeMor (C.g i₁ * C.g i₂)) = T.localizeMor (E.g l₁ * E.g l₂) :=
        CrisHom.liftOfIsAway_comp _ _ _ _
      have hunitW : IsUnit (χ₀.ringHom ((T.localizeDiv ⟨C.g i₂, rfl⟩).ringHom ((D i₁).g j₁) *
          (T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩).ringHom ((D i₂).g j₂))) := by
        rw [map_mul]
        have hL : χ₀.comp (T.localizeDiv ⟨C.g i₂, rfl⟩) =
            (T.localizeDiv ⟨E.g l₂, rfl⟩).comp
              ((ρ l₁).comp ((T.localize (C.g i₁)).localizeMor ((D i₁).g j₁))) := by
          apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i₁)) (T.localizeMor_isAway (C.g i₁))
          rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀,
              CrisHom.comp_assoc, CrisHom.comp_assoc, hρ l₁, T.localizeDiv_comp]
        have hR : χ₀.comp (T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩) =
            (T.localizeDiv ⟨E.g l₁, mul_comm _ _⟩).comp
              ((ρ l₂).comp ((T.localize (C.g i₂)).localizeMor ((D i₂).g j₂))) := by
          apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i₂)) (T.localizeMor_isAway (C.g i₂))
          rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀,
              CrisHom.comp_assoc, CrisHom.comp_assoc, hρ l₂, T.localizeDiv_comp]
        have huA : IsUnit ((χ₀.comp (T.localizeDiv ⟨C.g i₂, rfl⟩)).ringHom ((D i₁).g j₁)) := by
          rw [hL]
          exact (((T.localize (C.g i₁)).localizeMor_isAway ((D i₁).g j₁)).1.map
            (ρ l₁).ringHom).map (T.localizeDiv ⟨E.g l₂, rfl⟩).ringHom
        have huB : IsUnit ((χ₀.comp (T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩)).ringHom
            ((D i₂).g j₂)) := by
          rw [hR]
          exact (((T.localize (C.g i₂)).localizeMor_isAway ((D i₂).g j₂)).1.map
            (ρ l₂).ringHom).map (T.localizeDiv ⟨E.g l₁, mul_comm _ _⟩).ringHom
        exact huA.mul huB
      let χ : CrisHom (T.localize (E.g l₁ * E.g l₂)) W :=
        CrisHom.liftOfIsAway (T₁₂.localizeMor _) (T₁₂.localizeMor_isAway _) χ₀ hunitW
      have hχ : χ.comp (T₁₂.localizeMor _) = χ₀ := CrisHom.liftOfIsAway_comp _ _ _ _
      have hchiL :
          (χ.comp (T₁₂.localizeDiv
              ⟨(T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩).ringHom ((D i₂).g j₂), rfl⟩)).comp
            ((T.localizeDiv ⟨C.g i₂, rfl⟩).localizeMap ((D i₁).g j₁)) =
          (T.localizeDiv ⟨E.g l₂, rfl⟩).comp (ρ l₁) := by
        apply CrisHom.eq_of_comp_isAway ((T.localize (C.g i₁)).localizeMor ((D i₁).g j₁))
          ((T.localize (C.g i₁)).localizeMor_isAway ((D i₁).g j₁))
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i₁)) (T.localizeMor_isAway (C.g i₁))
        rw [CrisHom.comp_assoc, CrisHom.comp_assoc,
            ← CrisHom.comp_assoc ((T.localizeDiv _).localizeMap _), CrisHom.localizeMap_comp,
            ← CrisHom.comp_assoc, ← CrisHom.comp_assoc, CrisHom.comp_assoc χ, T₁₂.localizeDiv_comp,
            hχ, CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀,
            CrisHom.comp_assoc, CrisHom.comp_assoc, hρ l₁, T.localizeDiv_comp]
      have hchiR :
          (χ.comp (T₁₂.localizeDiv
              ⟨(T.localizeDiv ⟨C.g i₂, rfl⟩).ringHom ((D i₁).g j₁), mul_comm _ _⟩)).comp
            ((T.localizeDiv ⟨C.g i₁, mul_comm _ _⟩).localizeMap ((D i₂).g j₂)) =
          (T.localizeDiv ⟨E.g l₁, mul_comm _ _⟩).comp (ρ l₂) := by
        apply CrisHom.eq_of_comp_isAway ((T.localize (C.g i₂)).localizeMor ((D i₂).g j₂))
          ((T.localize (C.g i₂)).localizeMor_isAway ((D i₂).g j₂))
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i₂)) (T.localizeMor_isAway (C.g i₂))
        rw [CrisHom.comp_assoc, CrisHom.comp_assoc,
            ← CrisHom.comp_assoc ((T.localizeDiv _).localizeMap _), CrisHom.localizeMap_comp,
            ← CrisHom.comp_assoc, ← CrisHom.comp_assoc, CrisHom.comp_assoc χ, T₁₂.localizeDiv_comp,
            hχ, CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀,
            CrisHom.comp_assoc, CrisHom.comp_assoc, hρ l₂, T.localizeDiv_comp]
      have hEq := congrArg (Q.map χ) h12
      rw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, hchiL, hchiR,
          Q.map_comp, Q.map_comp] at hEq
      exact hEq
    let fGlued : CompatFam Q T := ⟨E, u, hu_compat⟩
    refine ⟨Quotient.mk (compatSetoid hQ T) fGlued, fun i => ?_⟩
    rw [← hfRep i]
    apply Quotient.sound
    change ∀ (l : Fin E.m) (j : Fin (D i).m), _
    intro l j
    let Ti := T.localize (C.g i)
    change Q.map (Ti.localizeDiv _) (Q.map ((T.localizeMor (C.g i)).localizeMap (E.g l)) (u l)) =
      Q.map (Ti.localizeDiv _) ((fRep i).s j)
    let i' := idxI l
    let j' := idxJ l
    have hcompat_s : compatRel Q (T.localize (C.g i' * C.g i))
        (compatPullback (T.localizeDiv ⟨C.g i, rfl⟩) (fRep i'))
        (compatPullback (T.localizeDiv ⟨C.g i', mul_comm _ _⟩) (fRep i)) := by
      have h := hs i' i
      rw [← hfRep i', ← hfRep i] at h
      exact Quotient.exact h
    have h12 := hcompat_s j' j
    let T₁₂ := T.localize (C.g i' * C.g i)
    change Q.map (T₁₂.localizeDiv _) (Q.map ((T.localizeDiv _).localizeMap _) ((fRep i').s j')) =
      Q.map (T₁₂.localizeDiv _) (Q.map ((T.localizeDiv _).localizeMap _) ((fRep i).s j)) at h12
    let gV : Ti.A := (T.localizeMor (C.g i)).ringHom (E.g l) * (D i).g j
    let V := Ti.localize gV
    let W := T₁₂.localize ((T.localizeDiv ⟨C.g i, rfl⟩).ringHom ((D i').g j') *
      (T.localizeDiv ⟨C.g i', mul_comm _ _⟩).ringHom ((D i).g j))
    have hunit1 : IsUnit (((Ti.localizeMor gV).comp (T.localizeMor (C.g i))).ringHom
        (C.g i' * C.g i)) := by
      rw [map_mul]
      have hu2 := (T.localizeMor_isAway (C.g i)).1.map (Ti.localizeMor gV).ringHom
      have huE : IsUnit ((Ti.localizeMor gV).ringHom
          ((T.localizeMor (C.g i)).ringHom (E.g l))) := by
        have hu := (Ti.localizeMor_isAway gV).1
        rw [map_mul] at hu; exact isUnit_of_mul_isUnit_left hu
      have hC' : IsUnit ((T.localizeMor (E.g l)).ringHom (C.g i')) := by
        rw [← hρ l]
        exact ((T.localizeMor_isAway (C.g i')).1.map
          ((T.localize (C.g i')).localizeMor ((D i').g j')).ringHom).map (ρ l).ringHom
      let σ : CrisHom V (T.localize (E.g l)) :=
        CrisHom.liftOfIsAway (T.localizeMor (E.g l)) (T.localizeMor_isAway (E.g l))
          ((Ti.localizeMor gV).comp (T.localizeMor (C.g i))) huE
      have hcomp := congrArg (fun m => m.ringHom (C.g i')) (CrisHom.liftOfIsAway_comp
        (T.localizeMor (E.g l)) (T.localizeMor_isAway (E.g l))
        ((Ti.localizeMor gV).comp (T.localizeMor (C.g i))) huE)
      have hu1 : IsUnit (((Ti.localizeMor gV).comp (T.localizeMor (C.g i))).ringHom (C.g i')) := by
        rw [← hcomp]; exact hC'.map σ.ringHom
      exact hu1.mul hu2
    let χ₀ : CrisHom V T₁₂ :=
      CrisHom.liftOfIsAway (T.localizeMor (C.g i' * C.g i))
        (T.localizeMor_isAway (C.g i' * C.g i))
        ((Ti.localizeMor gV).comp (T.localizeMor (C.g i))) hunit1
    have hχ₀ : χ₀.comp (T.localizeMor (C.g i' * C.g i)) =
        (Ti.localizeMor gV).comp (T.localizeMor (C.g i)) :=
      CrisHom.liftOfIsAway_comp _ _ _ _
    have hunitW : IsUnit (χ₀.ringHom ((T.localizeDiv ⟨C.g i, rfl⟩).ringHom ((D i').g j') *
        (T.localizeDiv ⟨C.g i', mul_comm _ _⟩).ringHom ((D i).g j))) := by
      rw [map_mul]
      have hL : χ₀.comp (T.localizeDiv ⟨C.g i, rfl⟩) =
          ((Ti.localizeDiv ⟨(D i).g j, rfl⟩).comp
            ((T.localizeMor (C.g i)).localizeMap (E.g l))).comp
            ((ρ l).comp ((T.localize (C.g i')).localizeMor ((D i').g j'))) := by
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i')) (T.localizeMor_isAway (C.g i'))
        rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀,
            CrisHom.comp_assoc, CrisHom.comp_assoc, CrisHom.comp_assoc, hρ l,
            CrisHom.localizeMap_comp, ← CrisHom.comp_assoc, Ti.localizeDiv_comp]
      have hR : χ₀.comp (T.localizeDiv ⟨C.g i', mul_comm _ _⟩) = Ti.localizeMor gV := by
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i)) (T.localizeMor_isAway (C.g i))
        rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀]
      have huA : IsUnit ((χ₀.comp (T.localizeDiv ⟨C.g i, rfl⟩)).ringHom ((D i').g j')) := by
        rw [hL]
        exact (((T.localize (C.g i')).localizeMor_isAway ((D i').g j')).1.map
          (ρ l).ringHom).map
          ((Ti.localizeDiv ⟨(D i).g j, rfl⟩).comp
            ((T.localizeMor (C.g i)).localizeMap (E.g l))).ringHom
      have huB : IsUnit ((χ₀.comp (T.localizeDiv ⟨C.g i', mul_comm _ _⟩)).ringHom ((D i).g j)) := by
        rw [hR]
        have hu := (Ti.localizeMor_isAway gV).1
        rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu
      exact huA.mul huB
    let χ : CrisHom V W :=
      CrisHom.liftOfIsAway (T₁₂.localizeMor _) (T₁₂.localizeMor_isAway _) χ₀ hunitW
    have hχ : χ.comp (T₁₂.localizeMor _) = χ₀ := CrisHom.liftOfIsAway_comp _ _ _ _
    have hchiL :
        (χ.comp (T₁₂.localizeDiv
            ⟨(T.localizeDiv ⟨C.g i', mul_comm _ _⟩).ringHom ((D i).g j), rfl⟩)).comp
          ((T.localizeDiv ⟨C.g i, rfl⟩).localizeMap ((D i').g j')) =
        (Ti.localizeDiv ⟨(D i).g j, rfl⟩).comp
          (((T.localizeMor (C.g i)).localizeMap (E.g l)).comp (ρ l)) := by
      apply CrisHom.eq_of_comp_isAway ((T.localize (C.g i')).localizeMor ((D i').g j'))
        ((T.localize (C.g i')).localizeMor_isAway ((D i').g j'))
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i')) (T.localizeMor_isAway (C.g i'))
      rw [CrisHom.comp_assoc, CrisHom.comp_assoc,
          ← CrisHom.comp_assoc ((T.localizeDiv _).localizeMap _), CrisHom.localizeMap_comp,
          ← CrisHom.comp_assoc, ← CrisHom.comp_assoc, CrisHom.comp_assoc χ, T₁₂.localizeDiv_comp,
          hχ, CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀,
          CrisHom.comp_assoc, CrisHom.comp_assoc, CrisHom.comp_assoc, hρ l,
          CrisHom.localizeMap_comp, ← CrisHom.comp_assoc, Ti.localizeDiv_comp]
    have hchiR :
        (χ.comp (T₁₂.localizeDiv
            ⟨(T.localizeDiv ⟨C.g i, rfl⟩).ringHom ((D i').g j'), mul_comm _ _⟩)).comp
          ((T.localizeDiv ⟨C.g i', mul_comm _ _⟩).localizeMap ((D i).g j)) =
        Ti.localizeDiv ⟨(T.localizeMor (C.g i)).ringHom (E.g l), mul_comm _ _⟩ := by
      apply CrisHom.eq_of_comp_isAway (Ti.localizeMor ((D i).g j))
        (Ti.localizeMor_isAway ((D i).g j))
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i)) (T.localizeMor_isAway (C.g i))
      rw [CrisHom.comp_assoc, CrisHom.comp_assoc,
          ← CrisHom.comp_assoc ((T.localizeDiv _).localizeMap _), CrisHom.localizeMap_comp,
          ← CrisHom.comp_assoc, ← CrisHom.comp_assoc, CrisHom.comp_assoc χ, T₁₂.localizeDiv_comp,
          hχ, CrisHom.comp_assoc, T.localizeDiv_comp, hχ₀, Ti.localizeDiv_comp]
    have hEq := congrArg (Q.map χ) h12
    rw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, hchiL, hchiR,
        Q.map_comp, Q.map_comp] at hEq
    exact hEq

/-- Universal property of 2-step sheafification `plusPMod (sepPMod P)`. -/
private noncomputable abbrev sheafifyPMod {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX) : CrisPMod k X sX :=
  plusPMod (sepPMod P) (sepPMod_isSeparated P)

private noncomputable def sheafifyUnit {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX) :
    CrisPModHom P (sheafifyPMod P) :=
  (sepPModUnit P).comp (plusPModUnit (sepPMod P) (sepPMod_isSeparated P))

private lemma sheafify_map_localizeMor_eq {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX)
    {T : CrisObj k X sX} (f : CompatFam (sepPMod P) T) (i : Fin f.C.m)
    {y : P.val (T.localize (f.C.g i))} (hy : Submodule.Quotient.mk y = f.s i) :
    (sheafifyPMod P).map (T.localizeMor (f.C.g i))
        (Quotient.mk (compatSetoid (sepPMod_isSeparated P) T) f) =
      (sheafifyUnit P).app (T.localize (f.C.g i)) y := by
  let Q := sepPMod P
  let hQ := sepPMod_isSeparated P
  change Quotient.mk (compatSetoid hQ (T.localize (f.C.g i)))
      (compatPullback (T.localizeMor (f.C.g i)) f) =
    Quotient.mk (compatSetoid hQ (T.localize (f.C.g i)))
      (constCompatFam Q (T.localize (f.C.g i)) (Submodule.Quotient.mk y))
  rw [hy]
  apply Quotient.sound
  change ∀ (j : Fin f.C.m) (_ : Fin 1), _
  intro j _
  let Ti := T.localize (f.C.g i)
  let gJ : Ti.A := (T.localizeMor (f.C.g i)).ringHom (f.C.g j) * 1
  change Q.map (Ti.localizeDiv ⟨1, rfl⟩)
      (Q.map ((T.localizeMor (f.C.g i)).localizeMap (f.C.g j)) (f.s j)) =
    Q.map (Ti.localizeDiv _) (Q.map (Ti.localizeMor 1) (f.s i))
  let χ : CrisHom (Ti.localize gJ) (T.localize (f.C.g j * f.C.g i)) :=
    CrisHom.liftOfIsAway (T.localizeMor (f.C.g j * f.C.g i))
      (T.localizeMor_isAway (f.C.g j * f.C.g i))
      ((Ti.localizeMor gJ).comp (T.localizeMor (f.C.g i))) <| by
      rw [map_mul]
      have hu1 : IsUnit ((Ti.localizeMor gJ).ringHom
          ((T.localizeMor (f.C.g i)).ringHom (f.C.g j))) := by
        have hu := (Ti.localizeMor_isAway gJ).1
        dsimp only [gJ] at hu
        rw [map_mul] at hu
        exact isUnit_of_mul_isUnit_left hu
      have hu2 := (T.localizeMor_isAway (f.C.g i)).1.map (Ti.localizeMor gJ).ringHom
      exact hu1.mul hu2
  have hχ : χ.comp (T.localizeMor (f.C.g j * f.C.g i)) =
      (Ti.localizeMor gJ).comp (T.localizeMor (f.C.g i)) := CrisHom.liftOfIsAway_comp _ _ _ _
  have h1 : (Ti.localizeDiv ⟨1, rfl⟩).comp ((T.localizeMor (f.C.g i)).localizeMap (f.C.g j)) =
      χ.comp (T.localizeDiv ⟨f.C.g i, rfl⟩) := by
    apply CrisHom.eq_of_comp_isAway (T.localizeMor (f.C.g j)) (T.localizeMor_isAway (f.C.g j))
    rw [CrisHom.comp_assoc, CrisHom.localizeMap_comp, ← CrisHom.comp_assoc, Ti.localizeDiv_comp,
        CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
  have h2 : (Ti.localizeDiv ⟨(T.localizeMor (f.C.g i)).ringHom (f.C.g j), mul_comm _ _⟩).comp
        (Ti.localizeMor 1) = χ.comp (T.localizeDiv ⟨f.C.g j, mul_comm _ _⟩) := by
    apply CrisHom.eq_of_comp_isAway (T.localizeMor (f.C.g i)) (T.localizeMor_isAway (f.C.g i))
    rw [Ti.localizeDiv_comp, CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
  rw [← Q.map_comp, ← Q.map_comp, h1, h2, Q.map_comp, Q.map_comp, f.compat j i]

private lemma sheafifyPMod_eq_of_unit {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (P : CrisPMod k X sX)
    (T : CrisObj k X sX) (z : (sheafifyPMod P).val T) :
    ∃ (C : CanonCover T) (u : ∀ i : Fin C.m, P.val (T.localize (C.g i))),
      ∀ i : Fin C.m, (sheafifyPMod P).map (T.localizeMor (C.g i)) z =
        (sheafifyUnit P).app (T.localize (C.g i)) (u i) := by
  obtain ⟨fm, rfl⟩ := Quotient.exists_rep z
  refine ⟨fm.C, fun i => (Submodule.Quotient.mk_surjective (sepSubmodule P _) (fm.s i)).choose,
    fun i => sheafify_map_localizeMor_eq P fm i
      (Submodule.Quotient.mk_surjective (sepSubmodule P _) (fm.s i)).choose_spec⟩

private lemma sheafify_universal {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (P G : CrisPMod k X sX) (hG : IsZariskiSheaf G) :
    Function.Bijective (fun ψ : CrisPModHom (sheafifyPMod P) G => (sheafifyUnit P).comp ψ) := by
  let Q := sepPMod P
  have hQ : IsCanonSeparated Q := sepPMod_isSeparated P
  constructor
  · intro ψ₁ ψ₂ h
    apply CrisPModHom.ext
    intro T x
    obtain ⟨f, hf⟩ := Quotient.exists_rep x
    let mkP (g : CompatFam Q T) : (sheafifyPMod P).val T := Quotient.mk (compatSetoid hQ T) g
    have hxf : x = mkP f := hf.symm
    rw [hxf]
    apply sub_eq_zero.mp
    apply (hG T f.C.toBasicCover).1
    intro i
    rw [map_sub, ← ψ₁.naturality, ← ψ₂.naturality]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (sepSubmodule P _) (f.s i)
    rw [sheafify_map_localizeMor_eq P f i hy]
    exact sub_eq_zero.mpr (congrArg (fun m => m.app (T.localize (f.C.g i)) y) h)
  · intro η
    let ηQ : CrisPModHom Q G :=
      { app := fun T => (sepSubmodule P T).liftQ (η.app T) (by
          rintro x ⟨C, hC⟩
          change η.app T x = 0
          apply (hG T C.toBasicCover).1
          intro i
          rw [← η.naturality, hC i, map_zero])
        naturality := fun {T₁ T₂} φ x => by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          exact η.naturality φ y }
    have hglue_ex : ∀ (T : CrisObj k X sX) (f : CompatFam Q T),
        ∃ y : G.val T, ∀ i : Fin f.C.m, G.map (T.localizeMor (f.C.g i)) y =
          ηQ.app (T.localize (f.C.g i)) (f.s i) := fun T f => by
      apply (hG T f.C.toBasicCover).2 (fun i => ηQ.app (T.localize (f.C.g i)) (f.s i))
      intro i j O
      let χ : CrisHom O.obj (T.localize (f.C.g i * f.C.g j)) :=
        CrisHom.liftOfIsAway (T.localizeMor (f.C.g i * f.C.g j))
          (T.localizeMor_isAway (f.C.g i * f.C.g j)) (O.p₁.comp (T.localizeMor (f.C.g i)))
          O.isAway.1
      have hχ : χ.comp (T.localizeMor (f.C.g i * f.C.g j)) = O.p₁.comp (T.localizeMor (f.C.g i)) :=
        CrisHom.liftOfIsAway_comp _ _ _ _
      have h1 : O.p₁ = χ.comp (T.localizeDiv ⟨f.C.g j, rfl⟩) := by
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (f.C.g i)) (T.localizeMor_isAway (f.C.g i))
        rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
      have h2 : O.p₂ = χ.comp (T.localizeDiv ⟨f.C.g i, mul_comm _ _⟩) := by
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (f.C.g j)) (T.localizeMor_isAway (f.C.g j))
        rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
        exact (CrisHomOver.ext O.comm).symm
      rw [h1, h2, G.map_comp, G.map_comp, ← ηQ.naturality, ← ηQ.naturality,
          ← ηQ.naturality, ← ηQ.naturality, f.compat i j]
    let glueVal (T : CrisObj k X sX) (f : CompatFam Q T) : G.val T := (hglue_ex T f).choose
    have hglueVal (T : CrisObj k X sX) (f : CompatFam Q T) (i : Fin f.C.m) :
        G.map (T.localizeMor (f.C.g i)) (glueVal T f) = ηQ.app (T.localize (f.C.g i)) (f.s i) :=
      (hglue_ex T f).choose_spec i
    have hglue_rel : ∀ (T : CrisObj k X sX) {f₁ f₂ : CompatFam Q T},
        compatRel Q T f₁ f₂ → glueVal T f₁ = glueVal T f₂ := fun T {f₁ f₂} h => by
      apply sub_eq_zero.mp
      apply (hG T (f₁.C.refine f₂.C).toBasicCover).1
      intro l
      let p := finProdFinEquiv.symm l
      rw [map_sub]
      dsimp only [CanonCover.toBasicCover]
      have hL : T.localizeMor ((f₁.C.refine f₂.C).g l) =
          (T.localizeDiv ⟨f₂.C.g p.2, rfl⟩).comp (T.localizeMor (f₁.C.g p.1)) :=
        (T.localizeDiv_comp _).symm
      have hR : T.localizeMor ((f₁.C.refine f₂.C).g l) =
          (T.localizeDiv ⟨f₁.C.g p.1, mul_comm _ _⟩).comp (T.localizeMor (f₂.C.g p.2)) :=
        (T.localizeDiv_comp _).symm
      rw [hL, G.map_comp, hglueVal T f₁ p.1, ← hL, hR, G.map_comp, hglueVal T f₂ p.2,
          ← ηQ.naturality, ← ηQ.naturality, h p.1 p.2, sub_self]
    let ψ : CrisPModHom (sheafifyPMod P) G :=
      { app := fun T =>
          { toFun := Quotient.lift (glueVal T) (fun _ _ h => hglue_rel T h)
            map_add' := fun x₁ x₂ => Quotient.inductionOn₂ x₁ x₂ fun f₁ f₂ => by
              apply sub_eq_zero.mp
              apply (hG T (f₁.C.refine f₂.C).toBasicCover).1
              intro l
              let p := finProdFinEquiv.symm l
              change G.map (T.localizeMor ((f₁.C.refine f₂.C).g l))
                (glueVal T (compatAdd f₁ f₂) - (glueVal T f₁ + glueVal T f₂)) = 0
              rw [map_sub, map_add, hglueVal T (compatAdd f₁ f₂) l]
              change ηQ.app _ (Q.map _ (f₁.s p.1) + Q.map _ (f₂.s p.2)) - _ = 0
              rw [map_add, ηQ.naturality, ηQ.naturality]
              have hL : T.localizeMor ((f₁.C.refine f₂.C).g l) =
                  (T.localizeDiv ⟨f₂.C.g p.2, rfl⟩).comp (T.localizeMor (f₁.C.g p.1)) :=
                (T.localizeDiv_comp _).symm
              have hR : T.localizeMor ((f₁.C.refine f₂.C).g l) =
                  (T.localizeDiv ⟨f₁.C.g p.1, mul_comm _ _⟩).comp (T.localizeMor (f₂.C.g p.2)) :=
                (T.localizeDiv_comp _).symm
              rw [hL, G.map_comp, hglueVal T f₁ p.1, ← hL, hR, G.map_comp, hglueVal T f₂ p.2,
                  sub_self]
            map_smul' := fun a x => Quotient.inductionOn x fun f => by
              apply sub_eq_zero.mp
              apply (hG T f.C.toBasicCover).1
              intro i
              change G.map (T.localizeMor (f.C.g i))
                (glueVal T (compatSmul a f) - a • glueVal T f) = 0
              rw [map_sub, G.map_smul, hglueVal T (compatSmul a f) i, hglueVal T f i]
              change ηQ.app _ ((T.localizeMor (f.C.g i)).ringHom a • f.s i) - _ = 0
              rw [map_smul, sub_self] }
        naturality := fun {T₁ T₂} φ x => Quotient.inductionOn x fun f => by
          apply sub_eq_zero.mp
          apply (hG T₁ (f.C.pullback φ).toBasicCover).1
          intro i
          change G.map (T₁.localizeMor (φ.ringHom (f.C.g i)))
            (glueVal T₁ (compatPullback φ f) - G.map φ (glueVal T₂ f)) = 0
          rw [map_sub, hglueVal T₁ (compatPullback φ f) i, ← G.map_comp, ← φ.localizeMap_comp,
              G.map_comp, hglueVal T₂ f i]
          change ηQ.app _ (Q.map (φ.localizeMap (f.C.g i)) (f.s i)) - _ = 0
          rw [ηQ.naturality, sub_self] }
    refine ⟨ψ, ?_⟩
    apply CrisPModHom.ext
    intro T x
    apply sub_eq_zero.mp
    apply (hG T (⟨1, fun _ => 1, ⟨fun _ => 1, by simp⟩⟩ : CanonCover T).toBasicCover).1
    intro i
    change G.map (T.localizeMor 1) (ψ.app T ((sheafifyUnit P).app T x) - η.app T x) = 0
    rw [map_sub]
    let f0 : CompatFam Q T := constCompatFam Q T ((sepPModUnit P).app T x)
    have hEq := hglueVal T f0 i
    change G.map (T.localizeMor (f0.C.g i)) (glueVal T f0) -
      G.map (T.localizeMor (f0.C.g i)) (η.app T x) = 0
    rw [hEq]
    change ηQ.app (T.localize 1) (Q.map (T.localizeMor 1) ((sepPModUnit P).app T x)) -
      G.map (T.localizeMor 1) (η.app T x) = 0
    rw [ηQ.naturality]
    change G.map (T.localizeMor 1) (η.app T x) - G.map (T.localizeMor 1) (η.app T x) = 0
    exact sub_self _

/-- Canonical crystalline pullback `f^* E` for ANY morphism `f : X ⟶ Y` and ANY
`E : CrisPMod k Y sY`. -/
private noncomputable abbrev pullback {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) : CrisPMod k X sX :=
  sheafifyPMod (prePullback sX f E)

private noncomputable def pullbackUnit {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) :
    CrisPModHom E (pushforward sY f (pullback sX f E)) :=
  (prePullbackUnit sX f E).comp (pushforwardMap sY f (sheafifyUnit (prePullback sX f E)))

private lemma pullbackUnit_apply {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) {T : CrisObj k X sX} {T' : CrisObj k Y sY}
    (φ : CrisHomOver f T T') (x : E.val T') :
    ((pullbackUnit sX f E).app T' x).1 T φ =
      (sheafifyUnit (prePullback sX f E)).app T (prePullbackMk sX f E T φ 1 x) := rfl

private lemma pullback_isPullbackWith {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} (sX : X ⟶ Spec (.of k)) {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) :
    IsPullbackWith f E (pullback sX f E) (pullbackUnit sX f E) := by
  refine ⟨plusPMod_isZariskiSheaf (sepPMod (prePullback sX f E)) (sepPMod_isSeparated _), ?_⟩
  intro G hG
  have h1 := prePullback_universal sX f E G
  have h2 := sheafify_universal (prePullback sX f E) G hG
  have hcomp : (fun ψ : CrisPModHom (pullback sX f E) G =>
        (pullbackUnit sX f E).comp (pushforwardMap sY f ψ)) =
      (fun χ : CrisPModHom (prePullback sX f E) G =>
        (prePullbackUnit sX f E).comp (pushforwardMap sY f χ)) ∘
      (fun ψ : CrisPModHom (pullback sX f E) G => (sheafifyUnit (prePullback sX f E)).comp ψ) := by
    funext ψ
    apply CrisPModHom.ext
    intro T' x
    rfl
  rw [hcomp]
  exact h1.comp h2

/-! ### Section 5: Part 1 — Exactness of `f^*` on quasi-coherent crystals -/

private noncomputable def locDivHom {A : Type} [CommRing A] {g h : A} (hdvd : g ∣ h) :
    Localization.Away g →+* Localization.Away h :=
  IsLocalization.Away.lift (S := Localization.Away g)
    (g := algebraMap A (Localization.Away h)) g <| by
    obtain ⟨c, rfl⟩ := hdvd
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g * c)) (g * c)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu

private lemma locDivHom_algebraMap {A : Type} [CommRing A] {g h : A} (hdvd : g ∣ h) (a : A) :
    locDivHom hdvd (algebraMap A (Localization.Away g) a) =
      algebraMap A (Localization.Away h) a := by
  unfold locDivHom
  exact IsLocalization.Away.lift_eq (S := Localization.Away g) g _ a

private noncomputable def locDivAlg {A : Type} [CommRing A] {g h : A} (hdvd : g ∣ h) :
    Localization.Away g →ₗ[A] Localization.Away h where
  toFun := locDivHom hdvd
  map_add' := map_add _
  map_smul' a x := by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, locDivHom_algebraMap]

private lemma locDivHom_eq_localizeDiv {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) {g h : T.A} (hdvd : g ∣ h)
    (b : Localization.Away g) :
    locDivHom hdvd b = (T.localizeDiv hdvd).ringHom b := by
  obtain ⟨c, n, hn⟩ := (isAwayMap_localizationAway g).2.1 b
  have hu : IsUnit ((T.localizeMor h).ringHom (g ^ n)) := by
    rw [← T.localizeDiv_ringHom_localizeMor hdvd, map_pow]
    exact ((T.localizeMor_isAway g).1.pow n).map (T.localizeDiv hdvd).ringHom
  apply hu.mul_right_cancel
  let b' : (T.localize g).A := b
  have hL : locDivHom hdvd b * algebraMap T.A (Localization.Away h) (g ^ n) =
      algebraMap T.A (Localization.Away h) c := by
    rw [← locDivHom_algebraMap hdvd (g ^ n), ← map_mul, hn, locDivHom_algebraMap]
  have hR : (T.localizeDiv hdvd).ringHom b' * (T.localizeMor h).ringHom (g ^ n) =
      (T.localizeMor h).ringHom c := by
    rw [← T.localizeDiv_ringHom_localizeMor hdvd, ← map_mul (T.localizeDiv hdvd).ringHom]
    have hn' : b' * (T.localizeMor g).ringHom (g ^ n) = (T.localizeMor g).ringHom c := hn
    rw [hn', T.localizeDiv_ringHom_localizeMor hdvd]
  exact hL.trans hR.symm

private lemma algMap_tmul_eq {A : Type} [CommRing A] {M : Type 1} [AddCommGroup M] [Module A M]
    (g a : A) (x : M) :
    (algebraMap A (Localization.Away g) a) ⊗ₜ[A] x = (1 : Localization.Away g) ⊗ₜ[A] (a • x) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

private noncomputable def toAlgTmul (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (b : B) (m : M) :
    (let _ : Algebra A B := (algebraMap A B).toAlgebra; B ⊗[A] M) :=
  let _ : Algebra A B := (algebraMap A B).toAlgebra
  b ⊗ₜ[A] m

private lemma toAlgTmul_add_right (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (b : B) (m₁ m₂ : M) :
    toAlgTmul A b (m₁ + m₂) = toAlgTmul A b m₁ + toAlgTmul A b m₂ := by
  let _ : Algebra A B := (algebraMap A B).toAlgebra
  exact TensorProduct.tmul_add b m₁ m₂

private lemma toAlgTmul_add_left (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (b₁ b₂ : B) (m : M) :
    toAlgTmul A (b₁ + b₂) m = toAlgTmul A b₁ m + toAlgTmul A b₂ m := by
  let _ : Algebra A B := (algebraMap A B).toAlgebra
  exact TensorProduct.add_tmul b₁ b₂ m

private lemma toAlgTmul_smul_right (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (a : A) (b : B) (m : M) :
    toAlgTmul A b (a • m) = a • toAlgTmul A b m := by
  let _ : Algebra A B := (algebraMap A B).toAlgebra
  rw [toAlgTmul, toAlgTmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]

private lemma toAlgTmul_smul_left (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (a : A) (b : B) (m : M) :
    toAlgTmul A (a • b) m = a • toAlgTmul A b m := by
  rw [Algebra.smul_def]
  let _ : Algebra A B := (algebraMap A B).toAlgebra
  exact (TensorProduct.smul_tmul' a b m).symm

private noncomputable def stdAlgTmul (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (b : B) (m : M) :
    B ⊗[A] M := b ⊗ₜ[A] m

private lemma stdAlgTmul_add_right (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (b : B) (m₁ m₂ : M) :
    stdAlgTmul A b (m₁ + m₂) = stdAlgTmul A b m₁ + stdAlgTmul A b m₂ :=
  TensorProduct.tmul_add b m₁ m₂

private lemma stdAlgTmul_add_left (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (b₁ b₂ : B) (m : M) :
    stdAlgTmul A (b₁ + b₂) m = stdAlgTmul A b₁ m + stdAlgTmul A b₂ m :=
  TensorProduct.add_tmul b₁ b₂ m

private lemma stdAlgTmul_smul_right (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (a : A) (b : B) (m : M) :
    stdAlgTmul A b (a • m) = a • stdAlgTmul A b m := by
  rw [stdAlgTmul, stdAlgTmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]

private lemma stdAlgTmul_smul_left (A : Type) {B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {M : Type 1} [AddCommGroup M] [Module A M] (a : A) (b : B) (m : M) :
    stdAlgTmul A (algebraMap A B a * b) m = a • stdAlgTmul A b m := by
  rw [stdAlgTmul, stdAlgTmul, ← Algebra.smul_def, TensorProduct.smul_tmul']

/-- Canonical `A`-linear equivalence identifying `B ⊗[A] M` under `[Algebra A B]` with
`B ⊗[A] M` under `(algebraMap A B).toAlgebra`. -/
private noncomputable def algToToAlgebraFwd {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (M : Type 1) [AddCommGroup M] [Module A M] :
    B ⊗[A] M →ₗ[A] (let _ : Algebra A B := (algebraMap A B).toAlgebra; B ⊗[A] M) :=
  TensorProduct.lift
    { toFun := fun b : B =>
        { toFun := fun m : M => toAlgTmul A b m
          map_add' := fun m₁ m₂ => toAlgTmul_add_right A b m₁ m₂
          map_smul' := fun a m => toAlgTmul_smul_right A a b m }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m => toAlgTmul_add_left A b₁ b₂ m
      map_smul' := fun a b => LinearMap.ext fun m => toAlgTmul_smul_left A a b m }

private noncomputable def algToToAlgebraBwd {A B : Type} [CommRing A] [CommRing B]
    [inst : Algebra A B] (M : Type 1) [AddCommGroup M] [Module A M] :
    (let _ : Algebra A B := (algebraMap A B).toAlgebra; B ⊗[A] M) →ₗ[A] B ⊗[A] M :=
  let _ : Algebra A B := (algebraMap A B).toAlgebra
  TensorProduct.lift
    { toFun := fun b : B =>
        { toFun := fun m : M => @stdAlgTmul A B _ _ inst M _ _ b m
          map_add' := fun m₁ m₂ => @stdAlgTmul_add_right A B _ _ inst M _ _ b m₁ m₂
          map_smul' := fun a m => @stdAlgTmul_smul_right A B _ _ inst M _ _ a b m }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m =>
        @stdAlgTmul_add_left A B _ _ inst M _ _ b₁ b₂ m
      map_smul' := fun a b => LinearMap.ext fun m =>
        @stdAlgTmul_smul_left A B _ _ inst M _ _ a b m }

private noncomputable def algToToAlgebraEquiv {A B : Type} [CommRing A] [CommRing B]
    [inst : Algebra A B] (M : Type 1) [AddCommGroup M] [Module A M] :
    B ⊗[A] M ≃ₗ[A] (let _ : Algebra A B := (algebraMap A B).toAlgebra; B ⊗[A] M) :=
  { toLinearMap := algToToAlgebraFwd M
    invFun := algToToAlgebraBwd M
    left_inv := fun t => by
      change algToToAlgebraBwd M (algToToAlgebraFwd M t) = t
      refine TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
        (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
    right_inv := fun t => by
      let fwd := algToToAlgebraFwd (A := A) (B := B) M
      let bwd := algToToAlgebraBwd (A := A) (B := B) M
      let _ : Algebra A B := (algebraMap A B).toAlgebra
      change fwd (bwd t) = t
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
        (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂]) }

private lemma exists_pow_smul_eq_zero_of_tmul_eq_zero_alg {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {g : A} (hφ : IsAwayMap g (algebraMap A B)) {V : Type 1}
    [AddCommGroup V] [Module A V] (u : V) (hu : (1 : B) ⊗ₜ[A] u = 0) :
    ∃ M : ℕ, g ^ M • u = 0 := by
  have hu' : let _ : Algebra A B := (algebraMap A B).toAlgebra; (1 : B) ⊗ₜ[A] u = 0 := by
    have h0 : algToToAlgebraFwd V ((1 : B) ⊗ₜ[A] u) = 0 := by rw [hu, map_zero]
    exact h0
  exact exists_pow_smul_eq_zero_of_tmul_eq_zero hφ u hu'

private def locToAway {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g : T.A) : (T.localize g).A → Localization.Away g := id

private def awayToLoc {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g : T.A) : Localization.Away g → (T.localize g).A := id

private lemma awayToLoc_one {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) (g : T.A) : awayToLoc T g 1 = 1 := rfl

private lemma locToAway_awayToLoc {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (b : Localization.Away g) :
    locToAway T g (awayToLoc T g b) = b := rfl

private lemma awayToLoc_locToAway {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (b : (T.localize g).A) :
    awayToLoc T g (locToAway T g b) = b := rfl

private noncomputable def stdLocTmul {A : Type} [CommRing A] (g : A) {M : Type 1}
    [AddCommGroup M] [Module A M] (b : Localization.Away g) (m : M) :
    Localization.Away g ⊗[A] M := b ⊗ₜ[A] m

private lemma stdLocTmul_add_right {A : Type} [CommRing A] (g : A) {M : Type 1}
    [AddCommGroup M] [Module A M] (b : Localization.Away g) (m₁ m₂ : M) :
    stdLocTmul g b (m₁ + m₂) = stdLocTmul g b m₁ + stdLocTmul g b m₂ :=
  TensorProduct.tmul_add b m₁ m₂

private lemma stdLocTmul_add_left {A : Type} [CommRing A] (g : A) {M : Type 1}
    [AddCommGroup M] [Module A M] (b₁ b₂ : Localization.Away g) (m : M) :
    stdLocTmul g (b₁ + b₂) m = stdLocTmul g b₁ m + stdLocTmul g b₂ m :=
  TensorProduct.add_tmul b₁ b₂ m

private lemma stdLocTmul_smul_right {A : Type} [CommRing A] (g : A) {M : Type 1}
    [AddCommGroup M] [Module A M] (a : A) (b : Localization.Away g) (m : M) :
    stdLocTmul g b (a • m) = a • stdLocTmul g b m := by
  rw [stdLocTmul, stdLocTmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]

private lemma stdLocTmul_smul_left {A : Type} [CommRing A] (g : A) {M : Type 1}
    [AddCommGroup M] [Module A M] (a : A) (b : Localization.Away g) (m : M) :
    stdLocTmul g (algebraMap A (Localization.Away g) a * b) m = a • stdLocTmul g b m := by
  rw [stdLocTmul, stdLocTmul, ← Algebra.smul_def, TensorProduct.smul_tmul']

private noncomputable def crisLocTmul {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) {M : Type 1}
    [AddCommGroup M] [Module T.A M] (b : (T.localize g).A) (m : M) :
    (let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
     (T.localize g).A ⊗[T.A] M) :=
  let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
  b ⊗ₜ[T.A] m

private lemma crisLocTmul_add_right {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) {M : Type 1}
    [AddCommGroup M] [Module T.A M] (b : (T.localize g).A) (m₁ m₂ : M) :
    crisLocTmul T g b (m₁ + m₂) = crisLocTmul T g b m₁ + crisLocTmul T g b m₂ := by
  let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
  exact TensorProduct.tmul_add b m₁ m₂

private lemma crisLocTmul_add_left {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) {M : Type 1}
    [AddCommGroup M] [Module T.A M] (b₁ b₂ : (T.localize g).A) (m : M) :
    crisLocTmul T g (b₁ + b₂) m = crisLocTmul T g b₁ m + crisLocTmul T g b₂ m := by
  let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
  exact TensorProduct.add_tmul b₁ b₂ m

private lemma crisLocTmul_smul_right {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) {M : Type 1}
    [AddCommGroup M] [Module T.A M] (a : T.A) (b : (T.localize g).A) (m : M) :
    crisLocTmul T g b (a • m) = a • crisLocTmul T g b m := by
  let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
  rw [crisLocTmul, crisLocTmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]

private lemma crisLocTmul_smul_left {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) {M : Type 1}
    [AddCommGroup M] [Module T.A M] (a : T.A) (b : Localization.Away g) (m : M) :
    crisLocTmul T g (awayToLoc T g (a • b)) m = a • crisLocTmul T g (awayToLoc T g b) m := by
  rw [Algebra.smul_def]
  let b' : (T.localize g).A := awayToLoc T g b
  let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
  exact (TensorProduct.smul_tmul' a b' m).symm

/-- Canonical `T.A`-linear equivalence between `(T.localize g).A ⊗[T.A] M` (using `localizeMor`)
and `Localization.Away g ⊗[T.A] M` (using standard `Localization.algebra`). -/
private noncomputable def localizeTensorFwd {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (M : Type 1)
    [AddCommGroup M] [Module T.A M] :
    (let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
     (T.localize g).A ⊗[T.A] M) →ₗ[T.A] Localization.Away g ⊗[T.A] M :=
  let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
  TensorProduct.lift
    { toFun := fun b : (T.localize g).A =>
        { toFun := fun m : M => stdLocTmul g (locToAway T g b) m
          map_add' := fun m₁ m₂ => stdLocTmul_add_right g (locToAway T g b) m₁ m₂
          map_smul' := fun a m => stdLocTmul_smul_right g a (locToAway T g b) m }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m =>
        stdLocTmul_add_left g (locToAway T g b₁) (locToAway T g b₂) m
      map_smul' := fun a b => LinearMap.ext fun m =>
        stdLocTmul_smul_left g a (locToAway T g b) m }

private noncomputable def localizeTensorBwd {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (M : Type 1)
    [AddCommGroup M] [Module T.A M] :
    Localization.Away g ⊗[T.A] M →ₗ[T.A]
      (let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
       (T.localize g).A ⊗[T.A] M) :=
  TensorProduct.lift
    { toFun := fun b : Localization.Away g =>
        { toFun := fun m : M => crisLocTmul T g (awayToLoc T g b) m
          map_add' := fun m₁ m₂ => crisLocTmul_add_right T g (awayToLoc T g b) m₁ m₂
          map_smul' := fun a m => crisLocTmul_smul_right T g a (awayToLoc T g b) m }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m =>
        crisLocTmul_add_left T g (awayToLoc T g b₁) (awayToLoc T g b₂) m
      map_smul' := fun a b => LinearMap.ext fun m => crisLocTmul_smul_left T g a b m }

private noncomputable def localizeTensorEquiv {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (M : Type 1)
    [AddCommGroup M] [Module T.A M] :
    (let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
     (T.localize g).A ⊗[T.A] M) ≃ₗ[T.A] Localization.Away g ⊗[T.A] M :=
  { toLinearMap := localizeTensorFwd T g M
    invFun := localizeTensorBwd T g M
    left_inv := fun t => by
      let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
      change localizeTensorBwd T g M (localizeTensorFwd T g M t) = t
      refine TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
        (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
    right_inv := fun t => by
      change localizeTensorFwd T g M (localizeTensorBwd T g M t) = t
      refine TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
        (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂]) }

private lemma localizeTensorEquiv_tmul {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (M : Type 1)
    [AddCommGroup M] [Module T.A M] (b : (T.localize g).A) (m : M) :
    localizeTensorEquiv T g M
      (let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
       b ⊗ₜ[T.A] m) =
      (locToAway T g b) ⊗ₜ[T.A] m := rfl

private lemma localizeTensorEquiv_symm_tmul {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g : T.A) (M : Type 1)
    [AddCommGroup M] [Module T.A M] (b : Localization.Away g) (m : M) :
    (localizeTensorEquiv T g M).symm (b ⊗ₜ[T.A] m) =
      (let _ : Algebra T.A (T.localize g).A := (T.localizeMor g).ringHom.toAlgebra
       (awayToLoc T g b) ⊗ₜ[T.A] m) := rfl

/-- Generic base-change lift `S ⊗[R] M →ₗ[S] N` from a `φ`-semilinear `g : M →+ N`, avoiding
local `IsScalarTower` / `DiscrTree` synthesis issues on `TensorProduct` targets. -/
private noncomputable def tensorBaseChange {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {M N : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (g : M →+ N) (hg : ∀ (r : R) (m : M), g (r • m) = φ r • g m) :
    let _ : Algebra R S := φ.toAlgebra
    S ⊗[R] M →ₗ[S] N :=
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  let _ : IsScalarTower R S N := ⟨fun r s n => mul_smul (φ r) s n⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun m => s • g m
          map_add' := fun m₁ m₂ => by rw [map_add, smul_add]
          map_smul' := fun r m => by rw [hg r m, smul_comm]; rfl }
      map_add' := fun s₁ s₂ => LinearMap.ext fun m => add_smul s₁ s₂ (g m)
      map_smul' := fun s₁ s₂ => LinearMap.ext fun m => mul_smul s₁ s₂ (g m) }

private lemma tensorBaseChange_tmul {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {M N : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (g : M →+ N) (hg : ∀ (r : R) (m : M), g (r • m) = φ r • g m) (s : S) (m : M) :
    let _ : Algebra R S := φ.toAlgebra
    tensorBaseChange φ g hg (s ⊗ₜ[R] m) = s • g m := rfl

/-- Canonical collapse `C ⊗[B] (B ⊗[A] M) →ₗ[C] C ⊗[A] M` for `φ : A →+* B`, `ψ : B →+* C`. -/
private noncomputable def tensorCollapse {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (M : Type 1) [AddCommGroup M] [Module A M] :
    let _ : Algebra A B := φ.toAlgebra
    let _ : Algebra B C := ψ.toAlgebra
    let _ : Algebra A C := (ψ.comp φ).toAlgebra
    C ⊗[B] (B ⊗[A] M) →ₗ[C] C ⊗[A] M :=
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  let g : B ⊗[A] M →ₗ[A] C ⊗[A] M :=
    LinearMap.rTensor M
      { toFun := ψ
        map_add' := map_add ψ
        map_smul' := fun a b => by
          change ψ (φ a * b) = ψ (φ a) * ψ b
          rw [map_mul] }
  tensorBaseChange ψ g.toAddMonoidHom fun b t => by
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      simp [smul_add, map_add, h₁, h₂])
    intro b' m
    change g ((b * b') ⊗ₜ[A] m) = ψ b • g (b' ⊗ₜ[A] m)
    dsimp only [g, LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, TensorProduct.smul_tmul']; rfl

private lemma tensorCollapse_tmul {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (M : Type 1) [AddCommGroup M] [Module A M]
    (c : C) (b : B) (m : M) :
    let _ : Algebra A B := φ.toAlgebra
    let _ : Algebra B C := ψ.toAlgebra
    let _ : Algebra A C := (ψ.comp φ).toAlgebra
    tensorCollapse φ ψ M (c ⊗ₜ[B] (b ⊗ₜ[A] m)) = (c * ψ b) ⊗ₜ[A] m := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  change c • (ψ b ⊗ₜ[A] m) = (c * ψ b) ⊗ₜ[A] m
  rw [TensorProduct.smul_tmul']; rfl

private noncomputable def tensorUncollapse {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (M : Type 1) [AddCommGroup M] [Module A M] :
    let _ : Algebra A B := φ.toAlgebra
    let _ : Algebra B C := ψ.toAlgebra
    let _ : Algebra A C := (ψ.comp φ).toAlgebra
    C ⊗[A] M →ₗ[C] C ⊗[B] (B ⊗[A] M) :=
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  tensorBaseChange (ψ.comp φ)
    { toFun := fun m => (1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)
      map_zero' := by simp
      map_add' := fun m₁ m₂ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add] }
    fun a m => by
      change (1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (a • m)) =
        ψ (φ a) • ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m))
      rw [← TensorProduct.smul_tmul]
      change (1 : C) ⊗ₜ[B] ((φ a • (1 : B)) ⊗ₜ[A] m) = _
      rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      congr 1

private lemma tensorCollapse_bijective {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (M : Type 1) [AddCommGroup M] [Module A M] :
    let _ : Algebra A B := φ.toAlgebra
    let _ : Algebra B C := ψ.toAlgebra
    let _ : Algebra A C := (ψ.comp φ).toAlgebra
    Function.Bijective (tensorCollapse φ ψ M) := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  refine Function.bijective_iff_has_inverse.mpr ⟨tensorUncollapse φ ψ M, ?_, ?_⟩
  · intro u
    refine TensorProduct.induction_on u (by simp) ?_ (fun u₁ u₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro c t
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      simp [TensorProduct.tmul_add, map_add, h₁, h₂])
    intro b m
    rw [tensorCollapse_tmul]
    change (c * ψ b) • ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) = c ⊗ₜ[B] (b ⊗ₜ[A] m)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have : (c * ψ b) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) = c ⊗ₜ[B] (b • ((1 : B) ⊗ₜ[A] m)) := by
      rw [← TensorProduct.smul_tmul]
      congr 1
      change c * ψ b = ψ b * c
      rw [mul_comm]
    rw [this, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · intro w
    refine TensorProduct.induction_on w (by simp) ?_ (fun w₁ w₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro c m
    change tensorCollapse φ ψ M (c • ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m))) = c ⊗ₜ[A] m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, tensorCollapse_tmul, map_one, mul_one]

private lemma tensorUncollapse_bijective {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (M : Type 1) [AddCommGroup M] [Module A M] :
    let _ : Algebra A B := φ.toAlgebra
    let _ : Algebra B C := ψ.toAlgebra
    let _ : Algebra A C := (ψ.comp φ).toAlgebra
    Function.Bijective (tensorUncollapse φ ψ M) := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  refine Function.bijective_iff_has_inverse.mpr ⟨tensorCollapse φ ψ M, ?_, ?_⟩
  · intro w
    refine TensorProduct.induction_on w (by simp) ?_ (fun w₁ w₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro c m
    change tensorCollapse φ ψ M (c • ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m))) = c ⊗ₜ[A] m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, tensorCollapse_tmul, map_one, mul_one]
  · intro u
    refine TensorProduct.induction_on u (by simp) ?_ (fun u₁ u₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro c t
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      simp [TensorProduct.tmul_add, map_add, h₁, h₂])
    intro b m
    rw [tensorCollapse_tmul]
    change (c * ψ b) • ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) = c ⊗ₜ[B] (b ⊗ₜ[A] m)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have : (c * ψ b) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) = c ⊗ₜ[B] (b • ((1 : B) ⊗ₜ[A] m)) := by
      rw [← TensorProduct.smul_tmul]
      congr 1; change c * ψ b = ψ b * c; rw [mul_comm]
    rw [this, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- For ANY `A`-module `M : Type 1` and ANY `CanonCover`-like partition of unity `∑ c_i g_i = 1`,
`i ↦ Localization.Away (g i) ⊗[A] M` satisfies separatedness and Zariski gluing. -/
private lemma module_localize_separated {A : Type} [CommRing A] {M : Type 1}
    [AddCommGroup M] [Module A M] {m : ℕ} {g : Fin m → A}
    (hspan : ∃ c : Fin m → A, ∑ i, c i * g i = 1) (x : M)
    (hx : ∀ i : Fin m, (1 : Localization.Away (g i)) ⊗ₜ[A] x = 0) :
    x = 0 := by
  have hkill : ∀ i : Fin m, ∃ N : ℕ, g i ^ N • x = 0 := fun i =>
    exists_pow_smul_eq_zero_of_tmul_eq_zero_alg (isAwayMap_localizationAway (g i)) x (hx i)
  let Nᵢ : Fin m → ℕ := fun i => (hkill i).choose
  let N : ℕ := ∑ i : Fin m, Nᵢ i
  obtain ⟨d, hd⟩ := exists_pow_span_top hspan N
  calc x = (1 : A) • x := (one_smul A x).symm
    _ = (∑ i : Fin m, d i * g i ^ N) • x := by rw [hd]
    _ = ∑ i : Fin m, (d i * g i ^ N) • x := by rw [Finset.sum_smul]
    _ = ∑ i : Fin m, (0 : M) := by
        apply Finset.sum_congr rfl; intro i _
        have hle : Nᵢ i ≤ N :=
          Finset.single_le_sum (f := Nᵢ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [show N = (N - Nᵢ i) + Nᵢ i from (Nat.sub_add_cancel hle).symm, pow_add,
            ← mul_assoc, mul_smul, (hkill i).choose_spec, smul_zero]
    _ = 0 := Finset.sum_const_zero

private lemma exists_pow_smul_eq_one_tmul {A : Type} [CommRing A] {M : Type 1}
    [AddCommGroup M] [Module A M] (g : A) (t : Localization.Away g ⊗[A] M) :
    ∃ (N : ℕ) (a : M), algebraMap A (Localization.Away g) (g ^ N) • t =
      (1 : Localization.Away g) ⊗ₜ[A] a := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · exact ⟨0, 0, by simp⟩
  · intro b u
    obtain ⟨c, n, hn⟩ := (isAwayMap_localizationAway g).2.1 b
    refine ⟨n, c • u, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hn, algMap_tmul_eq]
  · rintro t₁ t₂ ⟨n₁, a₁, h₁⟩ ⟨n₂, a₂, h₂⟩
    refine ⟨n₁ + n₂, g ^ n₂ • a₁ + g ^ n₁ • a₂, ?_⟩
    rw [smul_add, pow_add, map_mul]
    have hA : (algebraMap A (Localization.Away g) (g ^ n₁) *
        algebraMap A (Localization.Away g) (g ^ n₂)) • t₁ =
        (1 : Localization.Away g) ⊗ₜ[A] (g ^ n₂ • a₁) := by
      rw [mul_comm, mul_smul, h₁, TensorProduct.smul_tmul', smul_eq_mul, mul_one, algMap_tmul_eq]
    have hB : (algebraMap A (Localization.Away g) (g ^ n₁) *
        algebraMap A (Localization.Away g) (g ^ n₂)) • t₂ =
        (1 : Localization.Away g) ⊗ₜ[A] (g ^ n₁ • a₂) := by
      rw [mul_smul, h₂, TensorProduct.smul_tmul', smul_eq_mul, mul_one, algMap_tmul_eq]
    rw [hA, hB, TensorProduct.tmul_add]

private lemma module_localize_glue {A : Type} [CommRing A] {M : Type 1}
    [AddCommGroup M] [Module A M] {m : ℕ} {g : Fin m → A}
    (hspan : ∃ c : Fin m → A, ∑ i, c i * g i = 1)
    (s : ∀ i : Fin m, Localization.Away (g i) ⊗[A] M)
    (hs : ∀ i j : Fin m,
      LinearMap.rTensor M (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩) (s i) =
        LinearMap.rTensor M (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩) (s j)) :
    ∃ x : M, ∀ i : Fin m, (1 : Localization.Away (g i)) ⊗ₜ[A] x = s i := by
  have hlift : ∀ i : Fin m, ∃ (N : ℕ) (a : M),
      algebraMap A (Localization.Away (g i)) (g i ^ N) • s i =
        (1 : Localization.Away (g i)) ⊗ₜ[A] a :=
    fun i => exists_pow_smul_eq_one_tmul (g i) (s i)
  let Nᵢ : Fin m → ℕ := fun i => (hlift i).choose
  let N : ℕ := ∑ i : Fin m, Nᵢ i
  let a : Fin m → M := fun i => g i ^ (N - Nᵢ i) • (hlift i).choose_spec.choose
  have ha : ∀ i : Fin m,
      algebraMap A (Localization.Away (g i)) (g i ^ N) • s i =
        (1 : Localization.Away (g i)) ⊗ₜ[A] a i :=
    fun i => by
      have hle : Nᵢ i ≤ N :=
        Finset.single_le_sum (f := Nᵢ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hN : g i ^ N = g i ^ (N - Nᵢ i) * g i ^ Nᵢ i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      dsimp only [a]
      rw [hN, map_mul, mul_smul]
      conv_lhs => rw [(hlift i).choose_spec.choose_spec]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, algMap_tmul_eq]
  have hdiff_zero : ∀ i j : Fin m,
      (1 : Localization.Away (g i * g j)) ⊗ₜ[A] (g j ^ N • a i - g i ^ N • a j) = 0 := fun i j => by
    have hL : LinearMap.rTensor M (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩)
          ((1 : Localization.Away (g i)) ⊗ₜ[A] a i) =
        algebraMap A (Localization.Away (g i * g j)) (g i ^ N) •
          LinearMap.rTensor M (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩) (s i) := by
      rw [← ha i]
      refine TensorProduct.induction_on (s i) (by simp) ?_ ?_
      · intro b u
        simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, locDivAlg,
          LinearMap.coe_mk, AddHom.coe_mk, map_mul, locDivHom_algebraMap]
      · intro t₁ t₂ h₁ h₂; simp only [smul_add, map_add, h₁, h₂]
    have hR : LinearMap.rTensor M (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩)
          ((1 : Localization.Away (g j)) ⊗ₜ[A] a j) =
        algebraMap A (Localization.Away (g i * g j)) (g j ^ N) •
          LinearMap.rTensor M
            (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩) (s j) := by
      rw [← ha j]
      refine TensorProduct.induction_on (s j) (by simp) ?_ ?_
      · intro b u
        simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, locDivAlg,
          LinearMap.coe_mk, AddHom.coe_mk, map_mul, locDivHom_algebraMap]
      · intro t₁ t₂ h₁ h₂; simp only [smul_add, map_add, h₁, h₂]
    have h1 : (1 : Localization.Away (g i * g j)) ⊗ₜ[A] a i =
        algebraMap A (Localization.Away (g i * g j)) (g i ^ N) •
          LinearMap.rTensor M (locDivAlg ⟨g j, rfl⟩) (s i) := by
      simpa [locDivAlg, LinearMap.rTensor_tmul, map_one] using hL
    have h2 : (1 : Localization.Away (g i * g j)) ⊗ₜ[A] a j =
        algebraMap A (Localization.Away (g i * g j)) (g j ^ N) •
          LinearMap.rTensor M (locDivAlg ⟨g i, mul_comm _ _⟩) (s j) := by
      simpa [locDivAlg, LinearMap.rTensor_tmul, map_one] using hR
    rw [TensorProduct.tmul_sub]
    have hA : (1 : Localization.Away (g i * g j)) ⊗ₜ[A] (g j ^ N • a i) =
        algebraMap A (Localization.Away (g i * g j)) (g j ^ N) •
          ((1 : Localization.Away (g i * g j)) ⊗ₜ[A] a i) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, algMap_tmul_eq]
    have hB : (1 : Localization.Away (g i * g j)) ⊗ₜ[A] (g i ^ N • a j) =
        algebraMap A (Localization.Away (g i * g j)) (g i ^ N) •
          ((1 : Localization.Away (g i * g j)) ⊗ₜ[A] a j) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, algMap_tmul_eq]
    rw [hA, hB, h1, h2, ← mul_smul, ← mul_smul, mul_comm (algebraMap A _ (g j ^ N)), hs i j,
        sub_self]
  have hkill : ∀ i j : Fin m, ∃ K : ℕ, (g i * g j) ^ K • (g j ^ N • a i - g i ^ N • a j) = 0 :=
    fun i j => exists_pow_smul_eq_zero_of_tmul_eq_zero_alg
      (isAwayMap_localizationAway (g i * g j)) _
      (hdiff_zero i j)
  let Mᵢⱼ : Fin m → Fin m → ℕ := fun i j => (hkill i j).choose
  let M₀ : ℕ := ∑ i : Fin m, ∑ j : Fin m, Mᵢⱼ i j
  let K : ℕ := M₀ + N
  have hcompat_a : ∀ i j : Fin m, g i ^ K • (g j ^ M₀ • a j) = g j ^ K • (g i ^ M₀ • a i) := by
    intro i j
    have hle1 : Mᵢⱼ i j ≤ ∑ k : Fin m, Mᵢⱼ i k :=
      Finset.single_le_sum (f := Mᵢⱼ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hle2 : ∑ k : Fin m, Mᵢⱼ i k ≤ M₀ :=
      Finset.single_le_sum (f := fun r => ∑ k : Fin m, Mᵢⱼ r k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hle : Mᵢⱼ i j ≤ M₀ := le_trans hle1 hle2
    have h0 : (g i * g j) ^ M₀ • (g j ^ N • a i - g i ^ N • a j) = 0 := by
      have hM : (g i * g j) ^ M₀ = (g i * g j) ^ (M₀ - Mᵢⱼ i j) * (g i * g j) ^ Mᵢⱼ i j := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hM, mul_smul, (hkill i j).choose_spec, smul_zero]
    rw [smul_sub, sub_eq_zero] at h0
    symm
    calc g j ^ K • (g i ^ M₀ • a i)
        = (g j ^ (M₀ + N) * g i ^ M₀) • a i := by
          rw [← mul_smul (g j ^ K) (g i ^ M₀) (a i)]
      _ = ((g i * g j) ^ M₀ * g j ^ N) • a i := by
          congr 1; rw [pow_add, mul_pow]; ring
      _ = (g i * g j) ^ M₀ • (g j ^ N • a i) := by
          rw [mul_smul]
      _ = (g i * g j) ^ M₀ • (g i ^ N • a j) := h0
      _ = ((g i * g j) ^ M₀ * g i ^ N) • a j := by
          rw [← mul_smul]
      _ = (g i ^ (M₀ + N) * g j ^ M₀) • a j := by
          congr 1; rw [pow_add, mul_pow]; ring
      _ = g i ^ K • (g j ^ M₀ • a j) := by
          rw [mul_smul]
  obtain ⟨d, hd⟩ := exists_pow_span_top hspan K
  let x : M := ∑ j : Fin m, d j • (g j ^ M₀ • a j)
  refine ⟨x, fun i => ?_⟩
  have hu : IsUnit (algebraMap A (Localization.Away (g i)) (g i ^ K)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (g i)).pow K
  have hmul : algebraMap A (Localization.Away (g i)) (g i ^ K) •
      ((1 : Localization.Away (g i)) ⊗ₜ[A] x) =
      algebraMap A (Localization.Away (g i)) (g i ^ K) • s i := by
    have h1 : algebraMap A (Localization.Away (g i)) (g i ^ K) •
        ((1 : Localization.Away (g i)) ⊗ₜ[A] x) =
        (1 : Localization.Away (g i)) ⊗ₜ[A] (g i ^ K • x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, algMap_tmul_eq]
    rw [h1]
    have hxK : g i ^ K • x = g i ^ M₀ • a i := by
      dsimp [x]
      rw [Finset.smul_sum]
      calc ∑ j : Fin m, g i ^ K • (d j • (g j ^ M₀ • a j))
          = ∑ j : Fin m, d j • (g i ^ K • (g j ^ M₀ • a j)) := by
            apply Finset.sum_congr rfl; intro j _; rw [smul_comm]
        _ = ∑ j : Fin m, d j • (g j ^ K • (g i ^ M₀ • a i)) := by
            apply Finset.sum_congr rfl; intro j _; rw [hcompat_a i j]
        _ = (∑ j : Fin m, d j * g j ^ K) • (g i ^ M₀ • a i) := by
            rw [Finset.sum_smul]
            apply Finset.sum_congr rfl; intro j _; rw [mul_smul]
        _ = g i ^ M₀ • a i := by rw [hd, one_smul]
    rw [hxK]
    dsimp only [K]
    rw [pow_add, map_mul, mul_smul, ha i, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        algMap_tmul_eq]
  calc (1 : Localization.Away (g i)) ⊗ₜ[A] x
      = (↑hu.unit⁻¹ : Localization.Away (g i)) •
          (algebraMap A (Localization.Away (g i)) (g i ^ K) •
            ((1 : Localization.Away (g i)) ⊗ₜ[A] x)) := by
        rw [← mul_smul, IsUnit.val_inv_mul, one_smul]
    _ = (↑hu.unit⁻¹ : Localization.Away (g i)) •
          (algebraMap A (Localization.Away (g i)) (g i ^ K) • s i) := by rw [hmul]
    _ = s i := by rw [← mul_smul, IsUnit.val_inv_mul, one_smul]

/-- A linear map `L : P →ₗ[A] Q` whose localization away from every `g i` in a partition of unity
is bijective is itself bijective. -/
private lemma linearMap_bijective_of_localize_bijective {A : Type} [CommRing A]
    {P Q : Type 1} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (L : P →ₗ[A] Q) {m : ℕ} {g : Fin m → A} (hspan : ∃ c : Fin m → A, ∑ i, c i * g i = 1)
    (hbij : ∀ i : Fin m, Function.Bijective (LinearMap.lTensor (Localization.Away (g i)) L)) :
    Function.Bijective L := by
  constructor
  · intro x₁ x₂ hx
    apply sub_eq_zero.mp
    apply module_localize_separated hspan (x₁ - x₂)
    intro i
    apply (hbij i).1
    rw [map_zero, LinearMap.lTensor_tmul, map_sub, hx, sub_self, TensorProduct.tmul_zero]
  · intro y
    let s : ∀ i : Fin m, Localization.Away (g i) ⊗[A] P :=
      fun i => (Equiv.ofBijective _ (hbij i)).symm ((1 : Localization.Away (g i)) ⊗ₜ[A] y)
    have hs : ∀ i : Fin m, LinearMap.lTensor (Localization.Away (g i)) L (s i) =
        (1 : Localization.Away (g i)) ⊗ₜ[A] y := fun i =>
      (Equiv.ofBijective _ (hbij i)).apply_symm_apply _
    have hcompat : ∀ i j : Fin m,
        LinearMap.rTensor P (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩) (s i) =
          LinearMap.rTensor P
            (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩) (s j) := by
      intro i j
      -- Show both sides agree after applying `lTensor (Localization.Away (g i * g j)) L`, and note
      -- `lTensor (Localization.Away (g i * g j)) L` is injective because
      -- `Localization.Away (g i * g j)`
      -- is a localization of `Localization.Away (g i)`.
      -- Even simpler: clear denominators directly!
      obtain ⟨N₁, a₁, h₁⟩ := exists_pow_smul_eq_one_tmul (g i) (s i)
      obtain ⟨N₂, a₂, h₂⟩ := exists_pow_smul_eq_one_tmul (g j) (s j)
      have hLa₁ : (1 : Localization.Away (g i)) ⊗ₜ[A] (L a₁ - g i ^ N₁ • y) = 0 := by
        rw [TensorProduct.tmul_sub, sub_eq_zero]
        have hA := congrArg (LinearMap.lTensor (Localization.Away (g i)) L) h₁
        rw [LinearMap.lTensor_tmul, algebraMap_smul, map_smul, hs i,
            ← algebraMap_smul (Localization.Away (g i)), TensorProduct.smul_tmul', smul_eq_mul,
            mul_one, algMap_tmul_eq] at hA
        exact hA.symm
      have hLa₂ : (1 : Localization.Away (g j)) ⊗ₜ[A] (L a₂ - g j ^ N₂ • y) = 0 := by
        rw [TensorProduct.tmul_sub, sub_eq_zero]
        have hA := congrArg (LinearMap.lTensor (Localization.Away (g j)) L) h₂
        rw [LinearMap.lTensor_tmul, algebraMap_smul, map_smul, hs j,
            ← algebraMap_smul (Localization.Away (g j)), TensorProduct.smul_tmul', smul_eq_mul,
            mul_one, algMap_tmul_eq] at hA
        exact hA.symm
      obtain ⟨K₁, hK₁⟩ :=
        exists_pow_smul_eq_zero_of_tmul_eq_zero_alg (isAwayMap_localizationAway (g i)) _ hLa₁
      obtain ⟨K₂, hK₂⟩ :=
        exists_pow_smul_eq_zero_of_tmul_eq_zero_alg (isAwayMap_localizationAway (g j)) _ hLa₂
      have hEqL : L (g j ^ (K₂ + N₂) • (g i ^ K₁ • a₁) -
          g i ^ (K₁ + N₁) • (g j ^ K₂ • a₂)) = 0 := by
        rw [map_sub, map_smul, map_smul, map_smul, map_smul]
        rw [smul_sub, sub_eq_zero] at hK₁ hK₂
        rw [hK₁, hK₂, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, pow_add, pow_add]
        have : g j ^ K₂ * g j ^ N₂ * g i ^ K₁ * g i ^ N₁ =
            g i ^ K₁ * g i ^ N₁ * g j ^ K₂ * g j ^ N₂ := by ring
        rw [this, sub_self]
      have h0i : (1 : Localization.Away (g i)) ⊗ₜ[A]
          (g j ^ (K₂ + N₂) • (g i ^ K₁ • a₁) - g i ^ (K₁ + N₁) • (g j ^ K₂ • a₂)) = 0 := by
        apply (hbij i).1
        rw [map_zero, LinearMap.lTensor_tmul, hEqL, TensorProduct.tmul_zero]
      obtain ⟨R, hR⟩ :=
        exists_pow_smul_eq_zero_of_tmul_eq_zero_alg (isAwayMap_localizationAway (g i)) _ h0i
      have hu : IsUnit (algebraMap A (Localization.Away (g i * g j))
          (g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂))) := by
        have h1 : IsUnit (algebraMap A (Localization.Away (g i * g j)) (g i)) := by
          have hu' := IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (g i * g j)) (g i * g j)
          rw [map_mul] at hu'; exact isUnit_of_mul_isUnit_left hu'
        have h2 : IsUnit (algebraMap A (Localization.Away (g i * g j)) (g j)) := by
          have hu' := IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (g i * g j)) (g i * g j)
          rw [map_mul] at hu'; exact isUnit_of_mul_isUnit_right hu'
        rw [map_mul, map_pow, map_pow]; exact (h1.pow _).mul (h2.pow _)
      have hmul_eq : algebraMap A (Localization.Away (g i * g j))
            (g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂)) •
            LinearMap.rTensor P (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩) (s i) =
          algebraMap A (Localization.Away (g i * g j))
            (g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂)) •
            LinearMap.rTensor P
            (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩) (s j) := by
        have hL1 : algebraMap A (Localization.Away (g i * g j)) (g i ^ N₁) •
              LinearMap.rTensor P (locDivAlg ⟨g j, rfl⟩) (s i) =
            (1 : Localization.Away (g i * g j)) ⊗ₜ[A] a₁ := by
          have := congrArg (LinearMap.rTensor P
            (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩)) h₁
          have hsm : ∀ t : Localization.Away (g i) ⊗[A] P,
              LinearMap.rTensor P (locDivAlg (g := g i) (h := g i * g j) ⟨g j, rfl⟩)
                (algebraMap A (Localization.Away (g i)) (g i ^ N₁) • t) =
              algebraMap A (Localization.Away (g i * g j)) (g i ^ N₁) •
                LinearMap.rTensor P (locDivAlg ⟨g j, rfl⟩) t := fun t => by
            refine TensorProduct.induction_on t (by simp) ?_ ?_
            · intro b u
              simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, locDivAlg,
                LinearMap.coe_mk, AddHom.coe_mk, map_mul, locDivHom_algebraMap]
            · intro t₁ t₂ ht₁ ht₂; simp only [smul_add, map_add, ht₁, ht₂]
          rw [hsm] at this
          simpa [LinearMap.rTensor_tmul, locDivAlg, map_one] using this
        have hL2 : algebraMap A (Localization.Away (g i * g j)) (g j ^ N₂) •
              LinearMap.rTensor P (locDivAlg ⟨g i, mul_comm _ _⟩) (s j) =
            (1 : Localization.Away (g i * g j)) ⊗ₜ[A] a₂ := by
          have := congrArg (LinearMap.rTensor P
            (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩)) h₂
          have hsm : ∀ t : Localization.Away (g j) ⊗[A] P,
              LinearMap.rTensor P (locDivAlg (g := g j) (h := g i * g j) ⟨g i, mul_comm _ _⟩)
                (algebraMap A (Localization.Away (g j)) (g j ^ N₂) • t) =
              algebraMap A (Localization.Away (g i * g j)) (g j ^ N₂) •
                LinearMap.rTensor P (locDivAlg ⟨g i, mul_comm _ _⟩) t := fun t => by
            refine TensorProduct.induction_on t (by simp) ?_ ?_
            · intro b u
              simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, locDivAlg,
                LinearMap.coe_mk, AddHom.coe_mk, map_mul, locDivHom_algebraMap]
            · intro t₁ t₂ ht₁ ht₂; simp only [smul_add, map_add, ht₁, ht₂]
          rw [hsm] at this
          simpa [LinearMap.rTensor_tmul, locDivAlg, map_one] using this
        have h1' : algebraMap A (Localization.Away (g i * g j))
              (g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂)) •
              LinearMap.rTensor P (locDivAlg ⟨g j, rfl⟩) (s i) =
            (1 : Localization.Away (g i * g j)) ⊗ₜ[A]
              (g i ^ R • (g j ^ (K₂ + N₂) • (g i ^ K₁ • a₁))) := by
          have hp : g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂) =
              (g i ^ R * g j ^ (K₂ + N₂) * g i ^ K₁) * g i ^ N₁ := by rw [pow_add, pow_add]; ring
          rw [hp, map_mul, mul_smul, hL1, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              algMap_tmul_eq, mul_smul, mul_smul]
        have h2' : algebraMap A (Localization.Away (g i * g j))
              (g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂)) •
              LinearMap.rTensor P (locDivAlg ⟨g i, mul_comm _ _⟩) (s j) =
            (1 : Localization.Away (g i * g j)) ⊗ₜ[A]
              (g i ^ R • (g i ^ (K₁ + N₁) • (g j ^ K₂ • a₂))) := by
          have hp : g i ^ (R + K₁ + N₁) * g j ^ (K₂ + N₂) =
              (g i ^ R * g i ^ (K₁ + N₁) * g j ^ K₂) * g j ^ N₂ := by
            rw [pow_add, pow_add, pow_add]; ring
          rw [hp, map_mul, mul_smul, hL2, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              algMap_tmul_eq, mul_smul, mul_smul]
        rw [h1', h2']
        rw [smul_sub, sub_eq_zero] at hR
        rw [hR]
      calc LinearMap.rTensor P (locDivAlg ⟨g j, rfl⟩) (s i)
          = (↑hu.unit⁻¹ : Localization.Away (g i * g j)) •
              (algebraMap A _ _ • LinearMap.rTensor P (locDivAlg ⟨g j, rfl⟩) (s i)) := by
            rw [← mul_smul, IsUnit.val_inv_mul, one_smul]
        _ = (↑hu.unit⁻¹ : Localization.Away (g i * g j)) •
              (algebraMap A _ _ • LinearMap.rTensor P (locDivAlg ⟨g i, mul_comm _ _⟩) (s j)) := by
            rw [hmul_eq]
        _ = LinearMap.rTensor P (locDivAlg ⟨g i, mul_comm _ _⟩) (s j) := by
            rw [← mul_smul, IsUnit.val_inv_mul, one_smul]
    obtain ⟨x, hx⟩ := module_localize_glue hspan s hcompat
    refine ⟨x, ?_⟩
    apply sub_eq_zero.mp
    apply module_localize_separated hspan (L x - y)
    intro i
    rw [TensorProduct.tmul_sub, ← LinearMap.lTensor_tmul, hx i, hs i, sub_self]

/-! #### 5A: `FiberMod` functoriality and `FiberMod T V ≃ₗ[T.A] (pullback sX f E).val T` -/

private noncomputable abbrev FiberMod {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) : Type 1 :=
  let _ : Algebra (fiberObj f hf T V hV hUV).A T.A := (fiberMor f hf T V hV hUV).ringHom.toAlgebra
  T.A ⊗[(fiberObj f hf T V hV hUV).A] E.val (fiberObj f hf T V hV hUV)

private noncomputable def fiberObjMap {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂) :
    CrisHom (fiberObj f hf T₁ V₁ hV₁ hU₁V₁) (fiberObj f hf T₂ V₂ hV₂ hU₂V₂) :=
  fiberLift f hf (ψ.compLeft (fiberMor f hf T₂ V₂ hV₂ hU₂V₂)) V₁ hV₁ hU₁V₁ hV₁V₂

private lemma fiberObjMap_comp {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T₁ T₂ T₃ : CrisObj k X sX}
    (ψ₁ : CrisHom T₁ T₂) (ψ₂ : CrisHom T₂ T₃)
    {V₁ V₂ V₃ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂)
    (hV₃ : IsAffineOpen V₃) (hU₃V₃ : T₃.U ≤ f ⁻¹ᵁ V₃)
    (h₁₂ : V₁ ≤ V₂) (h₂₃ : V₂ ≤ V₃) :
    (fiberObjMap f hf ψ₁ hV₁ hU₁V₁ hV₂ hU₂V₂ h₁₂).comp
        (fiberObjMap f hf ψ₂ hV₂ hU₂V₂ hV₃ hU₃V₃ h₂₃) =
      fiberObjMap f hf (ψ₁.comp ψ₂) hV₁ hU₁V₁ hV₃ hU₃V₃ (le_trans h₁₂ h₂₃) := by
  apply CrisHomOver.ext
  apply RingHom.ext
  intro p
  apply Subtype.ext
  apply Prod.ext
  · have h1 : (Scheme.Hom.appLE (𝟙 Y) V₂ V₁ h₁₂).hom = (Y.presheaf.map (homOfLE h₁₂).op).hom :=
      appLE_id_eq_presheaf_map' h₁₂
    have h2 : (Scheme.Hom.appLE (𝟙 Y) V₃ V₂ h₂₃).hom = (Y.presheaf.map (homOfLE h₂₃).op).hom :=
      appLE_id_eq_presheaf_map' h₂₃
    have h3 : (Scheme.Hom.appLE (𝟙 Y) V₃ V₁ (le_trans h₁₂ h₂₃)).hom =
        (Y.presheaf.map (homOfLE (le_trans h₁₂ h₂₃)).op).hom :=
      appLE_id_eq_presheaf_map' (le_trans h₁₂ h₂₃)
    change (Scheme.Hom.appLE (𝟙 Y) V₂ V₁ h₁₂).hom ((Scheme.Hom.appLE (𝟙 Y) V₃ V₂ h₂₃).hom p.1.1) =
      (Scheme.Hom.appLE (𝟙 Y) V₃ V₁ (le_trans h₁₂ h₂₃)).hom p.1.1
    rw [h1, h2, h3]
    have hc : Y.presheaf.map (homOfLE h₂₃).op ≫ Y.presheaf.map (homOfLE h₁₂).op =
        Y.presheaf.map (homOfLE (le_trans h₁₂ h₂₃)).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun m => m.hom p.1.1) hc
  · rfl

private lemma fiberMor_compRight_fiberObjMap {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂) :
    (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).compRight
        (fiberObjMap f hf ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂) =
      ψ.compLeft (fiberMor f hf T₂ V₂ hV₂ hU₂V₂) :=
  fiberMor_compRight_fiberLift f hf (ψ.compLeft (fiberMor f hf T₂ V₂ hV₂ hU₂V₂))
    V₁ hV₁ hU₁V₁ hV₁V₂

private lemma fiberObjMap_comp_fiberLift {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T₁ T₂ : CrisObj k X sX} {T' : CrisObj k Y sY}
    (ψ : CrisHom T₁ T₂) (φ : CrisHomOver f T₂ T')
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂)
    (h₁₂ : V₁ ≤ V₂) (h₂' : V₂ ≤ T'.U) :
    (fiberObjMap f hf ψ hV₁ hU₁V₁ hV₂ hU₂V₂ h₁₂).comp (fiberLift f hf φ V₂ hV₂ hU₂V₂ h₂') =
      fiberLift f hf (ψ.compLeft φ) V₁ hV₁ hU₁V₁ (le_trans h₁₂ h₂') := by
  apply CrisHomOver.ext
  apply RingHom.ext
  intro b
  apply Subtype.ext
  apply Prod.ext
  · have h1 : (Scheme.Hom.appLE (𝟙 Y) V₂ V₁ h₁₂).hom = (Y.presheaf.map (homOfLE h₁₂).op).hom :=
      appLE_id_eq_presheaf_map' h₁₂
    have h2 : (Scheme.Hom.appLE (𝟙 Y) T'.U V₂ h₂').hom = (Y.presheaf.map (homOfLE h₂').op).hom :=
      appLE_id_eq_presheaf_map' h₂'
    have h3 : (Scheme.Hom.appLE (𝟙 Y) T'.U V₁ (le_trans h₁₂ h₂')).hom =
        (Y.presheaf.map (homOfLE (le_trans h₁₂ h₂')).op).hom :=
      appLE_id_eq_presheaf_map' (le_trans h₁₂ h₂')
    change (Scheme.Hom.appLE (𝟙 Y) V₂ V₁ h₁₂).hom
        ((Scheme.Hom.appLE (𝟙 Y) T'.U V₂ h₂').hom (T'.q b)) =
      (Scheme.Hom.appLE (𝟙 Y) T'.U V₁ (le_trans h₁₂ h₂')).hom (T'.q b)
    rw [h1, h2, h3]
    have hc : Y.presheaf.map (homOfLE h₂').op ≫ Y.presheaf.map (homOfLE h₁₂).op =
        Y.presheaf.map (homOfLE (le_trans h₁₂ h₂')).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun m => m.hom (T'.q b)) hc
  · rfl

private lemma fiberLift_comp_right {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {T : CrisObj k X sX} {T'₁ T'₂ : CrisObj k Y sY}
    (φ : CrisHomOver f T T'₁) (θ : CrisHom T'₁ T'₂)
    {V : Y.Opens} (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) (hV₁ : V ≤ T'₁.U) :
    (fiberLift f hf φ V hV hUV hV₁).comp θ =
      fiberLift f hf (φ.compRight θ) V hV hUV (le_trans hV₁ θ.hU') := by
  apply CrisHomOver.ext
  apply RingHom.ext
  intro b
  apply Subtype.ext
  apply Prod.ext
  · have h1 : (Scheme.Hom.appLE (𝟙 Y) T'₁.U V hV₁).hom = (Y.presheaf.map (homOfLE hV₁).op).hom :=
      appLE_id_eq_presheaf_map' hV₁
    have h2 : (Scheme.Hom.appLE (𝟙 Y) T'₂.U T'₁.U θ.hU).hom =
        (Y.presheaf.map (homOfLE θ.hU').op).hom :=
      appLE_id_eq_presheaf_map θ.hU
    have h3 : (Scheme.Hom.appLE (𝟙 Y) T'₂.U V (le_trans hV₁ θ.hU')).hom =
        (Y.presheaf.map (homOfLE (le_trans hV₁ θ.hU')).op).hom :=
      appLE_id_eq_presheaf_map' (le_trans hV₁ θ.hU')
    change (Scheme.Hom.appLE (𝟙 Y) T'₁.U V hV₁).hom (T'₁.q (θ.ringHom b)) =
      (Scheme.Hom.appLE (𝟙 Y) T'₂.U V (le_trans hV₁ θ.hU')).hom (T'₂.q b)
    rw [θ.comm b, h1, h2, h3]
    have hc : Y.presheaf.map (homOfLE θ.hU').op ≫ Y.presheaf.map (homOfLE hV₁).op =
        Y.presheaf.map (homOfLE (le_trans hV₁ θ.hU')).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun m => m.hom (T'₂.q b)) hc
  · rfl

private noncomputable def fiberModMap {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂) :
    FiberMod f hf E T₂ V₂ hV₂ hU₂V₂ →+ FiberMod f hf E T₁ V₁ hV₁ hU₁V₁ :=
  let B₁ := (fiberObj f hf T₁ V₁ hV₁ hU₁V₁).A
  let B₂ := (fiberObj f hf T₂ V₂ hV₂ hU₂V₂).A
  let _ : Algebra B₁ T₁.A := (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom.toAlgebra
  let _ : Algebra B₂ T₂.A := (fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom.toAlgebra
  let θ := fiberObjMap f hf ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂
  let M₁ := T₁.A ⊗[B₁] E.val (fiberObj f hf T₁ V₁ hV₁ hU₁V₁)
  let _ : Module B₂ M₁ :=
    Module.compHom M₁ (ψ.ringHom.comp (fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom)
  let bilin : T₂.A →ₗ[B₂] E.val (fiberObj f hf T₂ V₂ hV₂ hU₂V₂) →ₗ[B₂] M₁ :=
    { toFun := fun a : T₂.A =>
        { toFun := fun x : E.val (fiberObj f hf T₂ V₂ hV₂ hU₂V₂) =>
            (ψ.ringHom a) ⊗ₜ[B₁] E.map θ x
          map_add' := fun x₁ x₂ => by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun b x => by
            change (ψ.ringHom a) ⊗ₜ[B₁] E.map θ (b • x) =
              ψ.ringHom ((fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom b) •
                ((ψ.ringHom a) ⊗ₜ[B₁] E.map θ x)
            rw [E.map_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
            congr 1 }
      map_add' := fun a₁ a₂ => LinearMap.ext fun x => by
        change ψ.ringHom (a₁ + a₂) ⊗ₜ[B₁] E.map θ x =
          ψ.ringHom a₁ ⊗ₜ[B₁] E.map θ x + ψ.ringHom a₂ ⊗ₜ[B₁] E.map θ x
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun b a => LinearMap.ext fun x => by
        change ψ.ringHom ((fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom b * a) ⊗ₜ[B₁] E.map θ x =
          ψ.ringHom ((fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom b) • (ψ.ringHom a ⊗ₜ[B₁] E.map θ x)
        rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul] }
  (TensorProduct.lift bilin).toAddMonoidHom

private lemma fiberModMap_tmul {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂)
    (a : T₂.A) (x : E.val (fiberObj f hf T₂ V₂ hV₂ hU₂V₂)) :
    let _ : Algebra (fiberObj f hf T₁ V₁ hV₁ hU₁V₁).A T₁.A :=
      (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom.toAlgebra
    let _ : Algebra (fiberObj f hf T₂ V₂ hV₂ hU₂V₂).A T₂.A :=
      (fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom.toAlgebra
    fiberModMap f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ (a ⊗ₜ[_] x) =
      ψ.ringHom a ⊗ₜ[_] E.map (fiberObjMap f hf ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂) x := by
  simp [fiberModMap]

private lemma fiberModMap_smul {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂)
    (c : T₂.A) (t : FiberMod f hf E T₂ V₂ hV₂ hU₂V₂) :
    fiberModMap f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ (c • t) =
      ψ.ringHom c • fiberModMap f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ t := by
  let _ : Algebra (fiberObj f hf T₂ V₂ hV₂ hU₂V₂).A T₂.A :=
    (fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom.toAlgebra
  refine TensorProduct.induction_on t (by simp) ?_ ?_
  · intro a x
    change fiberModMap f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ ((c * a) ⊗ₜ[_] x) = _
    rw [fiberModMap_tmul, fiberModMap_tmul, map_mul]
    rfl
  · intro t₁ t₂ h₁ h₂
    rw [smul_add, map_add, map_add, smul_add, h₁, h₂]

private noncomputable def fiberModTransition {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂) :
    let _ : Algebra T₂.A T₁.A := ψ.ringHom.toAlgebra
    T₁.A ⊗[T₂.A] FiberMod f hf E T₂ V₂ hV₂ hU₂V₂ →ₗ[T₁.A] FiberMod f hf E T₁ V₁ hV₁ hU₁V₁ :=
  tensorBaseChange ψ.ringHom
    (fiberModMap f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂)
    (fiberModMap_smul f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂)

private lemma fiberModTransition_tmul {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂)
    (a : T₁.A) (t : FiberMod f hf E T₂ V₂ hV₂ hU₂V₂) :
    let _ : Algebra T₂.A T₁.A := ψ.ringHom.toAlgebra
    fiberModTransition f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ (a ⊗ₜ[T₂.A] t) =
      a • fiberModMap f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ t := rfl

private lemma fiberModTransition_bijective {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    {V₁ V₂ : Y.Opens} (hV₁ : IsAffineOpen V₁) (hU₁V₁ : T₁.U ≤ f ⁻¹ᵁ V₁)
    (hV₂ : IsAffineOpen V₂) (hU₂V₂ : T₂.U ≤ f ⁻¹ᵁ V₂) (hV₁V₂ : V₁ ≤ V₂) :
    let _ : Algebra T₂.A T₁.A := ψ.ringHom.toAlgebra
    Function.Bijective (fiberModTransition f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂) := by
  let _ : Algebra T₂.A T₁.A := ψ.ringHom.toAlgebra
  let F₁ := fiberObj f hf T₁ V₁ hV₁ hU₁V₁
  let F₂ := fiberObj f hf T₂ V₂ hV₂ hU₂V₂
  let _ : Algebra F₁.A T₁.A := (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom.toAlgebra
  let _ : Algebra F₂.A T₂.A := (fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom.toAlgebra
  let θ : CrisHom F₁ F₂ := fiberObjMap f hf ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂
  let _ : Algebra F₂.A F₁.A := θ.ringHom.toAlgebra
  let eθ : F₁.A ⊗[F₂.A] E.val F₂ ≃ₗ[F₁.A] E.val F₁ :=
    LinearEquiv.ofBijective (crystalTransition E θ) (hE θ)
  let Target := T₁.A ⊗[T₂.A] (T₂.A ⊗[F₂.A] E.val F₂)
  let modF₁ : Module F₁.A Target :=
    Module.compHom Target (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom
  let step1 : @LinearMap F₁.A F₁.A _ _ (RingHom.id F₁.A)
      (F₁.A ⊗[F₂.A] E.val F₂) Target _ _ _ modF₁ :=
    @tensorBaseChange F₂.A F₁.A _ _ θ.ringHom (E.val F₂) Target _ _ _ modF₁
      { toFun := fun x : E.val F₂ => (1 : T₁.A) ⊗ₜ[T₂.A] ((1 : T₂.A) ⊗ₜ[F₂.A] x)
        map_zero' := by simp
        map_add' := fun _ _ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add] }
      fun b₂ x => by
        change (1 : T₁.A) ⊗ₜ[T₂.A] ((1 : T₂.A) ⊗ₜ[F₂.A] (b₂ • x)) =
          (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom (θ.ringHom b₂) •
            ((1 : T₁.A) ⊗ₜ[T₂.A] ((1 : T₂.A) ⊗ₜ[F₂.A] x))
        rw [← TensorProduct.smul_tmul]
        change (1 : T₁.A) ⊗ₜ[T₂.A] (((fiberMor f hf T₂ V₂ hV₂ hU₂V₂).ringHom b₂ • (1 : T₂.A))
          ⊗ₜ[F₂.A] x) = _
        rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        congr 1
  let inv : T₁.A ⊗[F₁.A] E.val F₁ →ₗ[T₁.A] Target :=
    tensorBaseChange (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom
      (step1.toAddMonoidHom.comp eθ.symm.toAddMonoidHom)
      fun b₁ y => by
        change step1 (eθ.symm (b₁ • y)) =
          (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom b₁ • step1 (eθ.symm y)
        rw [map_smul]
        exact step1.map_smul b₁ (eθ.symm y)
  have hleft : ∀ z : Target, inv (fiberModTransition f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ z) = z := by
    intro z
    refine TensorProduct.induction_on z (by simp) ?_ (fun z₁ z₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro a₁ t₂
    refine TensorProduct.induction_on t₂ (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      simp [TensorProduct.tmul_add, map_add, h₁, h₂])
    intro a₂ x
    rw [fiberModTransition_tmul, fiberModMap_tmul]
    have hEθ : eθ.symm (E.map θ x) = (1 : F₁.A) ⊗ₜ[F₂.A] x := by
      apply eθ.injective
      rw [eθ.apply_symm_apply]
      change E.map θ x = crystalTransition E θ ((1 : F₁.A) ⊗ₜ[F₂.A] x)
      rw [crystalTransition_tmul, one_smul]
    rw [TensorProduct.smul_tmul', smul_eq_mul, tensorBaseChange_tmul]
    change (a₁ * ψ.ringHom a₂) • step1 (eθ.symm (E.map θ x)) = a₁ ⊗ₜ[T₂.A] (a₂ ⊗ₜ[F₂.A] x)
    rw [hEθ]
    change (a₁ * ψ.ringHom a₂) • ((fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom 1 •
      ((1 : T₁.A) ⊗ₜ[T₂.A] ((1 : T₂.A) ⊗ₜ[F₂.A] x))) = _
    rw [map_one, one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have : (a₁ * ψ.ringHom a₂) ⊗ₜ[T₂.A] ((1 : T₂.A) ⊗ₜ[F₂.A] x) =
        a₁ ⊗ₜ[T₂.A] (a₂ • ((1 : T₂.A) ⊗ₜ[F₂.A] x)) := by
      rw [← TensorProduct.smul_tmul]
      congr 1
      change a₁ * ψ.ringHom a₂ = ψ.ringHom a₂ * a₁
      rw [mul_comm]
    rw [this, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hright : ∀ w : T₁.A ⊗[F₁.A] E.val F₁,
      fiberModTransition f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂ (inv w) = w := by
    intro w
    refine TensorProduct.induction_on w (by simp) ?_ (fun w₁ w₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro a₁ y
    obtain ⟨u, rfl⟩ := eθ.surjective y
    refine TensorProduct.induction_on u (by simp) ?_ (fun u₁ u₂ h₁ h₂ => by
      simp [map_add, TensorProduct.tmul_add, h₁, h₂])
    intro b₁ x
    rw [tensorBaseChange_tmul]
    change fiberModTransition f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂
      (a₁ • step1 (eθ.symm (eθ (b₁ ⊗ₜ[F₂.A] x)))) = a₁ ⊗ₜ[F₁.A] (eθ (b₁ ⊗ₜ[F₂.A] x))
    rw [eθ.symm_apply_apply]
    change fiberModTransition f hf E ψ hV₁ hU₁V₁ hV₂ hU₂V₂ hV₁V₂
      (a₁ • ((fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom b₁ •
        ((1 : T₁.A) ⊗ₜ[T₂.A] ((1 : T₂.A) ⊗ₜ[F₂.A] x)))) = a₁ ⊗ₜ[F₁.A] (b₁ • E.map θ x)
    rw [map_smul, map_smul, fiberModTransition_tmul, fiberModMap_tmul, one_smul, map_one,
        ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one]
    congr 1
    change a₁ * (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom b₁ =
      (fiberMor f hf T₁ V₁ hV₁ hU₁V₁).ringHom b₁ * a₁
    rw [mul_comm]
  exact Function.bijective_iff_has_inverse.mpr ⟨inv, hleft, hright⟩

/-- Forward map `Φ_V : FiberMod T V →ₗ[T.A] F.val T` for ANY `F` and `η : E ⟶ f_* F`. -/
private noncomputable def fiberToPullbackWith {k : Type} [CommRing k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY) (F : CrisPMod k X sX)
    (η : CrisPModHom E (pushforward sY f F))
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    FiberMod f hf E T V hV hUV →ₗ[T.A] F.val T :=
  let FT := fiberObj f hf T V hV hUV
  let φF := fiberMor f hf T V hV hUV
  tensorBaseChange φF.ringHom
    { toFun := fun x : E.val FT => (η.app FT x).1 T φF
      map_zero' := by change (η.app FT 0).1 T φF = 0; rw [map_zero]; rfl
      map_add' := fun x₁ x₂ => by change (η.app FT (x₁ + x₂)).1 T φF = _; rw [map_add]; rfl }
    fun b x => congrArg (fun s => s.1 T φF) (map_smul (η.app FT) b x)

private lemma fiberToPullbackWith_tmul {k : Type} [CommRing k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY) (F : CrisPMod k X sX)
    (η : CrisPModHom E (pushforward sY f F))
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (a : T.A) (x : E.val (fiberObj f hf T V hV hUV)) :
    let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
      (fiberMor f hf T V hV hUV).ringHom.toAlgebra
    fiberToPullbackWith f hf E F η T V hV hUV (a ⊗ₜ[_] x) =
      a • (η.app (fiberObj f hf T V hV hUV) x).1 T (fiberMor f hf T V hV hUV) := rfl

private lemma fiberToPullbackWith_naturality {k : Type} [CommRing k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY) (F : CrisPMod k X sX)
    (η : CrisPModHom E (pushforward sY f F))
    {T₁ T : CrisObj k X sX} (ψ : CrisHom T₁ T) {W V : Y.Opens}
    (hW : IsAffineOpen W) (hU₁W : T₁.U ≤ f ⁻¹ᵁ W)
    (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) (hWV : W ≤ V)
    (w : FiberMod f hf E T V hV hUV) :
    F.map ψ (fiberToPullbackWith f hf E F η T V hV hUV w) =
      fiberToPullbackWith f hf E F η T₁ W hW hU₁W
        (fiberModMap f hf E ψ hW hU₁W hV hUV hWV w) := by
  let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
    (fiberMor f hf T V hV hUV).ringHom.toAlgebra
  refine TensorProduct.induction_on w (by simp) ?_ (fun w₁ w₂ h₁ h₂ => by
    simp [map_add, h₁, h₂])
  intro a x
  rw [fiberModMap_tmul, fiberToPullbackWith_tmul, fiberToPullbackWith_tmul,
      F.map_smul, (η.app _ x).2 ψ _]
  congr 1
  have hnat : (η.app _ (E.map (fiberObjMap f hf ψ hW hU₁W hV hUV hWV) x)).1 T₁
        (fiberMor f hf T₁ W hW hU₁W) =
      (η.app _ x).1 T₁
        ((fiberMor f hf T₁ W hW hU₁W).compRight (fiberObjMap f hf ψ hW hU₁W hV hUV hWV)) :=
    congrArg (fun s => s.1 T₁ (fiberMor f hf T₁ W hW hU₁W))
      (η.naturality (fiberObjMap f hf ψ hW hU₁W hV hUV hWV) x)
  rw [hnat, fiberMor_compRight_fiberObjMap]

/-- Forward map `Φ_V : FiberMod T V →ₗ[T.A] (pullback sX f E).val T`. -/
private noncomputable abbrev fiberToPullback {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    FiberMod f hf E T V hV hUV →ₗ[T.A] (pullback sX f E).val T :=
  fiberToPullbackWith f hf E (pullback sX f E) (pullbackUnit sX f E) T V hV hUV

/-- Local section on `T.localize (C.g i)` for a generator `(T', φ, x)` in `FiberMod T V`. -/
private noncomputable def genToFiberLoc {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T')
    (g : T.A) (W : Y.Opens) (hW : IsAffineOpen W) (hW_le : W ≤ V ⊓ T'.U)
    (hUW : (T.localize g).U ≤ f ⁻¹ᵁ W) :
    Localization.Away g ⊗[T.A] FiberMod f hf E T V hV hUV :=
  let Ti := T.localize g
  let _ : Algebra (fiberObj f hf Ti W hW hUW).A Ti.A :=
    (fiberMor f hf Ti W hW hUW).ringHom.toAlgebra
  let e := Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor g)
    hW hUW hV hUV (le_trans hW_le inf_le_left))
  localizeTensorEquiv T g (FiberMod f hf E T V hV hUV)
    (e.symm ((1 : Ti.A) ⊗ₜ[_]
      E.map (fiberLift f hf ((T.localizeMor g).compLeft φ) W hW hUW
        (le_trans hW_le inf_le_right)) x))

private lemma genToFiberLoc_eval {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T')
    {g₁ g₂ : T.A} (hdvd : g₁ ∣ g₂) {W : Y.Opens} (hW : IsAffineOpen W)
    (hW_le : W ≤ V ⊓ T'.U) (hUW : (T.localize g₁).U ≤ f ⁻¹ᵁ W)
    (d : (T.localize g₂).A) {Z : Y.Opens} (hZ : IsAffineOpen Z)
    (hUZ : ((T.localize g₂).localize d).U ≤ f ⁻¹ᵁ Z) (hZW : Z ≤ W) :
    let Tij := T.localize g₂
    let Tijl := Tij.localize d
    let ψijl : CrisHom Tijl T := (Tij.localizeMor d).comp (T.localizeMor g₂)
    let _ : Algebra (fiberObj f hf Tijl Z hZ hUZ).A Tijl.A :=
      (fiberMor f hf Tijl Z hZ hUZ).ringHom.toAlgebra
    let _ : Algebra T.A Tij.A := (T.localizeMor g₂).ringHom.toAlgebra
    let _ : Algebra Tij.A Tijl.A := (Tij.localizeMor d).ringHom.toAlgebra
    let _ : Algebra T.A Tijl.A :=
      ((Tij.localizeMor d).ringHom.comp (T.localizeMor g₂).ringHom).toAlgebra
    let Fijl : Tijl.A ⊗[T.A] FiberMod f hf E T V hV hUV →ₗ[Tijl.A]
        FiberMod f hf E Tijl Z hZ hUZ :=
      fiberModTransition f hf E ψijl hZ hUZ hV hUV (le_trans hZW (le_trans hW_le inf_le_left))
    let eij := localizeTensorEquiv T g₂ (FiberMod f hf E T V hV hUV)
    let eijl := localizeTensorEquiv Tij d (Tij.A ⊗[T.A] FiberMod f hf E T V hV hUV)
    let collapse := tensorCollapse (T.localizeMor g₂).ringHom (Tij.localizeMor d).ringHom
      (FiberMod f hf E T V hV hUV)
    Fijl (collapse (eijl.symm ((1 : Localization.Away d) ⊗ₜ[Tij.A]
      (eij.symm (LinearMap.rTensor (FiberMod f hf E T V hV hUV) (locDivAlg hdvd)
        (genToFiberLoc f hf hE T V hV hUV φ x g₁ W hW hW_le hUW)))))) =
    (1 : Tijl.A) ⊗ₜ[_] E.map (fiberLift f hf (ψijl.compLeft φ) Z hZ hUZ
      (le_trans hZW (le_trans hW_le inf_le_right))) x := by
  intro Tij Tijl ψijl _ _ _ _ Fijl eij eijl collapse
  have hZ_V : Z ≤ V := le_trans hZW (le_trans hW_le inf_le_left)
  have hFijl_tmul : ∀ (c : Tijl.A) (m : FiberMod f hf E T V hV hUV),
      Fijl (c ⊗ₜ[T.A] m) = c • fiberModMap f hf E ψijl hZ hUZ hV hUV hZ_V m :=
    fun _ _ => rfl
  let ψr : CrisHom Tijl (T.localize g₁) := (Tij.localizeMor d).comp (T.localizeDiv hdvd)
  have hψr_comp : ψr.comp (T.localizeMor g₁) = ψijl := by
    rw [CrisHom.comp_assoc, T.localizeDiv_comp]
  let _ : Algebra T.A (T.localize g₁).A := (T.localizeMor g₁).ringHom.toAlgebra
  have hstep : ∀ t : (T.localize g₁).A ⊗[T.A] FiberMod f hf E T V hV hUV,
      Fijl (collapse (eijl.symm ((1 : Localization.Away d) ⊗ₜ[Tij.A]
        (eij.symm (LinearMap.rTensor (FiberMod f hf E T V hV hUV) (locDivAlg hdvd)
          (localizeTensorEquiv T g₁ _ t)))))) =
      fiberModMap f hf E ψr hZ hUZ hW hUW hZW
        (fiberModTransition f hf E (T.localizeMor g₁) hW hUW hV hUV
          (le_trans hW_le inf_le_left) t) := fun t => by
    refine TensorProduct.induction_on t
      (by rw [map_zero, map_zero, map_zero, TensorProduct.tmul_zero, map_zero, map_zero,
              map_zero, map_zero, map_zero]) ?_
      (fun t₁ t₂ h₁ h₂ => by
        rw [map_add, map_add, map_add, TensorProduct.tmul_add, map_add, map_add, map_add,
            map_add, map_add, h₁, h₂])
    intro b m
    let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
      (fiberMor f hf T V hV hUV).ringHom.toAlgebra
    refine TensorProduct.induction_on m
      (by rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, TensorProduct.tmul_zero,
              map_zero, map_zero, map_zero, map_zero, map_zero]) ?_
      (fun m₁ m₂ h₁ h₂ => by
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, TensorProduct.tmul_add,
            map_add, map_add, map_add, map_add, map_add, h₁, h₂])
    intro a u
    have hloc_eq : (Tij.localizeMor d).ringHom
        (awayToLoc T g₂ (locDivHom hdvd (locToAway T g₁ b))) = ψr.ringHom b := by
      change (Tij.localizeMor d).ringHom (locDivHom hdvd (locToAway T g₁ b)) = _
      rw [locDivHom_eq_localizeDiv]; rfl
    rw [localizeTensorEquiv_tmul, LinearMap.rTensor_tmul]
    change Fijl (collapse ((1 : Tijl.A) ⊗ₜ[Tij.A]
      ((awayToLoc T g₂ (locDivHom hdvd (locToAway T g₁ b))) ⊗ₜ[T.A] (a ⊗ₜ[_] u)))) = _
    rw [tensorCollapse_tmul, one_mul, hFijl_tmul, fiberModTransition_tmul,
        fiberModMap_tmul, fiberModMap_tmul, hloc_eq, fiberModMap_smul, fiberModMap_tmul,
        ← E.map_comp, fiberObjMap_comp, hψr_comp]
    have hcomp_a : ψr.ringHom ((T.localizeMor g₁).ringHom a) = ψijl.ringHom a :=
      congrArg (fun m => m.ringHom a) hψr_comp
    rw [hcomp_a]
  dsimp only [genToFiberLoc]
  rw [hstep]
  let _ : Algebra (fiberObj f hf (T.localize g₁) W hW hUW).A (T.localize g₁).A :=
    (fiberMor f hf (T.localize g₁) W hW hUW).ringHom.toAlgebra
  have happly : fiberModTransition f hf E (T.localizeMor g₁) hW hUW hV hUV
      (le_trans hW_le inf_le_left)
      ((Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor g₁)
        hW hUW hV hUV (le_trans hW_le inf_le_left))).symm
        ((1 : (T.localize g₁).A) ⊗ₜ[_]
          E.map (fiberLift f hf ((T.localizeMor g₁).compLeft φ) W hW hUW
            (le_trans hW_le inf_le_right)) x)) =
      (1 : (T.localize g₁).A) ⊗ₜ[_]
        E.map (fiberLift f hf ((T.localizeMor g₁).compLeft φ) W hW hUW
          (le_trans hW_le inf_le_right)) x :=
    (Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor g₁)
      hW hUW hV hUV (le_trans hW_le inf_le_left))).apply_symm_apply _
  rw [happly, fiberModMap_tmul, map_one, ← E.map_comp, fiberObjMap_comp_fiberLift,
      ← CrisHomOver.compLeft_assoc, hψr_comp]

private lemma genToFiberLoc_compat {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T')
    (C : CanonCover T) (W : Fin C.m → Y.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (hW_le : ∀ i, W i ≤ V ⊓ T'.U) (hUW : ∀ i, (T.localize (C.g i)).U ≤ f ⁻¹ᵁ W i)
    (i j : Fin C.m) :
    LinearMap.rTensor (FiberMod f hf E T V hV hUV)
      (locDivAlg (g := C.g i) (h := C.g i * C.g j) ⟨C.g j, rfl⟩)
      (genToFiberLoc f hf hE T V hV hUV φ x (C.g i) (W i) (hW i) (hW_le i) (hUW i)) =
    LinearMap.rTensor (FiberMod f hf E T V hV hUV)
      (locDivAlg (g := C.g j) (h := C.g i * C.g j) ⟨C.g i, mul_comm _ _⟩)
      (genToFiberLoc f hf hE T V hV hUV φ x (C.g j) (W j) (hW j) (hW_le j) (hUW j)) := by
  let Tij := T.localize (C.g i * C.g j)
  let _ : Algebra T.A Tij.A := (T.localizeMor (C.g i * C.g j)).ringHom.toAlgebra
  have hUij : Tij.U ≤ f ⁻¹ᵁ (W i ⊓ W j) := fun pt hpt =>
    ⟨(T.localizeDiv (g := C.g i) (h := C.g i * C.g j) ⟨C.g j, rfl⟩).hU' hpt |> hUW i,
     (T.localizeDiv (g := C.g j) (h := C.g i * C.g j) ⟨C.g i, mul_comm _ _⟩).hU' hpt |> hUW j⟩
  obtain ⟨D, Z, hZ, hZ_le, hUZ⟩ := exists_canonCover_maps_into_affine_le f Tij (W i ⊓ W j) hUij
  let eij := localizeTensorEquiv T (C.g i * C.g j) (FiberMod f hf E T V hV hUV)
  apply eij.symm.injective
  apply sub_eq_zero.mp
  apply module_localize_separated (A := Tij.A) D.span_top
  intro l
  let Tijl := Tij.localize (D.g l)
  let ψijl : CrisHom Tijl T := (Tij.localizeMor (D.g l)).comp (T.localizeMor (C.g i * C.g j))
  have hZ_V : Z l ≤ V :=
    le_trans (le_trans (hZ_le l) inf_le_left) (le_trans (hW_le i) inf_le_left)
  let _ : Algebra Tij.A Tijl.A := (Tij.localizeMor (D.g l)).ringHom.toAlgebra
  let _ : Algebra T.A Tijl.A :=
    ((Tij.localizeMor (D.g l)).ringHom.comp (T.localizeMor (C.g i * C.g j)).ringHom).toAlgebra
  let Fijl : Tijl.A ⊗[T.A] FiberMod f hf E T V hV hUV →ₗ[Tijl.A]
      FiberMod f hf E Tijl (Z l) (hZ l) (hUZ l) :=
    fiberModTransition f hf E ψijl (hZ l) (hUZ l) hV hUV hZ_V
  have hbij_ijl : Function.Bijective Fijl :=
    fiberModTransition_bijective f hf hE ψijl (hZ l) (hUZ l) hV hUV hZ_V
  let eijl := localizeTensorEquiv Tij (D.g l) (Tij.A ⊗[T.A] FiberMod f hf E T V hV hUV)
  let collapse := tensorCollapse (T.localizeMor (C.g i * C.g j)).ringHom
    (Tij.localizeMor (D.g l)).ringHom (FiberMod f hf E T V hV hUV)
  have hcollapse_inj : Function.Injective collapse := (tensorCollapse_bijective _ _ _).1
  rw [TensorProduct.tmul_sub, sub_eq_zero]
  apply eijl.symm.injective
  apply hcollapse_inj
  apply hbij_ijl.1
  have hEi := genToFiberLoc_eval f hf hE T V hV hUV φ x ⟨C.g j, rfl⟩ (hW i) (hW_le i) (hUW i)
    (D.g l) (hZ l) (hUZ l) (le_trans (hZ_le l) inf_le_left)
  have hEj := genToFiberLoc_eval f hf hE T V hV hUV φ x ⟨C.g i, mul_comm _ _⟩ (hW j) (hW_le j)
    (hUW j) (D.g l) (hZ l) (hUZ l) (le_trans (hZ_le l) inf_le_right)
  exact hEi.trans hEj.symm

private lemma genToFiber_of_glue {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T')
    (C : CanonCover T) (W : Fin C.m → Y.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (hW_le : ∀ i, W i ≤ V ⊓ T'.U) (hUW : ∀ i, (T.localize (C.g i)).U ≤ f ⁻¹ᵁ W i)
    (z : FiberMod f hf E T V hV hUV)
    (hz : ∀ i : Fin C.m, (1 : Localization.Away (C.g i)) ⊗ₜ[T.A] z =
      genToFiberLoc f hf hE T V hV hUV φ x (C.g i) (W i) (hW i) (hW_le i) (hUW i))
    {T₁ : CrisObj k X sX} (ψ : CrisHom T₁ T) {W₁ : Y.Opens} (hW₁ : IsAffineOpen W₁)
    (hU₁W₁ : T₁.U ≤ f ⁻¹ᵁ W₁) (hW₁V : W₁ ≤ V) (hW₁T' : W₁ ≤ T'.U) :
    let _ : Algebra (fiberObj f hf T₁ W₁ hW₁ hU₁W₁).A T₁.A :=
      (fiberMor f hf T₁ W₁ hW₁ hU₁W₁).ringHom.toAlgebra
    fiberModMap f hf E ψ hW₁ hU₁W₁ hV hUV hW₁V z =
      (1 : T₁.A) ⊗ₜ[_] E.map (fiberLift f hf (ψ.compLeft φ) W₁ hW₁ hU₁W₁ hW₁T') x := by
  let _ : Algebra (fiberObj f hf T₁ W₁ hW₁ hU₁W₁).A T₁.A :=
    (fiberMor f hf T₁ W₁ hW₁ hU₁W₁).ringHom.toAlgebra
  let C₁ := C.pullback ψ
  apply sub_eq_zero.mp
  apply module_localize_separated C₁.span_top
  intro i
  let T₁i := T₁.localize (C₁.g i)
  let _ : Algebra T₁.A T₁i.A := (T₁.localizeMor (C₁.g i)).ringHom.toAlgebra
  have hU₁i : T₁i.U ≤ f ⁻¹ᵁ (W₁ ⊓ W i) := fun pt hpt =>
    ⟨hU₁W₁ ((T₁.localizeMor (C₁.g i)).hU' hpt),
     hUW i ((ψ.localizeMap (C.g i)).hU' hpt)⟩
  obtain ⟨D, Z, hZ, hZ_le, hUZ⟩ := exists_canonCover_maps_into_affine_le f T₁i (W₁ ⊓ W i) hU₁i
  let M₁ := FiberMod f hf E T₁ W₁ hW₁ hU₁W₁
  let e1i := localizeTensorEquiv T₁ (C₁.g i) M₁
  apply e1i.symm.injective
  rw [map_zero]
  apply module_localize_separated (A := T₁i.A) D.span_top
  intro l
  let T₁il := T₁i.localize (D.g l)
  let ψil : CrisHom T₁il T₁ := (T₁i.localizeMor (D.g l)).comp (T₁.localizeMor (C₁.g i))
  let χil : CrisHom T₁il (T.localize (C.g i)) :=
    (T₁i.localizeMor (D.g l)).comp (ψ.localizeMap (C.g i))
  have hχ_comp : χil.comp (T.localizeMor (C.g i)) = ψil.comp ψ := by
    rw [CrisHom.comp_assoc, ψ.localizeMap_comp, ← CrisHom.comp_assoc]
  have hZ_W₁ : Z l ≤ W₁ := le_trans (hZ_le l) inf_le_left
  have hZ_Wi : Z l ≤ W i := le_trans (hZ_le l) inf_le_right
  let _ : Algebra T₁i.A T₁il.A := (T₁i.localizeMor (D.g l)).ringHom.toAlgebra
  let _ : Algebra T₁.A T₁il.A :=
    ((T₁i.localizeMor (D.g l)).ringHom.comp (T₁.localizeMor (C₁.g i)).ringHom).toAlgebra
  let Fil : T₁il.A ⊗[T₁.A] M₁ →ₗ[T₁il.A] FiberMod f hf E T₁il (Z l) (hZ l) (hUZ l) :=
    fiberModTransition f hf E ψil (hZ l) (hUZ l) hW₁ hU₁W₁ hZ_W₁
  have hFil_tmul : ∀ (c : T₁il.A) (m : M₁),
      Fil (c ⊗ₜ[T₁.A] m) = c • fiberModMap f hf E ψil (hZ l) (hUZ l) hW₁ hU₁W₁ hZ_W₁ m :=
    fun _ _ => rfl
  have hbij : Function.Bijective Fil :=
    fiberModTransition_bijective f hf hE ψil (hZ l) (hUZ l) hW₁ hU₁W₁ hZ_W₁
  let e1il := localizeTensorEquiv T₁i (D.g l) (T₁i.A ⊗[T₁.A] M₁)
  let collapse := tensorCollapse (T₁.localizeMor (C₁.g i)).ringHom
    (T₁i.localizeMor (D.g l)).ringHom M₁
  have hcollapse_inj : Function.Injective collapse := (tensorCollapse_bijective _ _ _).1
  apply e1il.symm.injective
  apply hcollapse_inj
  apply hbij.1
  rw [map_zero, map_zero]
  change Fil (collapse (e1il.symm ((1 : Localization.Away (D.g l)) ⊗ₜ[T₁i.A]
        e1i.symm ((1 : Localization.Away (C₁.g i)) ⊗ₜ[T₁.A]
          (fiberModMap f hf E ψ hW₁ hU₁W₁ hV hUV hW₁V z -
            (1 : T₁.A) ⊗ₜ[_] E.map (fiberLift f hf (ψ.compLeft φ) W₁ hW₁ hU₁W₁ hW₁T') x))))) =
    Fil 0
  rw [map_zero, localizeTensorEquiv_symm_tmul, localizeTensorEquiv_symm_tmul,
      awayToLoc_one, awayToLoc_one, tensorCollapse_tmul, map_one, mul_one, hFil_tmul,
      one_smul, map_sub, sub_eq_zero, fiberModMap_tmul,
      map_one, ← E.map_comp, fiberObjMap_comp_fiberLift, ← CrisHomOver.compLeft_assoc]
  have hcomp_z : ∀ m : FiberMod f hf E T V hV hUV,
      fiberModMap f hf E ψil (hZ l) (hUZ l) hW₁ hU₁W₁ hZ_W₁
        (fiberModMap f hf E ψ hW₁ hU₁W₁ hV hUV hW₁V m) =
      fiberModMap f hf E χil (hZ l) (hUZ l) (hW i) (hUW i) hZ_Wi
        (fiberModMap f hf E (T.localizeMor (C.g i)) (hW i) (hUW i) hV hUV
          (le_trans (hW_le i) inf_le_left) m) := fun m => by
    let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
      (fiberMor f hf T V hV hUV).ringHom.toAlgebra
    refine TensorProduct.induction_on m (by simp) ?_ (fun m₁ m₂ h₁ h₂ => by
      simp [map_add, h₁, h₂])
    intro a u
    rw [fiberModMap_tmul, fiberModMap_tmul, fiberModMap_tmul, fiberModMap_tmul,
        ← E.map_comp, ← E.map_comp, fiberObjMap_comp, fiberObjMap_comp, hχ_comp]
    have hcomp_a : χil.ringHom ((T.localizeMor (C.g i)).ringHom a) =
        ψil.ringHom (ψ.ringHom a) := congrArg (fun m => m.ringHom a) hχ_comp
    rw [hcomp_a]
  rw [hcomp_z z]
  let _ : Algebra (fiberObj f hf (T.localize (C.g i)) (W i) (hW i) (hUW i)).A
      (T.localize (C.g i)).A :=
    (fiberMor f hf (T.localize (C.g i)) (W i) (hW i) (hUW i)).ringHom.toAlgebra
  have hz_i : fiberModMap f hf E (T.localizeMor (C.g i)) (hW i) (hUW i) hV hUV
      (le_trans (hW_le i) inf_le_left) z =
      (1 : (T.localize (C.g i)).A) ⊗ₜ[_]
        E.map (fiberLift f hf ((T.localizeMor (C.g i)).compLeft φ) (W i) (hW i) (hUW i)
          (le_trans (hW_le i) inf_le_right)) x := by
    let _ : Algebra T.A (T.localize (C.g i)).A := (T.localizeMor (C.g i)).ringHom.toAlgebra
    have h1 : fiberModTransition f hf E (T.localizeMor (C.g i)) (hW i) (hUW i) hV hUV
        (le_trans (hW_le i) inf_le_left) ((1 : (T.localize (C.g i)).A) ⊗ₜ[T.A] z) =
        fiberModMap f hf E (T.localizeMor (C.g i)) (hW i) (hUW i) hV hUV
          (le_trans (hW_le i) inf_le_left) z := by
      rw [fiberModTransition_tmul, one_smul]
    have hz' : (1 : (T.localize (C.g i)).A) ⊗ₜ[T.A] z =
        (localizeTensorEquiv T (C.g i) (FiberMod f hf E T V hV hUV)).symm
          (genToFiberLoc f hf hE T V hV hUV φ x (C.g i) (W i) (hW i) (hW_le i) (hUW i)) := by
      rw [← hz i, localizeTensorEquiv_symm_tmul, awayToLoc_one]
    rw [← h1, hz']
    dsimp only [genToFiberLoc]
    rw [LinearEquiv.symm_apply_apply]
    exact (Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (C.g i))
      (hW i) (hUW i) hV hUV (le_trans (hW_le i) inf_le_left))).apply_symm_apply _
  rw [hz_i, fiberModMap_tmul, map_one, ← E.map_comp, fiberObjMap_comp_fiberLift,
      ← CrisHomOver.compLeft_assoc, hχ_comp]

/-- Helper: given `T` with `T.U ≤ f ⁻¹ᵁ V` and a generator `(T', φ, x)`, construct its canonical
image in `FiberMod f hf E T V hV hUV` by refining `T` into affine opens `W_i ≤ V ⊓ T'.U`. -/
private lemma exists_genToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T') :
    ∃ z : FiberMod f hf E T V hV hUV,
      ∀ {T₁ : CrisObj k X sX} (ψ : CrisHom T₁ T) {W : Y.Opens} (hW : IsAffineOpen W)
        (hU₁W : T₁.U ≤ f ⁻¹ᵁ W) (hWV : W ≤ V) (hWT' : W ≤ T'.U),
        let _ : Algebra (fiberObj f hf T₁ W hW hU₁W).A T₁.A :=
          (fiberMor f hf T₁ W hW hU₁W).ringHom.toAlgebra
        fiberModMap f hf E ψ hW hU₁W hV hUV hWV z =
          (1 : T₁.A) ⊗ₜ[_] E.map (fiberLift f hf (ψ.compLeft φ) W hW hU₁W hWT') x := by
  obtain ⟨C, W, hW, hW_le, hUW⟩ :=
    exists_canonCover_maps_into_affine_le f T (V ⊓ T'.U) (le_inf hUV φ.hU)
  obtain ⟨z, hz⟩ := module_localize_glue C.span_top
    (fun i => genToFiberLoc f hf hE T V hV hUV φ x (C.g i) (W i) (hW i) (hW_le i) (hUW i))
    (genToFiberLoc_compat f hf hE T V hV hUV φ x C W hW hW_le hUW)
  exact ⟨z, fun {_} ψ {_} hW₁ hU₁W₁ hW₁V hW₁T' =>
    genToFiber_of_glue f hf hE T V hV hUV φ x C W hW hW_le hUW z hz ψ hW₁ hU₁W₁ hW₁V hW₁T'⟩

private noncomputable def genToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T') :
    FiberMod f hf E T V hV hUV :=
  (exists_genToFiber f hf hE T V hV hUV φ x).choose

private lemma genToFiber_spec {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T')
    {T₁ : CrisObj k X sX} (ψ : CrisHom T₁ T) {W : Y.Opens} (hW : IsAffineOpen W)
    (hU₁W : T₁.U ≤ f ⁻¹ᵁ W) (hWV : W ≤ V) (hWT' : W ≤ T'.U) :
    let _ : Algebra (fiberObj f hf T₁ W hW hU₁W).A T₁.A :=
      (fiberMor f hf T₁ W hW hU₁W).ringHom.toAlgebra
    fiberModMap f hf E ψ hW hU₁W hV hUV hWV (genToFiber f hf hE T V hV hUV φ x) =
      (1 : T₁.A) ⊗ₜ[_] E.map (fiberLift f hf (ψ.compLeft φ) W hW hU₁W hWT') x :=
  (exists_genToFiber f hf hE T V hV hUV φ x).choose_spec ψ hW hU₁W hWV hWT'

/-- Two elements of `FiberMod f hf E T V hV hUV` are equal if they become equal on every piece of
a `CanonCover` mapping into affine opens `W i ≤ V`. -/
private lemma fiberMod_eq_of_cover {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    {T : CrisObj k X sX} {V : Y.Opens} (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (C : CanonCover T) (W : Fin C.m → Y.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (hWV : ∀ i, W i ≤ V) (hUW : ∀ i, (T.localize (C.g i)).U ≤ f ⁻¹ᵁ W i)
    {z₁ z₂ : FiberMod f hf E T V hV hUV}
    (h : ∀ i : Fin C.m,
      fiberModMap f hf E (T.localizeMor (C.g i)) (hW i) (hUW i) hV hUV (hWV i) z₁ =
        fiberModMap f hf E (T.localizeMor (C.g i)) (hW i) (hUW i) hV hUV (hWV i) z₂) :
    z₁ = z₂ := by
  apply sub_eq_zero.mp
  apply module_localize_separated C.span_top (z₁ - z₂)
  intro i
  apply (localizeTensorEquiv T (C.g i) (FiberMod f hf E T V hV hUV)).symm.injective
  rw [map_zero, localizeTensorEquiv_symm_tmul]
  apply (fiberModTransition_bijective f hf hE (T.localizeMor (C.g i))
    (hW i) (hUW i) hV hUV (hWV i)).1
  rw [map_zero, fiberModTransition_tmul, awayToLoc_one, one_smul, map_sub, h i, sub_self]

/-- Step 1 of backward map `Ψ_V`: lift generators from `PreRaw f E T₁` to `FiberMod`. -/
private noncomputable def rawToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T₁ : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hU₁V : T₁.U ≤ f ⁻¹ᵁ V) :
    PreRaw f E T₁ →ₗ[T₁.A] FiberMod f hf E T₁ V hV hU₁V :=
  Finsupp.linearCombination T₁.A fun g : PreGen f E T₁ =>
    genToFiber f hf hE T₁ V hV hU₁V g.2.1 g.2.2

private lemma rawToFiber_single {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T₁ : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hU₁V : T₁.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f T₁ T') (a : T₁.A) (x : E.val T') :
    rawToFiber f hf hE T₁ V hV hU₁V (preSingle f E T₁ φ a x) =
      a • genToFiber f hf hE T₁ V hV hU₁V φ x :=
  Finsupp.linearCombination_single T₁.A a (⟨_, φ, x⟩ : PreGen f E T₁)

private noncomputable def preToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T₁ : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hU₁V : T₁.U ≤ f ⁻¹ᵁ V) :
    (prePullback sX f E).val T₁ →ₗ[T₁.A] FiberMod f hf E T₁ V hV hU₁V :=
  (PreRel f E T₁).liftQ (rawToFiber f hf hE T₁ V hV hU₁V) <| by
    refine Submodule.span_le.mpr ?_
    rintro _ ((⟨T', φ, x₁, x₂, rfl⟩ | ⟨T', φ, b, x, rfl⟩) | ⟨T'₁, T'₂, φ, θ, x, rfl⟩)
    · change rawToFiber f hf hE T₁ V hV hU₁V _ = 0
      rw [map_sub, map_add, rawToFiber_single, rawToFiber_single, rawToFiber_single,
          one_smul, one_smul, one_smul, sub_eq_zero]
      obtain ⟨C, W, hW, hW_le, hUW⟩ :=
        exists_canonCover_maps_into_affine_le f T₁ (V ⊓ T'.U) (le_inf hU₁V φ.hU)
      apply fiberMod_eq_of_cover f hf hE hV hU₁V C W hW
        (fun i => le_trans (hW_le i) inf_le_left) hUW
      intro i
      let _ : Algebra (fiberObj f hf (T₁.localize (C.g i)) (W i) (hW i) (hUW i)).A
          (T₁.localize (C.g i)).A :=
        (fiberMor f hf (T₁.localize (C.g i)) (W i) (hW i) (hUW i)).ringHom.toAlgebra
      rw [map_add,
          genToFiber_spec f hf hE T₁ V hV hU₁V φ (x₁ + x₂) (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
          genToFiber_spec f hf hE T₁ V hV hU₁V φ x₁ (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
          genToFiber_spec f hf hE T₁ V hV hU₁V φ x₂ (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
          map_add, TensorProduct.tmul_add]
    · change rawToFiber f hf hE T₁ V hV hU₁V _ = 0
      rw [map_sub, rawToFiber_single, rawToFiber_single, one_smul, sub_eq_zero]
      obtain ⟨C, W, hW, hW_le, hUW⟩ :=
        exists_canonCover_maps_into_affine_le f T₁ (V ⊓ T'.U) (le_inf hU₁V φ.hU)
      apply fiberMod_eq_of_cover f hf hE hV hU₁V C W hW
        (fun i => le_trans (hW_le i) inf_le_left) hUW
      intro i
      let _ : Algebra (fiberObj f hf (T₁.localize (C.g i)) (W i) (hW i) (hUW i)).A
          (T₁.localize (C.g i)).A :=
        (fiberMor f hf (T₁.localize (C.g i)) (W i) (hW i) (hUW i)).ringHom.toAlgebra
      rw [fiberModMap_smul,
          genToFiber_spec f hf hE T₁ V hV hU₁V φ (b • x) (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
          genToFiber_spec f hf hE T₁ V hV hU₁V φ x (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
          E.map_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      congr 1
    · change rawToFiber f hf hE T₁ V hV hU₁V _ = 0
      rw [map_sub, rawToFiber_single, rawToFiber_single, one_smul, one_smul, sub_eq_zero]
      obtain ⟨C, W, hW, hW_le, hUW⟩ :=
        exists_canonCover_maps_into_affine_le f T₁ (V ⊓ T'₁.U) (le_inf hU₁V φ.hU)
      apply fiberMod_eq_of_cover f hf hE hV hU₁V C W hW
        (fun i => le_trans (hW_le i) inf_le_left) hUW
      intro i
      rw [genToFiber_spec f hf hE T₁ V hV hU₁V φ (E.map θ x) (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
          genToFiber_spec f hf hE T₁ V hV hU₁V (φ.compRight θ) x
            (T₁.localizeMor (C.g i)) (hW i) (hUW i)
            (le_trans (hW_le i) inf_le_left) (le_trans (le_trans (hW_le i) inf_le_right) θ.hU'),
          ← E.map_comp, fiberLift_comp_right, CrisHomOver.compLeft_compRight]

private lemma preToFiber_naturality {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    {V : Y.Opens} (hV : IsAffineOpen V) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    (hU₂V : T₂.U ≤ f ⁻¹ᵁ V) (u : (prePullback sX f E).val T₂) :
    preToFiber f hf hE T₁ V hV (le_trans ψ.hU' hU₂V) ((prePullback sX f E).map ψ u) =
      fiberModMap f hf E ψ hV (le_trans ψ.hU' hU₂V) hV hU₂V le_rfl
        (preToFiber f hf hE T₂ V hV hU₂V u) := by
  let mkT₂ : PreRaw f E T₂ →ₗ[T₂.A] (prePullback sX f E).val T₂ := Submodule.mkQ (PreRel f E T₂)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (PreRel f E T₂) u
  have huz : u = mkT₂ z := hz.symm
  rw [huz]
  refine Finsupp.induction z (by rw [map_zero, map_zero, map_zero, map_zero, map_zero]) ?_
  intro g b z' _ _ ih
  rw [map_add, map_add, map_add, map_add, map_add, ih]
  congr 1
  rcases g with ⟨T', φ, x⟩
  change rawToFiber f hf hE T₁ V hV (le_trans ψ.hU' hU₂V)
      (preRawMap f E ψ (preSingle f E T₂ φ b x)) =
    fiberModMap f hf E ψ hV (le_trans ψ.hU' hU₂V) hV hU₂V le_rfl
      (rawToFiber f hf hE T₂ V hV hU₂V (preSingle f E T₂ φ b x))
  rw [preRawMap_single, rawToFiber_single, rawToFiber_single, fiberModMap_smul]
  congr 1
  obtain ⟨C, W, hW, hW_le, hUW⟩ :=
    exists_canonCover_maps_into_affine_le f T₁ (V ⊓ T'.U)
      (le_inf (le_trans ψ.hU' hU₂V) (le_trans ψ.hU' φ.hU))
  apply fiberMod_eq_of_cover f hf hE hV (le_trans ψ.hU' hU₂V) C W hW
    (fun i => le_trans (hW_le i) inf_le_left) hUW
  intro i
  rw [genToFiber_spec f hf hE T₁ V hV (le_trans ψ.hU' hU₂V) (ψ.compLeft φ) x
        (T₁.localizeMor (C.g i)) (hW i) (hUW i)
        (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right)]
  have hcomp_m : ∀ m : FiberMod f hf E T₂ V hV hU₂V,
      fiberModMap f hf E (T₁.localizeMor (C.g i)) (hW i) (hUW i) hV (le_trans ψ.hU' hU₂V)
        (le_trans (hW_le i) inf_le_left)
        (fiberModMap f hf E ψ hV (le_trans ψ.hU' hU₂V) hV hU₂V le_rfl m) =
      fiberModMap f hf E ((T₁.localizeMor (C.g i)).comp ψ) (hW i) (hUW i) hV hU₂V
        (le_trans (hW_le i) inf_le_left) m := fun m => by
    let _ : Algebra (fiberObj f hf T₂ V hV hU₂V).A T₂.A :=
      (fiberMor f hf T₂ V hV hU₂V).ringHom.toAlgebra
    refine TensorProduct.induction_on m (by simp) ?_ (fun m₁ m₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro a v
    rw [fiberModMap_tmul, fiberModMap_tmul, fiberModMap_tmul, ← E.map_comp, fiberObjMap_comp]; rfl
  rw [hcomp_m,
      genToFiber_spec f hf hE T₂ V hV hU₂V φ x ((T₁.localizeMor (C.g i)).comp ψ) (hW i) (hUW i)
        (le_trans (hW_le i) inf_le_left) (le_trans (hW_le i) inf_le_right),
      CrisHomOver.compLeft_assoc]

/-- Step 2 of backward map `Ψ_V`: descend through `sepPMod`. -/
private noncomputable def sepToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T₁ : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hU₁V : T₁.U ≤ f ⁻¹ᵁ V) :
    (sepPMod (prePullback sX f E)).val T₁ →ₗ[T₁.A] FiberMod f hf E T₁ V hV hU₁V :=
  (sepSubmodule (prePullback sX f E) T₁).liftQ (preToFiber f hf hE T₁ V hV hU₁V) <| by
    rintro u ⟨C, hC⟩
    change preToFiber f hf hE T₁ V hV hU₁V u = 0
    apply fiberMod_eq_of_cover f hf hE hV hU₁V C (fun _ => V) (fun _ => hV) (fun _ => le_rfl)
      (fun i => le_trans (T₁.localizeMor (C.g i)).hU' hU₁V)
    intro i
    rw [map_zero, ← preToFiber_naturality f hf hE hV (T₁.localizeMor (C.g i)) hU₁V u,
        hC i, map_zero]

private lemma sepToFiber_naturality {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    {V : Y.Opens} (hV : IsAffineOpen V) {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂)
    (hU₂V : T₂.U ≤ f ⁻¹ᵁ V) (u : (sepPMod (prePullback sX f E)).val T₂) :
    sepToFiber f hf hE T₁ V hV (le_trans ψ.hU' hU₂V) ((sepPMod (prePullback sX f E)).map ψ u) =
      fiberModMap f hf E ψ hV (le_trans ψ.hU' hU₂V) hV hU₂V le_rfl
        (sepToFiber f hf hE T₂ V hV hU₂V u) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact preToFiber_naturality f hf hE hV ψ hU₂V v

/-- Step 3 of backward map `Ψ_V`: glue a compatible family in `sepPMod (prePullback)` into
`FiberMod`. -/
private lemma pullbackToFiber_glue_exists {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (fm : CompatFam (sepPMod (prePullback sX f E)) T) :
    ∃ w : FiberMod f hf E T V hV hUV,
      ∀ i : Fin fm.C.m,
        fiberModMap f hf E (T.localizeMor (fm.C.g i)) hV
          (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl w =
        sepToFiber f hf hE (T.localize (fm.C.g i)) V hV
          (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) (fm.s i) := by
  let sM (i : Fin fm.C.m) : Localization.Away (fm.C.g i) ⊗[T.A] FiberMod f hf E T V hV hUV :=
    localizeTensorEquiv T (fm.C.g i) (FiberMod f hf E T V hV hUV)
      ((Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g i))
        hV (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl)).symm
        (sepToFiber f hf hE (T.localize (fm.C.g i)) V hV
          (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) (fm.s i)))
  have hsM_compat : ∀ i j : Fin fm.C.m,
      LinearMap.rTensor (FiberMod f hf E T V hV hUV)
        (locDivAlg (g := fm.C.g i) (h := fm.C.g i * fm.C.g j) ⟨fm.C.g j, rfl⟩) (sM i) =
      LinearMap.rTensor (FiberMod f hf E T V hV hUV)
        (locDivAlg (g := fm.C.g j) (h := fm.C.g i * fm.C.g j) ⟨fm.C.g i, mul_comm _ _⟩) (sM j) := by
    intro i j
    let eij := localizeTensorEquiv T (fm.C.g i * fm.C.g j) (FiberMod f hf E T V hV hUV)
    apply eij.symm.injective
    apply (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g i * fm.C.g j))
      hV (le_trans (T.localizeMor (fm.C.g i * fm.C.g j)).hU' hUV) hV hUV le_rfl).1
    have hstep : ∀ (r : Fin fm.C.m) (hdvd : fm.C.g r ∣ fm.C.g i * fm.C.g j)
        (t : (let _ : Algebra T.A (T.localize (fm.C.g r)).A :=
            (T.localizeMor (fm.C.g r)).ringHom.toAlgebra
          (T.localize (fm.C.g r)).A ⊗[T.A] FiberMod f hf E T V hV hUV)),
        fiberModTransition f hf E (T.localizeMor (fm.C.g i * fm.C.g j)) hV
          (le_trans (T.localizeMor (fm.C.g i * fm.C.g j)).hU' hUV) hV hUV le_rfl
          (eij.symm (LinearMap.rTensor (FiberMod f hf E T V hV hUV) (locDivAlg hdvd)
            (localizeTensorEquiv T (fm.C.g r) _ t))) =
        fiberModMap f hf E (T.localizeDiv hdvd) hV
          (le_trans (T.localizeMor (fm.C.g i * fm.C.g j)).hU' hUV) hV
          (le_trans (T.localizeMor (fm.C.g r)).hU' hUV) le_rfl
          (fiberModTransition f hf E (T.localizeMor (fm.C.g r)) hV
            (le_trans (T.localizeMor (fm.C.g r)).hU' hUV) hV hUV le_rfl t) := by
      intro r hdvd t
      let _ : Algebra T.A (T.localize (fm.C.g r)).A :=
        (T.localizeMor (fm.C.g r)).ringHom.toAlgebra
      refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
        simp [map_add, h₁, h₂])
      intro b m
      let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
        (fiberMor f hf T V hV hUV).ringHom.toAlgebra
      refine TensorProduct.induction_on m (by simp) ?_ (fun m₁ m₂ h₁ h₂ => by
        simp [TensorProduct.tmul_add, map_add, h₁, h₂])
      intro a u
      have hloc : awayToLoc T (fm.C.g i * fm.C.g j)
          (locDivHom hdvd (locToAway T (fm.C.g r) b)) = (T.localizeDiv hdvd).ringHom b :=
        locDivHom_eq_localizeDiv T hdvd (locToAway T (fm.C.g r) b)
      let _ : Algebra T.A (T.localize (fm.C.g i * fm.C.g j)).A :=
        (T.localizeMor (fm.C.g i * fm.C.g j)).ringHom.toAlgebra
      rw [localizeTensorEquiv_tmul, LinearMap.rTensor_tmul]
      change fiberModTransition f hf E (T.localizeMor (fm.C.g i * fm.C.g j)) hV
          (le_trans (T.localizeMor (fm.C.g i * fm.C.g j)).hU' hUV) hV hUV le_rfl
          ((awayToLoc T (fm.C.g i * fm.C.g j) (locDivHom hdvd (locToAway T (fm.C.g r) b))) ⊗ₜ[T.A]
            (a ⊗ₜ[_] u)) = _
      rw [fiberModTransition_tmul, fiberModTransition_tmul, fiberModMap_tmul, fiberModMap_tmul,
          hloc, fiberModMap_smul, fiberModMap_tmul, ← E.map_comp, fiberObjMap_comp,
          T.localizeDiv_comp, T.localizeDiv_ringHom_localizeMor]
    dsimp only [sM]
    rw [hstep i ⟨fm.C.g j, rfl⟩, hstep j ⟨fm.C.g i, mul_comm _ _⟩]
    have hA : fiberModTransition f hf E (T.localizeMor (fm.C.g i))
          hV (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl
          ((Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g i))
            hV (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl)).symm
            (sepToFiber f hf hE (T.localize (fm.C.g i)) V hV
              (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) (fm.s i))) =
        sepToFiber f hf hE (T.localize (fm.C.g i)) V hV
          (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) (fm.s i) :=
      (Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g i))
        hV (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl)).apply_symm_apply _
    have hB : fiberModTransition f hf E (T.localizeMor (fm.C.g j))
          hV (le_trans (T.localizeMor (fm.C.g j)).hU' hUV) hV hUV le_rfl
          ((Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g j))
            hV (le_trans (T.localizeMor (fm.C.g j)).hU' hUV) hV hUV le_rfl)).symm
            (sepToFiber f hf hE (T.localize (fm.C.g j)) V hV
              (le_trans (T.localizeMor (fm.C.g j)).hU' hUV) (fm.s j))) =
        sepToFiber f hf hE (T.localize (fm.C.g j)) V hV
          (le_trans (T.localizeMor (fm.C.g j)).hU' hUV) (fm.s j) :=
      (Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g j))
        hV (le_trans (T.localizeMor (fm.C.g j)).hU' hUV) hV hUV le_rfl)).apply_symm_apply _
    rw [hA, hB, ← sepToFiber_naturality f hf hE hV (T.localizeDiv ⟨fm.C.g j, rfl⟩),
        ← sepToFiber_naturality f hf hE hV (T.localizeDiv ⟨fm.C.g i, mul_comm _ _⟩), fm.compat i j]
  obtain ⟨w, hw⟩ := module_localize_glue fm.C.span_top sM hsM_compat
  refine ⟨w, fun i => ?_⟩
  let _ : Algebra T.A (T.localize (fm.C.g i)).A := (T.localizeMor (fm.C.g i)).ringHom.toAlgebra
  have h1 : fiberModTransition f hf E (T.localizeMor (fm.C.g i)) hV
      (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl
      ((1 : (T.localize (fm.C.g i)).A) ⊗ₜ[T.A] w) =
      fiberModMap f hf E (T.localizeMor (fm.C.g i)) hV
        (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl w := by
    rw [fiberModTransition_tmul, one_smul]
  have hw' : (1 : (T.localize (fm.C.g i)).A) ⊗ₜ[T.A] w =
      (localizeTensorEquiv T (fm.C.g i) (FiberMod f hf E T V hV hUV)).symm (sM i) := by
    rw [← hw i, localizeTensorEquiv_symm_tmul, awayToLoc_one]
  rw [← h1, hw']
  dsimp only [sM]
  rw [LinearEquiv.symm_apply_apply]
  exact (Equiv.ofBijective _ (fiberModTransition_bijective f hf hE (T.localizeMor (fm.C.g i))
    hV (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl)).apply_symm_apply _

private noncomputable def pullbackToFiberGlue {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (fm : CompatFam (sepPMod (prePullback sX f E)) T) :
    FiberMod f hf E T V hV hUV :=
  (pullbackToFiber_glue_exists f hf hE T V hV hUV fm).choose

private lemma pullbackToFiberGlue_spec {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (fm : CompatFam (sepPMod (prePullback sX f E)) T) (i : Fin fm.C.m) :
    fiberModMap f hf E (T.localizeMor (fm.C.g i)) hV
      (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hV hUV le_rfl
      (pullbackToFiberGlue f hf hE T V hV hUV fm) =
    sepToFiber f hf hE (T.localize (fm.C.g i)) V hV
      (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) (fm.s i) :=
  (pullbackToFiber_glue_exists f hf hE T V hV hUV fm).choose_spec i

private lemma fiberModMap_localizeDiv_comp {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    {g h : T.A} (hdvd : g ∣ h) (w : FiberMod f hf E T V hV hUV) :
    fiberModMap f hf E (T.localizeMor h) hV (le_trans (T.localizeMor h).hU' hUV) hV hUV le_rfl w =
      fiberModMap f hf E (T.localizeDiv hdvd) hV (le_trans (T.localizeMor h).hU' hUV)
        hV (le_trans (T.localizeMor g).hU' hUV) le_rfl
        (fiberModMap f hf E (T.localizeMor g) hV (le_trans (T.localizeMor g).hU' hUV)
          hV hUV le_rfl w) := by
  let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
    (fiberMor f hf T V hV hUV).ringHom.toAlgebra
  refine TensorProduct.induction_on w (by simp) ?_ (fun w₁ w₂ h₁ h₂ => by simp [map_add, h₁, h₂])
  intro a u
  rw [fiberModMap_tmul, fiberModMap_tmul, fiberModMap_tmul, ← E.map_comp, fiberObjMap_comp,
      T.localizeDiv_comp, T.localizeDiv_ringHom_localizeMor]

private noncomputable def pullbackToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    (pullback sX f E).val T → FiberMod f hf E T V hV hUV :=
  Quotient.lift (pullbackToFiberGlue f hf hE T V hV hUV) fun fm₁ fm₂ hrel => by
    apply fiberMod_eq_of_cover f hf hE hV hUV (fm₁.C.refine fm₂.C) (fun _ => V) (fun _ => hV)
      (fun _ => le_rfl) (fun l => le_trans (T.localizeMor ((fm₁.C.refine fm₂.C).g l)).hU' hUV)
    intro l
    let p := finProdFinEquiv.symm l
    rw [fiberModMap_localizeDiv_comp f hf E T V hV hUV (g := fm₁.C.g p.1) ⟨fm₂.C.g p.2, rfl⟩,
        fiberModMap_localizeDiv_comp f hf E T V hV hUV (g := fm₂.C.g p.2)
          ⟨fm₁.C.g p.1, mul_comm _ _⟩,
        pullbackToFiberGlue_spec f hf hE T V hV hUV fm₁ p.1,
        pullbackToFiberGlue_spec f hf hE T V hV hUV fm₂ p.2,
        ← sepToFiber_naturality, ← sepToFiber_naturality, hrel p.1 p.2]

private lemma pullbackToFiber_gen {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (a : T.A) {T' : CrisObj k Y sY} (φ : CrisHomOver f T T') (x : E.val T') :
    pullbackToFiber f hf hE T V hV hUV
        ((sheafifyUnit (prePullback sX f E)).app T (prePullbackMk sX f E T φ a x)) =
      a • genToFiber f hf hE T V hV hUV φ x := by
  let Q := sepPMod (prePullback sX f E)
  apply fiberMod_eq_of_cover f hf hE hV hUV ⟨1, fun _ => 1, ⟨fun _ => 1, by simp⟩⟩
    (fun _ => V) (fun _ => hV) (fun _ => le_rfl) (fun _ => le_trans (T.localizeMor 1).hU' hUV)
  intro i
  let f0 := constCompatFam Q T ((sepPModUnit (prePullback sX f E)).app T
    (prePullbackMk sX f E T φ a x))
  change fiberModMap f hf E (T.localizeMor (f0.C.g i)) hV (le_trans (T.localizeMor _).hU' hUV)
    hV hUV le_rfl (pullbackToFiberGlue f hf hE T V hV hUV f0) = _
  rw [pullbackToFiberGlue_spec f hf hE T V hV hUV f0 i]
  change sepToFiber f hf hE (T.localize 1) V hV (le_trans (T.localizeMor 1).hU' hUV)
    (Q.map (T.localizeMor 1) ((sepPModUnit (prePullback sX f E)).app T
      (prePullbackMk sX f E T φ a x))) = _
  rw [sepToFiber_naturality]
  congr 1
  exact rawToFiber_single f hf hE T V hV hUV φ a x

private lemma pullbackToFiber_add {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (z₁ z₂ : (pullback sX f E).val T) :
    pullbackToFiber f hf hE T V hV hUV (z₁ + z₂) =
      pullbackToFiber f hf hE T V hV hUV z₁ + pullbackToFiber f hf hE T V hV hUV z₂ := by
  obtain ⟨fm₁, rfl⟩ := Quotient.exists_rep z₁
  obtain ⟨fm₂, rfl⟩ := Quotient.exists_rep z₂
  apply fiberMod_eq_of_cover f hf hE hV hUV (fm₁.C.refine fm₂.C) (fun _ => V) (fun _ => hV)
    (fun _ => le_rfl) (fun l => le_trans (T.localizeMor _).hU' hUV)
  intro l
  let p := finProdFinEquiv.symm l
  change fiberModMap f hf E (T.localizeMor ((compatAdd fm₁ fm₂).C.g l)) hV
      (le_trans (T.localizeMor _).hU' hUV) hV hUV le_rfl
      (pullbackToFiberGlue f hf hE T V hV hUV (compatAdd fm₁ fm₂)) =
    fiberModMap f hf E (T.localizeMor ((fm₁.C.refine fm₂.C).g l)) hV
      (le_trans (T.localizeMor _).hU' hUV) hV hUV le_rfl
      (pullbackToFiberGlue f hf hE T V hV hUV fm₁ + pullbackToFiberGlue f hf hE T V hV hUV fm₂)
  rw [pullbackToFiberGlue_spec f hf hE T V hV hUV (compatAdd fm₁ fm₂) l, compatAdd_s,
      map_add, map_add, sepToFiber_naturality, sepToFiber_naturality,
      fiberModMap_localizeDiv_comp f hf E T V hV hUV (g := fm₁.C.g p.1) ⟨fm₂.C.g p.2, rfl⟩,
      fiberModMap_localizeDiv_comp f hf E T V hV hUV (g := fm₂.C.g p.2) ⟨fm₁.C.g p.1, mul_comm _ _⟩,
      pullbackToFiberGlue_spec f hf hE T V hV hUV fm₁ p.1,
      pullbackToFiberGlue_spec f hf hE T V hV hUV fm₂ p.2]

private lemma pullbackToFiber_smul {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (a : T.A) (z : (pullback sX f E).val T) :
    pullbackToFiber f hf hE T V hV hUV (a • z) =
      a • pullbackToFiber f hf hE T V hV hUV z := by
  obtain ⟨fm, rfl⟩ := Quotient.exists_rep z
  apply fiberMod_eq_of_cover f hf hE hV hUV fm.C (fun _ => V) (fun _ => hV)
    (fun _ => le_rfl) (fun i => le_trans (T.localizeMor _).hU' hUV)
  intro i
  change fiberModMap f hf E (T.localizeMor (fm.C.g i)) hV (le_trans (T.localizeMor _).hU' hUV)
      hV hUV le_rfl (pullbackToFiberGlue f hf hE T V hV hUV (compatSmul a fm)) =
    fiberModMap f hf E (T.localizeMor (fm.C.g i)) hV (le_trans (T.localizeMor _).hU' hUV)
      hV hUV le_rfl (a • pullbackToFiberGlue f hf hE T V hV hUV fm)
  rw [pullbackToFiberGlue_spec f hf hE T V hV hUV (compatSmul a fm) i, fiberModMap_smul,
      pullbackToFiberGlue_spec f hf hE T V hV hUV fm i]
  change sepToFiber f hf hE _ V hV _ ((T.localizeMor (fm.C.g i)).ringHom a • fm.s i) = _
  rw [map_smul]

private lemma fiberModMap_comp {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (E : CrisPMod k Y sY)
    {T₁ T₂ T₃ : CrisObj k X sX} (ψ₁ : CrisHom T₁ T₂) (ψ₂ : CrisHom T₂ T₃)
    {V : Y.Opens} (hV : IsAffineOpen V)
    (hU₁V : T₁.U ≤ f ⁻¹ᵁ V) (hU₂V : T₂.U ≤ f ⁻¹ᵁ V) (hU₃V : T₃.U ≤ f ⁻¹ᵁ V)
    (w : FiberMod f hf E T₃ V hV hU₃V) :
    fiberModMap f hf E ψ₁ hV hU₁V hV hU₂V le_rfl
        (fiberModMap f hf E ψ₂ hV hU₂V hV hU₃V le_rfl w) =
      fiberModMap f hf E (ψ₁.comp ψ₂) hV hU₁V hV hU₃V le_rfl w := by
  let _ : Algebra (fiberObj f hf T₃ V hV hU₃V).A T₃.A :=
    (fiberMor f hf T₃ V hV hU₃V).ringHom.toAlgebra
  refine TensorProduct.induction_on w (by simp) ?_ (fun w₁ w₂ h₁ h₂ => by simp [map_add, h₁, h₂])
  intro a u
  rw [fiberModMap_tmul, fiberModMap_tmul, fiberModMap_tmul, ← E.map_comp, fiberObjMap_comp]
  rfl

private lemma pullbackToFiber_unit {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (u : (prePullback sX f E).val T) :
    pullbackToFiber f hf hE T V hV hUV ((sheafifyUnit (prePullback sX f E)).app T u) =
      preToFiber f hf hE T V hV hUV u := by
  let Q := sepPMod (prePullback sX f E)
  apply fiberMod_eq_of_cover f hf hE hV hUV ⟨1, fun _ => 1, ⟨fun _ => 1, by simp⟩⟩
    (fun _ => V) (fun _ => hV) (fun _ => le_rfl) (fun _ => le_trans (T.localizeMor 1).hU' hUV)
  intro i
  let f0 := constCompatFam Q T ((sepPModUnit (prePullback sX f E)).app T u)
  change fiberModMap f hf E (T.localizeMor (f0.C.g i)) hV (le_trans (T.localizeMor _).hU' hUV)
    hV hUV le_rfl (pullbackToFiberGlue f hf hE T V hV hUV f0) = _
  rw [pullbackToFiberGlue_spec f hf hE T V hV hUV f0 i]
  change sepToFiber f hf hE (T.localize 1) V hV (le_trans (T.localizeMor 1).hU' hUV)
    (Q.map (T.localizeMor 1) ((sepPModUnit (prePullback sX f E)).app T u)) = _
  rw [sepToFiber_naturality]
  rfl

private lemma pullbackToFiber_naturality_localize {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (g : T.A) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (z : (pullback sX f E).val T) :
    fiberModMap f hf E (T.localizeMor g) hV (le_trans (T.localizeMor g).hU' hUV) hV hUV le_rfl
        (pullbackToFiber f hf hE T V hV hUV z) =
      pullbackToFiber f hf hE (T.localize g) V hV (le_trans (T.localizeMor g).hU' hUV)
        ((pullback sX f E).map (T.localizeMor g) z) := by
  obtain ⟨fm, rfl⟩ := Quotient.exists_rep z
  let Tg := T.localize g
  have hUgV : Tg.U ≤ f ⁻¹ᵁ V := le_trans (T.localizeMor g).hU' hUV
  apply fiberMod_eq_of_cover f hf hE hV hUgV (fm.C.pullback (T.localizeMor g)) (fun _ => V)
    (fun _ => hV) (fun _ => le_rfl)
    (fun i => le_trans (Tg.localizeMor ((T.localizeMor g).ringHom (fm.C.g i))).hU' hUgV)
  intro i
  change fiberModMap f hf E (Tg.localizeMor ((T.localizeMor g).ringHom (fm.C.g i))) hV _ hV hUgV
      le_rfl
      (fiberModMap f hf E (T.localizeMor g) hV hUgV hV hUV le_rfl
        (pullbackToFiberGlue f hf hE T V hV hUV fm)) =
    fiberModMap f hf E (Tg.localizeMor ((T.localizeMor g).ringHom (fm.C.g i))) hV _ hV hUgV le_rfl
      (pullbackToFiberGlue f hf hE Tg V hV hUgV (compatPullback (T.localizeMor g) fm))
  rw [pullbackToFiberGlue_spec f hf hE Tg V hV hUgV (compatPullback (T.localizeMor g) fm) i]
  change _ = sepToFiber f hf hE _ V hV _
    ((sepPMod (prePullback sX f E)).map ((T.localizeMor g).localizeMap (fm.C.g i)) (fm.s i))
  rw [sepToFiber_naturality f hf hE hV ((T.localizeMor g).localizeMap (fm.C.g i))
        (le_trans (T.localizeMor (fm.C.g i)).hU' hUV),
      ← pullbackToFiberGlue_spec f hf hE T V hV hUV fm i,
      fiberModMap_comp f hf E (Tg.localizeMor _) (T.localizeMor g) hV _ hUgV hUV,
      fiberModMap_comp f hf E ((T.localizeMor g).localizeMap (fm.C.g i)) (T.localizeMor (fm.C.g i))
        hV _ (le_trans (T.localizeMor (fm.C.g i)).hU' hUV) hUV,
      (T.localizeMor g).localizeMap_comp (fm.C.g i)]

private lemma fiberToPullbackWith_genToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (F : CrisPMod k X sX) (hSh : IsZariskiSheaf F)
    (η : CrisPModHom E (pushforward sY f F))
    (Ti : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUiV : Ti.U ≤ f ⁻¹ᵁ V)
    {T' : CrisObj k Y sY} (φ : CrisHomOver f Ti T') (x : E.val T') :
    fiberToPullbackWith f hf E F η Ti V hV hUiV (genToFiber f hf hE Ti V hV hUiV φ x) =
      (η.app T' x).1 Ti φ := by
  obtain ⟨D, W, hW, hW_le, hUW⟩ :=
    exists_canonCover_maps_into_affine_le f Ti (V ⊓ T'.U) (le_inf hUiV φ.hU)
  apply sub_eq_zero.mp
  apply (hSh Ti D.toBasicCover).1
  intro j
  dsimp only [CanonCover.toBasicCover]
  rw [map_sub,
      fiberToPullbackWith_naturality f hf E F η (Ti.localizeMor (D.g j)) (hW j) (hUW j) hV hUiV
        (le_trans (hW_le j) inf_le_left),
      genToFiber_spec f hf hE Ti V hV hUiV φ x (Ti.localizeMor (D.g j)) (hW j) (hUW j)
        (le_trans (hW_le j) inf_le_left) (le_trans (hW_le j) inf_le_right),
      fiberToPullbackWith_tmul, one_smul, (η.app T' x).2 (Ti.localizeMor (D.g j)) φ]
  have hnat : (η.app _ (E.map
        (fiberLift f hf ((Ti.localizeMor (D.g j)).compLeft φ) (W j) (hW j) (hUW j)
          (le_trans (hW_le j) inf_le_right)) x)).1 (Ti.localize (D.g j))
        (fiberMor f hf _ (W j) (hW j) (hUW j)) =
      (η.app T' x).1 (Ti.localize (D.g j))
        ((fiberMor f hf _ (W j) (hW j) (hUW j)).compRight
          (fiberLift f hf ((Ti.localizeMor (D.g j)).compLeft φ) (W j) (hW j) (hUW j)
            (le_trans (hW_le j) inf_le_right))) :=
    congrArg (fun s => s.1 (Ti.localize (D.g j)) (fiberMor f hf _ (W j) (hW j) (hUW j)))
      (η.naturality
        (fiberLift f hf ((Ti.localizeMor (D.g j)).compLeft φ) (W j) (hW j) (hUW j)
          (le_trans (hW_le j) inf_le_right)) x)
  rw [hnat, fiberMor_compRight_fiberLift, sub_self]

private lemma fiberToPullback_preToFiber {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (Ti : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUiV : Ti.U ≤ f ⁻¹ᵁ V)
    (u : (prePullback sX f E).val Ti) :
    fiberToPullback f hf E Ti V hV hUiV (preToFiber f hf hE Ti V hV hUiV u) =
      (sheafifyUnit (prePullback sX f E)).app Ti u := by
  let mkTi : PreRaw f E Ti →ₗ[Ti.A] (prePullback sX f E).val Ti := Submodule.mkQ (PreRel f E Ti)
  obtain ⟨raw, hraw⟩ := Submodule.Quotient.mk_surjective (PreRel f E Ti) u
  have huraw : u = mkTi raw := hraw.symm
  rw [huraw]
  refine Finsupp.induction raw (by rw [map_zero, map_zero, map_zero, map_zero]) ?_
  intro g b raw' _ _ ih
  rw [map_add, map_add, map_add, map_add, ih]
  congr 1
  rcases g with ⟨T', φ, x⟩
  change fiberToPullback f hf E Ti V hV hUiV
      (rawToFiber f hf hE Ti V hV hUiV (preSingle f E Ti φ b x)) =
    (sheafifyUnit (prePullback sX f E)).app Ti (prePullbackMk sX f E Ti φ b x)
  rw [rawToFiber_single, map_smul]
  have hsm : prePullbackMk sX f E Ti φ b x = b • prePullbackMk sX f E Ti φ 1 x := by
    change Submodule.Quotient.mk (Finsupp.single (⟨T', φ, x⟩ : PreGen f E Ti) b) =
      Submodule.Quotient.mk (b • Finsupp.single (⟨T', φ, x⟩ : PreGen f E Ti) (1 : Ti.A))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsm, map_smul, ← pullbackUnit_apply sX f E φ x]
  congr 1
  exact fiberToPullbackWith_genToFiber f hf hE (pullback sX f E)
    (pullback_isPullbackWith sX f E).1 (pullbackUnit sX f E) Ti V hV hUiV φ x

private lemma genToFiber_fiberMor {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V)
    (x : E.val (fiberObj f hf T V hV hUV)) :
    let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
      (fiberMor f hf T V hV hUV).ringHom.toAlgebra
    genToFiber f hf hE T V hV hUV (fiberMor f hf T V hV hUV) x = (1 : T.A) ⊗ₜ[_] x := by
  let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
    (fiberMor f hf T V hV hUV).ringHom.toAlgebra
  have h1 := genToFiber_spec f hf hE T V hV hUV (fiberMor f hf T V hV hUV) x
    (CrisHom.id T) hV hUV le_rfl le_rfl
  have hObjId : fiberObjMap f hf (CrisHom.id T) hV hUV hV hUV le_rfl =
      CrisHom.id (fiberObj f hf T V hV hUV) := by
    apply CrisHomOver.ext; apply RingHom.ext; intro p
    apply Subtype.ext; apply Prod.ext
    · change (Scheme.Hom.appLE (𝟙 Y) V V le_rfl).hom p.1.1 = p.1.1
      rw [appLE_id_eq_presheaf_map']; simp
    · rfl
  have hId : fiberModMap f hf E (CrisHom.id T) hV hUV hV hUV le_rfl
      (genToFiber f hf hE T V hV hUV (fiberMor f hf T V hV hUV) x) =
      genToFiber f hf hE T V hV hUV (fiberMor f hf T V hV hUV) x := by
    refine TensorProduct.induction_on
      (genToFiber f hf hE T V hV hUV (fiberMor f hf T V hV hUV) x)
      (by simp) ?_ (fun m₁ m₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro c u
    rw [fiberModMap_tmul, hObjId, E.map_id]; rfl
  have hLiftId : fiberLift f hf ((CrisHom.id T).compLeft (fiberMor f hf T V hV hUV))
      V hV hUV le_rfl = CrisHom.id (fiberObj f hf T V hV hUV) := by
    apply CrisHomOver.ext; apply RingHom.ext; intro p
    apply Subtype.ext; apply Prod.ext
    · change (Scheme.Hom.appLE (𝟙 Y) V V le_rfl).hom p.1.1 = p.1.1
      rw [appLE_id_eq_presheaf_map']; simp
    · rfl
  rw [hId, hLiftId, E.map_id] at h1
  exact h1

/-- `fiberToPullback` is bijective for every quasi-coherent crystal `E` whenever `T.U ≤ f ⁻¹ᵁ V`. -/
private lemma fiberToPullback_bijective {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V) :
    Function.Bijective (fiberToPullback f hf E T V hV hUV) := by
  have hleft : ∀ w : FiberMod f hf E T V hV hUV,
      pullbackToFiber f hf hE T V hV hUV (fiberToPullback f hf E T V hV hUV w) = w := by
    intro w
    let _ : Algebra (fiberObj f hf T V hV hUV).A T.A :=
      (fiberMor f hf T V hV hUV).ringHom.toAlgebra
    refine TensorProduct.induction_on w ?_ ?_ (fun w₁ w₂ h₁ h₂ => by
      rw [map_add, pullbackToFiber_add, h₁, h₂])
    · rw [map_zero]
      have h0 : pullbackToFiber f hf hE T V hV hUV (0 : (pullback sX f E).val T) +
          pullbackToFiber f hf hE T V hV hUV 0 = pullbackToFiber f hf hE T V hV hUV 0 := by
        rw [← pullbackToFiber_add, add_zero]
      exact add_left_cancel (by rw [h0, add_zero])
    · intro a x
      rw [fiberToPullbackWith_tmul, pullbackUnit_apply, pullbackToFiber_smul, pullbackToFiber_gen,
          one_smul, genToFiber_fiberMor, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hright : ∀ z : (pullback sX f E).val T,
      fiberToPullback f hf E T V hV hUV (pullbackToFiber f hf hE T V hV hUV z) = z := by
    intro z
    obtain ⟨C, u, hu⟩ := sheafifyPMod_eq_of_unit (prePullback sX f E) T z
    apply sub_eq_zero.mp
    apply ((pullback_isPullbackWith sX f E).1 T C.toBasicCover).1
    intro i
    dsimp only [CanonCover.toBasicCover]
    rw [map_sub,
        fiberToPullbackWith_naturality f hf E (pullback sX f E) (pullbackUnit sX f E)
          (T.localizeMor (C.g i)) hV (le_trans (T.localizeMor _).hU' hUV) hV hUV le_rfl,
        pullbackToFiber_naturality_localize f hf hE T (C.g i) V hV hUV z, hu i,
        pullbackToFiber_unit f hf hE (T.localize (C.g i)) V hV
          (le_trans (T.localizeMor _).hU' hUV) (u i),
        fiberToPullback_preToFiber f hf hE (T.localize (C.g i)) V hV
          (le_trans (T.localizeMor _).hU' hUV) (u i),
        sub_self]
  exact Function.bijective_iff_has_inverse.mpr ⟨pullbackToFiber f hf hE T V hV hUV, hleft, hright⟩

/-! #### 5B: `pullback sX f E` is a quasi-coherent crystal and preserves short exact sequences -/

private lemma pullback_crystal_of_le_affine {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E)
    {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) {V : Y.Opens} (hV : IsAffineOpen V)
    (hU₂V : T₂.U ≤ f ⁻¹ᵁ V) :
    Function.Bijective (crystalTransition (pullback sX f E) ψ) := by
  let _ : Algebra T₂.A T₁.A := ψ.ringHom.toAlgebra
  have hU₁V : T₁.U ≤ f ⁻¹ᵁ V := le_trans ψ.hU' hU₂V
  let Φ₁ := fiberToPullback f hf E T₁ V hV hU₁V
  let Φ₂ := fiberToPullback f hf E T₂ V hV hU₂V
  have hbij₁ := fiberToPullback_bijective f hf hE T₁ V hV hU₁V
  have hbij₂ := fiberToPullback_bijective f hf hE T₂ V hV hU₂V
  have hbijT := fiberModTransition_bijective f hf hE ψ hV hU₁V hV hU₂V le_rfl
  let e₂ : T₁.A ⊗[T₂.A] FiberMod f hf E T₂ V hV hU₂V ≃ₗ[T₂.A]
      T₁.A ⊗[T₂.A] (pullback sX f E).val T₂ :=
    LinearEquiv.lTensor T₁.A (LinearEquiv.ofBijective Φ₂ hbij₂)
  have hcomm : ∀ t : T₁.A ⊗[T₂.A] FiberMod f hf E T₂ V hV hU₂V,
      crystalTransition (pullback sX f E) ψ (e₂ t) =
        Φ₁ (fiberModTransition f hf E ψ hV hU₁V hV hU₂V le_rfl t) := by
    intro t
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    intro a w
    rw [LinearEquiv.lTensor_tmul, crystalTransition_tmul, fiberModTransition_tmul, map_smul]
    congr 1
    exact fiberToPullbackWith_naturality f hf E (pullback sX f E) (pullbackUnit sX f E)
      ψ hV hU₁V hV hU₂V le_rfl w
  have hcomp : crystalTransition (pullback sX f E) ψ ∘ e₂ =
      Φ₁ ∘ fiberModTransition f hf E ψ hV hU₁V hV hU₂V le_rfl :=
    funext hcomm
  have hbij_comp : Function.Bijective (crystalTransition (pullback sX f E) ψ ∘ e₂) := by
    rw [hcomp]; exact hbij₁.comp hbijT
  have heq : (crystalTransition (pullback sX f E) ψ : _ → _) =
      (crystalTransition (pullback sX f E) ψ ∘ e₂) ∘ e₂.symm := funext fun x => by
    change _ = crystalTransition (pullback sX f E) ψ (e₂ (e₂.symm x))
    rw [e₂.apply_symm_apply]
  rw [heq]
  exact hbij_comp.comp e₂.symm.bijective

/-- Helper: `T.localizeDiv ⟨h, rfl⟩ : T.localize (g * h) → T.localize g` is an `IsAwayMap`
away from `(T.localizeMor g).ringHom h`. -/
private lemma isAwayMap_localizeDiv {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) (g h : T.A) :
    IsAwayMap ((T.localizeMor g).ringHom h)
      (T.localizeDiv (g := g) (h := g * h) ⟨h, rfl⟩).ringHom := by
  refine ⟨?_, ?_, ?_⟩
  · rw [T.localizeDiv_ringHom_localizeMor]
    have hu := (T.localizeMor_isAway (g * h)).1
    rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu
  · intro b
    obtain ⟨a, n, hn⟩ := (T.localizeMor_isAway (g * h)).2.1 b
    have hu_g : IsUnit ((T.localizeMor g).ringHom (g ^ n)) := by
      rw [map_pow]; exact (T.localizeMor_isAway g).1.pow n
    refine ⟨(↑hu_g.unit⁻¹ : (T.localize g).A) * (T.localizeMor g).ringHom a, n, ?_⟩
    rw [map_mul, ← map_pow, T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor]
    have hu_g' : IsUnit ((T.localizeMor (g * h)).ringHom (g ^ n)) := by
      rw [← T.localizeDiv_ringHom_localizeMor ⟨h, rfl⟩]; exact hu_g.map _
    apply hu_g'.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, ← T.localizeDiv_ringHom_localizeMor ⟨h, rfl⟩, ← map_mul,
        IsUnit.mul_val_inv, map_one, one_mul, T.localizeDiv_ringHom_localizeMor]
    calc (T.localizeMor (g * h)).ringHom (g ^ n) * b * (T.localizeMor (g * h)).ringHom (h ^ n)
        = b * ((T.localizeMor (g * h)).ringHom (g ^ n) *
            (T.localizeMor (g * h)).ringHom (h ^ n)) := by
          ring
      _ = b * (T.localizeMor (g * h)).ringHom ((g * h) ^ n) := by
          rw [mul_pow, map_mul]
      _ = (T.localizeMor (g * h)).ringHom a := hn
  · intro b hb
    obtain ⟨a, r, hr⟩ := (T.localizeMor_isAway g).2.1 b
    have hba : (T.localizeMor (g * h)).ringHom a = 0 := by
      rw [← T.localizeDiv_ringHom_localizeMor ⟨h, rfl⟩, ← hr, map_mul, hb, zero_mul]
    obtain ⟨n, hn⟩ := (T.localizeMor_isAway (g * h)).2.2 a hba
    refine ⟨n, ?_⟩
    have hu_g : IsUnit ((T.localizeMor g).ringHom (g ^ (r + n))) := by
      rw [map_pow]; exact (T.localizeMor_isAway g).1.pow _
    apply hu_g.mul_right_cancel
    rw [zero_mul, pow_add, map_mul, ← map_pow]
    calc b * (T.localizeMor g).ringHom (h ^ n) *
          ((T.localizeMor g).ringHom (g ^ r) * (T.localizeMor g).ringHom (g ^ n))
        = (b * (T.localizeMor g).ringHom (g ^ r)) *
          ((T.localizeMor g).ringHom (g ^ n) * (T.localizeMor g).ringHom (h ^ n)) := by ring
      _ = (T.localizeMor g).ringHom a * (T.localizeMor g).ringHom ((g * h) ^ n) := by
          rw [hr, ← map_mul, mul_pow]
      _ = (T.localizeMor g).ringHom (a * (g * h) ^ n) := (map_mul _ _ _).symm
      _ = 0 := by rw [hn, map_zero]

private lemma localize_kill_of_le_affine {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (F : CrisPMod k X sX)
    (hLocal : ∀ {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) {V : Y.Opens},
      IsAffineOpen V → T₂.U ≤ f ⁻¹ᵁ V → Function.Bijective (crystalTransition F ψ))
    (T : CrisObj k X sX) (g h : T.A) {V : Y.Opens} (hV : IsAffineOpen V)
    (hUV : (T.localize g).U ≤ f ⁻¹ᵁ V) (x : F.val (T.localize g))
    (hx : F.map (T.localizeDiv (g := g) (h := g * h) ⟨h, rfl⟩) x = 0) :
    ∃ N : ℕ, (T.localizeMor g).ringHom (h ^ N) • x = 0 := by
  have hbij := hLocal (T.localizeDiv (g := g) (h := g * h) ⟨h, rfl⟩) hV hUV
  let _ : Algebra (T.localize g).A (T.localize (g * h)).A :=
    (T.localizeDiv ⟨h, rfl⟩).ringHom.toAlgebra
  have ht0 : (1 : (T.localize (g * h)).A) ⊗ₜ[(T.localize g).A] x = 0 :=
    hbij.1 (by rw [map_zero, crystalTransition_tmul, hx, smul_zero])
  obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero_of_tmul_eq_zero (isAwayMap_localizeDiv T g h) x ht0
  refine ⟨N, ?_⟩
  rw [map_pow]; exact hN

private lemma localize_injective_of_local {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (F : CrisPMod k X sX) (hSh : IsZariskiSheaf F)
    (hLocal : ∀ {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) {V : Y.Opens},
      IsAffineOpen V → T₂.U ≤ f ⁻¹ᵁ V → Function.Bijective (crystalTransition F ψ))
    (T : CrisObj k X sX) (h : T.A) :
    Function.Injective (crystalTransition F (T.localizeMor h)) := by
  obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T
  let _ : Algebra T.A (T.localize h).A := (T.localizeMor h).ringHom.toAlgebra
  intro t₁ t₂ ht
  apply sub_eq_zero.mp
  have ht0 : crystalTransition F (T.localizeMor h) (t₁ - t₂) = 0 := by
    rw [map_sub, ht, sub_self]
  let eH := localizeTensorEquiv T h (F.val T)
  obtain ⟨N, x, hx_loc⟩ := exists_pow_smul_eq_one_tmul h (eH (t₁ - t₂))
  have hx : (T.localizeMor h).ringHom (h ^ N) • (t₁ - t₂) = (1 : (T.localize h).A) ⊗ₜ[T.A] x := by
    apply eH.injective
    have he1 : eH ((1 : (T.localize h).A) ⊗ₜ[T.A] x) = (1 : Localization.Away h) ⊗ₜ[T.A] x :=
      localizeTensorEquiv_tmul T h (F.val T) 1 x
    rw [he1, ← hx_loc]
    refine TensorProduct.induction_on (t₁ - t₂) (by simp) ?_ (fun u₁ u₂ h₁ h₂ => by
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
    intro b v
    dsimp only [eH]
    rw [TensorProduct.smul_tmul', smul_eq_mul, localizeTensorEquiv_tmul, localizeTensorEquiv_tmul,
        TensorProduct.smul_tmul', smul_eq_mul]; rfl
  have hFx : F.map (T.localizeMor h) x = 0 := by
    have := congrArg (crystalTransition F (T.localizeMor h)) hx
    rw [map_smul, ht0, smul_zero, crystalTransition_tmul, one_smul] at this
    exact this.symm
  have hki : ∀ i : Fin C.m, ∃ M : ℕ, (T.localizeMor (C.g i)).ringHom (h ^ M) •
      F.map (T.localizeMor (C.g i)) x = 0 := fun i =>
    localize_kill_of_le_affine f F hLocal T (C.g i) h (hV i) (hUV i) _ (by
      rw [← F.map_comp, T.localizeDiv_comp, ← T.localizeDiv_comp (g := h) (h := C.g i * h)
        ⟨C.g i, mul_comm _ _⟩, F.map_comp, hFx, map_zero])
  let M : ℕ := ∑ i : Fin C.m, (hki i).choose
  have hMx : h ^ M • x = 0 := by
    apply (hSh T C.toBasicCover).1
    intro i
    dsimp only [CanonCover.toBasicCover]
    have hle : (hki i).choose ≤ M :=
      Finset.single_le_sum (f := fun j => (hki j).choose) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hpow : h ^ M = h ^ (M - (hki i).choose) * h ^ (hki i).choose := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [F.map_smul, hpow, map_mul, mul_smul, (hki i).choose_spec, smul_zero]
  have hu : IsUnit ((T.localizeMor h).ringHom (h ^ (M + N))) := by
    rw [map_pow]; exact (T.localizeMor_isAway h).1.pow _
  have hmul0 : (T.localizeMor h).ringHom (h ^ (M + N)) • (t₁ - t₂) = 0 := by
    rw [pow_add, map_mul, mul_smul, hx, TensorProduct.smul_tmul', smul_eq_mul]
    change (h ^ M • (1 : (T.localize h).A)) ⊗ₜ[T.A] x = 0
    rw [TensorProduct.smul_tmul, hMx, TensorProduct.tmul_zero]
  calc t₁ - t₂ = (↑hu.unit⁻¹ : (T.localize h).A) •
        ((T.localizeMor h).ringHom (h ^ (M + N)) • (t₁ - t₂)) := by
        rw [← mul_smul, IsUnit.val_inv_mul, one_smul]
    _ = 0 := by rw [hmul0, smul_zero]

private lemma localize_clear_denom_of_local {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (F : CrisPMod k X sX)
    (hLocal : ∀ {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) {V : Y.Opens},
      IsAffineOpen V → T₂.U ≤ f ⁻¹ᵁ V → Function.Bijective (crystalTransition F ψ))
    (T : CrisObj k X sX) (g h : T.A) {V : Y.Opens} (hV : IsAffineOpen V)
    (hUV : (T.localize g).U ≤ f ⁻¹ᵁ V) (y : F.val (T.localize h)) :
    ∃ (N : ℕ) (s : F.val (T.localize g)),
      (T.localizeMor (g * h)).ringHom (h ^ N) •
        F.map (T.localizeDiv ⟨g, mul_comm _ _⟩) y =
      F.map (T.localizeDiv ⟨h, rfl⟩) s := by
  have hbij := hLocal (T.localizeDiv (g := g) (h := g * h) ⟨h, rfl⟩) hV hUV
  let _ : Algebra (T.localize g).A (T.localize (g * h)).A :=
    (T.localizeDiv ⟨h, rfl⟩).ringHom.toAlgebra
  obtain ⟨t, ht⟩ := hbij.2 (F.map (T.localizeDiv ⟨g, mul_comm _ _⟩) y)
  have hclear : ∀ u : (T.localize (g * h)).A ⊗[(T.localize g).A] F.val (T.localize g),
      ∃ (N : ℕ) (s : F.val (T.localize g)),
        (T.localizeMor (g * h)).ringHom (h ^ N) •
          crystalTransition F (T.localizeDiv ⟨h, rfl⟩) u =
        F.map (T.localizeDiv ⟨h, rfl⟩) s := by
    intro u
    refine TensorProduct.induction_on u (⟨0, 0, by simp⟩) ?_ ?_
    · intro b v
      obtain ⟨a, n, hn⟩ := (T.localizeMor_isAway (g * h)).2.1 b
      have hu_g : IsUnit ((T.localizeMor g).ringHom (g ^ n)) := by
        rw [map_pow]; exact (T.localizeMor_isAway g).1.pow n
      refine ⟨n, ((↑hu_g.unit⁻¹ : (T.localize g).A) * (T.localizeMor g).ringHom a) • v, ?_⟩
      rw [crystalTransition_tmul, F.map_smul, map_mul, T.localizeDiv_ringHom_localizeMor,
          ← mul_smul]
      congr 1
      have hu_g' : IsUnit ((T.localizeMor (g * h)).ringHom (g ^ n)) := by
        rw [← T.localizeDiv_ringHom_localizeMor ⟨h, rfl⟩]; exact hu_g.map _
      apply hu_g'.mul_left_cancel
      rw [← mul_assoc, ← mul_assoc, ← T.localizeDiv_ringHom_localizeMor ⟨h, rfl⟩, ← map_mul,
          IsUnit.mul_val_inv, map_one, one_mul, T.localizeDiv_ringHom_localizeMor]
      calc (T.localizeMor (g * h)).ringHom (g ^ n) *
            (T.localizeMor (g * h)).ringHom (h ^ n) * b
          = b * ((T.localizeMor (g * h)).ringHom (g ^ n) *
            (T.localizeMor (g * h)).ringHom (h ^ n)) := by ring
        _ = b * (T.localizeMor (g * h)).ringHom ((g * h) ^ n) := by
            rw [mul_pow, map_mul]
        _ = (T.localizeMor (g * h)).ringHom a := hn
    · rintro u₁ u₂ ⟨n₁, s₁, h₁⟩ ⟨n₂, s₂, h₂⟩
      refine ⟨n₁ + n₂, (T.localizeMor g).ringHom (h ^ n₂) • s₁ +
        (T.localizeMor g).ringHom (h ^ n₁) • s₂, ?_⟩
      rw [map_add, map_add, smul_add, F.map_smul, F.map_smul, T.localizeDiv_ringHom_localizeMor,
          T.localizeDiv_ringHom_localizeMor, ← h₁, ← h₂, pow_add, map_mul, ← mul_smul, ← mul_smul,
          mul_comm ((T.localizeMor (g * h)).ringHom (h ^ n₁))]
  obtain ⟨N, s, hs⟩ := hclear t
  rw [ht] at hs
  exact ⟨N, s, hs⟩

private lemma localize_surjective_of_local {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (F : CrisPMod k X sX) (hSh : IsZariskiSheaf F)
    (hLocal : ∀ {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) {V : Y.Opens},
      IsAffineOpen V → T₂.U ≤ f ⁻¹ᵁ V → Function.Bijective (crystalTransition F ψ))
    (T : CrisObj k X sX) (h : T.A) :
    Function.Surjective (crystalTransition F (T.localizeMor h)) := by
  obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T
  let _ : Algebra T.A (T.localize h).A := (T.localizeMor h).ringHom.toAlgebra
  intro y
  have hlift : ∀ i : Fin C.m, ∃ (N : ℕ) (s : F.val (T.localize (C.g i))),
      (T.localizeMor (C.g i * h)).ringHom (h ^ N) •
        F.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) y =
      F.map (T.localizeDiv ⟨h, rfl⟩) s :=
    fun i => localize_clear_denom_of_local f F hLocal T (C.g i) h (hV i) (hUV i) y
  let N : ℕ := ∑ i : Fin C.m, (hlift i).choose
  let s (i : Fin C.m) : F.val (T.localize (C.g i)) :=
    (T.localizeMor (C.g i)).ringHom (h ^ (N - (hlift i).choose)) •
      (hlift i).choose_spec.choose
  have hs (i : Fin C.m) :
      (T.localizeMor (C.g i * h)).ringHom (h ^ N) •
        F.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) y =
      F.map (T.localizeDiv ⟨h, rfl⟩) (s i) := by
    have hle : (hlift i).choose ≤ N :=
      Finset.single_le_sum (f := fun j => (hlift j).choose) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    dsimp [s]
    rw [F.map_smul, T.localizeDiv_ringHom_localizeMor, ← (hlift i).choose_spec.choose_spec,
        ← mul_smul, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
  have hkill_ij : ∀ i j : Fin C.m, ∃ M : ℕ,
      (T.localizeMor (C.g i * C.g j)).ringHom (h ^ M) •
        (F.map (T.localizeDiv ⟨C.g j, rfl⟩) (s i) -
          F.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) (s j)) = 0 := by
    intro i j
    have hUijV : (T.localize (C.g i * C.g j)).U ≤ f ⁻¹ᵁ V i :=
      le_trans (T.localizeDiv ⟨C.g j, rfl⟩).hU' (hUV i)
    refine localize_kill_of_le_affine f F hLocal T (C.g i * C.g j) h (hV i) hUijV _ ?_
    rw [map_sub, ← F.map_comp, ← F.map_comp, T.localizeDiv_comp_localizeDiv,
        T.localizeDiv_comp_localizeDiv]
    have hA : T.localizeDiv (g := C.g i) (h := C.g i * C.g j * h) ⟨C.g j * h, by ring⟩ =
        (T.localizeDiv ⟨C.g j, by ring⟩).comp (T.localizeDiv ⟨h, rfl⟩) :=
      (T.localizeDiv_comp_localizeDiv _ _).symm
    have hB : T.localizeDiv (g := C.g j) (h := C.g i * C.g j * h) ⟨C.g i * h, by ring⟩ =
        (T.localizeDiv ⟨C.g i, by ring⟩).comp (T.localizeDiv ⟨h, rfl⟩) :=
      (T.localizeDiv_comp_localizeDiv _ _).symm
    rw [hA, hB, F.map_comp, F.map_comp, ← hs i, ← hs j, F.map_smul, F.map_smul,
        T.localizeDiv_ringHom_localizeMor, T.localizeDiv_ringHom_localizeMor,
        ← F.map_comp, ← F.map_comp, T.localizeDiv_comp_localizeDiv,
        T.localizeDiv_comp_localizeDiv, sub_self]
  let M : ℕ := ∑ i : Fin C.m, ∑ j : Fin C.m, (hkill_ij i j).choose
  let s' (i : Fin C.m) : F.val (T.localize (C.g i)) :=
    (T.localizeMor (C.g i)).ringHom (h ^ M) • s i
  have hs'_compat : ∀ (i j : Fin C.m) (O : BasicOverlap C.toBasicCover i j),
      F.map O.p₁ (s' i) = F.map O.p₂ (s' j) := by
    intro i j O
    let χ : CrisHom O.obj (T.localize (C.g i * C.g j)) :=
      CrisHom.liftOfIsAway (T.localizeMor (C.g i * C.g j))
        (T.localizeMor_isAway (C.g i * C.g j)) (O.p₁.comp (T.localizeMor (C.g i))) O.isAway.1
    have hχ : χ.comp (T.localizeMor (C.g i * C.g j)) = O.p₁.comp (T.localizeMor (C.g i)) :=
      CrisHom.liftOfIsAway_comp _ _ _ _
    have h1 : O.p₁ = χ.comp (T.localizeDiv ⟨C.g j, rfl⟩) := by
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i)) (T.localizeMor_isAway (C.g i))
      rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
    have h2 : O.p₂ = χ.comp (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) := by
      apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g j)) (T.localizeMor_isAway (C.g j))
      rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]; exact (CrisHomOver.ext O.comm).symm
    rw [h1, h2, F.map_comp, F.map_comp]; congr 1
    apply sub_eq_zero.mp
    have hs1 : F.map (T.localizeDiv ⟨C.g j, rfl⟩) (s' i) =
        (T.localizeMor (C.g i * C.g j)).ringHom (h ^ M) •
          F.map (T.localizeDiv ⟨C.g j, rfl⟩) (s i) := by
      dsimp only [s']; rw [F.map_smul, T.localizeDiv_ringHom_localizeMor]
    have hs2 : F.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) (s' j) =
        (T.localizeMor (C.g i * C.g j)).ringHom (h ^ M) •
          F.map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) (s j) := by
      dsimp only [s']; rw [F.map_smul, T.localizeDiv_ringHom_localizeMor]
    rw [hs1, hs2, ← smul_sub]
    have hle1 : (hkill_ij i j).choose ≤ ∑ k : Fin C.m, (hkill_ij i k).choose :=
      Finset.single_le_sum (f := fun k => (hkill_ij i k).choose) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have hle2 : ∑ k : Fin C.m, (hkill_ij i k).choose ≤ M :=
      Finset.single_le_sum (f := fun r => ∑ k : Fin C.m, (hkill_ij r k).choose)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hle := le_trans hle1 hle2
    have hpow : h ^ M = h ^ (M - (hkill_ij i j).choose) * h ^ (hkill_ij i j).choose := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, map_mul, mul_smul, (hkill_ij i j).choose_spec, smul_zero]
  obtain ⟨w, hw⟩ := (hSh T C.toBasicCover).2 s' hs'_compat
  have hw_y : F.map (T.localizeMor h) w = (T.localizeMor h).ringHom (h ^ (M + N)) • y := by
    apply sub_eq_zero.mp
    let Ch := C.pullback (T.localizeMor h)
    apply (hSh (T.localize h) Ch.toBasicCover).1
    intro i
    dsimp only [CanonCover.toBasicCover]
    rw [map_sub, F.map_smul]
    let Th := T.localize h
    let U := Th.localize (Ch.g i)
    let χ : CrisHom U (T.localize (C.g i * h)) :=
      CrisHom.liftOfIsAway (T.localizeMor (C.g i * h)) (T.localizeMor_isAway (C.g i * h))
        ((Th.localizeMor (Ch.g i)).comp (T.localizeMor h)) <| by
        rw [map_mul]
        exact (Th.localizeMor_isAway (Ch.g i)).1.mul
          ((T.localizeMor_isAway h).1.map (Th.localizeMor (Ch.g i)).ringHom)
    have hχ : χ.comp (T.localizeMor (C.g i * h)) =
        (Th.localizeMor (Ch.g i)).comp (T.localizeMor h) := CrisHom.liftOfIsAway_comp _ _ _ _
    have hL : (Th.localizeMor (Ch.g i)).comp (T.localizeMor h) =
        (χ.comp (T.localizeDiv ⟨h, rfl⟩)).comp (T.localizeMor (C.g i)) := by
      rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
    have hR : Th.localizeMor (Ch.g i) = χ.comp (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) := by
      apply CrisHom.eq_of_comp_isAway (T.localizeMor h) (T.localizeMor_isAway h)
      rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
    rw [← F.map_comp, hL, F.map_comp, F.map_comp, hw i]
    dsimp only [s']
    rw [F.map_smul, T.localizeDiv_ringHom_localizeMor, ← hs i, ← mul_smul, ← map_mul, ← pow_add,
        F.map_smul, ← F.map_comp, ← hR]
    have hcomp_h : χ.ringHom ((T.localizeMor (C.g i * h)).ringHom (h ^ (M + N))) =
        (Th.localizeMor (Ch.g i)).ringHom ((T.localizeMor h).ringHom (h ^ (M + N))) :=
      congrArg (fun m => m.ringHom (h ^ (M + N))) hχ
    rw [hcomp_h, sub_self]
  have hu : IsUnit ((T.localizeMor h).ringHom (h ^ (M + N))) := by
    rw [map_pow]; exact (T.localizeMor_isAway h).1.pow _
  refine ⟨(↑hu.unit⁻¹ : (T.localize h).A) ⊗ₜ[T.A] w, ?_⟩
  rw [crystalTransition_tmul, hw_y, ← mul_smul, IsUnit.val_inv_mul, one_smul]

private noncomputable def tensorEqRingHom {R S : Type} [CommRing R] [CommRing S]
    {φ₁ φ₂ : R →+* S} (h : φ₁ = φ₂) (M : Type 1) [AddCommGroup M] [Module R M] :
    (let _ : Algebra R S := φ₁.toAlgebra; S ⊗[R] M) →
      (let _ : Algebra R S := φ₂.toAlgebra; S ⊗[R] M) := by
  subst h; exact id

private lemma tensorEqRingHom_bijective {R S : Type} [CommRing R] [CommRing S]
    {φ₁ φ₂ : R →+* S} (h : φ₁ = φ₂) (M : Type 1) [AddCommGroup M] [Module R M] :
    Function.Bijective (tensorEqRingHom h M) := by
  subst h; exact Function.bijective_id

private lemma tensorEqRingHom_zero {R S : Type} [CommRing R] [CommRing S]
    {φ₁ φ₂ : R →+* S} (h : φ₁ = φ₂) (M : Type 1) [AddCommGroup M] [Module R M] :
    tensorEqRingHom h M (let _ : Algebra R S := φ₁.toAlgebra; (0 : S ⊗[R] M)) =
      (let _ : Algebra R S := φ₂.toAlgebra; (0 : S ⊗[R] M)) := by
  subst h; rfl

private lemma tensorEqRingHom_add {R S : Type} [CommRing R] [CommRing S]
    {φ₁ φ₂ : R →+* S} (h : φ₁ = φ₂) (M : Type 1) [AddCommGroup M] [Module R M]
    (x y : let _ : Algebra R S := φ₁.toAlgebra; S ⊗[R] M) :
    tensorEqRingHom h M (let _ : Algebra R S := φ₁.toAlgebra; x + y) =
      (let _ : Algebra R S := φ₂.toAlgebra; tensorEqRingHom h M x + tensorEqRingHom h M y) := by
  subst h; rfl

private lemma tensorEqRingHom_tmul {R S : Type} [CommRing R] [CommRing S]
    {φ₁ φ₂ : R →+* S} (h : φ₁ = φ₂) (M : Type 1) [AddCommGroup M] [Module R M]
    (s : S) (m : M) :
    tensorEqRingHom h M (let _ : Algebra R S := φ₁.toAlgebra; s ⊗ₜ[R] m) =
      (let _ : Algebra R S := φ₂.toAlgebra; s ⊗ₜ[R] m) := by
  subst h; rfl

/-- Zariski descent on `Spec T.A`: any Zariski sheaf `F` whose transitions are bijective over
every affine open of `Y` is a quasi-coherent crystal. -/
private lemma isQuasiCoherentCrystal_of_local {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (f : X ⟶ Y) (F : CrisPMod k X sX) (hSh : IsZariskiSheaf F)
    (hLocal : ∀ {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) {V : Y.Opens},
      IsAffineOpen V → T₂.U ≤ f ⁻¹ᵁ V → Function.Bijective (crystalTransition F ψ)) :
    IsQuasiCoherentCrystal F := by
  intro T₁ T₂ ψ
  let _ : Algebra T₂.A T₁.A := ψ.ringHom.toAlgebra
  obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T₂
  let C₁ := C.pullback ψ
  apply linearMap_bijective_of_localize_bijective (crystalTransition F ψ) C₁.span_top
  intro i
  let T₁i := T₁.localize (C₁.g i)
  let T₂i := T₂.localize (C.g i)
  let ψi : CrisHom T₁i T₂i := ψ.localizeMap (C.g i)
  have hbij₁ : Function.Bijective (crystalTransition F (T₁.localizeMor (C₁.g i))) :=
    ⟨localize_injective_of_local f F hSh hLocal T₁ (C₁.g i),
     localize_surjective_of_local f F hSh hLocal T₁ (C₁.g i)⟩
  have hbij₂ : Function.Bijective (crystalTransition F (T₂.localizeMor (C.g i))) :=
    ⟨localize_injective_of_local f F hSh hLocal T₂ (C.g i),
     localize_surjective_of_local f F hSh hLocal T₂ (C.g i)⟩
  have hbij_ψi : Function.Bijective (crystalTransition F ψi) :=
    hLocal ψi (hV i) (hUV i)
  let _ : Algebra T₁.A T₁i.A := (T₁.localizeMor (C₁.g i)).ringHom.toAlgebra
  let _ : Algebra T₂.A T₂i.A := (T₂.localizeMor (C.g i)).ringHom.toAlgebra
  let _ : Algebra T₂i.A T₁i.A := ψi.ringHom.toAlgebra
  let _ : Algebra T₂.A T₁i.A := (ψi.comp (T₂.localizeMor (C.g i))).ringHom.toAlgebra
  have hring_eq : (T₁.localizeMor (C₁.g i)).ringHom.comp ψ.ringHom =
      ψi.ringHom.comp (T₂.localizeMor (C.g i)).ringHom :=
    (congrArg CrisHomOver.ringHom (ψ.localizeMap_comp (C.g i))).symm
  let L₁ := tensorCollapse ψ.ringHom (T₁.localizeMor (C₁.g i)).ringHom (F.val T₂)
  have hL₁_bij : Function.Bijective L₁ := tensorCollapse_bijective _ _ _
  let R₂ := tensorUncollapse (T₂.localizeMor (C.g i)).ringHom ψi.ringHom (F.val T₂)
  have hR₂_bij : Function.Bijective R₂ := tensorUncollapse_bijective _ _ _
  let e_alg := tensorEqRingHom hring_eq (F.val T₂)
  have he_alg_bij : Function.Bijective e_alg := tensorEqRingHom_bijective hring_eq (F.val T₂)
  let e₂ := LinearEquiv.lTensor T₁i.A
    (LinearEquiv.ofBijective (crystalTransition F (T₂.localizeMor (C.g i))) hbij₂)
  have hcomm : ∀ z : T₁i.A ⊗[T₁.A] (T₁.A ⊗[T₂.A] F.val T₂),
      crystalTransition F (T₁.localizeMor (C₁.g i))
        (LinearMap.lTensor T₁i.A (crystalTransition F ψ) z) =
      crystalTransition F ψi (e₂ (R₂ (e_alg (L₁ z)))) := by
    intro z
    refine TensorProduct.induction_on z
      (by simp [e_alg, tensorEqRingHom_zero]) ?_
      (fun z₁ z₂ h₁ h₂ => by
        dsimp only [e_alg] at h₁ h₂ ⊢
        rw [map_add, map_add, map_add, tensorEqRingHom_add, map_add, map_add, map_add, h₁, h₂])
    intro b t
    refine TensorProduct.induction_on t
      (by simp [e_alg, tensorEqRingHom_zero]) ?_
      (fun t₁ t₂ h₁ h₂ => by
        dsimp only [e_alg] at h₁ h₂ ⊢
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, tensorEqRingHom_add,
            map_add, map_add, map_add, h₁, h₂])
    intro a u
    rw [LinearMap.lTensor_tmul, crystalTransition_tmul, crystalTransition_tmul,
        tensorCollapse_tmul]
    have he_tmul : e_alg (let _ : Algebra T₂.A T₁i.A :=
          ((T₁.localizeMor (C₁.g i)).ringHom.comp ψ.ringHom).toAlgebra
          (b * (T₁.localizeMor (C₁.g i)).ringHom a) ⊗ₜ[T₂.A] u) =
        (b * (T₁.localizeMor (C₁.g i)).ringHom a) ⊗ₜ[T₂.A] u :=
      tensorEqRingHom_tmul hring_eq (F.val T₂) _ u
    rw [he_tmul]
    change b • F.map (T₁.localizeMor (C₁.g i)) (a • F.map ψ u) =
      crystalTransition F ψi (e₂ ((b * (T₁.localizeMor (C₁.g i)).ringHom a) •
        ((1 : T₁i.A) ⊗ₜ[T₂i.A] ((1 : T₂i.A) ⊗ₜ[T₂.A] u))))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearEquiv.lTensor_tmul,
        crystalTransition_tmul]
    change b • F.map (T₁.localizeMor (C₁.g i)) (a • F.map ψ u) =
      (b * (T₁.localizeMor (C₁.g i)).ringHom a) •
        F.map ψi ((1 : T₂i.A) • F.map (T₂.localizeMor (C.g i)) u)
    rw [F.map_smul, ← mul_smul, one_smul, ← F.map_comp, ← F.map_comp, ψ.localizeMap_comp]
  have hRHS_bij : Function.Bijective (fun z => crystalTransition F ψi (e₂ (R₂ (e_alg (L₁ z))))) :=
    (((hbij_ψi.comp e₂.bijective).comp hR₂_bij).comp he_alg_bij).comp hL₁_bij
  have hcomp_eq : crystalTransition F (T₁.localizeMor (C₁.g i)) ∘
      LinearMap.lTensor T₁i.A (crystalTransition F ψ) =
      fun z => crystalTransition F ψi (e₂ (R₂ (e_alg (L₁ z)))) := funext hcomm
  have hLHS_bij : Function.Bijective (crystalTransition F (T₁.localizeMor (C₁.g i)) ∘
      LinearMap.lTensor T₁i.A (crystalTransition F ψ)) := by
    rw [hcomp_eq]; exact hRHS_bij
  have hT1i_bij : Function.Bijective (LinearMap.lTensor T₁i.A (crystalTransition F ψ)) :=
    (Function.Bijective.of_comp_iff' hbij₁ _).mp hLHS_bij
  let eDom := localizeTensorEquiv T₁ (C₁.g i) (T₁.A ⊗[T₂.A] F.val T₂)
  let eCod := localizeTensorEquiv T₁ (C₁.g i) (F.val T₁)
  have hconj : (LinearMap.lTensor (Localization.Away (C₁.g i)) (crystalTransition F ψ) : _ → _) =
      eCod ∘ LinearMap.lTensor T₁i.A (crystalTransition F ψ) ∘ eDom.symm := by
    funext z
    refine TensorProduct.induction_on z (by simp) ?_ (fun z₁ z₂ h₁ h₂ => by
      simp [map_add, h₁, h₂])
    intro b t
    change b ⊗ₜ[T₁.A] crystalTransition F ψ t =
      eCod (LinearMap.lTensor T₁i.A (crystalTransition F ψ) (eDom.symm (b ⊗ₜ[T₁.A] t)))
    rw [localizeTensorEquiv_symm_tmul]
    change b ⊗ₜ[T₁.A] crystalTransition F ψ t =
      eCod ((awayToLoc T₁ (C₁.g i) b) ⊗ₜ[T₁.A] crystalTransition F ψ t)
    rw [localizeTensorEquiv_tmul, locToAway_awayToLoc]
  rw [hconj]
  exact (eCod.bijective.comp hT1i_bij).comp eDom.symm.bijective

/-- For EVERY morphism `f : X ⟶ Y` and EVERY quasi-coherent crystal `E` on `Y/k`,
`pullback sX f E` is a quasi-coherent crystal on `X/k`! -/
private lemma pullback_isQuasiCoherentCrystal {p : ℕ} [Fact p.Prime] {k : Type}
    [CommRing k] [CharP k p] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {E : CrisPMod k Y sY} (hE : IsQuasiCoherentCrystal E) :
    IsQuasiCoherentCrystal (pullback sX f E) :=
  isQuasiCoherentCrystal_of_local f (pullback sX f E) (pullback_isPullbackWith sX f E).1
    fun {_ _} ψ {_} hV hU₂V => pullback_crystal_of_le_affine f hf hE ψ hV hU₂V

/-- Yoneda uniqueness of pullbacks: any two pullbacks of `E` along `f` are uniquely isomorphic. -/
private lemma pullback_unique_iso {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {E : CrisPMod k Y sY} {F F' : CrisPMod k X sX}
    {η : CrisPModHom E (pushforward sY f F)} {η' : CrisPModHom E (pushforward sY f F')}
    (hF : IsPullbackWith f E F η) (hF' : IsPullbackWith f E F' η') :
    ∃ (u : CrisPModHom F F') (v : CrisPModHom F' F),
      η.comp (pushforwardMap sY f u) = η' ∧
      η'.comp (pushforwardMap sY f v) = η ∧
      (∀ T x, v.app T (u.app T x) = x) ∧
      (∀ T y, u.app T (v.app T y) = y) := by
  obtain ⟨u, hu⟩ := (hF.2 F' hF'.1).2 η'
  obtain ⟨v, hv⟩ := (hF'.2 F hF.1).2 η
  dsimp only at hu hv
  let idF : CrisPModHom F F := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  let idF' : CrisPModHom F' F' := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  have hvu : u.comp v = idF := by
    apply (hF.2 F hF.1).1
    dsimp only
    have h1 : η.comp (pushforwardMap sY f (u.comp v)) =
        (η.comp (pushforwardMap sY f u)).comp (pushforwardMap sY f v) := by
      apply CrisPModHom.ext; intro T' x; rfl
    rw [h1, hu, hv]
    apply CrisPModHom.ext; intro T' x; rfl
  have huv : v.comp u = idF' := by
    apply (hF'.2 F' hF'.1).1
    dsimp only
    have h1 : η'.comp (pushforwardMap sY f (v.comp u)) =
        (η'.comp (pushforwardMap sY f v)).comp (pushforwardMap sY f u) := by
      apply CrisPModHom.ext; intro T' x; rfl
    rw [h1, hv, hu]
    apply CrisPModHom.ext; intro T' x; rfl
  exact ⟨u, v, hu, hv,
    fun T x => congrArg (fun m => m.app T x) hvu,
    fun T y => congrArg (fun m => m.app T y) huv⟩

/-- Proof of Part 1 of `main`: pullback `f^*` sends every `Mod(O_{Y/k})`-short exact sequence of
quasi-coherent crystals to a `Mod(O_{X/k})`-short exact sequence of quasi-coherent crystals. -/
lemma part1_proof (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k]
    (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) (hf : f ≫ sY = sX)
    (E₁ E₂ E₃ : CrisPMod k Y sY) (α : CrisPModHom E₁ E₂) (β : CrisPModHom E₂ E₃)
    (hS₁ : IsZariskiSheaf E₁) (hS₂ : IsZariskiSheaf E₂) (_hS₃ : IsZariskiSheaf E₃)
    (hC₁ : IsQuasiCoherentCrystal E₁) (hC₂ : IsQuasiCoherentCrystal E₂)
    (hC₃ : IsQuasiCoherentCrystal E₃) (hSE : IsShortExact α β) :
    (∃ (F₁ F₂ F₃ : CrisPMod k X sX),
      IsPullback f E₁ F₁ ∧ IsPullback f E₂ F₂ ∧ IsPullback f E₃ F₃ ∧
      IsQuasiCoherentCrystal F₁ ∧ IsQuasiCoherentCrystal F₂ ∧ IsQuasiCoherentCrystal F₃) ∧
    (∀ (F₁ F₂ F₃ : CrisPMod k X sX)
      (η₁ : CrisPModHom E₁ (pushforward sY f F₁))
      (η₂ : CrisPModHom E₂ (pushforward sY f F₂))
      (η₃ : CrisPModHom E₃ (pushforward sY f F₃))
      (α' : CrisPModHom F₁ F₂) (β' : CrisPModHom F₂ F₃),
      IsPullbackWith f E₁ F₁ η₁ → IsPullbackWith f E₂ F₂ η₂ → IsPullbackWith f E₃ F₃ η₃ →
      InducedPullback f η₁ η₂ α α' → InducedPullback f η₂ η₃ β β' →
      IsShortExact α' β') := by
  constructor
  · exact ⟨pullback sX f E₁, pullback sX f E₂, pullback sX f E₃,
      ⟨pullbackUnit sX f E₁, pullback_isPullbackWith sX f E₁⟩,
      ⟨pullbackUnit sX f E₂, pullback_isPullbackWith sX f E₂⟩,
      ⟨pullbackUnit sX f E₃, pullback_isPullbackWith sX f E₃⟩,
      pullback_isQuasiCoherentCrystal f hf hC₁,
      pullback_isQuasiCoherentCrystal f hf hC₂,
      pullback_isQuasiCoherentCrystal f hf hC₃⟩
  · intro F₁ F₂ F₃ η₁ η₂ η₃ α' β' hP₁ hP₂ hP₃ hIα hIβ
    obtain ⟨u₁, v₁, hu₁, hv₁, hvu₁, huv₁⟩ :=
      pullback_unique_iso (pullback_isPullbackWith sX f E₁) hP₁
    obtain ⟨u₂, v₂, hu₂, hv₂, hvu₂, huv₂⟩ :=
      pullback_unique_iso (pullback_isPullbackWith sX f E₂) hP₂
    obtain ⟨u₃, v₃, hu₃, hv₃, hvu₃, huv₃⟩ :=
      pullback_unique_iso (pullback_isPullbackWith sX f E₃) hP₃
    -- For any `T` with `T.U ≤ f ⁻¹ᵁ V` (`hV : IsAffineOpen V`), `u_i ∘ fiberToPullback` gives
    -- an isomorphism `FiberMod E_i T V ≃ₗ[T.A] F_i.val T` intertwining `lTensor T.A (α/β)`
    -- with `α'/β'`!
    have hlocal : ∀ (T : CrisObj k X sX) (V : Y.Opens) (hV : IsAffineOpen V) (hUV : T.U ≤ f ⁻¹ᵁ V),
        Function.Injective (α'.app T) ∧
        (∀ x, β'.app T (α'.app T x) = 0) ∧
        (∀ y, β'.app T y = 0 → ∃ x, α'.app T x = y) ∧
        Function.Surjective (β'.app T) := by
      intro T V hV hUV
      let FT := fiberObj f hf T V hV hUV
      let _ : Algebra FT.A T.A := (fiberMor f hf T V hV hUV).ringHom.toAlgebra
      have hPure := crystal_shortExact_pure hS₁ hS₂ hC₁ hC₂ hC₃ hSE FT T.A
      let e₁ : FiberMod f hf E₁ T V hV hUV ≃ₗ[T.A] F₁.val T :=
        (LinearEquiv.ofBijective (fiberToPullback f hf E₁ T V hV hUV)
          (fiberToPullback_bijective f hf hC₁ T V hV hUV)).trans
          { toLinearMap := u₁.app T
            invFun := v₁.app T
            left_inv := hvu₁ T
            right_inv := huv₁ T }
      let e₂ : FiberMod f hf E₂ T V hV hUV ≃ₗ[T.A] F₂.val T :=
        (LinearEquiv.ofBijective (fiberToPullback f hf E₂ T V hV hUV)
          (fiberToPullback_bijective f hf hC₂ T V hV hUV)).trans
          { toLinearMap := u₂.app T
            invFun := v₂.app T
            left_inv := hvu₂ T
            right_inv := huv₂ T }
      let e₃ : FiberMod f hf E₃ T V hV hUV ≃ₗ[T.A] F₃.val T :=
        (LinearEquiv.ofBijective (fiberToPullback f hf E₃ T V hV hUV)
          (fiberToPullback_bijective f hf hC₃ T V hV hUV)).trans
          { toLinearMap := u₃.app T
            invFun := v₃.app T
            left_inv := hvu₃ T
            right_inv := huv₃ T }
      have hα_comm : ∀ t, α'.app T (e₁ t) = e₂ (LinearMap.lTensor T.A (α.app FT) t) := by
        intro t
        refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
          simp [map_add, h₁, h₂])
        intro a x
        change α'.app T (u₁.app T (a • ((pullbackUnit sX f E₁).app FT x).1 T _)) =
          u₂.app T (a • ((pullbackUnit sX f E₂).app FT (α.app FT x)).1 T _)
        rw [map_smul, map_smul, map_smul]; congr 1
        have h1 : u₁.app T (((pullbackUnit sX f E₁).app FT x).1 T (fiberMor f hf T V hV hUV)) =
            (η₁.app FT x).1 T (fiberMor f hf T V hV hUV) :=
          congrArg (fun m => (m.app FT x).1 T (fiberMor f hf T V hV hUV)) hu₁
        have h2 : u₂.app T (((pullbackUnit sX f E₂).app FT (α.app FT x)).1 T
            (fiberMor f hf T V hV hUV)) =
            (η₂.app FT (α.app FT x)).1 T (fiberMor f hf T V hV hUV) :=
          congrArg (fun m => (m.app FT (α.app FT x)).1 T (fiberMor f hf T V hV hUV)) hu₂
        rw [h1, h2]
        exact congrArg (fun m => (m.app FT x).1 T (fiberMor f hf T V hV hUV)) hIα
      have hβ_comm : ∀ t, β'.app T (e₂ t) = e₃ (LinearMap.lTensor T.A (β.app FT) t) := by
        intro t
        refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
          simp [map_add, h₁, h₂])
        intro a x
        change β'.app T (u₂.app T (a • ((pullbackUnit sX f E₂).app FT x).1 T _)) =
          u₃.app T (a • ((pullbackUnit sX f E₃).app FT (β.app FT x)).1 T _)
        rw [map_smul, map_smul, map_smul]; congr 1
        have h1 : u₂.app T (((pullbackUnit sX f E₂).app FT x).1 T (fiberMor f hf T V hV hUV)) =
            (η₂.app FT x).1 T (fiberMor f hf T V hV hUV) :=
          congrArg (fun m => (m.app FT x).1 T (fiberMor f hf T V hV hUV)) hu₂
        have h2 : u₃.app T (((pullbackUnit sX f E₃).app FT (β.app FT x)).1 T
            (fiberMor f hf T V hV hUV)) =
            (η₃.app FT (β.app FT x)).1 T (fiberMor f hf T V hV hUV) :=
          congrArg (fun m => (m.app FT (β.app FT x)).1 T (fiberMor f hf T V hV hUV)) hu₃
        rw [h1, h2]
        exact congrArg (fun m => (m.app FT x).1 T (fiberMor f hf T V hV hUV)) hIβ
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x₁ x₂ hx
        rw [← e₁.apply_symm_apply x₁, ← e₁.apply_symm_apply x₂] at hx ⊢
        rw [hα_comm, hα_comm] at hx
        rw [hPure.1 (e₂.injective hx)]
      · intro x
        rw [← e₁.apply_symm_apply x, hα_comm, hβ_comm, hPure.2.1, map_zero]
      · intro y hy
        rw [← e₂.apply_symm_apply y, hβ_comm] at hy
        obtain ⟨t, ht⟩ := hPure.2.2.1 _ (e₃.injective (by rw [hy, map_zero]))
        refine ⟨e₁ t, ?_⟩
        rw [hα_comm, ht, e₂.apply_symm_apply]
      · intro z
        obtain ⟨t, ht⟩ := hPure.2.2.2 (e₃.symm z)
        refine ⟨e₂ t, ?_⟩
        rw [hβ_comm, ht, e₃.apply_symm_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T x₁ x₂ hx
      obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T
      apply sub_eq_zero.mp
      apply (hP₁.1 T C.toBasicCover).1
      intro i
      dsimp only [CanonCover.toBasicCover]
      apply (hlocal _ (V i) (hV i) (hUV i)).1
      rw [map_zero, α'.naturality, map_sub, hx, sub_self, map_zero]
    · intro T x
      obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T
      apply (hP₃.1 T C.toBasicCover).1
      intro i
      dsimp only [CanonCover.toBasicCover]
      rw [← β'.naturality, ← α'.naturality]
      exact (hlocal _ (V i) (hV i) (hUV i)).2.1 _
    · intro T y hy
      obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T
      refine ⟨C.toBasicCover, fun i => ?_⟩
      dsimp only [CanonCover.toBasicCover]
      apply (hlocal _ (V i) (hV i) (hUV i)).2.2.1
      rw [β'.naturality, hy, map_zero]
    · intro T z
      obtain ⟨C, V, hV, hUV⟩ := exists_canonCover_maps_into_affine f T
      refine ⟨C.toBasicCover, fun i => (hlocal _ (V i) (hV i) (hUV i)).2.2.2 _⟩

/-! ### Section 6: Part 2 — Non-exactness of `f^*` on general sheaves of `O_{Y/k}`-modules -/

private lemma CrisHomOver.map_mem_I {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T : CrisObj k X sX} {T' : CrisObj k Y sY} (φ : CrisHomOver f T T')
    {a : T'.A} (ha : a ∈ T'.I) : φ.ringHom a ∈ T.I :=
  φ.isDP.1 (Ideal.mem_map_of_mem φ.ringHom ha)

private lemma dpow_zero_of_ne_zero {A : Type} [CommRing A] {I : Ideal A} (dp : DividedPowers I)
    {n : ℕ} (hn : n ≠ 0) : dp.dpow n 0 = 0 := by
  have h := dp.dpow_mul (n := n) (a := (0 : A)) (x := (0 : A)) I.zero_mem
  rw [zero_mul, zero_pow hn, zero_mul] at h
  exact h

private lemma dpSqZero_dpow_succ {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {J : Ideal B} (dp : DividedPowers J) (n : ℕ) {x : SqZero B M} (hx : x.fst ∈ J) :
    (dpSqZero (M := M) dp).dpow (n + 1) x =
      ⟨dp.dpow (n + 1) x.fst, dp.dpow n x.fst • x.snd⟩ := by
  classical
  change (if x.fst ∈ J then
      ({ fst := dp.dpow (n + 1) x.fst, snd := dp.dpow n x.fst • x.snd } : SqZero B M)
    else 0) = _
  rw [if_pos hx]

/-- Trivial divided-power structure on the zero ideal `⊥ : Ideal R`. -/
private noncomputable def dpBot (R : Type) [CommRing R] : DividedPowers (⊥ : Ideal R) := by
  classical
  refine
    { dpow := fun n x => if x = 0 then (if n = 0 then 1 else 0) else 0
      dpow_null := fun {n x} hx => by
        rw [if_neg]
        exact fun h => hx (h ▸ Submodule.zero_mem _)
      dpow_zero := fun {x} hx => by rw [Ideal.mem_bot.mp hx, if_pos rfl, if_pos rfl]
      dpow_one := fun {x} hx => by rw [Ideal.mem_bot.mp hx, if_pos rfl, if_neg one_ne_zero]
      dpow_mem := fun {n x} hn hx => by
        rw [Ideal.mem_bot.mp hx, if_pos rfl, if_neg hn]
        exact Ideal.mem_bot.mpr rfl
      dpow_add := fun {n x y} hx hy => by
        rw [Ideal.mem_bot.mp hx, Ideal.mem_bot.mp hy, add_zero]
        cases n with
        | zero => simp
        | succ n =>
          rw [if_pos rfl, if_neg (Nat.succ_ne_zero n)]
          symm
          apply Finset.sum_eq_zero
          intro k hk
          have hkn : k.1 + k.2 = n + 1 := by simpa using hk
          by_cases h1 : k.1 = 0
          · have h2 : k.2 ≠ 0 := by omega
            simp [h1, h2]
          · simp [h1]
      dpow_mul := fun {n a x} hx => by
        rw [Ideal.mem_bot.mp hx, mul_zero]
        cases n <;> simp
      mul_dpow := fun {m n x} hx => by
        rw [Ideal.mem_bot.mp hx]
        cases m with
        | zero => cases n <;> simp
        | succ m => simp
      dpow_comp := fun {m n x} hn hx => by
        rw [Ideal.mem_bot.mp hx]
        cases m with
        | zero => simp [hn, Nat.uniformBell_zero_left]
        | succ m =>
          have hmn : (m + 1) * n ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero m) hn
          simp [hn, hmn] }

/-- Structure sheaf `O_{X/k}` on `CrisAff(X/k)`. -/
private noncomputable def structSheaf (k : Type) [CommRing k] (X : Scheme.{0})
    (sX : X ⟶ Spec (.of k)) : CrisPMod k X sX where
  val T := ULift.{1} T.A
  map φ :=
    { toFun := fun x => ⟨φ.ringHom x.down⟩
      map_zero' := congrArg ULift.up (map_zero φ.ringHom)
      map_add' := fun x y => congrArg ULift.up (map_add φ.ringHom x.down y.down) }
  map_smul φ a x := congrArg ULift.up (map_mul φ.ringHom a x.down)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- PD-ideal sheaf `J_{X/k} ⊆ O_{X/k}` on `CrisAff(X/k)`. -/
private noncomputable def pdIdealSheaf (k : Type) [CommRing k] (X : Scheme.{0})
    (sX : X ⟶ Spec (.of k)) : CrisPMod k X sX where
  val T := ULift.{1} T.I
  map φ :=
    { toFun := fun x => ⟨⟨φ.ringHom x.down.1, φ.map_mem_I x.down.2⟩⟩
      map_zero' := ULift.ext _ _ (Subtype.ext (map_zero φ.ringHom))
      map_add' := fun x y => ULift.ext _ _ (Subtype.ext (map_add φ.ringHom x.down.1 y.down.1)) }
  map_smul φ a x := ULift.ext _ _ (Subtype.ext (map_mul φ.ringHom a x.down.1))
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Canonical inclusion `ι : J_{X/k} ↪ O_{X/k}`. -/
private noncomputable def pdIdealInclusion (k : Type) [CommRing k] (X : Scheme.{0})
    (sX : X ⟶ Spec (.of k)) : CrisPModHom (pdIdealSheaf k X sX) (structSheaf k X sX) where
  app _ :=
    { toFun := fun x => ⟨x.down.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

private lemma pdIdealInclusion_isMono (k : Type) [CommRing k] (X : Scheme.{0})
    (sX : X ⟶ Spec (.of k)) : IsMono (pdIdealInclusion k X sX) := by
  intro T x y h
  exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))

private lemma structSheaf_isZariskiSheaf {p : ℕ} [Fact p.Prime] (k : Type) [CommRing k] [CharP k p]
    (X : Scheme.{0}) (sX : X ⟶ Spec (.of k)) : IsZariskiSheaf (structSheaf k X sX) := by
  apply isZariskiSheaf_of_canon
  · intro T C x hx
    have hkill : ∀ i : Fin C.m, ∃ N : ℕ, x.down * C.g i ^ N = 0 := fun i =>
      (T.localizeMor_isAway (C.g i)).2.2 x.down (congrArg ULift.down (hx i))
    let N : ℕ := ∑ i : Fin C.m, (hkill i).choose
    obtain ⟨d, hd⟩ := exists_pow_span_top C.span_top N
    apply ULift.ext
    calc x.down = (∑ i : Fin C.m, d i * C.g i ^ N) * x.down := by rw [hd, one_mul]
      _ = ∑ i : Fin C.m, d i * (C.g i ^ N * x.down) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i : Fin C.m, (0 : T.A) := by
          apply Finset.sum_congr rfl; intro i _
          have hle : (hkill i).choose ≤ N :=
            Finset.single_le_sum (f := fun j => (hkill j).choose) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          have hpow : C.g i ^ N = C.g i ^ (N - (hkill i).choose) * C.g i ^ (hkill i).choose := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [hpow, mul_assoc, mul_comm (C.g i ^ (hkill i).choose) x.down, (hkill i).choose_spec,
              mul_zero, mul_zero]
      _ = 0 := Finset.sum_const_zero
  · intro T C s hs
    let sT : ∀ i : Fin C.m, Localization.Away (C.g i) ⊗[T.A] ULift.{1} T.A :=
      fun i => (locToAway T (C.g i) (s i).down) ⊗ₜ[T.A] ⟨(1 : T.A)⟩
    have hsT : ∀ i j : Fin C.m,
        LinearMap.rTensor (ULift.{1} T.A) (locDivAlg (g := C.g i) (h := C.g i * C.g j) ⟨C.g j, rfl⟩)
          (sT i) =
        LinearMap.rTensor (ULift.{1} T.A)
          (locDivAlg (g := C.g j) (h := C.g i * C.g j) ⟨C.g i, mul_comm _ _⟩) (sT j) := by
      intro i j
      dsimp only [sT]
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change locDivHom (g := C.g i) (h := C.g i * C.g j) ⟨C.g j, rfl⟩
          (locToAway T (C.g i) (s i).down) ⊗ₜ[T.A] (⟨1⟩ : ULift.{1} T.A) =
        locDivHom (g := C.g j) (h := C.g i * C.g j) ⟨C.g i, mul_comm _ _⟩
          (locToAway T (C.g j) (s j).down) ⊗ₜ[T.A] (⟨1⟩ : ULift.{1} T.A)
      rw [locDivHom_eq_localizeDiv T ⟨C.g j, rfl⟩,
          locDivHom_eq_localizeDiv T ⟨C.g i, mul_comm _ _⟩]
      exact congrArg (fun a : (T.localize (C.g i * C.g j)).A =>
        (locToAway T (C.g i * C.g j) a) ⊗ₜ[T.A] (⟨1⟩ : ULift.{1} T.A))
        (congrArg ULift.down (hs i j))
    obtain ⟨x, hx⟩ := module_localize_glue C.span_top sT hsT
    refine ⟨x, fun i => ?_⟩
    let evalA : Localization.Away (C.g i) ⊗[T.A] ULift.{1} T.A →ₗ[T.A]
        ULift.{1} (Localization.Away (C.g i)) :=
      TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun a => ⟨b * algebraMap T.A _ a.down⟩
              map_add' := fun a₁ a₂ => congrArg ULift.up (by
                change b * algebraMap T.A _ (a₁.down + a₂.down) =
                  b * algebraMap T.A _ a₁.down + b * algebraMap T.A _ a₂.down
                rw [map_add, mul_add])
              map_smul' := fun r a => congrArg ULift.up (by
                change b * algebraMap T.A _ (r * a.down) = r • (b * algebraMap T.A _ a.down)
                rw [map_mul, Algebra.smul_def]; ring) }
          map_add' := fun b₁ b₂ => LinearMap.ext fun a => congrArg ULift.up (add_mul b₁ b₂ _)
          map_smul' := fun r b => LinearMap.ext fun a => congrArg ULift.up (by
            change (r • b) * algebraMap T.A _ a.down = r • (b * algebraMap T.A _ a.down)
            rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]) }
    have hEq := congrArg evalA (hx i)
    change (⟨(1 : Localization.Away (C.g i)) * algebraMap T.A _ x.down⟩ :
        ULift.{1} (Localization.Away (C.g i))) =
      ⟨locToAway T (C.g i) (s i).down * algebraMap T.A _ 1⟩ at hEq
    rw [one_mul, map_one, mul_one] at hEq
    exact hEq

private lemma pdIdealSheaf_isZariskiSheaf {p : ℕ} [Fact p.Prime] (k : Type) [CommRing k] [CharP k p]
    (X : Scheme.{0}) (sX : X ⟶ Spec (.of k)) : IsZariskiSheaf (pdIdealSheaf k X sX) := by
  have hO := structSheaf_isZariskiSheaf k X sX
  apply isZariskiSheaf_of_canon
  · intro T C x hx
    apply pdIdealInclusion_isMono k X sX T
    rw [map_zero]
    apply (hO T C.toBasicCover).1
    intro i
    dsimp only [CanonCover.toBasicCover]
    rw [← (pdIdealInclusion k X sX).naturality, hx i, map_zero]
  · intro T C s hs
    let sO : ∀ i : Fin C.m, (structSheaf k X sX).val (T.localize (C.g i)) :=
      fun i => ⟨(s i).down.1⟩
    have hsO : ∀ (i j : Fin C.m) (O : BasicOverlap C.toBasicCover i j),
        (structSheaf k X sX).map O.p₁ (sO i) = (structSheaf k X sX).map O.p₂ (sO j) := by
      intro i j O
      let χ : CrisHom O.obj (T.localize (C.g i * C.g j)) :=
        CrisHom.liftOfIsAway (T.localizeMor (C.g i * C.g j))
          (T.localizeMor_isAway (C.g i * C.g j)) (O.p₁.comp (T.localizeMor (C.g i))) O.isAway.1
      have hχ : χ.comp (T.localizeMor (C.g i * C.g j)) = O.p₁.comp (T.localizeMor (C.g i)) :=
        CrisHom.liftOfIsAway_comp _ _ _ _
      have h1 : O.p₁ = χ.comp (T.localizeDiv ⟨C.g j, rfl⟩) := by
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g i)) (T.localizeMor_isAway (C.g i))
        rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]
      have h2 : O.p₂ = χ.comp (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) := by
        apply CrisHom.eq_of_comp_isAway (T.localizeMor (C.g j)) (T.localizeMor_isAway (C.g j))
        rw [CrisHom.comp_assoc, T.localizeDiv_comp, hχ]; exact (CrisHomOver.ext O.comm).symm
      rw [h1, h2, (structSheaf k X sX).map_comp, (structSheaf k X sX).map_comp]
      have hij : (structSheaf k X sX).map (T.localizeDiv ⟨C.g j, rfl⟩) (sO i) =
          (structSheaf k X sX).map (T.localizeDiv ⟨C.g i, mul_comm _ _⟩) (sO j) :=
        congrArg (fun v : ULift.{1} (T.localize (C.g i * C.g j)).I =>
          (⟨v.down.1⟩ : ULift.{1} (T.localize (C.g i * C.g j)).A)) (hs i j)
      exact congrArg ((structSheaf k X sX).map χ) hij
    obtain ⟨a, ha⟩ := (hO T C.toBasicCover).2 sO hsO
    have ha_mem_i : ∀ i : Fin C.m, ∃ N : ℕ, C.g i ^ N * a.down ∈ T.I := by
      intro i
      have hsi : (algebraMap T.A (Localization.Away (C.g i)) a.down) ∈
          T.I.map (algebraMap T.A (Localization.Away (C.g i))) := by
        have hEq : (T.localizeMor (C.g i)).ringHom a.down = (s i).down.1 :=
          congrArg ULift.down (ha i)
        change (T.localizeMor (C.g i)).ringHom a.down ∈ (T.localize (C.g i)).I
        rw [hEq]
        exact (s i).down.2
      obtain ⟨b, r, hb, hbr⟩ := mem_ideal_map_localizationAway T.I (C.g i) hsi
      have hsub : algebraMap T.A (Localization.Away (C.g i)) (a.down * C.g i ^ r - b) = 0 := by
        rw [map_sub, map_mul, hbr, sub_self]
      obtain ⟨t, ht⟩ := (isAwayMap_localizationAway (C.g i)).2.2 _ hsub
      refine ⟨r + t, ?_⟩
      have heq : C.g i ^ (r + t) * a.down = b * C.g i ^ t := by
        rw [sub_mul, sub_eq_zero] at ht
        rw [pow_add]
        calc C.g i ^ r * C.g i ^ t * a.down = a.down * C.g i ^ r * C.g i ^ t := by ring
          _ = b * C.g i ^ t := ht
      rw [heq]
      exact T.I.mul_mem_right _ hb
    let N : ℕ := ∑ i : Fin C.m, (ha_mem_i i).choose
    obtain ⟨d, hd⟩ := exists_pow_span_top C.span_top N
    have haI : a.down ∈ T.I := by
      have hsum : a.down = ∑ i : Fin C.m, d i * (C.g i ^ N * a.down) := by
        calc a.down = (∑ i : Fin C.m, d i * C.g i ^ N) * a.down := by rw [hd, one_mul]
          _ = ∑ i : Fin C.m, d i * (C.g i ^ N * a.down) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]
      refine T.I.sum_mem fun i _ => T.I.mul_mem_left (d i) ?_
      have hle : (ha_mem_i i).choose ≤ N :=
        Finset.single_le_sum (f := fun j => (ha_mem_i j).choose) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hpow : C.g i ^ N = C.g i ^ (N - (ha_mem_i i).choose) * C.g i ^ (ha_mem_i i).choose := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, mul_assoc]
      exact T.I.mul_mem_left _ (ha_mem_i i).choose_spec
    refine ⟨⟨⟨a.down, haI⟩⟩, fun i => ?_⟩
    exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down (ha i)))

/-! #### 6B: The smooth flat counterexample morphism `f : A¹_k → Spec k` -/

private noncomputable abbrev Y_k (k : Type) [Field k] : Scheme.{0} := Spec (.of k)

private noncomputable abbrev sY_k (k : Type) [Field k] : Y_k k ⟶ Spec (.of k) := 𝟙 (Y_k k)

private noncomputable abbrev X_poly (k : Type) [Field k] : Scheme.{0} :=
  Spec (.of (Polynomial k))

private noncomputable abbrev f_poly (k : Type) [Field k] : X_poly k ⟶ Y_k k :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

private noncomputable abbrev sX_poly (k : Type) [Field k] : X_poly k ⟶ Spec (.of k) :=
  f_poly k

private lemma f_poly_smooth (k : Type) [Field k] : Smooth (f_poly k) := by
  rw [f_poly, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change RingHom.Smooth (algebraMap k (Polynomial k))
  rw [RingHom.smooth_algebraMap]
  exact ⟨Algebra.FormallySmooth.polynomial k, Algebra.FinitePresentation.polynomial k k⟩

private lemma f_poly_flat (k : Type) [Field k] : Flat (f_poly k) := by
  rw [f_poly, HasRingHomProperty.Spec_iff (P := @Flat)]
  change RingHom.Flat (Polynomial.C : k →+* Polynomial k)
  rw [RingHom.Flat]
  exact inferInstance

private lemma spec_empty_subsingleton (R : Type) [CommRing R] :
    Subsingleton Γ(Spec (.of R), ⊥) := by
  let X := Spec (.of R)
  have htop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have h0 : X.basicOpen (0 : Γ(X, ⊤)) = ⊥ := X.basicOpen_zero ⊤
  let _ : IsLocalization.Away (0 : Γ(X, ⊤)) Γ(X, X.basicOpen (0 : Γ(X, ⊤))) :=
    htop.isLocalization_basicOpen 0
  have hu : IsUnit (0 : Γ(X, X.basicOpen (0 : Γ(X, ⊤)))) := by
    have := IsLocalization.Away.algebraMap_isUnit
      (S := Γ(X, X.basicOpen (0 : Γ(X, ⊤)))) (0 : Γ(X, ⊤))
    rwa [map_zero] at this
  have hsub : Subsingleton Γ(X, X.basicOpen (0 : Γ(X, ⊤))) :=
    subsingleton_of_zero_eq_one (by obtain ⟨u, hu'⟩ := hu; simpa [hu'] using u.val_inv)
  rw [h0] at hsub
  exact hsub

private noncomputable abbrev T_k (k : Type) [Field k] : CrisObj k (Y_k k) (sY_k k) where
  U := ⊤
  hU := isAffineOpen_top (Y_k k)
  A := k
  commRing := inferInstance
  algebra := Algebra.id k
  I := ⊥
  dp := dpBot k
  q := (Scheme.ΓSpecIso (.of k)).inv.hom
  q_surj := fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom.hom y, by
    change ((Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv).hom y = y
    rw [Iso.hom_inv_id]; rfl⟩
  q_ker := by
    ext c
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hc
      have h1 := congrArg (Scheme.ΓSpecIso (.of k)).hom.hom hc
      rw [map_zero] at h1
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Scheme.ΓSpecIso (.of k)).hom).hom c = 0 at h1
      rw [Iso.inv_hom_id] at h1
      exact h1
    · intro hc; rw [hc, map_zero]
  q_comm := fun c => by
    change (Scheme.ΓSpecIso (.of k)).inv.hom c =
      (Scheme.Hom.appLE (𝟙 (Y_k k)) ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
    rw [appLE_id_eq_presheaf_map' le_rfl]
    have hid : (Y_k k).presheaf.map (homOfLE (le_rfl : (⊤ : (Y_k k).Opens) ≤ ⊤)).op = 𝟙 _ :=
      (Y_k k).presheaf.map_id _
    exact (congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) hid).symm

private noncomputable def toTkOver (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k)) :
    CrisHomOver (f_poly k) T (T_k k) where
  hU := le_top
  ringHom := algebraMap k T.A
  ringHom_k _ := rfl
  isDP := by
    refine ⟨Ideal.map_le_iff_le_comap.mpr fun a ha => ?_, ?_⟩
    · have ha0 : a = 0 := Ideal.mem_bot.mp ha
      change algebraMap k T.A a ∈ T.I
      rw [ha0, map_zero]
      exact T.I.zero_mem
    · intro n c hc
      have hc0 : c = 0 := Ideal.mem_bot.mp hc
      rw [hc0, map_zero]
      cases n with
      | zero =>
        rw [T.dp.dpow_zero T.I.zero_mem, (dpBot k).dpow_zero (Ideal.mem_bot.mpr rfl), map_one]
      | succ n =>
        rw [dpow_zero_of_ne_zero T.dp (Nat.succ_ne_zero n),
            dpow_zero_of_ne_zero (dpBot k) (Nat.succ_ne_zero n), map_zero]
  comm c := by
    change T.q (algebraMap k T.A c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (f_poly k).appLE ⊤ T.U le_top).hom c
    exact T.q_comm c

private noncomputable def toTk (k : Type) [Field k] (T' : CrisObj k (Y_k k) (sY_k k)) :
    CrisHom T' (T_k k) where
  hU := le_top
  ringHom := algebraMap k T'.A
  ringHom_k _ := rfl
  isDP := by
    refine ⟨Ideal.map_le_iff_le_comap.mpr fun a ha => ?_, ?_⟩
    · have ha0 : a = 0 := Ideal.mem_bot.mp ha
      change algebraMap k T'.A a ∈ T'.I
      rw [ha0, map_zero]
      exact T'.I.zero_mem
    · intro n c hc
      have hc0 : c = 0 := Ideal.mem_bot.mp hc
      rw [hc0, map_zero]
      cases n with
      | zero =>
        rw [T'.dp.dpow_zero T'.I.zero_mem, (dpBot k).dpow_zero (Ideal.mem_bot.mpr rfl), map_one]
      | succ n =>
        rw [dpow_zero_of_ne_zero T'.dp (Nat.succ_ne_zero n),
            dpow_zero_of_ne_zero (dpBot k) (Nat.succ_ne_zero n), map_zero]
  comm c := by
    change T'.q (algebraMap k T'.A c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (sY_k k).appLE ⊤ T'.U le_top).hom c
    exact T'.q_comm c

private noncomputable def structSheafUnit (k : Type) [Field k] :
    CrisPModHom (structSheaf k (Y_k k) (sY_k k))
      (pushforward (sY_k k) (f_poly k) (structSheaf k (X_poly k) (sX_poly k))) where
  app _ :=
    { toFun := fun a' => ⟨fun _ φ => ⟨φ.ringHom a'.down⟩, fun _ _ => rfl⟩
      map_add' := fun a₁ a₂ => Subtype.ext <| funext fun _ => funext fun φ =>
        congrArg ULift.up (map_add φ.ringHom a₁.down a₂.down)
      map_smul' := fun b a' => Subtype.ext <| funext fun _ => funext fun φ =>
        congrArg ULift.up (map_mul φ.ringHom b a'.down) }
  naturality _ _ := rfl

private lemma structSheaf_isPullbackWith {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    IsPullbackWith (f_poly k) (structSheaf k (Y_k k) (sY_k k))
      (structSheaf k (X_poly k) (sX_poly k)) (structSheafUnit k) := by
  refine ⟨structSheaf_isZariskiSheaf k (X_poly k) (sX_poly k), fun G _ => ⟨?_, ?_⟩⟩
  · intro ψ₁ ψ₂ h
    apply CrisPModHom.ext
    intro T x
    let oneT : (structSheaf k (X_poly k) (sX_poly k)).val T := ⟨(1 : T.A)⟩
    have h1 : ψ₁.app T oneT = ψ₂.app T oneT := by
      have h' := congrArg (fun m => (m.app (T_k k) (⟨1⟩ : ULift.{1} k)).1 T (toTkOver k T)) h
      change ψ₁.app T ⟨(toTkOver k T).ringHom 1⟩ = ψ₂.app T ⟨(toTkOver k T).ringHom 1⟩ at h'
      rw [map_one] at h'
      exact h'
    have hx : x = x.down • oneT := ULift.ext _ _ (mul_one x.down).symm
    rw [hx, map_smul, map_smul, h1]
  · intro η
    let oneTk : (structSheaf k (Y_k k) (sY_k k)).val (T_k k) := ⟨(1 : k)⟩
    let ψ : CrisPModHom (structSheaf k (X_poly k) (sX_poly k)) G :=
      { app := fun T =>
          { toFun := fun x => x.down • (η.app (T_k k) oneTk).1 T (toTkOver k T)
            map_add' := fun x y => add_smul x.down y.down _
            map_smul' := fun a x => mul_smul a x.down _ }
        naturality := fun {T₁ T₂} χ x => by
          change χ.ringHom x.down • (η.app (T_k k) oneTk).1 T₁ (toTkOver k T₁) =
            G.map χ (x.down • (η.app (T_k k) oneTk).1 T₂ (toTkOver k T₂))
          rw [G.map_smul, (η.app (T_k k) oneTk).2 χ (toTkOver k T₂)]
          have hcomp : χ.compLeft (toTkOver k T₂) = toTkOver k T₁ :=
            CrisHomOver.ext (RingHom.ext fun c => χ.ringHom_k c)
          rw [hcomp] }
    refine ⟨ψ, ?_⟩
    apply CrisPModHom.ext
    intro T' a'
    apply Subtype.ext; funext T; funext φ
    change φ.ringHom a'.down • (η.app (T_k k) oneTk).1 T (toTkOver k T) = (η.app T' a').1 T φ
    have hcomp : φ.compRight (toTk k T') = toTkOver k T :=
      CrisHomOver.ext (RingHom.ext fun c => φ.ringHom_k c)
    rw [← hcomp]
    have hnat : (η.app T' ((structSheaf k (Y_k k) (sY_k k)).map (toTk k T') oneTk)).1 T φ =
        (η.app (T_k k) oneTk).1 T (φ.compRight (toTk k T')) :=
      congrArg (fun s => s.1 T φ) (η.naturality (toTk k T') oneTk)
    rw [← hnat]
    let oneT' : (structSheaf k (Y_k k) (sY_k k)).val T' := ⟨(1 : T'.A)⟩
    have h1 : (structSheaf k (Y_k k) (sY_k k)).map (toTk k T') oneTk = oneT' :=
      ULift.ext _ _ (map_one _)
    rw [h1]
    have ha' : a' = a'.down • oneT' := ULift.ext _ _ (mul_one a'.down).symm
    have hsm : (η.app T' a').1 T φ = φ.ringHom a'.down • (η.app T' oneT').1 T φ := by
      have hm := (η.app T').map_smul a'.down oneT'
      rw [← ha'] at hm
      exact congrArg (fun s => s.1 T φ) hm
    exact hsm.symm

private noncomputable abbrev T_poly (k : Type) [Field k] : CrisObj k (X_poly k) (sX_poly k) where
  U := ⊤
  hU := isAffineOpen_top (X_poly k)
  A := Polynomial k
  commRing := inferInstance
  algebra := inferInstance
  I := ⊥
  dp := dpBot (Polynomial k)
  q := (Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom
  q_surj := fun y => ⟨(Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom y, by
    change ((Scheme.ΓSpecIso (.of (Polynomial k))).hom ≫
      (Scheme.ΓSpecIso (.of (Polynomial k))).inv).hom y = y
    rw [Iso.hom_inv_id]; rfl⟩
  q_ker := by
    ext p
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hp
      have h1 := congrArg (Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom hp
      rw [map_zero] at h1
      change ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫
        (Scheme.ΓSpecIso (.of (Polynomial k))).hom).hom p = 0 at h1
      rw [Iso.inv_hom_id] at h1
      exact h1
    · intro hp; rw [hp, map_zero]
  q_comm := fun c => by
    have happ : (f_poly k).appLE ⊤ ⊤ le_top = (f_poly k).appTop :=
      Scheme.Hom.appLE_eq_app (f_poly k) (U := ⊤)
    change (Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.C c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (f_poly k).appLE ⊤ ⊤ le_top).hom c
    rw [happ]
    exact congrArg (fun m => m.hom c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))

private noncomputable abbrev T'₀ (k : Type) [Field k] : CrisObj k (Y_k k) (sY_k k) where
  U := ⊤
  hU := isAffineOpen_top (Y_k k)
  A := SqZero k (Polynomial k)
  commRing := inferInstance
  algebra := RingHom.toAlgebra (SqZero.inlHom k (Polynomial k))
  I := (⊥ : Ideal k).comap (SqZero.fstHom k (Polynomial k))
  dp := dpSqZero (M := Polynomial k) (dpBot k)
  q := (T_k k).q.comp (SqZero.fstHom k (Polynomial k))
  q_surj := fun y => by
    obtain ⟨c, rfl⟩ := (T_k k).q_surj y
    exact ⟨⟨c, 0⟩, rfl⟩
  q_ker := by
    ext x
    exact SetLike.ext_iff.mp (T_k k).q_ker x.fst
  q_comm := fun c => (T_k k).q_comm c

private noncomputable abbrev T₀ (k : Type) [Field k] : CrisObj k (X_poly k) (sX_poly k) where
  U := ⊤
  hU := isAffineOpen_top (X_poly k)
  A := SqZero (Polynomial k) (Polynomial k)
  commRing := inferInstance
  algebra := RingHom.toAlgebra ((SqZero.inlHom (Polynomial k) (Polynomial k)).comp Polynomial.C)
  I := (⊥ : Ideal (Polynomial k)).comap (SqZero.fstHom (Polynomial k) (Polynomial k))
  dp := dpSqZero (M := Polynomial k) (dpBot (Polynomial k))
  q := (T_poly k).q.comp (SqZero.fstHom (Polynomial k) (Polynomial k))
  q_surj := fun y => by
    obtain ⟨p, rfl⟩ := (T_poly k).q_surj y
    exact ⟨⟨p, 0⟩, rfl⟩
  q_ker := by
    ext x
    exact SetLike.ext_iff.mp (T_poly k).q_ker x.fst
  q_comm := fun c => (T_poly k).q_comm c

private noncomputable def phi0RingHom (k : Type) [Field k] :
    SqZero k (Polynomial k) →+* SqZero (Polynomial k) (Polynomial k) where
  toFun x := ⟨Polynomial.C x.fst, x.snd⟩
  map_one' := SqZero.ext (map_one Polynomial.C) rfl
  map_mul' x y := SqZero.ext (map_mul Polynomial.C x.fst y.fst) <| by
    change x.fst • y.snd + y.fst • x.snd = Polynomial.C x.fst * y.snd + Polynomial.C y.fst * x.snd
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  map_zero' := SqZero.ext (map_zero Polynomial.C) rfl
  map_add' x y := SqZero.ext (map_add Polynomial.C x.fst y.fst) rfl

private noncomputable def phi0 (k : Type) [Field k] :
    CrisHomOver (f_poly k) (T₀ k) (T'₀ k) where
  hU := le_top
  ringHom := phi0RingHom k
  ringHom_k c := SqZero.ext rfl rfl
  isDP := by
    refine ⟨Ideal.map_le_iff_le_comap.mpr fun x hx => ?_, ?_⟩
    · have hfst : x.fst = 0 := Ideal.mem_bot.mp hx
      change Polynomial.C x.fst ∈ (⊥ : Ideal (Polynomial k))
      rw [hfst, map_zero]
      exact Ideal.mem_bot.mpr rfl
    · intro n x hx
      have hfst : x.fst = 0 := Ideal.mem_bot.mp hx
      have hx' : (phi0RingHom k x).fst ∈ (⊥ : Ideal (Polynomial k)) := by
        change Polynomial.C x.fst ∈ (⊥ : Ideal (Polynomial k))
        rw [hfst, map_zero]; exact Ideal.mem_bot.mpr rfl
      cases n with
      | zero =>
        rw [(T₀ k).dp.dpow_zero hx', (T'₀ k).dp.dpow_zero hx, map_one]
      | succ n =>
        cases n with
        | zero =>
          rw [(T₀ k).dp.dpow_one hx', (T'₀ k).dp.dpow_one hx]
        | succ n =>
          have hL : (T₀ k).dp.dpow (n + 2) (phi0RingHom k x) = 0 := by
            rw [dpSqZero_dpow_succ (dpBot (Polynomial k)) (n + 1) hx']
            apply SqZero.ext
            · change (dpBot (Polynomial k)).dpow (n + 2) (Polynomial.C x.fst) = 0
              rw [hfst, map_zero, dpow_zero_of_ne_zero (dpBot _) (Nat.succ_ne_zero _)]
            · change (dpBot (Polynomial k)).dpow (n + 1) (Polynomial.C x.fst) • x.snd = 0
              rw [hfst, map_zero, dpow_zero_of_ne_zero (dpBot _) (Nat.succ_ne_zero _), zero_smul]
          have hR : (T'₀ k).dp.dpow (n + 2) x = 0 := by
            rw [dpSqZero_dpow_succ (dpBot k) (n + 1) hx]
            apply SqZero.ext
            · change (dpBot k).dpow (n + 2) x.fst = 0
              rw [hfst, dpow_zero_of_ne_zero (dpBot k) (Nat.succ_ne_zero _)]
            · change (dpBot k).dpow (n + 1) x.fst • x.snd = 0
              rw [hfst, dpow_zero_of_ne_zero (dpBot k) (Nat.succ_ne_zero _), zero_smul]
          rw [hL, hR, map_zero]
  comm x := by
    change (T_poly k).q (Polynomial.C x.fst) =
      ((f_poly k).appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom x.fst)
    exact (T_poly k).q_comm x.fst

/-! #### 6C: Test Zariski sheaf `G` separating `z = X • e₁ - e₂` from `0` -/

private noncomputable def etaX (k : Type) [Field k] : X_poly k :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial k))

private lemma etaX_mem_of_ne_bot (k : Type) [Field k] {U : (X_poly k).Opens} (hU : U ≠ ⊥) :
    etaX k ∈ U := by
  have hne : (U : Set (X_poly k)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hU (TopologicalSpace.Opens.ext h)
  obtain ⟨x, hx⟩ := hne
  have hspec : Specializes (etaX k) x := (PrimeSpectrum.le_iff_specializes (etaX k) x).mp bot_le
  exact hspec.mem_open U.isOpen hx

private noncomputable abbrev K_poly (k : Type) [Field k] : Type :=
  ↑((X_poly k).presheaf.stalk (etaX k))

private lemma K_poly_nontrivial (k : Type) [Field k] : Nontrivial (K_poly k) := by
  let _ : Algebra (Polynomial k)
      ((structurePresheafInCommRingCat (Polynomial k)).stalk (etaX k)) :=
    StructureSheaf.stalkAlgebra (Polynomial k) (etaX k)
  exact (StructureSheaf.stalkIso (Polynomial k) (etaX k)).symm.toRingHom.domain_nontrivial

private noncomputable def germX (k : Type) [Field k] (U : (X_poly k).Opens) (hU : etaX k ∈ U) :
    Γ(X_poly k, U) →+* K_poly k :=
  ((X_poly k).presheaf.germ U (etaX k) hU).hom

private lemma germX_res (k : Type) [Field k] {U V : (X_poly k).Opens} (hVU : V ≤ U)
    (hV : etaX k ∈ V) (r : Γ(X_poly k, U)) :
    germX k V hV (((X_poly k).presheaf.map (homOfLE hVU).op).hom r) = germX k U (hVU hV) r :=
  congrArg (fun m => m.hom r) ((X_poly k).presheaf.germ_res (homOfLE hVU) (etaX k) hV)

private noncomputable def kToΓ (k : Type) [Field k] (U : (X_poly k).Opens) :
    k →+* Γ(X_poly k, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (sX_poly k).appLE ⊤ U le_top).hom

private lemma kToΓ_res (k : Type) [Field k] {U V : (X_poly k).Opens} (hVU : V ≤ U) (c : k) :
    ((X_poly k).presheaf.map (homOfLE hVU).op).hom (kToΓ k U c) = kToΓ k V c := by
  have hm : (sX_poly k).appLE ⊤ U le_top ≫ (X_poly k).presheaf.map (homOfLE hVU).op =
      (sX_poly k).appLE ⊤ V le_top := Scheme.Hom.appLE_map (sX_poly k) _ (homOfLE hVU).op
  change ((Scheme.ΓSpecIso (.of k)).inv ≫
      ((sX_poly k).appLE ⊤ U le_top ≫ (X_poly k).presheaf.map (homOfLE hVU).op)).hom c =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (sX_poly k).appLE ⊤ V le_top).hom c
  rw [hm]

private lemma etaX_mem_top (k : Type) [Field k] : etaX k ∈ (⊤ : (X_poly k).Opens) := trivial

private noncomputable def kToK (k : Type) [Field k] : k →+* K_poly k :=
  (germX k ⊤ (etaX_mem_top k)).comp (kToΓ k ⊤)

private noncomputable instance kPolyAlgebra (k : Type) [Field k] : Algebra k (K_poly k) :=
  (kToK k).toAlgebra

private lemma germX_kToΓ (k : Type) [Field k] (U : (X_poly k).Opens) (hU : etaX k ∈ U) (c : k) :
    germX k U hU (kToΓ k U c) = algebraMap k (K_poly k) c := by
  rw [← kToΓ_res k (le_top : U ≤ ⊤) c, germX_res]
  rfl

/-- `Type 1` wrapper on `T.I` with a single unique `k`-module structure. -/
private structure ILift (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k)) : Type 1 where
  down : T.I

private lemma ILift.ext {k : Type} [Field k] {T : CrisObj k (X_poly k) (sX_poly k)}
    {x y : ILift k T} (h : x.down = y.down) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance iLiftAddCommGroup (k : Type) [Field k]
    (T : CrisObj k (X_poly k) (sX_poly k)) : AddCommGroup (ILift k T) where
  add x y := ⟨x.down + y.down⟩
  zero := ⟨0⟩
  neg x := ⟨-x.down⟩
  nsmul n x := ⟨n • x.down⟩
  nsmul_zero x := ILift.ext (zero_nsmul x.down)
  nsmul_succ n x := ILift.ext (succ_nsmul x.down n)
  zsmul n x := ⟨n • x.down⟩
  zsmul_zero' x := ILift.ext (zero_zsmul x.down)
  zsmul_succ' n x := ILift.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.down = (n : ℤ) • x.down + x.down
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ILift.ext (by
    change Int.negSucc n • x.down = -(((n + 1 : ℕ) : ℤ) • x.down)
    rw [negSucc_zsmul, natCast_zsmul])
  add_assoc x y z := ILift.ext (add_assoc x.down y.down z.down)
  zero_add x := ILift.ext (zero_add x.down)
  add_zero x := ILift.ext (add_zero x.down)
  neg_add_cancel x := ILift.ext (neg_add_cancel x.down)
  add_comm x y := ILift.ext (add_comm x.down y.down)

private noncomputable instance iLiftModuleK (k : Type) [Field k]
    (T : CrisObj k (X_poly k) (sX_poly k)) : Module k (ILift k T) where
  smul c x := ⟨algebraMap k T.A c • x.down⟩
  one_smul x := ILift.ext (by change algebraMap k T.A 1 • x.down = x.down; rw [map_one, one_smul])
  mul_smul c₁ c₂ x := ILift.ext (by
    change algebraMap k T.A (c₁ * c₂) • x.down =
      algebraMap k T.A c₁ • (algebraMap k T.A c₂ • x.down)
    rw [map_mul, mul_smul])
  smul_zero c := ILift.ext (smul_zero _)
  smul_add c x y := ILift.ext (smul_add _ _ _)
  add_smul c₁ c₂ x := ILift.ext (by
    change algebraMap k T.A (c₁ + c₂) • x.down =
      algebraMap k T.A c₁ • x.down + algebraMap k T.A c₂ • x.down
    rw [map_add, add_smul])
  zero_smul x := ILift.ext (by change algebraMap k T.A 0 • x.down = 0; rw [map_zero, zero_smul])

/-- `Type 1` wrapper on `Γ(X_poly k, U)` with a single unique `k`-module structure. -/
private structure ΓLift (k : Type) [Field k] (U : (X_poly k).Opens) : Type 1 where
  down : Γ(X_poly k, U)

private lemma ΓLift.ext {k : Type} [Field k] {U : (X_poly k).Opens}
    {x y : ΓLift k U} (h : x.down = y.down) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance γLiftAddCommGroup (k : Type) [Field k] (U : (X_poly k).Opens) :
    AddCommGroup (ΓLift k U) where
  add x y := ⟨x.down + y.down⟩
  zero := ⟨0⟩
  neg x := ⟨-x.down⟩
  nsmul n x := ⟨n • x.down⟩
  nsmul_zero x := ΓLift.ext (zero_nsmul x.down)
  nsmul_succ n x := ΓLift.ext (succ_nsmul x.down n)
  zsmul n x := ⟨n • x.down⟩
  zsmul_zero' x := ΓLift.ext (zero_zsmul x.down)
  zsmul_succ' n x := ΓLift.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.down = (n : ℤ) • x.down + x.down
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ΓLift.ext (by
    change Int.negSucc n • x.down = -(((n + 1 : ℕ) : ℤ) • x.down)
    rw [negSucc_zsmul, natCast_zsmul])
  add_assoc x y z := ΓLift.ext (add_assoc x.down y.down z.down)
  zero_add x := ΓLift.ext (zero_add x.down)
  add_zero x := ΓLift.ext (add_zero x.down)
  neg_add_cancel x := ΓLift.ext (neg_add_cancel x.down)
  add_comm x y := ΓLift.ext (add_comm x.down y.down)

private noncomputable instance γLiftModuleK (k : Type) [Field k] (U : (X_poly k).Opens) :
    Module k (ΓLift k U) where
  smul c r := ⟨kToΓ k U c * r.down⟩
  one_smul r := ΓLift.ext (by change kToΓ k U 1 * r.down = r.down; rw [map_one, one_mul])
  mul_smul c₁ c₂ r := ΓLift.ext (by
    change kToΓ k U (c₁ * c₂) * r.down = kToΓ k U c₁ * (kToΓ k U c₂ * r.down)
    rw [map_mul, mul_assoc])
  smul_zero c := ΓLift.ext (mul_zero _)
  smul_add c r₁ r₂ := ΓLift.ext (mul_add _ _ _)
  add_smul c₁ c₂ r := ΓLift.ext (by
    change kToΓ k U (c₁ + c₂) * r.down = kToΓ k U c₁ * r.down + kToΓ k U c₂ * r.down
    rw [map_add, add_mul])
  zero_smul r := ΓLift.ext (by change kToΓ k U 0 * r.down = 0; rw [map_zero, zero_mul])

private noncomputable abbrev γLiftModuleA (k : Type) [Field k]
    (T : CrisObj k (X_poly k) (sX_poly k)) : Module T.A (ΓLift k T.U) where
  smul a r := ⟨T.q a * r.down⟩
  one_smul r := ΓLift.ext (by change T.q 1 * r.down = r.down; rw [map_one, one_mul])
  mul_smul a₁ a₂ r := ΓLift.ext (by
    change T.q (a₁ * a₂) * r.down = T.q a₁ * (T.q a₂ * r.down); rw [map_mul, mul_assoc])
  smul_zero a := ΓLift.ext (mul_zero _)
  smul_add a r₁ r₂ := ΓLift.ext (mul_add _ _ _)
  add_smul a₁ a₂ r := ΓLift.ext (by
    change T.q (a₁ + a₂) * r.down = T.q a₁ * r.down + T.q a₂ * r.down; rw [map_add, add_mul])
  zero_smul r := ΓLift.ext (by change T.q 0 * r.down = 0; rw [map_zero, zero_mul])

/-- Relations defining `MVal k T := K ⊗[T.A] T.I` when `etaX ∈ T.U`, and `0` when `etaX ∉ T.U`. -/
private noncomputable def MRel (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k)) :
    Submodule k (K_poly k ⊗[k] ILift k T) := by
  classical
  exact if h : etaX k ∈ T.U then
    Submodule.span k {t | ∃ (c : K_poly k) (a : T.A) (x : T.I),
      t = (c * germX k T.U h (T.q a)) ⊗ₜ[k] (⟨x⟩ : ILift k T) -
        c ⊗ₜ[k] (⟨a • x⟩ : ILift k T)}
  else
    ⊤

private noncomputable abbrev MVal (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k)) :
    Type 1 :=
  (K_poly k ⊗[k] ILift k T) ⧸ MRel k T

private noncomputable def mkM (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k))
    (c : K_poly k) (x : T.I) : MVal k T :=
  Submodule.Quotient.mk (c ⊗ₜ[k] (⟨x⟩ : ILift k T))

private lemma mkM_mul_germ (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k))
    (h : etaX k ∈ T.U) (c : K_poly k) (a : T.A) (x : T.I) :
    mkM k T (c * germX k T.U h (T.q a)) x = mkM k T c (a • x) := by
  apply sub_eq_zero.mp
  change Submodule.Quotient.mk (_ - _) = (0 : MVal k T)
  rw [Submodule.Quotient.mk_eq_zero, MRel, dif_pos h]
  exact Submodule.subset_span ⟨c, a, x, rfl⟩

private noncomputable def MMap (k : Type) [Field k] {T₁ T₂ : CrisObj k (X_poly k) (sX_poly k)}
    (ψ : CrisHom T₁ T₂) : MVal k T₂ →ₗ[k] MVal k T₁ :=
  let ψI : ILift k T₂ →ₗ[k] ILift k T₁ :=
    { toFun := fun x => ⟨⟨ψ.ringHom x.down.1, ψ.map_mem_I x.down.2⟩⟩
      map_add' := fun x y => ILift.ext (Subtype.ext (map_add ψ.ringHom x.down.1 y.down.1))
      map_smul' := fun c x => ILift.ext (Subtype.ext (by
        change ψ.ringHom (algebraMap k T₂.A c * x.down.1) =
          algebraMap k T₁.A c * ψ.ringHom x.down.1
        rw [map_mul, ψ.ringHom_k c])) }
  (MRel k T₂).liftQ ((MRel k T₁).mkQ.comp (LinearMap.lTensor (K_poly k) ψI)) <| by
    by_cases h₁ : etaX k ∈ T₁.U
    · have h₂ : etaX k ∈ T₂.U := ψ.hU' h₁
      rw [MRel, dif_pos h₂]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨c, a, x, rfl⟩
      change Submodule.Quotient.mk _ = (0 : MVal k T₁)
      rw [map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      have hcomm : germX k T₂.U h₂ (T₂.q a) = germX k T₁.U h₁ (T₁.q (ψ.ringHom a)) := by
        rw [ψ.comm a, appLE_id_eq_presheaf_map ψ.hU]
        exact (germX_res k ψ.hU' h₁ (T₂.q a)).symm
      rw [hcomm]
      have hsm : ψI ⟨a • x⟩ = ⟨ψ.ringHom a • (ψI ⟨x⟩).down⟩ :=
        ILift.ext (Subtype.ext (map_mul ψ.ringHom a x.1))
      rw [hsm]
      exact sub_eq_zero.mpr (mkM_mul_germ k T₁ h₁ c (ψ.ringHom a) (ψI ⟨x⟩).down)
    · intro t _
      change Submodule.Quotient.mk _ = (0 : MVal k T₁)
      rw [Submodule.Quotient.mk_eq_zero, MRel, dif_neg h₁]
      exact Submodule.mem_top

private lemma MMap_mkM (k : Type) [Field k] {T₁ T₂ : CrisObj k (X_poly k) (sX_poly k)}
    (ψ : CrisHom T₁ T₂) (c : K_poly k) (x : T₂.I) :
    MMap k ψ (mkM k T₂ c x) = mkM k T₁ c ⟨ψ.ringHom x.1, ψ.map_mem_I x.2⟩ := rfl

private lemma MMap_id (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k)) (m : MVal k T) :
    MMap k (CrisHom.id T) m = m := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine TensorProduct.induction_on t (by simp) (fun c x => rfl)
    (fun t₁ t₂ h₁ h₂ => by rw [Submodule.Quotient.mk_add, map_add, h₁, h₂])

private lemma MMap_comp (k : Type) [Field k] {T₁ T₂ T₃ : CrisObj k (X_poly k) (sX_poly k)}
    (ψ : CrisHom T₁ T₂) (φ : CrisHom T₂ T₃) (m : MVal k T₃) :
    MMap k (ψ.comp φ) m = MMap k ψ (MMap k φ m) := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine TensorProduct.induction_on t (by simp) (fun c x => rfl)
    (fun t₁ t₂ h₁ h₂ => by rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, h₁, h₂])

/-- When `etaX k ∈ (T.localize g).U`, `MMap k (T.localizeMor g)` is bijective. -/
private lemma MMap_localize_bijective {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (T : CrisObj k (X_poly k) (sX_poly k)) (g : T.A) (hηg : etaX k ∈ (T.localize g).U) :
    Function.Bijective (MMap k (T.localizeMor g)) := by
  let Tg := T.localize g
  let ι := algebraMap T.A (Localization.Away g)
  have hη : etaX k ∈ T.U := (T.localizeMor g).hU' hηg
  have hu : IsUnit (germX k T.U hη (T.q g)) :=
    (Scheme.mem_basicOpen (X_poly k) (T.q g) (etaX k) hη).mp hηg
  let u : K_poly k := ↑hu.unit⁻¹
  have hu_mul : u * germX k T.U hη (T.q g) = 1 := hu.val_inv_mul
  have hpow_germ : ∀ (c : K_poly k) (n : ℕ) (x : T.I),
      mkM k T (c * (germX k T.U hη (T.q g)) ^ n) x = mkM k T c (g ^ n • x) := by
    intro c n x
    rw [← map_pow (germX k T.U hη), ← map_pow T.q]
    exact mkM_mul_germ k T hη c (g ^ n) x
  have hcancel : ∀ n : ℕ, u ^ n * (germX k T.U hη (T.q g)) ^ n = 1 := fun n => by
    rw [← mul_pow, hu_mul, one_pow]
  have hmk_eq : ∀ (c : K_poly k) {y : Tg.I} {a b : T.I} {r s : ℕ},
      locToAway T g y.1 * ι (g ^ r) = ι a.1 → locToAway T g y.1 * ι (g ^ s) = ι b.1 →
      mkM k T (c * u ^ r) a = mkM k T (c * u ^ s) b := by
    intro c y a b r s hxr hxs
    have hab : ι (a.1 * g ^ s - b.1 * g ^ r) = 0 := by
      rw [map_sub, map_mul, map_mul, ← hxr, ← hxs]; ring
    obtain ⟨t, ht⟩ := (isAwayMap_localizationAway g).2.2 _ hab
    have hsm : g ^ (s + t) • a = g ^ (r + t) • b := by
      apply Subtype.ext
      rw [sub_mul, sub_eq_zero] at ht
      change g ^ (s + t) * a.1 = g ^ (r + t) * b.1
      rw [pow_add, pow_add]
      calc g ^ s * g ^ t * a.1 = a.1 * g ^ s * g ^ t := by ring
        _ = b.1 * g ^ r * g ^ t := ht
        _ = g ^ r * g ^ t * b.1 := by ring
    calc mkM k T (c * u ^ r) a
        = mkM k T ((c * u ^ (r + s + t)) * (germX k T.U hη (T.q g)) ^ (s + t)) a := by
          congr 1
          rw [show r + s + t = r + (s + t) by omega, pow_add, ← mul_assoc c,
              mul_assoc (c * u ^ r), hcancel (s + t), mul_one]
      _ = mkM k T (c * u ^ (r + s + t)) (g ^ (s + t) • a) := hpow_germ _ (s + t) a
      _ = mkM k T (c * u ^ (r + s + t)) (g ^ (r + t) • b) := by rw [hsm]
      _ = mkM k T ((c * u ^ (r + s + t)) * (germX k T.U hη (T.q g)) ^ (r + t)) b :=
          (hpow_germ _ (r + t) b).symm
      _ = mkM k T (c * u ^ s) b := by
          congr 1
          rw [show r + s + t = s + (r + t) by omega, pow_add, ← mul_assoc c,
              mul_assoc (c * u ^ s), hcancel (r + t), mul_one]
  let repA (y : Tg.I) : T.I :=
    ⟨(mem_ideal_map_localizationAway T.I g y.2).choose,
     (mem_ideal_map_localizationAway T.I g y.2).choose_spec.choose_spec.1⟩
  let repR (y : Tg.I) : ℕ := (mem_ideal_map_localizationAway T.I g y.2).choose_spec.choose
  have hrep (y : Tg.I) : locToAway T g y.1 * ι (g ^ repR y) = ι (repA y).1 :=
    (mem_ideal_map_localizationAway T.I g y.2).choose_spec.choose_spec.2
  let invRaw : K_poly k ⊗[k] ILift k Tg →ₗ[k] MVal k T :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun y => mkM k T (c * u ^ repR y.down) (repA y.down)
            map_add' := fun y₁ y₂ => by
              have hsum : locToAway T g (y₁.down + y₂.down).1 *
                    ι (g ^ (repR y₁.down + repR y₂.down)) =
                  ι ((g ^ repR y₂.down • repA y₁.down + g ^ repR y₁.down • repA y₂.down).1) := by
                change (locToAway T g y₁.down.1 + locToAway T g y₂.down.1) *
                    ι (g ^ (repR y₁.down + repR y₂.down)) =
                  ι (g ^ repR y₂.down * (repA y₁.down).1 + g ^ repR y₁.down * (repA y₂.down).1)
                rw [pow_add, map_mul, add_mul, map_add, map_mul, map_mul]
                calc locToAway T g y₁.down.1 * (ι (g ^ repR y₁.down) * ι (g ^ repR y₂.down)) +
                      locToAway T g y₂.down.1 * (ι (g ^ repR y₁.down) * ι (g ^ repR y₂.down))
                    = ι (g ^ repR y₂.down) * (locToAway T g y₁.down.1 * ι (g ^ repR y₁.down)) +
                      ι (g ^ repR y₁.down) * (locToAway T g y₂.down.1 * ι (g ^ repR y₂.down)) := by
                      ring
                  _ = ι (g ^ repR y₂.down) * ι (repA y₁.down).1 +
                      ι (g ^ repR y₁.down) * ι (repA y₂.down).1 := by
                      rw [hrep y₁.down, hrep y₂.down]
              rw [hmk_eq c (hrep (y₁.down + y₂.down)) hsum]
              change Submodule.Quotient.mk ((c * u ^ (repR y₁.down + repR y₂.down)) ⊗ₜ[k]
                  ((⟨g ^ repR y₂.down • repA y₁.down⟩ : ILift k T) +
                    ⟨g ^ repR y₁.down • repA y₂.down⟩)) = _
              rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]
              have h1 : mkM k T (c * u ^ (repR y₁.down + repR y₂.down))
                    (g ^ repR y₂.down • repA y₁.down) =
                  mkM k T (c * u ^ repR y₁.down) (repA y₁.down) := by
                rw [← hpow_germ]
                congr 1
                rw [pow_add, ← mul_assoc c, mul_assoc (c * u ^ repR y₁.down),
                    hcancel (repR y₂.down), mul_one]
              have h2 : mkM k T (c * u ^ (repR y₁.down + repR y₂.down))
                    (g ^ repR y₁.down • repA y₂.down) =
                  mkM k T (c * u ^ repR y₂.down) (repA y₂.down) := by
                rw [← hpow_germ]
                congr 1
                rw [add_comm (repR y₁.down), pow_add, ← mul_assoc c,
                    mul_assoc (c * u ^ repR y₂.down), hcancel (repR y₁.down), mul_one]
              exact congrArg₂ (· + ·) h1 h2
            map_smul' := fun r y => by
              dsimp only [RingHom.id_apply]
              have hsm : locToAway T g (algebraMap k Tg.A r • y.down).1 * ι (g ^ repR y.down) =
                  ι ((algebraMap k T.A r • repA y.down).1) := by
                change (ι (algebraMap k T.A r) * locToAway T g y.down.1) * ι (g ^ repR y.down) =
                  ι (algebraMap k T.A r * (repA y.down).1)
                rw [mul_assoc, hrep y.down, map_mul]
              rw [hmk_eq c (hrep (algebraMap k Tg.A r • y.down)) hsm]
              change Submodule.Quotient.mk ((c * u ^ repR y.down) ⊗ₜ[k]
                (r • (⟨repA y.down⟩ : ILift k T))) =
                r • Submodule.Quotient.mk ((c * u ^ repR y.down) ⊗ₜ[k] (⟨repA y.down⟩ : ILift k T))
              exact ((Submodule.Quotient.mk_smul (MRel k T) r _).trans
                (congrArg Submodule.Quotient.mk
                  (TensorProduct.smul_tmul r (c * u ^ repR y.down)
                    (⟨repA y.down⟩ : ILift k T)))).symm }
        map_add' := fun c₁ c₂ => LinearMap.ext fun y => by
          change Submodule.Quotient.mk (((c₁ + c₂) * u ^ repR y.down) ⊗ₜ[k]
            (⟨repA y.down⟩ : ILift k T)) = _
          rw [add_mul, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
          rfl
        map_smul' := fun r c => LinearMap.ext fun y => by
          change (MRel k T).mkQ (((r • c) * u ^ repR y.down) ⊗ₜ[k]
            (⟨repA y.down⟩ : ILift k T)) =
            r • (MRel k T).mkQ ((c * u ^ repR y.down) ⊗ₜ[k] (⟨repA y.down⟩ : ILift k T))
          rw [smul_mul_assoc, ← (MRel k T).mkQ.map_smul r]
          exact congrArg (MRel k T).mkQ
            (TensorProduct.smul_tmul' r (c * u ^ repR y.down) (⟨repA y.down⟩ : ILift k T)).symm }
  let inv : MVal k Tg →ₗ[k] MVal k T :=
    (MRel k Tg).liftQ invRaw <| by
      rw [MRel, dif_pos hηg]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨c, b, y, rfl⟩
      change invRaw (_ - _) = 0
      rw [map_sub, sub_eq_zero]
      change mkM k T (c * germX k Tg.U hηg (Tg.q b) * u ^ repR y) (repA y) =
        mkM k T (c * u ^ repR (b • y)) (repA (b • y))
      obtain ⟨a₀, s, hs⟩ := (isAwayMap_localizationAway g).2.1 (locToAway T g b)
      have hby : locToAway T g (b • y).1 * ι (g ^ (s + repR y)) = ι ((a₀ • repA y).1) := by
        change (locToAway T g b * locToAway T g y.1) * ι (g ^ (s + repR y)) =
          ι (a₀ * (repA y).1)
        rw [pow_add, map_mul, map_mul]
        calc locToAway T g b * locToAway T g y.1 * (ι (g ^ s) * ι (g ^ repR y))
            = (locToAway T g b * ι (g ^ s)) * (locToAway T g y.1 * ι (g ^ repR y)) := by ring
          _ = ι a₀ * ι (repA y).1 := by rw [hs, hrep y]
      rw [hmk_eq c (hrep (b • y)) hby]
      have hgb : germX k Tg.U hηg (Tg.q b) = germX k T.U hη (T.q a₀) * u ^ s := by
        have h1 : germX k Tg.U hηg (Tg.q b) * (germX k T.U hη (T.q g)) ^ s =
            germX k T.U hη (T.q a₀) := by
          have hcomm_g : germX k Tg.U hηg (Tg.q (awayToLoc T g (ι (g ^ s)))) =
              (germX k T.U hη (T.q g)) ^ s := by
            change germX k (T.localize g).U hηg
                ((T.localize g).q ((T.localizeMor g).ringHom (g ^ s))) = _
            rw [(T.localizeMor g).comm (g ^ s), appLE_id_eq_presheaf_map (T.localizeMor g).hU]
            exact (germX_res k (T.localizeMor g).hU' hηg (T.q (g ^ s))).trans
              (by rw [map_pow, map_pow])
          have hcomm_a : germX k Tg.U hηg (Tg.q (awayToLoc T g (ι a₀))) =
              germX k T.U hη (T.q a₀) := by
            change germX k (T.localize g).U hηg
                ((T.localize g).q ((T.localizeMor g).ringHom a₀)) = _
            rw [(T.localizeMor g).comm a₀, appLE_id_eq_presheaf_map (T.localizeMor g).hU]
            exact germX_res k (T.localizeMor g).hU' hηg (T.q a₀)
          have hs' : b * awayToLoc T g (ι (g ^ s)) = awayToLoc T g (ι a₀) := hs
          rw [← hcomm_g, ← hcomm_a, ← map_mul, ← map_mul, hs']
        calc germX k Tg.U hηg (Tg.q b)
            = germX k Tg.U hηg (Tg.q b) * ((germX k T.U hη (T.q g)) ^ s * u ^ s) := by
              rw [mul_comm _ (u ^ s), hcancel s, mul_one]
          _ = (germX k Tg.U hηg (Tg.q b) * (germX k T.U hη (T.q g)) ^ s) * u ^ s := by ring
          _ = germX k T.U hη (T.q a₀) * u ^ s := by rw [h1]
      rw [hgb, ← mkM_mul_germ k T hη]
      congr 1
      rw [pow_add]; ring
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro m
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂])
    intro c x
    let yx : Tg.I := ⟨(T.localizeMor g).ringHom x.down.1, (T.localizeMor g).map_mem_I x.down.2⟩
    change mkM k T (c * u ^ repR yx) (repA yx) = mkM k T c x.down
    have h0 : locToAway T g yx.1 * ι (g ^ 0) = ι x.down.1 := by
      change ι x.down.1 * ι (g ^ 0) = ι x.down.1; simp
    rw [hmk_eq c (hrep yx) h0, pow_zero, mul_one]
  · intro m
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂])
    intro c y
    change MMap k (T.localizeMor g) (mkM k T (c * u ^ repR y.down) (repA y.down)) =
      mkM k Tg c y.down
    rw [MMap_mkM]
    have hEq : (⟨(T.localizeMor g).ringHom (repA y.down).1,
          (T.localizeMor g).map_mem_I (repA y.down).2⟩ : Tg.I) =
        (T.localizeMor g).ringHom (g ^ repR y.down) • y.down := by
      apply Subtype.ext
      change ι (repA y.down).1 = ι (g ^ repR y.down) * locToAway T g y.down.1
      rw [mul_comm, hrep y.down]
    rw [hEq, ← mkM_mul_germ k Tg hηg]
    congr 1
    have hcomm_g : germX k Tg.U hηg (Tg.q ((T.localizeMor g).ringHom (g ^ repR y.down))) =
        (germX k T.U hη (T.q g)) ^ repR y.down := by
      change germX k (T.localize g).U hηg
          ((T.localize g).q ((T.localizeMor g).ringHom (g ^ repR y.down))) = _
      rw [(T.localizeMor g).comm (g ^ repR y.down),
          appLE_id_eq_presheaf_map (T.localizeMor g).hU]
      exact (germX_res k (T.localizeMor g).hU' hηg (T.q (g ^ repR y.down))).trans
        (by rw [map_pow, map_pow])
    rw [hcomm_g, mul_assoc, hcancel (repR y.down), mul_one]

/-- Localization equivalence `Localization.Away g ⊗[T.A] Γ(X, T.U) ≃ₗ[k] Γ(X, (T.localize g).U)`. -/
private lemma locΓ_bijective {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (T : CrisObj k (X_poly k) (sX_poly k)) (g : T.A) :
    let _ : Module T.A (ΓLift k T.U) := γLiftModuleA k T
    let Tg := T.localize g
    let res : Γ(X_poly k, T.U) →+* Γ(X_poly k, Tg.U) :=
      ((X_poly k).presheaf.map (homOfLE (T.localizeMor g).hU').op).hom
    ∃ (fwd : Localization.Away g ⊗[T.A] ΓLift k T.U →ₗ[k] ΓLift k Tg.U)
      (bwd : ΓLift k Tg.U →ₗ[k] Localization.Away g ⊗[T.A] ΓLift k T.U),
      (∀ b r, fwd (b ⊗ₜ[T.A] r) = ⟨Tg.q (awayToLoc T g b) * res r.down⟩) ∧
      (∀ t, bwd (fwd t) = t) ∧ (∀ s, fwd (bwd s) = s) := by
  let _ : Module T.A (ΓLift k T.U) := γLiftModuleA k T
  let Tg := T.localize g
  let ι := algebraMap T.A (Localization.Away g)
  let res : Γ(X_poly k, T.U) →+* Γ(X_poly k, Tg.U) :=
    ((X_poly k).presheaf.map (homOfLE (T.localizeMor g).hU').op).hom
  let modTgA : Module T.A (ΓLift k Tg.U) :=
    let _ : Module Tg.A (ΓLift k Tg.U) := γLiftModuleA k Tg
    Module.compHom (ΓLift k Tg.U) (T.localizeMor g).ringHom
  let _ : Module T.A (ΓLift k Tg.U) := modTgA
  let fwdA : Localization.Away g ⊗[T.A] ΓLift k T.U →ₗ[T.A] ΓLift k Tg.U :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun r => ⟨Tg.q (awayToLoc T g b) * res r.down⟩
            map_add' := fun r₁ r₂ => ΓLift.ext (by
              change Tg.q (awayToLoc T g b) * res (r₁.down + r₂.down) =
                Tg.q (awayToLoc T g b) * res r₁.down + Tg.q (awayToLoc T g b) * res r₂.down
              rw [map_add, mul_add])
            map_smul' := fun a r => ΓLift.ext (by
              change Tg.q (awayToLoc T g b) * res (T.q a * r.down) =
                Tg.q ((T.localizeMor g).ringHom a) * (Tg.q (awayToLoc T g b) * res r.down)
              rw [map_mul, (T.localizeMor g).comm a, appLE_id_eq_presheaf_map (T.localizeMor g).hU]
              change Tg.q (awayToLoc T g b) * (res (T.q a) * res r.down) =
                res (T.q a) * (Tg.q (awayToLoc T g b) * res r.down)
              ring) }
        map_add' := fun b₁ b₂ => LinearMap.ext fun r => ΓLift.ext (by
          change Tg.q (awayToLoc T g b₁ + awayToLoc T g b₂) * res r.down =
            Tg.q (awayToLoc T g b₁) * res r.down + Tg.q (awayToLoc T g b₂) * res r.down
          rw [map_add, add_mul])
        map_smul' := fun a b => LinearMap.ext fun r => ΓLift.ext (by
          change Tg.q (awayToLoc T g (a • b)) * res r.down =
            Tg.q ((T.localizeMor g).ringHom a) * (Tg.q (awayToLoc T g b) * res r.down)
          have hsm : awayToLoc T g (a • b) = (T.localizeMor g).ringHom a * awayToLoc T g b :=
            Algebra.smul_def a b
          rw [hsm, map_mul, mul_assoc]) }
  let fwd : Localization.Away g ⊗[T.A] ΓLift k T.U →ₗ[k] ΓLift k Tg.U :=
    { toFun := fwdA
      map_add' := map_add fwdA
      map_smul' := fun c t => by
        dsimp only [RingHom.id_apply]
        have hsm : (c • t : Localization.Away g ⊗[T.A] ΓLift k T.U) =
            (algebraMap k T.A c) • t := by
          refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
            rw [smul_add, smul_add, h₁, h₂])
          intro b r
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
          congr 1
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [hsm, fwdA.map_smul]
        apply ΓLift.ext
        change Tg.q ((T.localizeMor g).ringHom (algebraMap k T.A c)) * (fwdA t).down =
          kToΓ k Tg.U c * (fwdA t).down
        rw [(T.localizeMor g).ringHom_k c, Tg.q_comm c]; rfl }
  have hloc : let _ : Algebra Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) := res.toAlgebra
      IsLocalization.Away (T.q g) Γ(X_poly k, Tg.U) :=
    T.hU.isLocalization_basicOpen (T.q g)
  have hsurj : ∀ s : Γ(X_poly k, Tg.U), ∃ (r : Γ(X_poly k, T.U)) (n : ℕ),
      s * res (T.q g ^ n) = res r := fun s => by
    let _ : Algebra Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) := res.toAlgebra
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hn⟩ :=
      @IsLocalization.surj _ _ (Submonoid.powers (T.q g)) _ _ _ hloc s
    exact ⟨r, n, hn⟩
  have hzero : ∀ r : Γ(X_poly k, T.U), res r = 0 → ∃ t : ℕ, T.q g ^ t * r = 0 := fun r hr => by
    let _ : Algebra Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) := res.toAlgebra
    have h0 : algebraMap Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) r =
        algebraMap Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) 0 := by rw [map_zero]; exact hr
    obtain ⟨⟨_, t, rfl⟩, ht⟩ :=
      @IsLocalization.exists_of_eq _ _ (Submonoid.powers (T.q g)) _ _ _ hloc r 0 h0
    exact ⟨t, by simpa using ht⟩
  let u : Localization.Away g :=
    ↑(IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).unit⁻¹
  have hu_mul : u * ι g = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).val_inv_mul
  have hcancel : ∀ n : ℕ, u ^ n * ι (g ^ n) = 1 := fun n => by
    rw [map_pow, ← mul_pow, hu_mul, one_pow]
  have hbwd_eq : ∀ {s : Γ(X_poly k, Tg.U)} {r₁ r₂ : Γ(X_poly k, T.U)} {n₁ n₂ : ℕ},
      s * res (T.q g ^ n₁) = res r₁ → s * res (T.q g ^ n₂) = res r₂ →
      (u ^ n₁) ⊗ₜ[T.A] (⟨r₁⟩ : ΓLift k T.U) = (u ^ n₂) ⊗ₜ[T.A] (⟨r₂⟩ : ΓLift k T.U) := by
    intro s r₁ r₂ n₁ n₂ h₁ h₂
    have hsub : res (r₁ * T.q g ^ n₂ - r₂ * T.q g ^ n₁) = 0 := by
      rw [map_sub, map_mul, map_mul, ← h₁, ← h₂]; ring
    obtain ⟨t, ht⟩ := hzero _ hsub
    have hsm : g ^ (n₂ + t) • (⟨r₁⟩ : ΓLift k T.U) = g ^ (n₁ + t) • (⟨r₂⟩ : ΓLift k T.U) := by
      apply ΓLift.ext
      rw [mul_sub, sub_eq_zero] at ht
      change T.q (g ^ (n₂ + t)) * r₁ = T.q (g ^ (n₁ + t)) * r₂
      rw [map_pow, map_pow, pow_add, pow_add]
      calc T.q g ^ n₂ * T.q g ^ t * r₁ = T.q g ^ t * (r₁ * T.q g ^ n₂) := by ring
        _ = T.q g ^ t * (r₂ * T.q g ^ n₁) := ht
        _ = T.q g ^ n₁ * T.q g ^ t * r₂ := by ring
    calc (u ^ n₁) ⊗ₜ[T.A] (⟨r₁⟩ : ΓLift k T.U)
        = (u ^ (n₁ + n₂ + t) * ι (g ^ (n₂ + t))) ⊗ₜ[T.A] ⟨r₁⟩ := by
          congr 1
          rw [show n₁ + n₂ + t = n₁ + (n₂ + t) by omega, pow_add, mul_assoc,
              hcancel (n₂ + t), mul_one]
      _ = (u ^ (n₁ + n₂ + t)) ⊗ₜ[T.A] (g ^ (n₂ + t) • ⟨r₁⟩) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      _ = (u ^ (n₁ + n₂ + t)) ⊗ₜ[T.A] (g ^ (n₁ + t) • ⟨r₂⟩) := by rw [hsm]
      _ = (u ^ (n₁ + n₂ + t) * ι (g ^ (n₁ + t))) ⊗ₜ[T.A] ⟨r₂⟩ := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      _ = (u ^ n₂) ⊗ₜ[T.A] ⟨r₂⟩ := by
          congr 1
          rw [show n₁ + n₂ + t = n₂ + (n₁ + t) by omega, pow_add, mul_assoc,
              hcancel (n₁ + t), mul_one]
  let repR (s : Γ(X_poly k, Tg.U)) : Γ(X_poly k, T.U) := (hsurj s).choose
  let repN (s : Γ(X_poly k, Tg.U)) : ℕ := (hsurj s).choose_spec.choose
  have hrep (s : Γ(X_poly k, Tg.U)) : s * res (T.q g ^ repN s) = res (repR s) :=
    (hsurj s).choose_spec.choose_spec
  let bwd : ΓLift k Tg.U →ₗ[k] Localization.Away g ⊗[T.A] ΓLift k T.U :=
    { toFun := fun s => (u ^ repN s.down) ⊗ₜ[T.A] ⟨repR s.down⟩
      map_add' := fun s₁ s₂ => by
        have hsum : (s₁.down + s₂.down) * res (T.q g ^ (repN s₁.down + repN s₂.down)) =
            res (T.q g ^ repN s₂.down * repR s₁.down + T.q g ^ repN s₁.down * repR s₂.down) := by
          rw [pow_add, map_mul, add_mul, map_add, map_mul, map_mul]
          calc s₁.down * (res (T.q g ^ repN s₁.down) * res (T.q g ^ repN s₂.down)) +
                s₂.down * (res (T.q g ^ repN s₁.down) * res (T.q g ^ repN s₂.down))
              = res (T.q g ^ repN s₂.down) * (s₁.down * res (T.q g ^ repN s₁.down)) +
                res (T.q g ^ repN s₁.down) * (s₂.down * res (T.q g ^ repN s₂.down)) := by ring
            _ = res (T.q g ^ repN s₂.down) * res (repR s₁.down) +
                res (T.q g ^ repN s₁.down) * res (repR s₂.down) := by
                rw [hrep s₁.down, hrep s₂.down]
        rw [hbwd_eq (hrep (s₁.down + s₂.down)) hsum, ← map_pow T.q, ← map_pow T.q]
        change (u ^ (repN s₁.down + repN s₂.down)) ⊗ₜ[T.A]
            (g ^ repN s₂.down • (⟨repR s₁.down⟩ : ΓLift k T.U) +
              g ^ repN s₁.down • (⟨repR s₂.down⟩ : ΓLift k T.U)) = _
        rw [TensorProduct.tmul_add]
        have h1 : (u ^ (repN s₁.down + repN s₂.down)) ⊗ₜ[T.A]
              (g ^ repN s₂.down • (⟨repR s₁.down⟩ : ΓLift k T.U)) =
            (u ^ repN s₁.down) ⊗ₜ[T.A] ⟨repR s₁.down⟩ := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, pow_add]
          congr 1
          rw [mul_comm (ι _), mul_assoc, hcancel (repN s₂.down), mul_one]
        have h2 : (u ^ (repN s₁.down + repN s₂.down)) ⊗ₜ[T.A]
              (g ^ repN s₁.down • (⟨repR s₂.down⟩ : ΓLift k T.U)) =
            (u ^ repN s₂.down) ⊗ₜ[T.A] ⟨repR s₂.down⟩ := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, add_comm (repN s₁.down), pow_add]
          congr 1
          rw [mul_comm (ι _), mul_assoc, hcancel (repN s₁.down), mul_one]
        exact congrArg₂ (· + ·) h1 h2
      map_smul' := fun c s => by
        dsimp only [RingHom.id_apply]
        have hsm : (kToΓ k Tg.U c * s.down) * res (T.q g ^ repN s.down) =
            res (kToΓ k T.U c * repR s.down) := by
          rw [mul_assoc, hrep s.down, map_mul, kToΓ_res]
        rw [hbwd_eq (hrep (kToΓ k Tg.U c * s.down)) hsm]
        change (u ^ repN s.down) ⊗ₜ[T.A] (c • (⟨repR s.down⟩ : ΓLift k T.U)) =
          c • ((u ^ repN s.down) ⊗ₜ[T.A] (⟨repR s.down⟩ : ΓLift k T.U))
        have hc : (c • (⟨repR s.down⟩ : ΓLift k T.U)) =
            algebraMap k T.A c • (⟨repR s.down⟩ : ΓLift k T.U) :=
          ΓLift.ext (by change kToΓ k T.U c * repR s.down = T.q (algebraMap k T.A c) * repR s.down
                        rw [T.q_comm c]; rfl)
        rw [hc, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def]; rfl }
  refine ⟨fwd, bwd, fun _ _ => rfl, ?_, ?_⟩
  · intro t
    refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
      rw [map_add, map_add, h₁, h₂])
    intro b r
    obtain ⟨a, n, hn⟩ := (isAwayMap_localizationAway g).2.1 b
    have hmul : (Tg.q (awayToLoc T g b) * res r.down) * res (T.q g ^ n) =
        res (T.q a * r.down) := by
      have hcomm_g : res (T.q g ^ n) = Tg.q (awayToLoc T g (ι (g ^ n))) := by
        change res (T.q g ^ n) = (T.localize g).q ((T.localizeMor g).ringHom (g ^ n))
        rw [(T.localizeMor g).comm (g ^ n), appLE_id_eq_presheaf_map (T.localizeMor g).hU,
            map_pow T.q]
        rfl
      have hcomm_a : res (T.q a) = Tg.q (awayToLoc T g (ι a)) := by
        change res (T.q a) = (T.localize g).q ((T.localizeMor g).ringHom a)
        rw [(T.localizeMor g).comm a, appLE_id_eq_presheaf_map (T.localizeMor g).hU]
        rfl
      have hn' : awayToLoc T g b * awayToLoc T g (ι (g ^ n)) = awayToLoc T g (ι a) := hn
      rw [map_mul, hcomm_g, hcomm_a]
      calc Tg.q (awayToLoc T g b) * res r.down * Tg.q (awayToLoc T g (ι (g ^ n)))
          = (Tg.q (awayToLoc T g b) * Tg.q (awayToLoc T g (ι (g ^ n)))) * res r.down := by ring
        _ = Tg.q (awayToLoc T g b * awayToLoc T g (ι (g ^ n))) * res r.down := by rw [← map_mul]
        _ = Tg.q (awayToLoc T g (ι a)) * res r.down := by rw [hn']
    change (u ^ repN (Tg.q (awayToLoc T g b) * res r.down)) ⊗ₜ[T.A]
        ⟨repR (Tg.q (awayToLoc T g b) * res r.down)⟩ = b ⊗ₜ[T.A] r
    rw [hbwd_eq (hrep (Tg.q (awayToLoc T g b) * res r.down)) hmul]
    change (u ^ n) ⊗ₜ[T.A] (a • r) = b ⊗ₜ[T.A] r
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    congr 1
    calc ι a * u ^ n = (b * ι (g ^ n)) * u ^ n := by rw [hn]
      _ = b * (u ^ n * ι (g ^ n)) := by ring
      _ = b := by rw [hcancel n, mul_one]
  · intro s
    change (⟨Tg.q (awayToLoc T g (u ^ repN s.down)) * res (repR s.down)⟩ : ΓLift k Tg.U) = s
    apply ΓLift.ext
    rw [← hrep s.down]
    have hcomm_g : res (T.q g ^ repN s.down) = Tg.q (awayToLoc T g (ι (g ^ repN s.down))) := by
      change res (T.q g ^ repN s.down) =
        (T.localize g).q ((T.localizeMor g).ringHom (g ^ repN s.down))
      rw [(T.localizeMor g).comm (g ^ repN s.down),
          appLE_id_eq_presheaf_map (T.localizeMor g).hU, map_pow T.q]
      rfl
    have hcan : awayToLoc T g (u ^ repN s.down) * awayToLoc T g (ι (g ^ repN s.down)) = 1 :=
      hcancel (repN s.down)
    rw [hcomm_g]
    calc Tg.q (awayToLoc T g (u ^ repN s.down)) *
            (s.down * Tg.q (awayToLoc T g (ι (g ^ repN s.down))))
        = s.down * (Tg.q (awayToLoc T g (u ^ repN s.down)) *
            Tg.q (awayToLoc T g (ι (g ^ repN s.down)))) := by ring
      _ = s.down * Tg.q (awayToLoc T g (u ^ repN s.down) *
            awayToLoc T g (ι (g ^ repN s.down))) := by rw [← map_mul]
      _ = s.down := by rw [hcan, map_one, mul_one]

/-- Our test presheaf `G(T) := MVal k T ⊗[k] Γ(X, T.U)` with `T.A` acting on `Γ(X, T.U)`. -/
private noncomputable abbrev GVal (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k)) :
    Type 1 :=
  MVal k T ⊗[k] ΓLift k T.U

private noncomputable def gValMulLeft (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k))
    (a : T.A) : ΓLift k T.U →ₗ[k] ΓLift k T.U where
  toFun r := ⟨T.q a * r.down⟩
  map_add' r₁ r₂ := ΓLift.ext (mul_add _ _ _)
  map_smul' c r := ΓLift.ext (by
    change T.q a * (kToΓ k T.U c * r.down) = kToΓ k T.U c * (T.q a * r.down); ring)

private noncomputable instance gValModuleA (k : Type) [Field k]
    (T : CrisObj k (X_poly k) (sX_poly k)) : Module T.A (GVal k T) where
  smul a := LinearMap.lTensor (MVal k T) (gValMulLeft k T a)
  one_smul x := by
    change LinearMap.lTensor (MVal k T) (gValMulLeft k T 1) x = x
    refine TensorProduct.induction_on x (map_zero _) ?_ (fun x₁ x₂ h₁ h₂ => by rw [map_add, h₁, h₂])
    intro m r
    rw [LinearMap.lTensor_tmul]
    congr 1; exact ΓLift.ext (by change T.q 1 * r.down = r.down; rw [map_one, one_mul])
  mul_smul a b x := by
    change LinearMap.lTensor (MVal k T) (gValMulLeft k T (a * b)) x =
      LinearMap.lTensor (MVal k T) (gValMulLeft k T a)
        (LinearMap.lTensor (MVal k T) (gValMulLeft k T b) x)
    refine TensorProduct.induction_on x (by rw [map_zero, map_zero, map_zero]) ?_
      (fun x₁ x₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
    intro m r
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    congr 1; exact ΓLift.ext (by
      change T.q (a * b) * r.down = T.q a * (T.q b * r.down); rw [map_mul, mul_assoc])
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a b x := by
    change LinearMap.lTensor (MVal k T) (gValMulLeft k T (a + b)) x =
      LinearMap.lTensor (MVal k T) (gValMulLeft k T a) x +
        LinearMap.lTensor (MVal k T) (gValMulLeft k T b) x
    refine TensorProduct.induction_on x (by rw [map_zero, map_zero, map_zero, add_zero]) ?_
      (fun x₁ x₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂]; abel)
    intro m r
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        ← TensorProduct.tmul_add]
    congr 1; exact ΓLift.ext (by
      change T.q (a + b) * r.down = T.q a * r.down + T.q b * r.down; rw [map_add, add_mul])
  zero_smul x := by
    change LinearMap.lTensor (MVal k T) (gValMulLeft k T 0) x = 0
    refine TensorProduct.induction_on x (map_zero _) ?_ (fun x₁ x₂ h₁ h₂ => by
      rw [map_add, h₁, h₂, add_zero])
    intro m r
    rw [LinearMap.lTensor_tmul]
    have h0 : gValMulLeft k T 0 r = 0 := ΓLift.ext (by
      change T.q 0 * r.down = 0; rw [map_zero, zero_mul])
    rw [h0, TensorProduct.tmul_zero]

private lemma gVal_smul_tmul (k : Type) [Field k] (T : CrisObj k (X_poly k) (sX_poly k))
    (a : T.A) (m : MVal k T) (r : ΓLift k T.U) :
    a • (m ⊗ₜ[k] r) = m ⊗ₜ[k] (⟨T.q a * r.down⟩ : ΓLift k T.U) := rfl

private noncomputable def γLiftRes (k : Type) [Field k] {U V : (X_poly k).Opens} (hVU : V ≤ U) :
    ΓLift k U →ₗ[k] ΓLift k V where
  toFun r := ⟨((X_poly k).presheaf.map (homOfLE hVU).op).hom r.down⟩
  map_add' r₁ r₂ := ΓLift.ext (map_add _ r₁.down r₂.down)
  map_smul' c r := ΓLift.ext (by
    change ((X_poly k).presheaf.map (homOfLE hVU).op).hom (kToΓ k U c * r.down) =
      kToΓ k V c * ((X_poly k).presheaf.map (homOfLE hVU).op).hom r.down
    rw [map_mul, kToΓ_res])

private noncomputable abbrev testSheaf (k : Type) [Field k] :
    CrisPMod k (X_poly k) (sX_poly k) where
  val T := GVal k T
  addCommGroup _ := inferInstance
  module T := gValModuleA k T
  map ψ := (TensorProduct.map (MMap k ψ) (γLiftRes k ψ.hU')).toAddMonoidHom
  map_smul ψ a x := by
    refine TensorProduct.induction_on x (by simp) ?_ (fun x₁ x₂ h₁ h₂ => by
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
    intro m r
    change TensorProduct.map (MMap k ψ) (γLiftRes k ψ.hU') (m ⊗ₜ[k] ⟨_ * r.down⟩) =
      ψ.ringHom a • (TensorProduct.map (MMap k ψ) (γLiftRes k ψ.hU') (m ⊗ₜ[k] r))
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, gVal_smul_tmul]
    congr 1
    apply ΓLift.ext
    change ((X_poly k).presheaf.map (homOfLE ψ.hU').op).hom (_ * r.down) =
      _ * ((X_poly k).presheaf.map (homOfLE ψ.hU').op).hom r.down
    rw [map_mul, ψ.comm a, appLE_id_eq_presheaf_map ψ.hU]
    rfl
  map_id T x := by
    refine TensorProduct.induction_on x (by simp) ?_ (fun x₁ x₂ h₁ h₂ => by rw [map_add, h₁, h₂])
    intro m r
    change MMap k (CrisHom.id T) m ⊗ₜ[k] γLiftRes k (CrisHom.id T).hU' r = m ⊗ₜ[k] r
    rw [MMap_id]
    rfl
  map_comp ψ φ x := by
    refine TensorProduct.induction_on x (by simp) ?_ (fun x₁ x₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, h₁, h₂])
    intro m r
    change MMap k (ψ.comp φ) m ⊗ₜ[k] γLiftRes k (ψ.comp φ).hU' r =
      MMap k ψ (MMap k φ m) ⊗ₜ[k] γLiftRes k ψ.hU' (γLiftRes k φ.hU' r)
    rw [MMap_comp]
    rfl

private noncomputable def locToG {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (T : CrisObj k (X_poly k) (sX_poly k)) (g : T.A) :
    let _ : Module T.A ((testSheaf k).val (T.localize g)) :=
      Module.compHom ((testSheaf k).val (T.localize g)) (T.localizeMor g).ringHom
    Localization.Away g ⊗[T.A] (testSheaf k).val T →ₗ[T.A] (testSheaf k).val (T.localize g) :=
  let _ : Module T.A ((testSheaf k).val (T.localize g)) :=
    Module.compHom ((testSheaf k).val (T.localize g)) (T.localizeMor g).ringHom
  TensorProduct.lift
    { toFun := fun b : Localization.Away g =>
        { toFun := fun x => awayToLoc T g b • (testSheaf k).map (T.localizeMor g) x
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun a x => by
            change awayToLoc T g b • (testSheaf k).map (T.localizeMor g) (a • x) =
              (T.localizeMor g).ringHom a •
                (awayToLoc T g b • (testSheaf k).map (T.localizeMor g) x)
            rw [(testSheaf k).map_smul, ← mul_smul, ← mul_smul, mul_comm] }
      map_add' := fun b₁ b₂ => LinearMap.ext fun x =>
        add_smul (awayToLoc T g b₁) (awayToLoc T g b₂) _
      map_smul' := fun a b => LinearMap.ext fun x => by
        change awayToLoc T g (a • b) • (testSheaf k).map (T.localizeMor g) x =
          (T.localizeMor g).ringHom a •
            (awayToLoc T g b • (testSheaf k).map (T.localizeMor g) x)
        have hsm : awayToLoc T g (a • b) = (T.localizeMor g).ringHom a * awayToLoc T g b :=
          Algebra.smul_def a b
        rw [hsm, mul_smul] }

private lemma locToG_tmul {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (T : CrisObj k (X_poly k) (sX_poly k)) (g : T.A) (b : Localization.Away g)
    (x : (testSheaf k).val T) :
    locToG k T g (b ⊗ₜ[T.A] x) =
      awayToLoc T g b • (testSheaf k).map (T.localizeMor g) x := rfl

private lemma locToG_bijective {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (T : CrisObj k (X_poly k) (sX_poly k)) (g : T.A) :
    Function.Bijective (locToG k T g) := by
  let Tg := T.localize g
  by_cases hηg : etaX k ∈ Tg.U
  · let _ : Module T.A (ΓLift k T.U) := γLiftModuleA k T
    obtain ⟨fwdΓ, bwdΓ, hfwdΓ, hΓ_left, hΓ_right⟩ := locΓ_bijective k T g
    let eM_invL : MVal k Tg →ₗ[k] MVal k T :=
      (LinearEquiv.ofBijective (MMap k (T.localizeMor g))
        (MMap_localize_bijective k T g hηg)).symm.toLinearMap
    have hML : ∀ m, eM_invL (MMap k (T.localizeMor g) m) = m := fun m =>
      (LinearEquiv.ofBijective (MMap k (T.localizeMor g))
        (MMap_localize_bijective k T g hηg)).symm_apply_apply m
    have hMR : ∀ m', MMap k (T.localizeMor g) (eM_invL m') = m' := fun m' =>
      (LinearEquiv.ofBijective (MMap k (T.localizeMor g))
        (MMap_localize_bijective k T g hηg)).apply_symm_apply m'
    let insM (m : MVal k T) : ΓLift k T.U →ₗ[T.A] (testSheaf k).val T :=
      { toFun := fun r => m ⊗ₜ[k] r
        map_add' := fun r₁ r₂ => TensorProduct.tmul_add m r₁ r₂
        map_smul' := fun _ _ => rfl }
    let GInv : GVal k Tg →ₗ[k] Localization.Away g ⊗[T.A] (testSheaf k).val T :=
      TensorProduct.lift
        { toFun := fun m' =>
            { toFun := fun s =>
                LinearMap.lTensor (Localization.Away g) (insM (eM_invL m')) (bwdΓ s)
              map_add' := fun s₁ s₂ => by rw [map_add, map_add]
              map_smul' := fun c s => by
                dsimp only [RingHom.id_apply]
                rw [map_smul]
                have hsm : ∀ t : Localization.Away g ⊗[T.A] ΓLift k T.U,
                    LinearMap.lTensor (Localization.Away g) (insM (eM_invL m')) (c • t) =
                      c • LinearMap.lTensor (Localization.Away g) (insM (eM_invL m')) t := by
                  intro t
                  refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
                    rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
                  intro b r
                  rw [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
                      TensorProduct.smul_tmul']
                exact hsm (bwdΓ s) }
          map_add' := fun m₁ m₂ => LinearMap.ext fun s => by
            change LinearMap.lTensor (Localization.Away g) (insM (eM_invL (m₁ + m₂))) (bwdΓ s) =
              LinearMap.lTensor (Localization.Away g) (insM (eM_invL m₁)) (bwdΓ s) +
                LinearMap.lTensor (Localization.Away g) (insM (eM_invL m₂)) (bwdΓ s)
            rw [map_add]
            refine TensorProduct.induction_on (bwdΓ s)
              (by rw [map_zero, map_zero, map_zero, add_zero]) ?_
              (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂]; abel)
            intro b r
            rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
            change b ⊗ₜ[T.A] ((eM_invL m₁ + eM_invL m₂) ⊗ₜ[k] r) =
              b ⊗ₜ[T.A] (eM_invL m₁ ⊗ₜ[k] r) + b ⊗ₜ[T.A] (eM_invL m₂ ⊗ₜ[k] r)
            rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
          map_smul' := fun c m' => LinearMap.ext fun s => by
            change LinearMap.lTensor (Localization.Away g) (insM (eM_invL (c • m'))) (bwdΓ s) =
              c • LinearMap.lTensor (Localization.Away g) (insM (eM_invL m')) (bwdΓ s)
            rw [map_smul]
            refine TensorProduct.induction_on (bwdΓ s)
              (by rw [map_zero, map_zero, smul_zero]) ?_
              (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, smul_add, h₁, h₂])
            intro b r
            rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
            change b ⊗ₜ[T.A] ((c • eM_invL m') ⊗ₜ[k] r) = c • (b ⊗ₜ[T.A] (eM_invL m' ⊗ₜ[k] r))
            rw [TensorProduct.smul_tmul]
            have hc : (c • r : ΓLift k T.U) = algebraMap k T.A c • r :=
              ΓLift.ext (by change kToΓ k T.U c * r.down = T.q (algebraMap k T.A c) * r.down
                            rw [T.q_comm c]; rfl)
            have hc' : eM_invL m' ⊗ₜ[k] (c • r) = algebraMap k T.A c • (eM_invL m' ⊗ₜ[k] r) := by
              rw [hc]; rfl
            rw [hc', ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
            congr 1; rw [Algebra.smul_def, Algebra.smul_def]; rfl }
    refine Function.bijective_iff_has_inverse.mpr ⟨GInv, ?_, ?_⟩
    · intro z
      refine TensorProduct.induction_on z (by simp) ?_ (fun z₁ z₂ h₁ h₂ => by
        rw [map_add, map_add, h₁, h₂])
      intro b x
      refine TensorProduct.induction_on x (by simp) ?_ (fun x₁ x₂ h₁ h₂ => by
        rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂])
      intro m r
      rw [locToG_tmul]
      change GInv (MMap k (T.localizeMor g) m ⊗ₜ[k]
        (⟨Tg.q (awayToLoc T g b) *
          ((X_poly k).presheaf.map (homOfLE (T.localizeMor g).hU').op).hom r.down⟩ :
            ΓLift k Tg.U)) = b ⊗ₜ[T.A] (m ⊗ₜ[k] r)
      rw [← hfwdΓ b r]
      change LinearMap.lTensor (Localization.Away g) (insM (eM_invL (MMap k (T.localizeMor g) m)))
        (bwdΓ (fwdΓ (b ⊗ₜ[T.A] r))) = b ⊗ₜ[T.A] (m ⊗ₜ[k] r)
      rw [hML m, hΓ_left, LinearMap.lTensor_tmul]
      rfl
    · intro y
      refine TensorProduct.induction_on y (by simp) ?_ (fun y₁ y₂ h₁ h₂ => by
        rw [map_add, map_add, h₁, h₂])
      intro m' s
      change locToG k T g (LinearMap.lTensor (Localization.Away g) (insM (eM_invL m')) (bwdΓ s)) =
        m' ⊗ₜ[k] s
      have hstep : ∀ t : Localization.Away g ⊗[T.A] ΓLift k T.U,
          locToG k T g (LinearMap.lTensor (Localization.Away g) (insM (eM_invL m')) t) =
            MMap k (T.localizeMor g) (eM_invL m') ⊗ₜ[k] fwdΓ t := by
        intro t
        refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
          rw [map_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂])
        intro b r
        rw [LinearMap.lTensor_tmul, locToG_tmul, hfwdΓ b r]
        rfl
      rw [hstep (bwdΓ s), hMR m', hΓ_right s]
  · have hbot : Tg.U = ⊥ := by
      by_contra hne
      exact hηg (etaX_mem_of_ne_bot k hne)
    have hsubΓ : Subsingleton (ΓLift k Tg.U) := by
      rw [hbot]
      let _ : Subsingleton Γ(X_poly k, ⊥) := spec_empty_subsingleton (Polynomial k)
      exact ⟨fun a b => ΓLift.ext (Subsingleton.elim a.down b.down)⟩
    have hsubCod : Subsingleton ((testSheaf k).val Tg) :=
      ⟨fun x y => by
        have hz : ∀ v : (testSheaf k).val Tg, v = 0 := fun v => by
          refine TensorProduct.induction_on v rfl ?_ (fun v₁ v₂ h₁ h₂ => by rw [h₁, h₂, add_zero])
          intro m r
          rw [hsubΓ.elim r 0, TensorProduct.tmul_zero]
        rw [hz x, hz y]⟩
    have hloc : let _ : Algebra Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) :=
          ((X_poly k).presheaf.map (homOfLE (T.localizeMor g).hU').op).hom.toAlgebra
        IsLocalization.Away (T.q g) Γ(X_poly k, Tg.U) :=
      T.hU.isLocalization_basicOpen (T.q g)
    have hnil : ∃ n : ℕ, T.q g ^ n = 0 := by
      let res := ((X_poly k).presheaf.map (homOfLE (T.localizeMor g).hU').op).hom
      let _ : Algebra Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) := res.toAlgebra
      have h01 : algebraMap Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) 1 =
          algebraMap Γ(X_poly k, T.U) Γ(X_poly k, Tg.U) 0 :=
        congrArg ΓLift.down (hsubΓ.elim ⟨_⟩ ⟨_⟩)
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        @IsLocalization.exists_of_eq _ _ (Submonoid.powers (T.q g)) _ _ _ hloc 1 0 h01
      exact ⟨n, by simpa using hn⟩
    obtain ⟨n, hn⟩ := hnil
    have hkillG : ∀ x : (testSheaf k).val T, g ^ n • x = 0 := fun x => by
      refine TensorProduct.induction_on x (smul_zero _) ?_ (fun x₁ x₂ h₁ h₂ => by
        rw [smul_add, h₁, h₂, add_zero])
      intro m r
      rw [gVal_smul_tmul, map_pow, hn, zero_mul]
      exact TensorProduct.tmul_zero _ _
    have hsubDom : Subsingleton (Localization.Away g ⊗[T.A] (testSheaf k).val T) :=
      ⟨fun z₁ z₂ => by
        have hz : ∀ z : Localization.Away g ⊗[T.A] (testSheaf k).val T, z = 0 := fun z => by
          refine TensorProduct.induction_on z rfl ?_ (fun a b ha hb => by rw [ha, hb, add_zero])
          intro b x
          have hu : IsUnit (algebraMap T.A (Localization.Away g) (g ^ n)) := by
            rw [map_pow]
            exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).pow n
          calc b ⊗ₜ[T.A] x
              = (↑hu.unit⁻¹ * b * algebraMap T.A (Localization.Away g) (g ^ n)) ⊗ₜ[T.A] x := by
                congr 1; rw [mul_comm (↑hu.unit⁻¹) b, mul_assoc, IsUnit.val_inv_mul, mul_one]
            _ = (↑hu.unit⁻¹ * b) ⊗ₜ[T.A] (g ^ n • x) := by
                rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
            _ = 0 := by rw [hkillG x, TensorProduct.tmul_zero]
        rw [hz z₁, hz z₂]⟩
    exact ⟨fun _ _ _ => hsubDom.elim _ _, fun y => ⟨0, hsubCod.elim _ _⟩⟩

private lemma testSheaf_isZariskiSheaf {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    IsZariskiSheaf (testSheaf k) := by
  apply isZariskiSheaf_of_canon
  · intro T C x hx
    apply module_localize_separated C.span_top x
    intro i
    apply (locToG_bijective k T (C.g i)).1
    rw [map_zero, locToG_tmul, hx i, smul_zero]
  · intro T C s hs
    let sT : ∀ i : Fin C.m, Localization.Away (C.g i) ⊗[T.A] (testSheaf k).val T :=
      fun i => (Equiv.ofBijective _ (locToG_bijective k T (C.g i))).symm (s i)
    have hsT_app : ∀ i, locToG k T (C.g i) (sT i) = s i :=
      fun i => (Equiv.ofBijective _ (locToG_bijective k T (C.g i))).apply_symm_apply (s i)
    have hstep : ∀ (i j : Fin C.m) (r : Fin C.m) (hdvd : C.g r ∣ C.g i * C.g j)
        (t : Localization.Away (C.g r) ⊗[T.A] (testSheaf k).val T),
        locToG k T (C.g i * C.g j)
            (LinearMap.rTensor ((testSheaf k).val T) (locDivAlg hdvd) t) =
          (testSheaf k).map (T.localizeDiv hdvd) (locToG k T (C.g r) t) := by
      intro i j r hdvd t
      refine TensorProduct.induction_on t (by simp) ?_ (fun t₁ t₂ h₁ h₂ => by
        rw [map_add, map_add, map_add, map_add, h₁, h₂])
      intro b x
      rw [LinearMap.rTensor_tmul, locToG_tmul, locToG_tmul, (testSheaf k).map_smul,
          ← (testSheaf k).map_comp, T.localizeDiv_comp]
      change awayToLoc T (C.g i * C.g j) (locDivHom hdvd b) • _ =
        (T.localizeDiv hdvd).ringHom (awayToLoc T (C.g r) b) • _
      rw [locDivHom_eq_localizeDiv T hdvd b]; rfl
    have hsT : ∀ i j : Fin C.m,
        LinearMap.rTensor ((testSheaf k).val T)
          (locDivAlg (g := C.g i) (h := C.g i * C.g j) ⟨C.g j, rfl⟩) (sT i) =
        LinearMap.rTensor ((testSheaf k).val T)
          (locDivAlg (g := C.g j) (h := C.g i * C.g j) ⟨C.g i, mul_comm _ _⟩) (sT j) := by
      intro i j
      apply (locToG_bijective k T (C.g i * C.g j)).1
      rw [hstep i j i ⟨C.g j, rfl⟩, hstep i j j ⟨C.g i, mul_comm _ _⟩, hsT_app i, hsT_app j,
          hs i j]
    obtain ⟨x, hx⟩ := module_localize_glue C.span_top sT hsT
    refine ⟨x, fun i => ?_⟩
    have := congrArg (locToG k T (C.g i)) (hx i)
    rw [locToG_tmul, show awayToLoc T (C.g i) 1 = 1 from rfl, one_smul, hsT_app i] at this
    exact this

/-- Canonical morphism `α : J_{Y/k} ⟶ f_* G`. -/
private noncomputable def testAlpha (k : Type) [Field k] :
    CrisPModHom (pdIdealSheaf k (Y_k k) (sY_k k))
      (pushforward (sY_k k) (f_poly k) (testSheaf k)) where
  app T' :=
    { toFun := fun u =>
        ⟨fun T φ =>
          mkM k T 1 ⟨φ.ringHom u.down.1, φ.map_mem_I u.down.2⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k T.U),
         fun {T₁ T₂} ψ φ => by
          change MMap k ψ (mkM k T₂ 1 ⟨φ.ringHom u.down.1, φ.map_mem_I u.down.2⟩) ⊗ₜ[k]
              γLiftRes k ψ.hU' (⟨1⟩ : ΓLift k T₂.U) = _
          rw [MMap_mkM]
          rfl⟩
      map_add' := fun u₁ u₂ => Subtype.ext <| funext fun T => funext fun φ => by
        change mkM k T 1 ⟨φ.ringHom (u₁.down.1 + u₂.down.1), _⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k T.U) =
          mkM k T 1 ⟨φ.ringHom u₁.down.1, _⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k T.U) +
            mkM k T 1 ⟨φ.ringHom u₂.down.1, _⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k T.U)
        rw [← TensorProduct.add_tmul]
        congr 1
        have hadd : (⟨φ.ringHom (u₁.down.1 + u₂.down.1),
              φ.map_mem_I (T'.I.add_mem u₁.down.2 u₂.down.2)⟩ : T.I) =
            ⟨φ.ringHom u₁.down.1, φ.map_mem_I u₁.down.2⟩ +
              ⟨φ.ringHom u₂.down.1, φ.map_mem_I u₂.down.2⟩ :=
          Subtype.ext (map_add φ.ringHom u₁.down.1 u₂.down.1)
        rw [hadd]
        change Submodule.Quotient.mk ((1 : K_poly k) ⊗ₜ[k]
            ((⟨⟨φ.ringHom u₁.down.1, φ.map_mem_I u₁.down.2⟩⟩ : ILift k T) +
              ⟨⟨φ.ringHom u₂.down.1, φ.map_mem_I u₂.down.2⟩⟩)) = _
        rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun a' u => Subtype.ext <| funext fun T => funext fun φ => by
        dsimp only [RingHom.id_apply]
        change mkM k T 1 ⟨φ.ringHom (a' * u.down.1), _⟩ ⊗ₜ[k] ⟨1⟩ =
          φ.ringHom a' • (mkM k T 1 ⟨φ.ringHom u.down.1, _⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k T.U))
        by_cases hη : etaX k ∈ T.U
        · have hT'top : T'.U = ⊤ := by
            refine le_antisymm le_top fun pt _ => ?_
            have hpt : (f_poly k).base (etaX k) ∈ T'.U := φ.hU hη
            rwa [Subsingleton.elim pt ((f_poly k).base (etaX k))]
          let c : k := (Scheme.ΓSpecIso (.of k)).hom.hom
            (((Y_k k).presheaf.map (eqToHom hT'top.symm).op).hom (T'.q a'))
          have hqc : T'.q (algebraMap k T'.A c) = T'.q a' := by
            rw [T'.q_comm c]
            have h1 : (Scheme.ΓSpecIso (.of k)).inv.hom c =
                ((Y_k k).presheaf.map (eqToHom hT'top.symm).op).hom (T'.q a') := by
              change ((Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv).hom _ = _
              rw [Iso.hom_inv_id]; rfl
            change ((sY_k k).appLE ⊤ T'.U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
              T'.q a'
            rw [h1, appLE_id_eq_presheaf_map' (le_top : T'.U ≤ ⊤)]
            have hcomp : (Y_k k).presheaf.map (eqToHom hT'top.symm).op ≫
                (Y_k k).presheaf.map (homOfLE (le_top : T'.U ≤ ⊤)).op = 𝟙 _ := by
              rw [← Functor.map_comp]
              have : (eqToHom hT'top.symm).op ≫ (homOfLE (le_top : T'.U ≤ ⊤)).op = 𝟙 _ :=
                Subsingleton.elim _ _
              rw [this]
              exact (Y_k k).presheaf.map_id _
            exact congrArg (fun m => m.hom (T'.q a')) hcomp
          have hj : a' - algebraMap k T'.A c ∈ T'.I := by
            rw [← T'.q_ker, RingHom.mem_ker, map_sub, hqc, sub_self]
          have hTq : T.q (φ.ringHom a') = kToΓ k T.U c := by
            have h0 : T.q (φ.ringHom (a' - algebraMap k T'.A c)) = 0 :=
              RingHom.mem_ker.mp (T.q_ker.symm ▸ φ.map_mem_I hj)
            rw [map_sub, map_sub, sub_eq_zero, φ.ringHom_k c, T.q_comm c] at h0
            exact h0
          have hsmI : (⟨φ.ringHom (a' * u.down.1),
                φ.map_mem_I (T'.I.mul_mem_left a' u.down.2)⟩ : T.I) =
              φ.ringHom a' • ⟨φ.ringHom u.down.1, φ.map_mem_I u.down.2⟩ :=
            Subtype.ext (map_mul φ.ringHom a' u.down.1)
          rw [hsmI, ← mkM_mul_germ k T hη, hTq, germX_kToΓ k T.U hη c, gVal_smul_tmul, hTq]
          have hL : mkM k T (1 * algebraMap k (K_poly k) c)
              ⟨φ.ringHom u.down.1, φ.map_mem_I u.down.2⟩ =
              c • mkM k T 1 ⟨φ.ringHom u.down.1, φ.map_mem_I u.down.2⟩ := by
            change Submodule.Quotient.mk ((1 * algebraMap k (K_poly k) c) ⊗ₜ[k] _) =
              c • Submodule.Quotient.mk ((1 : K_poly k) ⊗ₜ[k] _)
            rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
            congr 1; congr 1
            rw [Algebra.smul_def, mul_comm]
          rw [hL, TensorProduct.smul_tmul]
          rfl
        · have hbot : T.U = ⊥ := by
            by_contra hne; exact hη (etaX_mem_of_ne_bot k hne)
          have hsubΓ : Subsingleton (ΓLift k T.U) := by
            rw [hbot]
            let _ : Subsingleton Γ(X_poly k, ⊥) := spec_empty_subsingleton (Polynomial k)
            exact ⟨fun a b => ΓLift.ext (Subsingleton.elim a.down b.down)⟩
          have hz : ∀ v : GVal k T, v = 0 := fun v => by
            refine TensorProduct.induction_on v rfl ?_ (fun v₁ v₂ h₁ h₂ => by rw [h₁, h₂, add_zero])
            intro m r; rw [hsubΓ.elim r 0, TensorProduct.tmul_zero]
          exact (hz _).trans (hz _).symm }
  naturality _ _ := rfl

/-- `k`-linear functional `Φ : G(T₀) →ₗ[k] K` evaluating `αHat(z) = 1 ≠ 0`. -/
private noncomputable def testEval (k : Type) [Field k] :
    GVal k (T₀ k) →ₗ[k] K_poly k :=
  let γPoly : Polynomial k →+* K_poly k :=
    (germX k ⊤ (etaX_mem_top k)).comp (Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom
  let ΦM_raw : K_poly k ⊗[k] ILift k (T₀ k) →ₗ[k] K_poly k :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun x => c * γPoly x.down.1.snd
            map_add' := fun x₁ x₂ => by
              change c * γPoly (x₁.down.1.snd + x₂.down.1.snd) = _
              rw [map_add, mul_add]
            map_smul' := fun r x => by
              dsimp only [RingHom.id_apply]
              change c * γPoly (Polynomial.C r * x.down.1.snd + x.down.1.fst * 0) =
                r • (c * γPoly x.down.1.snd)
              rw [mul_zero, add_zero, map_mul, Algebra.smul_def]
              have hC : γPoly (Polynomial.C r) = algebraMap k (K_poly k) r := by
                change germX k ⊤ (etaX_mem_top k)
                    ((T_poly k).q (algebraMap k (T_poly k).A r)) =
                  algebraMap k (K_poly k) r
                rw [(T_poly k).q_comm r]
                exact germX_kToΓ k ⊤ (etaX_mem_top k) r
              rw [hC]; ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun x => add_mul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun x => by
          change (r • c) * γPoly x.down.1.snd = r • (c * γPoly x.down.1.snd)
          rw [smul_mul_assoc] }
  let ΦM : MVal k (T₀ k) →ₗ[k] K_poly k :=
    (MRel k (T₀ k)).liftQ ΦM_raw <| by
      rw [MRel, dif_pos (etaX_mem_top k)]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨c, a, x, rfl⟩
      change ΦM_raw (_ - _) = 0
      rw [map_sub, sub_eq_zero]
      have hxfst : x.1.fst = 0 := Ideal.mem_bot.mp x.2
      change c * γPoly a.fst * γPoly x.1.snd = c * γPoly (a.fst * x.1.snd + x.1.fst * a.snd)
      rw [hxfst, zero_mul, add_zero, map_mul, mul_assoc]
  let ΦΓ : ΓLift k (T₀ k).U →ₗ[k] k :=
    { toFun := fun r => Polynomial.coeff ((Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom r.down) 1
      map_add' := fun r₁ r₂ => by
        change Polynomial.coeff
            ((Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom (r₁.down + r₂.down)) 1 = _
        rw [map_add, Polynomial.coeff_add]
      map_smul' := fun c r => by
        dsimp only [RingHom.id_apply]
        have hc : (Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom (kToΓ k ⊤ c) = Polynomial.C c := by
          have hq : kToΓ k ⊤ c = (Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.C c) :=
            ((T_poly k).q_comm c).symm
          rw [hq]
          change ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫
            (Scheme.ΓSpecIso (.of (Polynomial k))).hom).hom (Polynomial.C c) = Polynomial.C c
          rw [Iso.inv_hom_id]; rfl
        change Polynomial.coeff
            ((Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom (kToΓ k ⊤ c * r.down)) 1 =
          c * Polynomial.coeff ((Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom r.down) 1
        rw [map_mul, hc, Polynomial.coeff_C_mul] }
  TensorProduct.lift
    { toFun := fun m =>
        { toFun := fun r => ΦΓ r • ΦM m
          map_add' := fun r₁ r₂ => by rw [map_add, add_smul]
          map_smul' := fun c r => by
            dsimp only [RingHom.id_apply]; rw [map_smul, smul_eq_mul, mul_smul] }
      map_add' := fun m₁ m₂ => LinearMap.ext fun r => by
        change ΦΓ r • ΦM (m₁ + m₂) = ΦΓ r • ΦM m₁ + ΦΓ r • ΦM m₂
        rw [map_add, smul_add]
      map_smul' := fun c m => LinearMap.ext fun r => by
        change ΦΓ r • ΦM (c • m) = c • (ΦΓ r • ΦM m)
        rw [map_smul, smul_comm] }

/-- Proof of Part 2 of `main`: even for the smooth flat morphism `f : A¹_k → Spec k`, pullback
`f^*` fails to preserve the monomorphism `J_{Y/k} ↪ O_{Y/k}` in `Mod(O_{Y/k})`. -/
lemma part2_proof (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k] :
    ∃ (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
      (f : X ⟶ Y), f ≫ sY = sX ∧ Smooth f ∧ Flat f ∧
      ∃ (E₁ E₂ : CrisPMod k Y sY) (ι : CrisPModHom E₁ E₂),
        IsZariskiSheaf E₁ ∧ IsZariskiSheaf E₂ ∧ IsMono ι ∧
        (∃ (F₁ F₂ : CrisPMod k X sX), IsPullback f E₁ F₁ ∧ IsPullback f E₂ F₂) ∧
        ∀ (F₁ F₂ : CrisPMod k X sX)
          (η₁ : CrisPModHom E₁ (pushforward sY f F₁))
          (η₂ : CrisPModHom E₂ (pushforward sY f F₂))
          (ι' : CrisPModHom F₁ F₂),
          IsPullbackWith f E₁ F₁ η₁ →
          IsPullbackWith f E₂ F₂ η₂ →
          InducedPullback f η₁ η₂ ι ι' →
          ¬ IsMono ι' := by
  refine ⟨X_poly k, Y_k k, sX_poly k, sY_k k, f_poly k, Category.comp_id (f_poly k),
    f_poly_smooth k, f_poly_flat k,
    pdIdealSheaf k (Y_k k) (sY_k k), structSheaf k (Y_k k) (sY_k k),
    pdIdealInclusion k (Y_k k) (sY_k k),
    pdIdealSheaf_isZariskiSheaf k (Y_k k) (sY_k k),
    structSheaf_isZariskiSheaf k (Y_k k) (sY_k k),
    pdIdealInclusion_isMono k (Y_k k) (sY_k k),
    ⟨pullback (sX_poly k) (f_poly k) (pdIdealSheaf k (Y_k k) (sY_k k)),
     structSheaf k (X_poly k) (sX_poly k),
     ⟨pullbackUnit (sX_poly k) (f_poly k) _, pullback_isPullbackWith _ _ _⟩,
     ⟨structSheafUnit k, structSheaf_isPullbackWith k⟩⟩,
    ?_⟩
  intro F₁ F₂ η₁ η₂ ι' hP₁ hP₂ hIι hMono
  let _ : Module (T₀ k).A (F₁.val (T₀ k)) := F₁.module (T₀ k)
  let _ : Module (T₀ k).A (F₂.val (T₀ k)) := F₂.module (T₀ k)
  let _ : Module (T₀ k).A ((structSheaf k (X_poly k) (sX_poly k)).val (T₀ k)) :=
    (structSheaf k (X_poly k) (sX_poly k)).module (T₀ k)
  let _ : Module (T₀ k).A (GVal k (T₀ k)) := gValModuleA k (T₀ k)
  have h01 : ({ fst := (0 : Polynomial k), snd := (1 : Polynomial k) } : (T₀ k).A) ∈ (T₀ k).I :=
    Ideal.mem_bot.mpr rfl
  have h0X : ({ fst := (0 : Polynomial k), snd := Polynomial.X } : (T₀ k).A) ∈ (T₀ k).I :=
    Ideal.mem_bot.mpr rfl
  have h01' : ({ fst := (0 : k), snd := (1 : Polynomial k) } : (T'₀ k).A) ∈ (T'₀ k).I :=
    Ideal.mem_bot.mpr rfl
  have h0X' : ({ fst := (0 : k), snd := Polynomial.X } : (T'₀ k).A) ∈ (T'₀ k).I :=
    Ideal.mem_bot.mpr rfl
  let u₁_elem : (pdIdealSheaf k (Y_k k) (sY_k k)).val (T'₀ k) := ⟨⟨⟨0, 1⟩, h01'⟩⟩
  let uX_elem : (pdIdealSheaf k (Y_k k) (sY_k k)).val (T'₀ k) := ⟨⟨⟨0, Polynomial.X⟩, h0X'⟩⟩
  let e₁ : F₁.val (T₀ k) := (η₁.app (T'₀ k) u₁_elem).1 (T₀ k) (phi0 k)
  let e₂ : F₁.val (T₀ k) := (η₁.app (T'₀ k) uX_elem).1 (T₀ k) (phi0 k)
  let xA : (T₀ k).A := ⟨Polynomial.X, 0⟩
  let z : F₁.val (T₀ k) := xA • e₁ - e₂
  -- Step 1: `ι'.app (T₀ k) z = 0` via the canonical isomorphism `F₂ ≃ O_{X/k}`
  obtain ⟨u₂, v₂, hu₂, _, hvu₂, _⟩ :=
    pullback_unique_iso hP₂ (structSheaf_isPullbackWith k)
  have hcomp_ι : ∀ u : (pdIdealSheaf k (Y_k k) (sY_k k)).val (T'₀ k),
      u₂.app (T₀ k) (ι'.app (T₀ k) ((η₁.app (T'₀ k) u).1 (T₀ k) (phi0 k))) =
        ⟨(phi0 k).ringHom u.down.1⟩ := by
    intro u
    have h1 : ι'.app (T₀ k) ((η₁.app (T'₀ k) u).1 (T₀ k) (phi0 k)) =
        (η₂.app (T'₀ k) ((pdIdealInclusion k (Y_k k) (sY_k k)).app (T'₀ k) u)).1 (T₀ k) (phi0 k) :=
      congrArg (fun m => (m.app (T'₀ k) u).1 (T₀ k) (phi0 k)) hIι
    rw [h1]
    exact congrArg (fun m => (m.app (T'₀ k) ⟨u.down.1⟩).1 (T₀ k) (phi0 k)) hu₂
  have hu2z : u₂.app (T₀ k) (ι'.app (T₀ k) z) = 0 := by
    dsimp only [z]
    rw [map_sub, map_sub, map_smul, map_smul, hcomp_ι u₁_elem, hcomp_ι uX_elem]
    apply ULift.ext
    apply SqZero.ext
    · change (Polynomial.X : Polynomial k) * Polynomial.C 0 - Polynomial.C 0 = 0
      rw [map_zero, mul_zero, sub_zero]
    · change (Polynomial.X : Polynomial k) * 1 + Polynomial.C 0 * 0 - Polynomial.X = 0
      rw [map_zero]; ring
  have hιz : ι'.app (T₀ k) z = 0 := by
    rw [← hvu₂ (T₀ k) (ι'.app (T₀ k) z), hu2z, map_zero]
  have hz0 : z = 0 := hMono (T₀ k) (by rw [hιz, map_zero])
  -- Step 2: `z ≠ 0` via the universal morphism `αHat : F₁ ⟶ testSheaf k` and `testEval k`
  obtain ⟨αHat, hαHat⟩ := (hP₁.2 (testSheaf k) (testSheaf_isZariskiSheaf k)).2 (testAlpha k)
  dsimp only at hαHat
  have hαe₁ : αHat.app (T₀ k) e₁ =
      mkM k (T₀ k) 1 ⟨⟨0, 1⟩, h01⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k (T₀ k).U) := by
    have h := congrArg (fun m => (m.app (T'₀ k) u₁_elem).1 (T₀ k) (phi0 k)) hαHat
    change αHat.app (T₀ k) e₁ =
      mkM k (T₀ k) 1 ⟨⟨Polynomial.C 0, 1⟩, _⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k (T₀ k).U) at h
    rw [h]
    congr 2
    apply Subtype.ext
    exact SqZero.ext (map_zero Polynomial.C) rfl
  have hαe₂ : αHat.app (T₀ k) e₂ =
      mkM k (T₀ k) 1 ⟨⟨0, Polynomial.X⟩, h0X⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k (T₀ k).U) := by
    have h := congrArg (fun m => (m.app (T'₀ k) uX_elem).1 (T₀ k) (phi0 k)) hαHat
    change αHat.app (T₀ k) e₂ =
      mkM k (T₀ k) 1 ⟨⟨Polynomial.C 0, Polynomial.X⟩, _⟩ ⊗ₜ[k] (⟨1⟩ : ΓLift k (T₀ k).U) at h
    rw [h]
    congr 2
    apply Subtype.ext
    exact SqZero.ext (map_zero Polynomial.C) rfl
  have hEval0 : testEval k (αHat.app (T₀ k) z) = 0 := by rw [hz0, map_zero, map_zero]
  have hEval1 : testEval k (αHat.app (T₀ k) z) = 1 := by
    dsimp only [z]
    rw [map_sub, map_smul, hαe₁, hαe₂, gVal_smul_tmul, map_sub]
    have hT1 : testEval k (mkM k (T₀ k) 1 ⟨⟨0, 1⟩, h01⟩ ⊗ₜ[k]
        (⟨(T₀ k).q xA * 1⟩ : ΓLift k (T₀ k).U)) = (1 : K_poly k) := by
      rw [mul_one]
      have hinv : ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫
          (Scheme.ΓSpecIso (.of (Polynomial k))).hom).hom Polynomial.X = Polynomial.X := by
        rw [Iso.inv_hom_id]; rfl
      change (Polynomial.coeff (((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫
          (Scheme.ΓSpecIso (.of (Polynomial k))).hom).hom Polynomial.X) 1) •
          ((1 : K_poly k) * germX k ⊤ (etaX_mem_top k)
            ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom 1)) =
        (1 : K_poly k)
      rw [hinv, Polynomial.coeff_X_one, one_smul, map_one, map_one, mul_one]
    have hT2 : testEval k (mkM k (T₀ k) 1 ⟨⟨0, Polynomial.X⟩, h0X⟩ ⊗ₜ[k]
        (⟨1⟩ : ΓLift k (T₀ k).U)) = (0 : K_poly k) := by
      change (Polynomial.coeff
          ((Scheme.ΓSpecIso (.of (Polynomial k))).hom.hom (1 : Γ(X_poly k, ⊤))) 1) • _ =
        (0 : K_poly k)
      rw [map_one, Polynomial.coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0), zero_smul]
    rw [hT1, hT2, sub_zero]
  let _ : Nontrivial (K_poly k) := K_poly_nontrivial k
  exact one_ne_zero (hEval1.symm.trans hEval0)

end OMA.S_mo_383738

theorem OMA.solution : type_of% @OMA.S_mo_383738.main :=
  ⟨OMA.S_mo_383738.part1_proof, OMA.S_mo_383738.part2_proof⟩
