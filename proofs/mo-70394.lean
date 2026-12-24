import OMAStatements.S_mo_70394
import Mathlib

open OMA.S_mo_70394

namespace OMA.Mo70394Proof

private theorem affine {p : ℕ} [Fact p.Prime] (g h : AGL1 p)
    (ha : g.a = h.a) (hb : g.b = h.b) : g = h := by
  cases g
  cases h
  congr

private theorem trans_mul {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    AGL1.transElem p x * AGL1.transElem p y = AGL1.transElem p (y + x) := by
  apply affine
  · change (1 : (ZMod p)ˣ) * 1 = 1
    simp
  · change (1 : ZMod p) * y + x = y + x
    simp

private theorem trans_pow {p : ℕ} [Fact p.Prime] (x : ZMod p) (n : ℕ) :
    AGL1.transElem p x ^ n = AGL1.transElem p ((n : ZMod p) * x) := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ, ih, trans_mul, Nat.cast_succ]
    congr 1
    ring

private theorem partOne (p : ℕ) [Fact p.Prime] :
    Function.Injective (AGL1.toPerm p) ∧
    Function.Surjective (AGL1.linPart p) ∧
    (AGL1.linPart p).ker = AGL1.transSubgroup p ∧
    (∀ (g : AGL1 p) (b : ZMod p),
      g * AGL1.transElem p b * g⁻¹ = AGL1.transElem p ((AGL1.linPart p g : ZMod p) * b)) ∧
    (∀ (H : Subgroup (AGL1 p)), AGL1.IsTransitive H →
      AGL1.transSubgroup p ≤ H ∧
      ((∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ = h₂ * h₁) ↔ H = AGL1.transSubgroup p)) := by
  classical
  have conj (g : AGL1 p) (b : ZMod p) :
      g * AGL1.transElem p b * g⁻¹ = AGL1.transElem p ((g.a : ZMod p) * b) := by
    have hh : g * AGL1.transElem p b = AGL1.transElem p ((g.a : ZMod p) * b) * g := by
      apply affine
      · change g.a * 1 = 1 * g.a
        simp
      · change (g.a : ZMod p) * b + g.b = 1 * g.b + (g.a : ZMod p) * b
        ring
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨?_, fun a => ⟨⟨a, 0⟩, rfl⟩, rfl, conj, ?_⟩
  · intro g h he
    have hb : g.b = h.b := by
      have hh := DFunLike.congr_fun he (0 : ZMod p)
      change (g.a : ZMod p) * 0 + g.b = (h.a : ZMod p) * 0 + h.b at hh
      simpa using hh
    apply affine g h _ hb
    apply Units.ext
    have hh := DFunLike.congr_fun he (1 : ZMod p)
    change (g.a : ZMod p) * 1 + g.b = (h.a : ZMod p) * 1 + h.b at hh
    simpa [hb] using hh
  intro H htrans
  let e : AGL1 p ≃ (ZMod p)ˣ × ZMod p :=
    ⟨fun g => (g.a, g.b), fun x => ⟨x.1, x.2⟩, fun g => by cases g; rfl,
      fun x => by cases x; rfl⟩
  let _ : Fintype (AGL1 p) := Fintype.ofEquiv _ e.symm
  let _ : Fintype H := Fintype.ofFinite H
  have hcard : p ≤ Fintype.card H := by
    have hs : Function.Surjective (fun g : H => g.val.b) := by
      intro b
      obtain ⟨g, hg, he⟩ := htrans 0 b
      change (g.a : ZMod p) * 0 + g.b = b at he
      exact ⟨⟨g, hg⟩, by simpa using he⟩
    simpa [ZMod.card] using Fintype.card_le_of_surjective _ hs
  obtain ⟨x, hx, hx0⟩ : ∃ x : ZMod p, AGL1.transElem p x ∈ H ∧ x ≠ 0 := by
    by_contra! h
    let l := (AGL1.linPart p).comp H.subtype
    have hl : Function.Injective l := by
      apply (injective_iff_map_eq_one l).2
      intro g hg
      have ha : g.val.a = 1 := hg
      have he : g.val = AGL1.transElem p g.val.b := affine _ _ ha rfl
      have hb : g.val.b = 0 := h _ (he ▸ g.property)
      exact Subtype.ext (affine _ _ ha hb)
    have hc := Fintype.card_le_of_injective l hl
    rw [ZMod.card_units] at hc
    have hp := (Fact.out : p.Prime).pos
    omega
  have hle : AGL1.transSubgroup p ≤ H := by
    intro g hg
    have he : g = AGL1.transElem p g.b := affine _ _ hg rfl
    have hh := H.pow_mem hx (g.b * x⁻¹).val
    rw [trans_pow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at hh
    exact he ▸ hh
  refine ⟨hle, ?_, ?_⟩
  · intro hc
    apply le_antisymm _ hle
    intro g hg
    have ht : AGL1.transElem p 1 ∈ H := hle rfl
    have hh := conj g 1
    rw [hc g hg _ ht, mul_assoc, mul_inv_cancel, mul_one] at hh
    have hb := congrArg AGL1.b hh
    change (1 : ZMod p) = (g.a : ZMod p) * 1 at hb
    change g.a = 1
    apply Units.ext
    simpa using hb.symm
  · rintro rfl g hg h hh
    have eg : g = AGL1.transElem p g.b := affine _ _ hg rfl
    have eh : h = AGL1.transElem p h.b := affine _ _ hh rfl
    calc g * h = AGL1.transElem p (h.b + g.b) := by
          rw [← trans_mul, ← eg, ← eh]
      _ = h * g := by rw [add_comm, ← trans_mul, ← eg, ← eh]

private theorem partTwo (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hfix : ∀ u : Kˣ, u ^ (p - 1) = 1 → ∀ σ : K ≃ₐ[F] K, σ (u : K) = (u : K))
    (hroot : ∀ a : Fˣ, ∃ α : Kˣ, α ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom a) :
    ∃ Φ : (Fˣ ⧸ powSubgroup F (p - 1)) →* ((K ≃ₐ[F] K) →* muSubgroup K (p - 1)),
      (∀ (a : Fˣ) (α : Kˣ) (hα : α ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom a),
        Φ (QuotientGroup.mk a) = kummerCocycle a α hα hfix) ∧
      ((∀ x : K, (∀ σ : K ≃ₐ[F] K, σ x = x) → ∃ c : F, algebraMap F K c = x) →
        Function.Injective Φ) := by
  classical
  let i := Units.map (algebraMap F K).toMonoidHom
  let act (σ : K ≃ₐ[F] K) := Units.map σ.toMonoidHom
  have act_i (σ : K ≃ₐ[F] K) (a : Fˣ) : act σ (i a) = i a :=
    Units.ext (σ.commutes (a : F))
  choose root hr using hroot
  let C (a : Fˣ) := kummerCocycle a (root a) (hr a) hfix
  have eval (a : Fˣ) (x : Kˣ) (hx : x ^ (p - 1) = i a) :
      C a = kummerCocycle a x hx hfix := by
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    change act σ (root a) / root a = act σ x / x
    have hpow : (root a / x) ^ (p - 1) = 1 := by rw [div_pow, hr, hx, div_self']
    have hfixed : act σ (root a / x) = root a / x := Units.ext (hfix _ hpow σ)
    rw [map_div] at hfixed
    apply eq_of_div_eq_one
    rw [div_div_div_comm, hfixed, div_self']
  let f : Fˣ →* ((K ≃ₐ[F] K) →* muSubgroup K (p - 1)) :=
    { toFun := C
      map_one' := by
        change C 1 = 1
        rw [eval 1 1 (by simp)]
        apply MonoidHom.ext
        intro σ
        apply Subtype.ext
        change act σ 1 / 1 = 1
        simp
      map_mul' := by
        intro a b
        change C (a * b) = C a * C b
        rw [eval (a * b) (root a * root b) (by rw [mul_pow, hr, hr, map_mul])]
        apply MonoidHom.ext
        intro σ
        apply Subtype.ext
        change act σ (root a * root b) / (root a * root b) =
          (act σ (root a) / root a) * (act σ (root b) / root b)
        rw [map_mul, mul_div_mul_comm] }
  let Φ := QuotientGroup.lift (powSubgroup F (p - 1)) f (by
    rintro a ⟨b, rfl⟩
    change C (b ^ (p - 1)) = 1
    rw [eval _ (i b) (by rw [map_pow])]
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    change act σ (i b) / i b = 1
    rw [act_i, div_self'])
  refine ⟨Φ, eval, fun hbase => (injective_iff_map_eq_one Φ).2 ?_⟩
  intro q hq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (powSubgroup F (p - 1)) q
  apply (QuotientGroup.eq_one_iff a).2
  have hfixed (σ : K ≃ₐ[F] K) : act σ (root a) = root a := by
    have hh := congrArg (fun c : (K ≃ₐ[F] K) →* muSubgroup K (p - 1) => (c σ).val) hq
    change act σ (root a) / root a = 1 at hh
    exact eq_of_div_eq_one hh
  obtain ⟨c, hc⟩ := hbase (root a : K) fun σ => congrArg Units.val (hfixed σ)
  have hc0 : c ≠ 0 := by
    intro he
    apply (root a).ne_zero
    rw [← hc, he, map_zero]
  let b := Units.mk0 c hc0
  have hb : i b = root a := Units.ext hc
  refine ⟨b, ?_⟩
  apply (Units.map_injective (algebraMap F K).injective : Function.Injective i)
  rw [map_pow, hb, hr]

private theorem partTwoCard (p : ℕ) [Fact p.Prime] (F k : Type*) [Field F] [Field k]
    [Fintype k] [CharP k p]
    (v : Fˣ →* Multiplicative ℤ) (hv : Function.Surjective v)
    (res : v.ker →* kˣ) (hres : Function.Surjective res)
    (hdiv : ∀ u ∈ res.ker, ∃ w ∈ res.ker, w ^ (p - 1) = u) :
    Nat.card (Fˣ ⧸ powSubgroup F (p - 1)) = (p - 1) ^ 2 := by
  classical
  let m := p - 1
  have _ : NeZero m := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  obtain ⟨t, ht⟩ := hv (Multiplicative.ofAdd 1)
  have ht_pow (n : ℤ) : v (t ^ n) = Multiplicative.ofAdd n := by
    rw [map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  let u : Fˣ →* v.ker :=
    { toFun := fun x => ⟨x / t ^ (v x).toAdd, by
        change v (x / t ^ (v x).toAdd) = 1
        rw [map_div, ht_pow, ofAdd_toAdd, div_self']⟩
      map_one' := by
        apply Subtype.ext
        change 1 / t ^ (v 1).toAdd = 1
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change x * y / t ^ (v (x * y)).toAdd =
          x / t ^ (v x).toAdd * (y / t ^ (v y).toAdd)
        rw [map_mul, toAdd_mul, zpow_add, mul_div_mul_comm] }
  let j : Fˣ →* Multiplicative (ZMod m) :=
    { toFun := fun x => Multiplicative.ofAdd ((v x).toAdd : ZMod m)
      map_one' := by simp
      map_mul' := fun x y => by simp [← ofAdd_add] }
  let π := QuotientGroup.mk' (powSubgroup k m)
  let φ := j.prod ((π.comp res).comp u)
  have hres_pow (x : v.ker) (hx : π (res x) = 1) : ∃ w : v.ker, w ^ m = x := by
    obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff _).1 hx
    obtain ⟨w, hw⟩ := hres c
    have hh : x / w ^ m ∈ res.ker := by
      change res (x / w ^ m) = 1
      rw [map_div, map_pow, hw, hc, div_self']
    obtain ⟨z, _, hz⟩ := hdiv _ hh
    exact ⟨z * w, by rw [mul_pow, hz, div_mul_cancel]⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective (powSubgroup k m) b
    obtain ⟨w, hw⟩ := hres c
    let n : ℤ := a.toAdd.val
    let x := (w : Fˣ) * t ^ n
    have hx : v x = Multiplicative.ofAdd n := by
      change v ((w : Fˣ) * t ^ n) = _
      rw [map_mul, ht_pow, show v (w : Fˣ) = 1 from w.property, one_mul]
    have hu : u x = w := by
      apply Subtype.ext
      change (w : Fˣ) * t ^ n / t ^ (v x).toAdd = (w : Fˣ)
      rw [hx, toAdd_ofAdd, mul_div_cancel_right]
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change Multiplicative.ofAdd ((v x).toAdd : ZMod m) = a
      rw [hx, toAdd_ofAdd]
      dsimp [n]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · change π (res (u x)) = b
      rw [hu, hw, hc]
  have hker : φ.ker = powSubgroup F m := by
    ext x
    constructor
    · intro hx
      change φ x = 1 at hx
      have hj : ((v x).toAdd : ZMod m) = 0 :=
        congrArg (fun z => Multiplicative.toAdd z.1) hx
      have hr : π (res (u x)) = 1 := congrArg Prod.snd hx
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hj
      obtain ⟨w, hw⟩ := hres_pow _ hr
      have hw' : (w : Fˣ) ^ m = x / t ^ (v x).toAdd := congrArg Subtype.val hw
      refine ⟨(w : Fˣ) * t ^ n, ?_⟩
      rw [mul_pow, hw', hn, zpow_mul', zpow_natCast, div_mul_cancel]
    · rintro ⟨y, rfl⟩
      change φ (y ^ m) = 1
      rw [map_pow]
      apply Prod.ext
      · change (Multiplicative.ofAdd ((v y).toAdd : ZMod m)) ^ m = 1
        rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rfl
      · change π (res (u y)) ^ m = 1
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩
  have hk : Nat.card (kˣ ⧸ powSubgroup k m) = m := by
    have he : powSubgroup k m = (powMonoidHom m : kˣ →* kˣ).range := by
      ext z
      rfl
    rw [he]
    change (powMonoidHom m : kˣ →* kˣ).range.index = m
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units]
    obtain ⟨n, _, hn⟩ := FiniteField.card k p
    rw [hn]
    apply Nat.gcd_eq_right
    simpa only [m, one_pow] using Nat.sub_dvd_pow_sub_pow p 1 (n : ℕ)
  rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card, hk,
    pow_two]

private theorem pow_eq_cast_eq {M : Type*} [Group M] {p : ℕ} [Fact p.Prime]
    {d : M} (hp : d ^ p = 1) (hd : d ≠ 1) (n m : ℕ) :
    d ^ n = d ^ m ↔ (n : ZMod p) = (m : ZMod p) := by
  rw [pow_eq_pow_iff_modEq, orderOf_eq_prime hp hd, ZMod.natCast_eq_natCast_iff]

private theorem lineCharacter {G M : Type*} [Group G] [Group M] (p : ℕ) [Fact p.Prime]
    (act : G → M →* M) (d : M) (hd : d ≠ 1) (hp : d ^ p = 1)
    (hid : act 1 d = d) (hcomp : ∀ s t, act (s * t) d = act s (act t d))
    (hstab : ∀ s, ∃ c : ZMod p, act s d = d ^ c.val) :
    ∃! χ : G →* (ZMod p)ˣ,
      (∀ s, act s d = d ^ (χ s : ZMod p).val) ∧
      (∀ (u : (ZMod p)ˣ) s,
        act s (d ^ u.val.val) = (d ^ u.val.val) ^ (χ s : ZMod p).val) ∧
      (χ = 1 ↔ ∀ s, act s d = d) := by
  classical
  have inj (c e : ZMod p) (h : d ^ c.val = d ^ e.val) : c = e := by
    simpa only [ZMod.natCast_zmod_val] using (pow_eq_cast_eq hp hd _ _).1 h
  have val_mul (c e : ZMod p) : d ^ (c * e).val = (d ^ c.val) ^ e.val := by
    rw [← pow_mul]
    apply (pow_eq_cast_eq hp hd _ _).2
    rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hunit (s : G) : ∃ u : (ZMod p)ˣ, act s d = d ^ (u : ZMod p).val := by
    obtain ⟨c, hc⟩ := hstab s
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [ZMod.val_zero, pow_zero] at hc
      have hh := hcomp s⁻¹ s
      rw [inv_mul_cancel, hid, hc, map_one] at hh
      exact hd hh
    exact ⟨Units.mk0 c hc0, hc⟩
  choose f hf using hunit
  let χ : G →* (ZMod p)ˣ :=
    { toFun := f
      map_one' := by
        apply Units.ext
        apply inj
        rw [← hf 1, hid, Units.val_one, ZMod.val_one, pow_one]
      map_mul' := fun s t => by
        apply Units.ext
        apply inj
        rw [← hf (s * t), hcomp, hf t, map_pow, hf s, Units.val_mul, val_mul] }
  have hχ (s : G) : act s d = d ^ (χ s : ZMod p).val := hf s
  refine ⟨χ, ⟨hχ, ?_, ?_⟩, ?_⟩
  · intro u s
    rw [map_pow, hχ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · constructor
    · intro he s
      rw [hχ, he, MonoidHom.one_apply, Units.val_one, ZMod.val_one, pow_one]
    · intro hfix
      apply MonoidHom.ext
      intro s
      apply Units.ext
      apply inj
      rw [← hχ, hfix, MonoidHom.one_apply, Units.val_one, ZMod.val_one, pow_one]
  · rintro χ' ⟨hχ', _, _⟩
    apply MonoidHom.ext
    intro s
    apply Units.ext
    apply inj
    rw [← hχ', hχ]

private theorem partThreeAS (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] [CharP K p] (d : K ⧸ artinSchreierIm K p) (hd : d ≠ 0)
    (hstab : ∀ σ : K ≃ₐ[F] K, ∃ c : ZMod p, asQuotAct p σ d = c.val • d) :
    ∃! χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ,
      (∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = (χ σ : ZMod p).val • d) ∧
      (∀ (u : (ZMod p)ˣ) (σ : K ≃ₐ[F] K),
        asQuotAct p σ (u.val.val • d) = (χ σ : ZMod p).val • (u.val.val • d)) ∧
      (χ = 1 ↔ ∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = d) := by
  have hp : p • d = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (artinSchreierIm K p) d
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, map_zero]
  refine lineCharacter p (fun σ : K ≃ₐ[F] K => (asQuotAct p σ).toMultiplicative)
    (Multiplicative.ofAdd d) hd hp ?_ ?_ hstab
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (artinSchreierIm K p) d
    rfl
  · intro s t
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (artinSchreierIm K p) d
    rfl

private theorem partThreeKummer (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] (d : Kˣ ⧸ powSubgroup K p) (hd : d ≠ 1)
    (hstab : ∀ σ : K ≃ₐ[F] K, ∃ c : ZMod p, kummerQuotAct p σ d = d ^ c.val) :
    ∃! χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ,
      (∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d ^ (χ σ : ZMod p).val) ∧
      (∀ (u : (ZMod p)ˣ) (σ : K ≃ₐ[F] K),
        kummerQuotAct p σ (d ^ u.val.val) = (d ^ u.val.val) ^ (χ σ : ZMod p).val) ∧
      (χ = 1 ↔ ∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d) := by
  have hp : d ^ p = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (powSubgroup K p) d
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩
  refine lineCharacter p (fun σ : K ≃ₐ[F] K => kummerQuotAct p σ) d hd hp ?_ ?_ hstab
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (powSubgroup K p) d
    rfl
  · intro s t
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (powSubgroup K p) d
    rfl

private theorem partFourAS (p : ℕ) [Fact p.Prime] (F K L : Type*) [Field F] [Field K] [Field L]
    [Algebra K L] [Algebra F L] [CharP L p]
    (α y : L) (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[F] L) (a b : (ZMod p)ˣ)
    (hτα : τ α = α + 1) (hτy : τ y = y)
    (hconj : ∀ x : L, σ (τ x) = (τ ^ (a : ZMod p).val) (σ x))
    (hσα : σ α = ((b : ZMod p).val : L) * α + y) :
    a * b = 1 := by
  have hstep : τ (σ α) = σ α + ((b : ZMod p).val : L) := by
    rw [hσα, map_add, map_mul, map_natCast, hτα, hτy]
    ring
  have hpow (n : ℕ) : (τ ^ n) (σ α) = σ α + (n : L) * ((b : ZMod p).val : L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_mul, map_natCast, map_natCast, hstep]
      push_cast
      ring
  have h := hconj α
  rw [hpow, hτα, map_add, map_one] at h
  let f := ZMod.castHom (dvd_refl p) L
  have hf (z : ZMod p) : f z = (z.val : L) := by
    rw [← map_natCast f, ZMod.natCast_zmod_val]
  apply Units.ext
  apply f.injective
  change f ((a : ZMod p) * (b : ZMod p)) = f 1
  rw [map_mul, map_one, hf, hf]
  exact (add_left_cancel h).symm

private theorem partFourKummer (p : ℕ) [Fact p.Prime] (F K L : Type*) [Field F] [Field K] [Field L]
    [Algebra K L] [Algebra F L]
    (α y ζ : Lˣ) (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[F] L) (a b e : (ZMod p)ˣ)
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1)
    (hτζ : τ (ζ : L) = (ζ : L))
    (hτα : τ (α : L) = (ζ : L) * (α : L))
    (hτy : τ (y : L) = (y : L))
    (hconj : ∀ x : L, σ (τ x) = (τ ^ (a : ZMod p).val) (σ x))
    (hσζ : σ (ζ : L) = ((ζ ^ (e : ZMod p).val : Lˣ) : L))
    (hσα : σ (α : L) = ((α ^ (b : ZMod p).val * y : Lˣ) : L)) :
    a * b = e := by
  have hstep : τ (σ (α : L)) = (ζ : L) ^ (b : ZMod p).val * σ (α : L) := by
    rw [hσα]
    push_cast
    rw [map_mul, map_pow, hτα, hτy, mul_pow, mul_assoc]
  have hpow (n : ℕ) :
      (τ ^ n) (σ (α : L)) = (ζ : L) ^ ((b : ZMod p).val * n) * σ (α : L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hτζ, hstep,
        Nat.mul_succ, pow_add, mul_assoc]
  have h := hconj (α : L)
  rw [hpow, hτα, map_mul, hσζ] at h
  push_cast at h
  have hσα0 : σ (α : L) ≠ 0 := (map_ne_zero σ).2 α.ne_zero
  have heq : ζ ^ ((b : ZMod p).val * (a : ZMod p).val) = ζ ^ (e : ZMod p).val := by
    apply Units.ext
    push_cast
    exact (mul_right_cancel₀ hσα0 h).symm
  have hc := (pow_eq_cast_eq hζp hζ1 _ _).1 heq
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
  apply Units.ext
  simpa only [Units.val_mul, mul_comm] using hc

end OMA.Mo70394Proof

theorem OMA.solution : type_of% @OMA.S_mo_70394.main :=
  ⟨OMA.Mo70394Proof.partOne,
   OMA.Mo70394Proof.partTwo,
   OMA.Mo70394Proof.partTwoCard,
   OMA.Mo70394Proof.partThreeAS,
   OMA.Mo70394Proof.partThreeKummer,
   OMA.Mo70394Proof.partFourAS,
   OMA.Mo70394Proof.partFourKummer⟩
