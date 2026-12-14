import OMAStatements.S_mo_319596
import Mathlib

open OMA.S_mo_319596

namespace OMA319596

theorem lift_surj {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (p : X →+ Y) (hp : Function.Surjective p) (h : X →+ Z) (hk : ∀ x, p x = 0 → h x = 0) :
    ∃ h' : Y →+ Z, ∀ x, h' (p x) = h x :=
  ⟨p.liftOfRightInverse (Function.surjInv hp) (Function.rightInverse_surjInv hp)
      ⟨h, fun x hx => AddMonoidHom.mem_ker.mpr (hk x (AddMonoidHom.mem_ker.mp hx))⟩,
    fun x => AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩

theorem baerQ : Module.Baer ℤ QModZ := by
  letI : DivisibleBy QModZ ℤ := divisibleByOfSMulRightSurj _ _ (fun {n} hn x => by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    refine ⟨QuotientAddGroup.mk (q / (n : ℚ)), ?_⟩
    have h1 : n • (q / (n : ℚ)) = q := by
      rw [zsmul_eq_mul]
      field_simp
    have h2 : (QuotientAddGroup.mk (n • (q / (n : ℚ))) : QModZ)
        = n • (QuotientAddGroup.mk (q / (n : ℚ)) : QModZ) := rfl
    show n • (QuotientAddGroup.mk (q / (n : ℚ)) : QModZ) = QuotientAddGroup.mk q
    rw [← h2, h1])
  exact Module.Baer.of_divisible _

theorem baerChar (J : Type) [AddCommGroup J]
    (hJ : ∀ (n : ℤ) (x : J), n ≠ 0 → n • x = 0 → x = 0) :
    Module.Baer ℤ (J →+ QModZ) := by
  letI : DivisibleBy (J →+ QModZ) ℤ := divisibleByOfSMulRightSurj _ _ (fun {n} hn χ => by
    let m : J →+ J := AddMonoidHom.mk' (fun x : J => n • x) (fun a b => smul_add n a b)
    have hinj : Function.Injective m := by
      intro x y hxy
      have h1 : n • x = n • y := hxy
      have h2 : n • (x - y) = 0 := by rw [smul_sub, h1, sub_self]
      exact sub_eq_zero.mp (hJ n _ hn h2)
    obtain ⟨χ', hχ'⟩ := baerQ.extension_property_addMonoidHom m hinj χ
    refine ⟨χ', ?_⟩
    show n • χ' = χ
    refine AddMonoidHom.ext fun x => ?_
    have h3 : χ' (n • x) = χ x := DFunLike.congr_fun hχ' x
    have h4 : (n • χ') x = n • χ' x := rfl
    exact h4.trans ((map_zsmul χ' n x).symm.trans h3))
  exact Module.Baer.of_divisible _

theorem baerK (B : Type) [AddCommGroup B] : Module.Baer ℤ (pushQModZ B).range := by
  letI : DivisibleBy (pushQModZ B).range ℤ := divisibleByOfSMulRightSurj _ _ (fun {n} hn k => by
    obtain ⟨k, hk⟩ := k
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp hk
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    let v' : B →+ ℚ := (AddMonoidHom.mulLeft ((n : ℚ)⁻¹)).comp v
    refine ⟨⟨pushQModZ B v', AddMonoidHom.mem_range.mpr ⟨v', rfl⟩⟩, ?_⟩
    apply Subtype.ext
    have h1 : n • v' = v := by
      refine AddMonoidHom.ext fun b => ?_
      show n • ((n : ℚ)⁻¹ * v b) = v b
      rw [zsmul_eq_mul, mul_inv_cancel_left₀ hn']
    show n • pushQModZ B v' = pushQModZ B v
    rw [← map_zsmul, h1])
  exact Module.Baer.of_divisible _

def precomp {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    (Y →+ QModZ) →+ (X →+ QModZ) where
  toFun c := c.comp f
  map_zero' := by ext; rfl
  map_add' a b := by ext; rfl

theorem char_section {X Y J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup J]
    (ι : X →+ Y) (π : Y →+ J) (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ y ∈ ι.range)
    (hJ : ∀ (n : ℤ) (x : J), n ≠ 0 → n • x = 0 → x = 0) :
    ∃ σ : (X →+ QModZ) →+ (Y →+ QModZ), ∀ c, (σ c).comp ι = c := by
  have hinfl : Function.Injective (precomp π) := by
    intro a b hab
    refine AddMonoidHom.ext fun j => ?_
    obtain ⟨y, rfl⟩ := hπ j
    exact DFunLike.congr_fun hab y
  obtain ⟨t, ht⟩ := (baerChar J hJ).extension_property_addMonoidHom (precomp π) hinfl
    (AddMonoidHom.id _)
  have ht' : ∀ c : J →+ QModZ, t (c.comp π) = c := fun c => DFunLike.congr_fun ht c
  have hres : Function.Surjective (precomp ι) := fun c => by
    obtain ⟨c', hc'⟩ := baerQ.extension_property_addMonoidHom ι hι c
    exact ⟨c', hc'⟩
  obtain ⟨σ, hσ⟩ := lift_surj (precomp ι) hres (AddMonoidHom.id _ - (precomp π).comp t) (by
    intro χ hχ
    have hχ' : ∀ x, χ (ι x) = 0 := fun x => DFunLike.congr_fun hχ x
    obtain ⟨χb, hχb⟩ := lift_surj π hπ χ (fun y hy => by
      obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp ((hex y).mp hy)
      exact hχ' x)
    have h1 : χ = χb.comp π := AddMonoidHom.ext fun y => (hχb y).symm
    show χ - (t χ).comp π = 0
    rw [h1, ht', sub_self])
  refine ⟨σ, fun c => ?_⟩
  obtain ⟨c', rfl⟩ := hres c
  rw [hσ]
  refine AddMonoidHom.ext fun x => ?_
  show c' (ι x) - (t c') (π (ι x)) = c' (ι x)
  have h0 : π (ι x) = 0 := (hex _).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
  rw [h0, map_zero, sub_zero]

theorem split_lemma (A B M : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (ι : Ext1Z B →+ M) (π : M →+ (A →+ ℤ)) (h : IsShortExact ι π) :
    ∃ s : (A →+ ℤ) →+ M, ∀ φ, π (s φ) = φ := by
  obtain ⟨hι, hπ, hex⟩ := h
  obtain ⟨κ, hκ⟩ := (baerK B).extension_property_addMonoidHom (pushQModZ B).range.subtype
    Subtype.val_injective (AddMonoidHom.id _)
  have hκ' : ∀ (d : B →+ QModZ) (hd : d ∈ (pushQModZ B).range), κ d = ⟨d, hd⟩ :=
    fun d hd => DFunLike.congr_fun hκ ⟨d, hd⟩
  let e0 : (B →+ QModZ) →+ (B →+ QModZ) :=
    AddMonoidHom.id _ - (pushQModZ B).range.subtype.comp κ
  have he0 : (pushQModZ B).range ≤ e0.ker := by
    intro d hd
    rw [AddMonoidHom.mem_ker]
    show d - ((κ d : (pushQModZ B).range) : B →+ QModZ) = 0
    rw [hκ' d hd, sub_self]
  let ι' : Ext1Z B →+ (B →+ QModZ) := QuotientAddGroup.lift _ e0 he0
  have hι' : ∀ e : Ext1Z B, (QuotientAddGroup.mk (ι' e) : Ext1Z B) = e := by
    intro e
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective e
    have h1 : ι' (QuotientAddGroup.mk d)
        = d - ((κ d : (pushQModZ B).range) : B →+ QModZ) := rfl
    rw [h1]
    apply QuotientAddGroup.eq.mpr
    rw [neg_sub, sub_add_cancel]
    exact (κ d).2
  have hJ : ∀ (n : ℤ) (x : A →+ ℤ), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn hx
    refine AddMonoidHom.ext fun a => ?_
    have h1 : n • x a = 0 := DFunLike.congr_fun hx a
    have h1' : n = 0 ∨ x a = 0 := by simpa [smul_eq_mul] using h1
    rcases h1' with h2 | h2
    · exact absurd h2 hn
    · exact h2
  obtain ⟨σ, hσ⟩ := char_section ι π hι hπ hex hJ
  let g : M →+ (B →+ QModZ) := (σ.comp ι'.flip).flip
  have hg : ∀ e, g (ι e) = ι' e := by
    intro e
    refine AddMonoidHom.ext fun b => ?_
    exact DFunLike.congr_fun (hσ (ι'.flip b)) e
  let r : M →+ Ext1Z B := (QuotientAddGroup.mk' (pushQModZ B).range).comp g
  have hr : ∀ e, r (ι e) = e := by
    intro e
    show (QuotientAddGroup.mk (g (ι e)) : Ext1Z B) = e
    rw [hg]
    exact hι' e
  obtain ⟨s, hs⟩ := lift_surj π hπ (AddMonoidHom.id M - ι.comp r) (by
    intro m hm
    obtain ⟨e, rfl⟩ := AddMonoidHom.mem_range.mp ((hex m).mp hm)
    show ι e - ι (r (ι e)) = 0
    rw [hr, sub_self])
  refine ⟨s, fun φ => ?_⟩
  obtain ⟨m, rfl⟩ := hπ φ
  rw [hs]
  show π (m - ι (r m)) = π m
  have h0 : π (ι (r m)) = 0 := (hex _).mpr (AddMonoidHom.mem_range.mpr ⟨_, rfl⟩)
  rw [map_sub, h0, sub_zero]

theorem part1 (A B I : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup I]
    (h : AndersonDualLES A B I) :
    ∃ (ι : Ext1Z B →+ I) (π : I →+ (A →+ ℤ)),
        (∀ f, ι (QuotientAddGroup.mk f) = h.delta f) ∧
        (∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a) ∧
        IsShortExact ι π ∧
        ∃ s : (A →+ ℤ) →+ I, ∀ φ, π (s φ) = φ := by
  have hmem : ∀ x a, h.alpha x a ∈ (Int.castAddHom ℚ).range := by
    intro x a
    have h1 : pushQModZ A (h.alpha x) = 0 :=
      (h.exact_push _).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
    have h2 : (QuotientAddGroup.mk (h.alpha x a) : QModZ) = 0 := DFunLike.congr_fun h1 a
    exact (QuotientAddGroup.eq_zero_iff _).mp h2
  have hfl : ∀ q : ℚ, q ∈ (Int.castAddHom ℚ).range → ((⌊q⌋ : ℤ) : ℚ) = q := by
    intro q hq
    obtain ⟨n, rfl⟩ := AddMonoidHom.mem_range.mp hq
    show ((⌊((n : ℤ) : ℚ)⌋ : ℤ) : ℚ) = ((n : ℤ) : ℚ)
    rw [Int.floor_intCast]
  have key : ∀ q r : ℚ, q ∈ (Int.castAddHom ℚ).range → r ∈ (Int.castAddHom ℚ).range →
      ⌊q + r⌋ = ⌊q⌋ + ⌊r⌋ := by
    intro q r hq hr
    obtain ⟨m, rfl⟩ := AddMonoidHom.mem_range.mp hq
    obtain ⟨n, rfl⟩ := AddMonoidHom.mem_range.mp hr
    show ⌊((m : ℤ) : ℚ) + ((n : ℤ) : ℚ)⌋ = ⌊((m : ℤ) : ℚ)⌋ + ⌊((n : ℤ) : ℚ)⌋
    rw [← Int.cast_add, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]
  let π : I →+ (A →+ ℤ) :=
    { toFun := fun x =>
        { toFun := fun a => ⌊h.alpha x a⌋
          map_zero' := by
            show ⌊h.alpha x 0⌋ = 0
            rw [map_zero]
            exact Int.floor_zero
          map_add' := fun a b => by
            show ⌊h.alpha x (a + b)⌋ = ⌊h.alpha x a⌋ + ⌊h.alpha x b⌋
            rw [map_add]
            exact key _ _ (hmem x a) (hmem x b) }
      map_zero' := by
        refine AddMonoidHom.ext fun a => ?_
        show ⌊h.alpha 0 a⌋ = 0
        rw [map_zero]
        exact Int.floor_zero
      map_add' := fun x y => by
        refine AddMonoidHom.ext fun a => ?_
        show ⌊h.alpha (x + y) a⌋ = ⌊h.alpha x a⌋ + ⌊h.alpha y a⌋
        rw [map_add, AddMonoidHom.add_apply]
        exact key _ _ (hmem x a) (hmem y a) }
  have hπ : ∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a := fun x a => hfl _ (hmem x a)
  let ι : Ext1Z B →+ I := QuotientAddGroup.lift _ h.delta
    (fun f hf => AddMonoidHom.mem_ker.mpr ((h.exact_delta f).mpr hf))
  have hι : ∀ f, ι (QuotientAddGroup.mk f) = h.delta f := fun f => rfl
  have hinj : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).mpr ?_
    intro e he
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective e
    have he' : h.delta f = 0 := he
    exact (QuotientAddGroup.eq_zero_iff f).mpr ((h.exact_delta f).mp he')
  have hsurj : Function.Surjective π := by
    intro φ
    have h1 : pushQModZ A ((Int.castAddHom ℚ).comp φ) = 0 := by
      refine AddMonoidHom.ext fun a => ?_
      show (QuotientAddGroup.mk (((φ a : ℤ) : ℚ)) : QModZ) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨φ a, rfl⟩)
    obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.mp ((h.exact_push _).mp h1)
    refine ⟨x, ?_⟩
    refine AddMonoidHom.ext fun a => ?_
    show ⌊h.alpha x a⌋ = φ a
    rw [hx]
    exact Int.floor_intCast (φ a)
  have hex : ∀ x, π x = 0 ↔ x ∈ ι.range := by
    intro x
    constructor
    · intro hx
      have h1 : h.alpha x = 0 := by
        refine AddMonoidHom.ext fun a => ?_
        rw [← hπ x a, hx]
        simp
      obtain ⟨f, hf⟩ := AddMonoidHom.mem_range.mp ((h.exact_alpha x).mp h1)
      exact AddMonoidHom.mem_range.mpr ⟨QuotientAddGroup.mk f, hf⟩
    · intro hx
      obtain ⟨e, rfl⟩ := AddMonoidHom.mem_range.mp hx
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective e
      have h1 : h.alpha (h.delta f) = 0 :=
        (h.exact_alpha _).mpr (AddMonoidHom.mem_range.mpr ⟨f, rfl⟩)
      refine AddMonoidHom.ext fun a => ?_
      show ⌊h.alpha (h.delta f) a⌋ = 0
      rw [h1]
      exact Int.floor_zero
  exact ⟨ι, π, hι, hπ, ⟨hinj, hsurj, hex⟩, split_lemma A B I ι π ⟨hinj, hsurj, hex⟩⟩

end OMA319596

theorem OMA.solution : type_of% @OMA.S_mo_319596.main := by
  refine ⟨fun A B I _ _ _ h => OMA319596.part1 A B I h,
    fun A B M _ _ _ ι π h => OMA319596.split_lemma A B M ι π h, ?_⟩
  let F : ℤ →+ QModZ :=
    qToQModZ.comp ((AddMonoidHom.mulLeft (1 / 2 : ℚ)).comp (Int.castAddHom ℚ))
  have hF2 : F ((2 : ℕ) : ℤ) = 0 := by
    show (QuotientAddGroup.mk ((1 / 2 : ℚ) * (((2 : ℕ) : ℤ) : ℚ)) : QModZ) = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨1, ?_⟩)
    show ((1 : ℤ) : ℚ) = (1 / 2 : ℚ) * (((2 : ℕ) : ℤ) : ℚ)
    norm_num
  let f₀ : ZMod 2 →+ QModZ := ZMod.lift 2 ⟨F, hF2⟩
  have hf₀ : f₀ 1 ≠ 0 := by
    have h1 : f₀ ((1 : ℤ) : ZMod 2) = F 1 := ZMod.lift_coe 2 ⟨F, hF2⟩ 1
    rw [Int.cast_one] at h1
    rw [h1]
    show (QuotientAddGroup.mk ((1 / 2 : ℚ) * ((1 : ℤ) : ℚ)) : QModZ) ≠ 0
    intro h0
    obtain ⟨n, hn⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
    have hn' : ((n : ℤ) : ℚ) = (1 / 2 : ℚ) * ((1 : ℤ) : ℚ) := hn
    have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      rw [hn']
      norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  have hg0 : ∀ g : ZMod 2 →+ ℚ, g = 0 := by
    intro g
    refine AddMonoidHom.ext fun x => ?_
    have h1 : (2 : ℕ) • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h2 : (2 : ℕ) • g x = 0 := by rw [← map_nsmul, h1, map_zero]
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsubQ : ∀ f f' : PUnit →+ QModZ, f = f' := by
    intro f f'
    refine AddMonoidHom.ext fun x => ?_
    rw [show x = 0 from Subsingleton.elim _ _, map_zero, map_zero]
  refine ⟨ℤ, PUnit, ℤ, PUnit, ZMod 2, Ext1Z (ZMod 2), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 0, AddMonoidHom.mul,
    AddMonoidHom.id _, 0, 0, 0, (zmultiplesHom _) (QuotientAddGroup.mk f₀), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a b _
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [hsubQ f f']
    · intro φ
      refine ⟨φ 1, ?_⟩
      refine AddMonoidHom.ext_int ?_
      show φ 1 * 1 = φ 1
      rw [mul_one]
    · intro x
      constructor
      · intro hx
        have h1 : x * 1 = 0 := DFunLike.congr_fun hx 1
        rw [mul_one] at h1
        refine AddMonoidHom.mem_range.mpr ⟨0, ?_⟩
        rw [h1]
        rfl
      · intro hx
        obtain ⟨e, rfl⟩ := AddMonoidHom.mem_range.mp hx
        show AddMonoidHom.mul (0 : ℤ) = 0
        exact map_zero _
  · refine ⟨fun a b hab => hab, ?_,
      fun x => ⟨fun _ => AddMonoidHom.mem_range.mpr ⟨x, rfl⟩, fun _ => rfl⟩⟩
    intro φ
    refine ⟨0, ?_⟩
    refine AddMonoidHom.ext fun x => ?_
    show (0 : ℤ) = φ x
    rw [show x = 0 from Subsingleton.elim _ _, map_zero]
  · intro f
    show (zmultiplesHom _ (QuotientAddGroup.mk f₀ : Ext1Z (ZMod 2))) 0
      = QuotientAddGroup.mk (f.comp 0)
    rw [map_zero, AddMonoidHom.comp_zero]
    rfl
  · intro x
    show (0 : PUnit →+ ℤ) = (AddMonoidHom.mul x).comp 0
    rw [AddMonoidHom.comp_zero]
  · intro s₁ s₂ h₁ h₂
    refine ⟨AddMonoidHom.id ℤ, ?_⟩
    have e1 : s₁ (AddMonoidHom.id ℤ) = 1 := by
      have h' : s₁ (AddMonoidHom.id ℤ) * 1 = 1 := DFunLike.congr_fun (h₁ (AddMonoidHom.id ℤ)) 1
      rwa [mul_one] at h'
    rw [e1, AddMonoidHom.comp_zero, map_zero]
    show (1 : ℤ) • (QuotientAddGroup.mk f₀ : Ext1Z (ZMod 2)) ≠ 0
    rw [one_zsmul]
    intro h0
    obtain ⟨g, hg⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff f₀).mp h0)
    rw [hg0 g, map_zero] at hg
    apply hf₀
    rw [← hg]
    rfl
