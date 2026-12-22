import OMAStatements.S_mo_243973
import Mathlib
-- Credit: @pankajarm
namespace OMA.X195w6B
open OMA.S_mo_243973

theorem isUnit_sub_iff {L : Type*} [Field L] (S : Subring L) (x : S) :
    IsUnit x ↔ (x : L) ≠ 0 ∧ (x : L)⁻¹ ∈ S := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : S) : L) * ((u⁻¹ : Sˣ) : S) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    have h0 : ((u : S) : L) ≠ 0 := left_ne_zero_of_mul_eq_one h
    refine ⟨h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((u⁻¹ : Sˣ) : S).2
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

section PB
variable {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k)

theorem mem_pb {x : K} : x ∈ pullbackSubring V π W ↔ ∃ hx : x ∈ V, π ⟨x, hx⟩ ∈ W := Iff.rfl

theorem pbV (x : pullbackSubring V π W) : (x : K) ∈ V := ((mem_pb V π W).1 x.2).fst
theorem pbW (x : pullbackSubring V π W) : π ⟨x, pbV V π W x⟩ ∈ W := ((mem_pb V π W).1 x.2).snd

def pbHom : pullbackSubring V π W →+* W where
  toFun x := ⟨π ⟨x, pbV V π W x⟩, pbW V π W x⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' x y := Subtype.ext (map_mul π ⟨x, pbV V π W x⟩ ⟨y, pbV V π W y⟩)
  map_zero' := Subtype.ext (map_zero π)
  map_add' x y := Subtype.ext (map_add π ⟨x, pbV V π W x⟩ ⟨y, pbV V π W y⟩)

def pbIncl : pullbackSubring V π W →+* V where
  toFun x := ⟨x, pbV V π W x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem pbIncl_coe (x : pullbackSubring V π W) : ((pbIncl V π W x : V) : K) = x := rfl

theorem pbHom_coe (x : pullbackSubring V π W) :
    ((pbHom V π W x : W) : k) = π (pbIncl V π W x) := rfl

theorem pbHom_surj (hs : Function.Surjective π) : Function.Surjective (pbHom V π W) := by
  intro w
  obtain ⟨v, hv⟩ := hs w
  refine ⟨⟨v, (mem_pb V π W).2 ⟨v.2, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [show (⟨(v : K), v.2⟩ : V) = v from rfl, hv]; exact w.2
  · exact hv

theorem pb_val (hV : IsValSubring V) (hπ : IsResidueMap V π) (hW : IsValSubring W) :
    IsValSubring (pullbackSubring V π W) := by
  intro x
  by_cases hx0 : x = 0
  · left; rw [hx0]; exact Subring.zero_mem _
  by_cases hxV : x ∈ V
  · by_cases hxi : x⁻¹ ∈ V
    · have h1 : π ⟨x, hxV⟩ * π ⟨x⁻¹, hxi⟩ = 1 := by
        rw [← map_mul, show (⟨x, hxV⟩ * ⟨x⁻¹, hxi⟩ : V) = 1 from
          Subtype.ext (mul_inv_cancel₀ hx0)]
        exact map_one π
      rcases hW (π ⟨x, hxV⟩) with h | h
      · left; exact (mem_pb V π W).2 ⟨hxV, h⟩
      · right; refine (mem_pb V π W).2 ⟨hxi, ?_⟩
        rw [inv_eq_of_mul_eq_one_right h1] at h; exact h
    · left
      refine (mem_pb V π W).2 ⟨hxV, ?_⟩
      have : π ⟨x, hxV⟩ = 0 := by
        rw [hπ.2]; intro hu; exact hxi ((isUnit_sub_iff V _).1 hu).2
      rw [this]; exact W.zero_mem
  · right
    have hxi : x⁻¹ ∈ V := by
      rcases hV x with h | h
      · exact absurd h hxV
      · exact h
    refine (mem_pb V π W).2 ⟨hxi, ?_⟩
    have : π ⟨x⁻¹, hxi⟩ = 0 := by
      rw [hπ.2]; intro hu
      have := ((isUnit_sub_iff V _).1 hu).2
      simp only [inv_inv] at this
      exact hxV this
    rw [this]; exact W.zero_mem

theorem nonunit_of_mem_prime {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime) {x : R}
    (hx : x ∈ P) : ¬ IsUnit x := fun hu => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem pb_prime (hπ : IsResidueMap V π) (hV : HasDim1 V) (P : Ideal (pullbackSubring V π W))
    (hP : P.IsPrime) : P = ⊥ ∨ RingHom.ker (pbHom V π W) ≤ P := by
  obtain ⟨P₁, hP₁, hlt, hcl⟩ := hV
  by_cases hPb : P = ⊥
  · left; exact hPb
  right
  obtain ⟨s, hsP, hs0⟩ := SetLike.exists_of_lt hlt
  have hsk : π s = 0 := by rw [hπ.2]; exact nonunit_of_mem_prime hP₁ hsP
  have hm : RingHom.ker π = P₁ := by
    rcases hcl (RingHom.ker π) (RingHom.ker_isPrime π) with h | h
    · exfalso
      have : s ∈ RingHom.ker π := hsk
      rw [h] at this; exact hs0 this
    · exact h
  have hsR : (s : K) ∈ pullbackSubring V π W := (mem_pb V π W).2 ⟨s.2, by
    rw [show (⟨(s : K), s.2⟩ : V) = s from rfl, hsk]; exact W.zero_mem⟩
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPb
  have hx'P : x * ⟨s, hsR⟩ ∈ P := P.mul_mem_right _ hxP
  have hs0' : (s : K) ≠ 0 := fun h => hs0 (by rw [Ideal.mem_bot]; exact Subtype.ext h)
  have hx'0 : ((x * ⟨s, hsR⟩ : pullbackSubring V π W) : K) ≠ 0 :=
    mul_ne_zero (fun h => hx0 (Subtype.ext h)) hs0'
  have hx'k : π (pbIncl V π W (x * ⟨s, hsR⟩)) = 0 := by
    rw [map_mul, map_mul, show pbIncl V π W ⟨s, hsR⟩ = s from rfl, hsk, mul_zero]
  intro y hy
  have hyk : π (pbIncl V π W y) = 0 := by
    have := congrArg Subtype.val ((RingHom.mem_ker).1 hy); exact this
  have hrad : pbIncl V π W y ∈ Ideal.radical (Ideal.span {pbIncl V π W (x * ⟨s, hsR⟩)}) := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    rcases hcl J hJp with h | h
    · exfalso; apply hx'0
      have := hJ (Ideal.mem_span_singleton_self _); rw [h, Ideal.mem_bot] at this
      exact congrArg Subtype.val this
    · rw [h, ← hm]; exact hyk
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hcyR : ((c : K) * y) ∈ pullbackSubring V π W :=
    (mem_pb V π W).2 ⟨V.mul_mem c.2 (pbV V π W y), by
      rw [show (⟨(c : K) * y, V.mul_mem c.2 (pbV V π W y)⟩ : V) = c * pbIncl V π W y from rfl,
        map_mul, hyk, mul_zero]; exact W.zero_mem⟩
  have hc' : (c : K) * ((x : K) * s) = (y : K) ^ n := by
    have := congrArg Subtype.val hc; simpa using this
  have hpow : y ^ (n + 1) = (x * ⟨s, hsR⟩) * ⟨(c : K) * y, hcyR⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul]
    rw [pow_succ, ← hc']; ring
  exact hP.mem_of_pow_mem (n + 1) (hpow ▸ P.mul_mem_right _ hx'P)

theorem pb_classify (hπ : IsResidueMap V π) (hV : HasDim1 V) (P : Ideal (pullbackSubring V π W))
    (hP : P.IsPrime) : P = ⊥ ∨ ∃ Q : Ideal W, Q.IsPrime ∧ P = Q.comap (pbHom V π W) := by
  rcases pb_prime V π W hπ hV P hP with h | h
  · left; exact h
  · right
    have := hP
    refine ⟨P.map (pbHom V π W), Ideal.map_isPrime_of_surjective (pbHom_surj V π W hπ.1) h, ?_⟩
    rw [Ideal.comap_map_of_surjective _ (pbHom_surj V π W hπ.1), ← RingHom.ker_eq_comap_bot]
    exact (sup_eq_left.2 h).symm

theorem pb_bot_lt (hπ : IsResidueMap V π) (hV : HasDim1 V) :
    (⊥ : Ideal (pullbackSubring V π W)) < Ideal.comap (pbHom V π W) ⊥ := by
  obtain ⟨P₁, hP₁, hlt, hcl⟩ := hV
  obtain ⟨s, hsP, hs0⟩ := SetLike.exists_of_lt hlt
  have hsk : π s = 0 := by rw [hπ.2]; exact nonunit_of_mem_prime hP₁ hsP
  have hsR : (s : K) ∈ pullbackSubring V π W := (mem_pb V π W).2 ⟨s.2, by
    rw [show (⟨(s : K), s.2⟩ : V) = s from rfl, hsk]; exact W.zero_mem⟩
  refine lt_of_le_of_ne bot_le (fun h => ?_)
  have hm : (⟨s, hsR⟩ : pullbackSubring V π W) ∈ Ideal.comap (pbHom V π W) ⊥ := by
    rw [Ideal.mem_comap, Ideal.mem_bot]; exact Subtype.ext hsk
  rw [← h, Ideal.mem_bot] at hm
  apply hs0; rw [Ideal.mem_bot]; exact Subtype.ext (by simpa using congrArg Subtype.val hm)

theorem comap_strict {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {I J : Ideal S} (h : I < J) : I.comap f < J.comap f :=
  lt_of_le_of_ne (Ideal.comap_mono h.le)
    (fun e => h.ne (Ideal.comap_injective_of_surjective f hf e))

theorem pb_dim2 (hπ : IsResidueMap V π) (hV : HasDim1 V) (hW1 : HasDim1 W) :
    HasDim2 (pullbackSubring V π W) := by
  obtain ⟨Q₁, hQ₁, hQlt, hQcl⟩ := hW1
  have hs := pbHom_surj V π W hπ.1
  have := hQ₁
  refine ⟨Ideal.comap (pbHom V π W) ⊥, Ideal.comap (pbHom V π W) Q₁,
    Ideal.comap_isPrime _ _, Ideal.comap_isPrime _ _, pb_bot_lt V π W hπ hV,
    comap_strict _ hs hQlt, ?_⟩
  intro P hP
  rcases pb_classify V π W hπ hV P hP with h | ⟨Q, hQ, rfl⟩
  · left; exact h
  · rcases hQcl Q hQ with h | h
    · right; left; rw [h]
    · right; right; rw [h]

theorem pb_dim3 (hπ : IsResidueMap V π) (hV : HasDim1 V) (hW2 : HasDim2 W) :
    HasDim3 (pullbackSubring V π W) := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQlt, hQlt2, hQcl⟩ := hW2
  have hs := pbHom_surj V π W hπ.1
  have := hQ₁
  have := hQ₂
  refine ⟨Ideal.comap (pbHom V π W) ⊥, Ideal.comap (pbHom V π W) Q₁,
    Ideal.comap (pbHom V π W) Q₂,
    Ideal.comap_isPrime _ _, Ideal.comap_isPrime _ _, Ideal.comap_isPrime _ _,
    pb_bot_lt V π W hπ hV, comap_strict _ hs hQlt, comap_strict _ hs hQlt2, ?_⟩
  intro P hP
  rcases pb_classify V π W hπ hV P hP with h | ⟨Q, hQ, rfl⟩
  · left; exact h
  · rcases hQcl Q hQ with h | h | h
    · right; left; rw [h]
    · right; right; left; rw [h]
    · right; right; right; rw [h]

theorem pb_residue {k' : Type*} [Field k'] (hπ : IsResidueMap V π) (πW : W →+* k')
    (hπW : IsResidueMap W πW) :
    IsResidueMap (pullbackSubring V π W) (πW.comp (pbHom V π W)) := by
  refine ⟨hπW.1.comp (pbHom_surj V π W hπ.1), fun x => ?_⟩
  rw [RingHom.comp_apply]
  constructor
  · intro h hu
    exact (hπW.2 _).1 h (hu.map (pbHom V π W))
  · intro hnu
    by_contra h
    apply hnu
    have hφu : IsUnit (pbHom V π W x) := by
      by_contra hn; exact h ((hπW.2 _).2 hn)
    obtain ⟨hφ0, hφi⟩ := (isUnit_sub_iff W _).1 hφu
    rw [pbHom_coe] at hφ0 hφi
    have hu : IsUnit (pbIncl V π W x) := by
      by_contra hn; exact hφ0 ((hπ.2 _).2 hn)
    obtain ⟨hx0, hxi⟩ := (isUnit_sub_iff V _).1 hu
    have h1 : π (pbIncl V π W x) * π ⟨_, hxi⟩ = 1 := by
      rw [← map_mul, show (pbIncl V π W x * ⟨_, hxi⟩ : V) = 1 from
        Subtype.ext (mul_inv_cancel₀ hx0)]
      exact map_one π
    refine (isUnit_sub_iff _ x).2 ⟨hx0, (mem_pb V π W).2 ⟨hxi, ?_⟩⟩
    have e := inv_eq_of_mul_eq_one_right h1
    exact e ▸ hφi

end PB

end OMA.X195w6B

namespace OMA.X195w6B
open OMA.S_mo_243973

section Rep
variable {A L M : Type*} [CommRing A] [Field L] [Field M] (ι : A →+* L) (φ : A →+* M)

theorem ne0_of (hι : Function.Injective ι) {b : A} (hb : φ b ≠ 0) : ι b ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from hι (h.trans (map_zero ι).symm), map_zero]

def repSub (hι : Function.Injective ι) : Subring L where
  carrier := {x | ∃ a b, φ b ≠ 0 ∧ x = ι a / ι b}
  mul_mem' := by
    rintro x y ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    have h1 := ne0_of ι φ hι hb
    have h2 := ne0_of ι φ hι hd
    rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩

variable (S : Subring L) (hS : ∀ x, x ∈ S ↔ ∃ a b, φ b ≠ 0 ∧ x = ι a / ι b)

noncomputable def repFun (x : S) : M :=
  φ (Classical.choose ((hS x).1 x.2)) /
    φ (Classical.choose (Classical.choose_spec ((hS x).1 x.2)))

theorem repFun_eq (hι : Function.Injective ι) (x : S) (a b : A) (hb : φ b ≠ 0)
    (hx : (x : L) = ι a / ι b) : repFun ι φ S hS x = φ a / φ b := by
  have h := Classical.choose_spec (Classical.choose_spec ((hS x).1 x.2))
  set a0 := Classical.choose ((hS x).1 x.2)
  set b0 := Classical.choose (Classical.choose_spec ((hS x).1 x.2))
  show φ a0 / φ b0 = φ a / φ b
  obtain ⟨hb0, hx0⟩ := h
  have e : ι a0 / ι b0 = ι a / ι b := hx0.symm.trans hx
  rw [div_eq_div_iff (ne0_of ι φ hι hb0) (ne0_of ι φ hι hb), ← map_mul, ← map_mul] at e
  have e2 := congrArg φ (hι e)
  rw [map_mul, map_mul] at e2
  rw [div_eq_div_iff hb0 hb, e2]

noncomputable def repHom (hι : Function.Injective ι) : S →+* M where
  toFun := repFun ι φ S hS
  map_one' := by
    rw [repFun_eq ι φ S hS hι 1 1 1 (by simp) (by simp)]; simp
  map_mul' x y := by
    obtain ⟨a, b, hb, hx⟩ := (hS x).1 x.2
    obtain ⟨c, d, hd, hy⟩ := (hS y).1 y.2
    rw [repFun_eq ι φ S hS hι x a b hb hx, repFun_eq ι φ S hS hι y c d hd hy,
      repFun_eq ι φ S hS hι (x * y) (a * c) (b * d) (by rw [map_mul]; exact mul_ne_zero hb hd)
        (by rw [Subring.coe_mul, hx, hy, map_mul, map_mul, div_mul_div_comm]),
      map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [repFun_eq ι φ S hS hι 0 0 1 (by simp) (by simp)]; simp
  map_add' x y := by
    obtain ⟨a, b, hb, hx⟩ := (hS x).1 x.2
    obtain ⟨c, d, hd, hy⟩ := (hS y).1 y.2
    have h1 := ne0_of ι φ hι hb
    have h2 := ne0_of ι φ hι hd
    rw [repFun_eq ι φ S hS hι x a b hb hx, repFun_eq ι φ S hS hι y c d hd hy,
      repFun_eq ι φ S hS hι (x + y) (a * d + b * c) (b * d)
        (by rw [map_mul]; exact mul_ne_zero hb hd)
        (by rw [Subring.coe_add, hx, hy, div_add_div _ _ h1 h2, map_add, map_mul, map_mul,
          map_mul]),
      div_add_div _ _ hb hd, map_add, map_mul, map_mul, map_mul]

theorem repHom_eq (hι : Function.Injective ι) (x : S) (a b : A) (hb : φ b ≠ 0)
    (hx : (x : L) = ι a / ι b) : repHom ι φ S hS hι x = φ a / φ b :=
  repFun_eq ι φ S hS hι x a b hb hx

theorem repHom_surj (hι : Function.Injective ι)
    (hsur : ∀ m : M, ∃ a b, φ b ≠ 0 ∧ m = φ a / φ b) : Function.Surjective (repHom ι φ S hS hι) := by
  intro m
  obtain ⟨a, b, hb, rfl⟩ := hsur m
  exact ⟨⟨ι a / ι b, (hS _).2 ⟨a, b, hb, rfl⟩⟩, repHom_eq ι φ S hS hι _ a b hb rfl⟩

theorem repHom_ker (hι : Function.Injective ι) (x : S) :
    repHom ι φ S hS hι x = 0 ↔ ¬ IsUnit x := by
  constructor
  · intro h hu
    have := hu.map (repHom ι φ S hS hι)
    rw [h] at this; exact not_isUnit_zero this
  · intro hnu
    by_contra h
    apply hnu
    obtain ⟨a, b, hb, hx⟩ := (hS x).1 x.2
    rw [repHom_eq ι φ S hS hι x a b hb hx] at h
    have ha : φ a ≠ 0 := by intro h0; apply h; rw [h0, zero_div]
    have ha' := ne0_of ι φ hι ha
    have hb' := ne0_of ι φ hι hb
    refine (isUnit_sub_iff S x).2 ⟨?_, (hS _).2 ⟨b, a, ha, ?_⟩⟩
    · rw [hx]; exact div_ne_zero ha' hb'
    · rw [hx, inv_div]

theorem repHom_res (hι : Function.Injective ι)
    (hsur : ∀ m : M, ∃ a b, φ b ≠ 0 ∧ m = φ a / φ b) : IsResidueMap S (repHom ι φ S hS hι) :=
  ⟨repHom_surj ι φ S hS hι hsur, repHom_ker ι φ S hS hι⟩

end Rep

/-- discrete valuation data -/
def DV {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (t : V) : Prop :=
  IsResidueMap V π ∧ (t : K) ≠ 0 ∧ π t = 0 ∧
    ∀ x : K, x ≠ 0 → ∃ n : ℤ, ∃ u : V, π u ≠ 0 ∧ x = u * (t : K) ^ n

section DVs
variable {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (t : V)

theorem dv_val (hD : DV V π t) : IsValSubring V := by
  obtain ⟨hπ, ht0, htk, hfac⟩ := hD
  intro x
  by_cases hx0 : x = 0
  · left; rw [hx0]; exact V.zero_mem
  obtain ⟨n, u, hu, hx⟩ := hfac x hx0
  rcases le_or_gt 0 n with hn | hn
  · left
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hx, zpow_natCast]; exact V.mul_mem u.2 (V.pow_mem t.2 m)
  · right
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hn.le
    have huu : IsUnit u := by by_contra h; exact hu ((hπ.2 u).2 h)
    have hui := ((isUnit_sub_iff V u).1 huu).2
    rw [hx, hm, zpow_neg, zpow_natCast, mul_inv, inv_inv]
    exact V.mul_mem hui (V.pow_mem t.2 m)

theorem dv_nat (hD : DV V π t) (x : V) (hx0 : (x : K) ≠ 0) :
    ∃ m : ℕ, ∃ u : V, π u ≠ 0 ∧ x = u * t ^ m := by
  obtain ⟨hπ, ht0, htk, hfac⟩ := hD
  obtain ⟨n, u, hu, hx⟩ := hfac x hx0
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨m, u, hu, Subtype.ext ?_⟩
    rw [hx, zpow_natCast]; simp
  · exfalso
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hn.le
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
    have e : u = x * t ^ m := by
      apply Subtype.ext
      simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [hx, hm, zpow_neg, zpow_natCast]
      field_simp
    apply hu
    rw [e, map_mul, map_pow, htk, zero_pow hm0, mul_zero]

theorem dv_dim1 (hD : DV V π t) : HasDim1 V := by
  have hD' := hD
  obtain ⟨hπ, ht0, htk, hfac⟩ := hD'
  have hpos : ∀ x : V, (x : K) ≠ 0 → π x = 0 → ∃ m : ℕ, ∃ u : V, π u ≠ 0 ∧ x = u * t ^ (m + 1) := by
    intro x hx0 hxk
    obtain ⟨m, u, hu, rfl⟩ := dv_nat V π t hD x hx0
    rcases m with _ | m
    · exfalso; apply hu; simpa using hxk
    · exact ⟨m, u, hu, rfl⟩
  refine ⟨RingHom.ker π, RingHom.ker_isPrime π, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le (fun h => ?_)
    have : t ∈ RingHom.ker π := htk
    rw [← h, Ideal.mem_bot] at this
    exact ht0 (congrArg Subtype.val this)
  · intro P hP
    by_cases hPb : P = ⊥
    · left; exact hPb
    right
    have hle : P ≤ RingHom.ker π := fun x hx => (hπ.2 x).2 (nonunit_of_mem_prime hP hx)
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPb
    have hx0' : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨m, u, hu, hxe⟩ := hpos x hx0' (hle hxP)
    have htP : t ∈ P := by
      rw [hxe] at hxP
      rcases hP.mem_or_mem hxP with h | h
      · exact absurd (hle h) hu
      · exact hP.mem_of_pow_mem _ h
    refine le_antisymm hle (fun y hy => ?_)
    by_cases hy0 : (y : K) = 0
    · rw [show y = 0 from Subtype.ext hy0]; exact P.zero_mem
    obtain ⟨m', u', _, rfl⟩ := hpos y hy0 hy
    rw [pow_succ, ← mul_assoc]
    exact P.mul_mem_left _ htP

theorem dv_res (hD : DV V π t) : IsResidueMap V π := hD.1

end DVs

end OMA.X195w6B

namespace OMA.X195w6B
open OMA.S_mo_243973

section Zero
variable (F : Type*) [Field F]

theorem zinj : Function.Injective (algebraMap (Polynomial F) (RatFunc F)) :=
  IsFractionRing.injective _ _

theorem zS : ∀ x, x ∈ valSubringAtZero F ↔ ∃ a b : Polynomial F,
    Polynomial.constantCoeff b ≠ 0 ∧
      x = algebraMap (Polynomial F) (RatFunc F) a / algebraMap (Polynomial F) (RatFunc F) b :=
  fun _ => Iff.rfl

noncomputable def rhoZ : valSubringAtZero F →+* F :=
  repHom (algebraMap (Polynomial F) (RatFunc F)) Polynomial.constantCoeff
    (valSubringAtZero F) (zS F) (zinj F)

theorem rhoZ_eq (x : valSubringAtZero F) (a b : Polynomial F) (hb : b.coeff 0 ≠ 0)
    (hx : (x : RatFunc F) = algebraMap (Polynomial F) (RatFunc F) a /
      algebraMap (Polynomial F) (RatFunc F) b) : rhoZ F x = a.coeff 0 / b.coeff 0 :=
  repHom_eq _ _ _ (zS F) (zinj F) x a b hb hx

theorem rhoZ_res : IsResidueMap _ (rhoZ F) :=
  repHom_res _ _ _ (zS F) (zinj F) (fun m => ⟨Polynomial.C m, 1, by simp, by simp⟩)

theorem const_mem (c : F) : algebraMap F (RatFunc F) c ∈ valSubringAtZero F :=
  ⟨Polynomial.C c, 1, by simp, by rw [map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C]⟩

theorem rhoZ_const (c : F) : rhoZ F ⟨_, const_mem F c⟩ = c := by
  rw [rhoZ_eq F _ (Polynomial.C c) 1 (by simp) (by
    show algebraMap F (RatFunc F) c = _
    rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C])]
  simp

theorem X_mem : algebraMap (Polynomial F) (RatFunc F) Polynomial.X ∈ valSubringAtZero F :=
  ⟨Polynomial.X, 1, by simp, by simp⟩

theorem split0 (q : Polynomial F) (hq : q ≠ 0) :
    ∃ m : ℕ, ∃ r : Polynomial F, r.coeff 0 ≠ 0 ∧ q = Polynomial.X ^ m * r := by
  obtain ⟨r, h1, h2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  simp only [map_zero, sub_zero] at h1 h2
  exact ⟨_, r, fun h => h2 (Polynomial.X_dvd_iff.2 h), h1⟩

theorem zero_dv : DV (valSubringAtZero F) (rhoZ F) ⟨_, X_mem F⟩ := by
  have hX : algebraMap (Polynomial F) (RatFunc F) Polynomial.X ≠ 0 :=
    RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  refine ⟨rhoZ_res F, hX, ?_, ?_⟩
  · rw [rhoZ_eq F _ Polynomial.X 1 (by simp) (by simp)]; simp
  · intro x hx0
    have hn : x.num ≠ 0 := fun h => hx0 (RatFunc.num_eq_zero_iff.1 h)
    obtain ⟨a, r, hr, hra⟩ := split0 F _ hn
    obtain ⟨b, s, hs, hsb⟩ := split0 F _ (RatFunc.denom_ne_zero x)
    have hs0 : s ≠ 0 := fun h => hs (by rw [h]; simp)
    have hs' : algebraMap (Polynomial F) (RatFunc F) s ≠ 0 := RatFunc.algebraMap_ne_zero hs0
    refine ⟨(a : ℤ) - b, ⟨_, ⟨r, s, hs, rfl⟩⟩, ?_, ?_⟩
    · rw [rhoZ_eq F _ r s hs rfl]; exact div_ne_zero hr hs
    · show x = algebraMap (Polynomial F) (RatFunc F) r / algebraMap (Polynomial F) (RatFunc F) s *
        algebraMap (Polynomial F) (RatFunc F) Polynomial.X ^ ((a : ℤ) - b)
      conv_lhs => rw [← RatFunc.num_div_denom x, hra, hsb]
      rw [zpow_sub₀ hX, zpow_natCast, zpow_natCast, map_mul, map_mul, map_pow, map_pow]
      field_simp

theorem zero_all : IsValSubring (valSubringAtZero F) ∧ HasDim1 (valSubringAtZero F) ∧
    ∃ π : valSubringAtZero F →+* F, IsResidueMap (valSubringAtZero F) π :=
  ⟨dv_val _ _ _ (zero_dv F), dv_dim1 _ _ _ (zero_dv F), rhoZ F, rhoZ_res F⟩

end Zero

end OMA.X195w6B

namespace OMA.X195w6B
open OMA.S_mo_243973

section Padic
variable (p : Nat) [hp : Fact p.Prime]

theorem pinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective

theorem pS : ∀ x, x ∈ padicSubring p ↔ ∃ a b : ℤ, Int.castRingHom (ZMod p) b ≠ 0 ∧
    x = Int.castRingHom ℚ a / Int.castRingHom ℚ b := by
  intro x
  constructor
  · intro hx
    refine ⟨x.num, x.den, ?_, ?_⟩
    · rw [eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
      exact hx
    · simp [Rat.num_div_den]
  · rintro ⟨a, b, hb, rfl⟩ hdiv
    apply hb
    rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := Rat.den_dvd a b
    rw [Rat.divInt_eq_div] at h1
    simp only [eq_intCast] at hdiv
    exact dvd_trans (Int.natCast_dvd_natCast.2 hdiv) h1

noncomputable def rhoP : padicSubring p →+* ZMod p :=
  repHom (Int.castRingHom ℚ) (Int.castRingHom (ZMod p)) (padicSubring p) (pS p) Int.cast_injective

theorem rhoP_eq (x : padicSubring p) (a b : ℤ) (hb : (b : ZMod p) ≠ 0)
    (hx : (x : ℚ) = (a : ℚ) / (b : ℚ)) : rhoP p x = (a : ZMod p) / (b : ZMod p) :=
  repHom_eq _ _ _ (pS p) Int.cast_injective x a b hb hx

theorem rhoP_res : IsResidueMap _ (rhoP p) :=
  repHom_res _ _ _ (pS p) Int.cast_injective
    (fun m => ⟨(m.val : ℤ), 1, by simp, by simp⟩)

theorem p_mem : (p : ℚ) ∈ padicSubring p := by
  show ¬ p ∣ (p : ℚ).den
  rw [Rat.den_natCast]; exact hp.out.not_dvd_one

theorem intsplit (z : ℤ) (hz : z ≠ 0) :
    ∃ a : ℕ, ∃ r : ℤ, (r : ZMod p) ≠ 0 ∧ z = (p : ℤ) ^ a * r := by
  obtain ⟨e, n', hn', he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hz) p
    hp.out.ne_one
  refine ⟨e, z.sign * n', ?_, ?_⟩
  · rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, Int.natAbs_mul,
      Int.natAbs_sign_of_ne_zero hz, one_mul, Int.natAbs_natCast]
    exact hn'
  · conv_lhs => rw [← Int.sign_mul_natAbs z, he]
    push_cast; ring

theorem padic_dv : DV (padicSubring p) (rhoP p) ⟨p, p_mem p⟩ := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨rhoP_res p, hp0, ?_, ?_⟩
  · rw [rhoP_eq p _ p 1 (by simp) (by simp)]; simp
  · intro x hx0
    have hn : x.num ≠ 0 := Rat.num_ne_zero.2 hx0
    obtain ⟨a, r, hr, hra⟩ := intsplit p _ hn
    obtain ⟨b, s, hs, hsb⟩ := intsplit p (x.den : ℤ) (by exact_mod_cast x.den_nz)
    have hs0 : (s : ℚ) ≠ 0 := by
      intro h; apply hs; rw [show s = 0 by exact_mod_cast h]; simp
    have hmem : (r : ℚ) / (s : ℚ) ∈ padicSubring p := (pS p _).2 ⟨r, s, hs, by simp⟩
    refine ⟨(a : ℤ) - b, ⟨_, hmem⟩, ?_, ?_⟩
    · rw [rhoP_eq p _ r s hs rfl]; exact div_ne_zero hr hs
    · show x = (r : ℚ) / (s : ℚ) * (p : ℚ) ^ ((a : ℤ) - b)
      have e1 : (x.num : ℚ) = (p : ℚ) ^ a * r := by rw [hra]; push_cast; ring
      have e2 : (x.den : ℚ) = (p : ℚ) ^ b * s := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hsb
        simp only [Int.cast_natCast] at this
        rw [this]; push_cast; ring
      conv_lhs => rw [← Rat.num_div_den x, e1, e2]
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
      field_simp

theorem padic_all : IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
    ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀ :=
  ⟨dv_val _ _ _ (padic_dv p), dv_dim1 _ _ _ (padic_dv p), rhoP p, rhoP_res p⟩

end Padic

end OMA.X195w6B

namespace OMA.X195w6B
open OMA.S_mo_243973

section Gauss
variable {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k)

noncomputable def gι : Polynomial V →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom V.subtype)

noncomputable def gφ : Polynomial V →+* RatFunc k :=
  (algebraMap (Polynomial k) (RatFunc k)).comp (Polynomial.mapRingHom π)

theorem gι_apply (P : Polynomial V) :
    gι V P = algebraMap (Polynomial K) (RatFunc K) (P.map V.subtype) := rfl

theorem gφ_apply (P : Polynomial V) :
    gφ V π P = algebraMap (Polynomial k) (RatFunc k) (P.map π) := rfl

theorem ginj : Function.Injective (gι V) :=
  (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp
    (Polynomial.map_injective _ Subtype.val_injective)

noncomputable def gSub : Subring (RatFunc K) := repSub (gι V) (gφ V π) (ginj V)

noncomputable def gHom : gSub V π →+* RatFunc k :=
  repHom (gι V) (gφ V π) (gSub V π) (fun _ => Iff.rfl) (ginj V)

theorem gHom_eq (x : gSub V π) (a b : Polynomial V) (hb : gφ V π b ≠ 0)
    (hx : (x : RatFunc K) = gι V a / gι V b) : gHom V π x = gφ V π a / gφ V π b :=
  repHom_eq _ _ _ (fun _ => Iff.rfl) (ginj V) x a b hb hx

theorem gHom_res (hs : Function.Surjective π) : IsResidueMap (gSub V π) (gHom V π) := by
  refine repHom_res _ _ _ (fun _ => Iff.rfl) (ginj V) (fun m => ?_)
  obtain ⟨P, hP⟩ := Polynomial.map_surjective π hs m.num
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective π hs m.denom
  refine ⟨P, Q, ?_, ?_⟩
  · rw [gφ_apply, hQ]; exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero m)
  · rw [gφ_apply, gφ_apply, hP, hQ, RatFunc.num_div_denom]

theorem gconst (v : V) : gι V (Polynomial.C v) = RatFunc.C (v : K) := by
  rw [gι_apply, Polynomial.map_C, RatFunc.algebraMap_C]; rfl

theorem gconst_mem (v : V) : RatFunc.C (v : K) ∈ gSub V π :=
  ⟨Polynomial.C v, 1, by simp, by rw [map_one, div_one, gconst]⟩

theorem gHom_const (v : V) :
    gHom V π ⟨RatFunc.C (v : K), gconst_mem V π v⟩ = RatFunc.C (π v) := by
  rw [gHom_eq V π _ (Polynomial.C v) 1 (by simp) (by rw [map_one, div_one, gconst])]
  rw [map_one, div_one, gφ_apply, Polynomial.map_C, RatFunc.algebraMap_C]

variable (t : V)

theorem content (hD : DV V π t) (P : Polynomial K) (hP : P ≠ 0) :
    ∃ a : ℤ, ∃ P' : Polynomial V, P'.map π ≠ 0 ∧
      P = Polynomial.C ((t : K) ^ a) * P'.map V.subtype := by
  classical
  obtain ⟨hπ, ht0, htk, hfac⟩ := hD
  let nf : ℕ → ℤ := fun i => if h : P.coeff i = 0 then 0 else Classical.choose (hfac _ h)
  have hnf : ∀ i, P.coeff i ≠ 0 → ∃ u : V, π u ≠ 0 ∧ P.coeff i = u * (t : K) ^ (nf i) := by
    intro i hi
    simp only [nf, dif_neg hi]
    exact Classical.choose_spec (hfac _ hi)
  have hsupp : P.support.Nonempty := Polynomial.nonempty_support_iff.2 hP
  obtain ⟨i0, hi0, hia⟩ := Finset.exists_mem_eq_inf' hsupp nf
  set a := P.support.inf' hsupp nf with ha
  set Q := Polynomial.C ((t : K) ^ (-a)) * P with hQdef
  have hQ : ∀ n, Q.coeff n ∈ Set.range V.subtype := by
    intro n
    rw [hQdef, Polynomial.coeff_C_mul]
    by_cases hn : P.coeff n = 0
    · exact ⟨0, by simp [hn]⟩
    · obtain ⟨u, _, he⟩ := hnf n hn
      have hle : a ≤ nf n := Finset.inf'_le _ (Polynomial.mem_support_iff.2 hn)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
      refine ⟨u * t ^ m, ?_⟩
      have e : (t : K) ^ (nf n) = (t : K) ^ (m : ℤ) * (t : K) ^ a := by
        rw [← hm, ← zpow_add₀ ht0]; ring_nf
      simp only [Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [he, e, zpow_natCast, zpow_neg]
      field_simp
  obtain ⟨P', hP'⟩ := (Polynomial.lifts_iff_set_range _).1 ((Polynomial.lifts_iff_coeff_lifts Q).2 hQ)
  refine ⟨a, P', ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun f => f.coeff i0) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    obtain ⟨u, hu, he⟩ := hnf i0 (Polynomial.mem_support_iff.1 hi0)
    have hcu : P'.coeff i0 = u := by
      apply Subtype.ext
      have h2 := congrArg (fun f => f.coeff i0) hP'
      simp only [Polynomial.coeff_map, hQdef, Polynomial.coeff_C_mul] at h2
      rw [show ((P'.coeff i0 : V) : K) = V.subtype (P'.coeff i0) from rfl, h2, he, ← hia,
        zpow_neg]
      field_simp
    exact hu (hcu ▸ hc)
  · rw [hP', hQdef, ← mul_assoc, ← Polynomial.C_mul, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero,
      Polynomial.C_1, one_mul]

theorem gauss_dv (hD : DV V π t) :
    DV (gSub V π) (gHom V π) ⟨RatFunc.C (t : K), gconst_mem V π t⟩ := by
  have hD' := hD
  obtain ⟨hπ, ht0, htk, hfac⟩ := hD'
  have hT : RatFunc.C (t : K) ≠ 0 := (map_ne_zero _).2 ht0
  refine ⟨gHom_res V π hπ.1, hT, ?_, ?_⟩
  · rw [gHom_const, htk, map_zero]
  · intro x hx0
    have hn : x.num ≠ 0 := fun h => hx0 (RatFunc.num_eq_zero_iff.1 h)
    obtain ⟨a, P', hP'0, hP'⟩ := content V π t hD _ hn
    obtain ⟨b, Q', hQ'0, hQ'⟩ := content V π t hD _ (RatFunc.denom_ne_zero x)
    have hφQ : gφ V π Q' ≠ 0 := by rw [gφ_apply]; exact RatFunc.algebraMap_ne_zero hQ'0
    have hφP : gφ V π P' ≠ 0 := by rw [gφ_apply]; exact RatFunc.algebraMap_ne_zero hP'0
    have hιQ : gι V Q' ≠ 0 := ne0_of _ _ (ginj V) hφQ
    refine ⟨a - b, ⟨gι V P' / gι V Q', ⟨P', Q', hφQ, rfl⟩⟩, ?_, ?_⟩
    · rw [gHom_eq V π _ P' Q' hφQ rfl]; exact div_ne_zero hφP hφQ
    · show x = gι V P' / gι V Q' * (RatFunc.C (t : K)) ^ (a - b)
      have e : ∀ (c : ℤ) (R : Polynomial V), algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.C ((t : K) ^ c) * R.map V.subtype) =
          (RatFunc.C (t : K)) ^ c * gι V R := by
        intro c R
        rw [map_mul, RatFunc.algebraMap_C, map_zpow₀, gι_apply]
      conv_lhs => rw [← RatFunc.num_div_denom x, hP', hQ', e, e]
      rw [zpow_sub₀ hT]
      field_simp

theorem gauss_comap (hD : DV V π t) :
    (gSub V π).comap RatFunc.C = V := by
  ext x
  constructor
  · intro hx
    by_contra hxV
    have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
    have hxi : x⁻¹ ∈ V := by
      rcases dv_val V π t hD x with h | h
      · exact absurd h hxV
      · exact h
    have hk : π ⟨x⁻¹, hxi⟩ = 0 := by
      rw [hD.1.2]; intro hu
      have := ((isUnit_sub_iff V _).1 hu).2
      simp only [inv_inv] at this
      exact hxV this
    have h1 : (⟨RatFunc.C x, hx⟩ : gSub V π) *
        ⟨RatFunc.C ((⟨x⁻¹, hxi⟩ : V) : K), gconst_mem V π ⟨x⁻¹, hxi⟩⟩ = 1 := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_one]
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h2 := congrArg (gHom V π) h1
    rw [map_mul, gHom_const, hk, map_zero, mul_zero, map_one] at h2
    exact zero_ne_one h2
  · intro hx
    exact gconst_mem V π ⟨x, hx⟩

end Gauss

end OMA.X195w6B

namespace OMA.X195w6B
open OMA.S_mo_243973

theorem part2b (p : Nat) [Fact p.Prime] :
    (∃ V₁ : Subring (RatFunc (RatFunc (ZMod p))),
      IsValSubring V₁ ∧ HasDim1 V₁ ∧
      ∃ π₁ : V₁ →+* RatFunc (ZMod p), IsResidueMap V₁ π₁) ∧
    (∃ V₂ : Subring (RatFunc (RatFunc (ZMod p))),
      IsValSubring V₂ ∧ HasDim2 V₂ ∧
      ∃ π₂ : V₂ →+* ZMod p, IsResidueMap V₂ π₂) := by
  refine ⟨⟨_, zero_all (RatFunc (ZMod p))⟩, ?_⟩
  obtain ⟨h1, h2, _⟩ := zero_all (RatFunc (ZMod p))
  obtain ⟨g1, g2, _⟩ := zero_all (ZMod p)
  refine ⟨pullbackSubring _ (rhoZ (RatFunc (ZMod p))) (valSubringAtZero (ZMod p)),
    pb_val _ _ _ h1 (rhoZ_res _) g1, pb_dim2 _ _ _ (rhoZ_res _) h2 g2, _,
    pb_residue _ _ _ (rhoZ_res _) (rhoZ (ZMod p)) (rhoZ_res _)⟩

theorem part3 (p : Nat) [Fact p.Prime] :
      (IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
        ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀) ∧
      (∃ Vp : Subring (RatFunc (RatFunc ℚ)),
        IsValSubring Vp ∧ HasDim1 Vp ∧
        Vp.comap constEmbedQ = padicSubring p ∧
        ∃ πp : Vp →+* RatFunc (RatFunc (ZMod p)), IsResidueMap Vp πp) ∧
      (∃ V₃ : Subring (RatFunc (RatFunc ℚ)),
        IsValSubring V₃ ∧ HasDim3 V₃ ∧
        V₃.comap constEmbedQ = padicSubring p) := by
  have D0 := padic_dv p
  have D1 := gauss_dv _ _ _ D0
  have D2 := gauss_dv _ _ _ D1
  have hE : constEmbedQ = (RatFunc.C (K := RatFunc ℚ)).comp (RatFunc.C (K := ℚ)) :=
    Subsingleton.elim _ _
  have hcomap : (gSub (gSub (padicSubring p) (rhoP p)) (gHom (padicSubring p) (rhoP p))).comap
      constEmbedQ = padicSubring p := by
    rw [hE, ← Subring.comap_comap, gauss_comap _ _ _ D1, gauss_comap _ _ _ D0]
  refine ⟨padic_all p, ⟨_, dv_val _ _ _ D2, dv_dim1 _ _ _ D2, hcomap, _, D2.1⟩, ?_⟩
  obtain ⟨h1, h2, _⟩ := zero_all (RatFunc (ZMod p))
  obtain ⟨g1, g2, _⟩ := zero_all (ZMod p)
  set V₂ := pullbackSubring _ (rhoZ (RatFunc (ZMod p))) (valSubringAtZero (ZMod p)) with hV₂
  have hV₂val : IsValSubring V₂ := pb_val _ _ _ h1 (rhoZ_res _) g1
  have hV₂dim : HasDim2 V₂ := pb_dim2 _ _ _ (rhoZ_res _) h2 g2
  set Vp := gSub (gSub (padicSubring p) (rhoP p)) (gHom (padicSubring p) (rhoP p)) with hVp
  set πp := gHom (gSub (padicSubring p) (rhoP p)) (gHom (padicSubring p) (rhoP p)) with hπp
  refine ⟨pullbackSubring Vp πp V₂, pb_val _ _ _ (dv_val _ _ _ D2) D2.1 hV₂val,
    pb_dim3 _ _ _ D2.1 (dv_dim1 _ _ _ D2) hV₂dim, ?_⟩
  ext x
  constructor
  · intro hx
    have hx' : constEmbedQ x ∈ Vp := ((mem_pb _ _ _).1 hx).fst
    rw [← hcomap]; exact hx'
  · intro hx
    have hx1 : RatFunc.C x ∈ gSub (padicSubring p) (rhoP p) :=
      gconst_mem _ _ ⟨x, hx⟩
    have hx2' : RatFunc.C (RatFunc.C x) ∈ Vp := gconst_mem _ _ ⟨_, hx1⟩
    have hce : constEmbedQ x = RatFunc.C (RatFunc.C x) := by rw [hE]; rfl
    have hx2 : constEmbedQ x ∈ Vp := hce ▸ hx2'
    show constEmbedQ x ∈ pullbackSubring Vp πp V₂
    refine (mem_pb _ _ _).2 ⟨hx2, ?_⟩
    have e : πp ⟨constEmbedQ x, hx2⟩ = RatFunc.C (RatFunc.C (rhoP p ⟨x, hx⟩)) := by
      have e0 : (⟨constEmbedQ x, hx2⟩ : Vp) = ⟨RatFunc.C (RatFunc.C x), hx2'⟩ := Subtype.ext hce
      have e1 := gHom_const _ (gHom (padicSubring p) (rhoP p)) ⟨_, hx1⟩
      have e2 := gHom_const _ (rhoP p) ⟨x, hx⟩
      rw [e0, ← e2]; exact e1
    rw [e]
    set c := rhoP p ⟨x, hx⟩
    have m1 := const_mem (RatFunc (ZMod p)) (RatFunc.C c)
    have m2 := const_mem (ZMod p) c
    rw [RatFunc.algebraMap_eq_C] at m1 m2
    refine (mem_pb _ _ _).2 ⟨m1, ?_⟩
    have := rhoZ_const (RatFunc (ZMod p)) (RatFunc.C c)
    simp only [RatFunc.algebraMap_eq_C] at this
    rw [this]
    exact m2

theorem solution' :
    ((∀ {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k),
        IsValSubring V → IsResidueMap V π → IsValSubring W →
        IsValSubring (pullbackSubring V π W)) ∧
     (∀ {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k),
        IsResidueMap V π → IsValSubring W →
        HasDim1 V → HasDim1 W → HasDim2 (pullbackSubring V π W)) ∧
     (∀ {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k),
        IsResidueMap V π → IsValSubring W →
        HasDim1 V → HasDim2 W → HasDim3 (pullbackSubring V π W))) ∧
    ((∀ (F : Type*) [Field F],
        IsValSubring (valSubringAtZero F) ∧
        HasDim1 (valSubringAtZero F) ∧
        ∃ π : valSubringAtZero F →+* F, IsResidueMap (valSubringAtZero F) π) ∧
     (∀ (p : Nat) [Fact p.Prime],
        (∃ V₁ : Subring (RatFunc (RatFunc (ZMod p))),
          IsValSubring V₁ ∧ HasDim1 V₁ ∧
          ∃ π₁ : V₁ →+* RatFunc (ZMod p), IsResidueMap V₁ π₁) ∧
        (∃ V₂ : Subring (RatFunc (RatFunc (ZMod p))),
          IsValSubring V₂ ∧ HasDim2 V₂ ∧
          ∃ π₂ : V₂ →+* ZMod p, IsResidueMap V₂ π₂))) ∧
    (∀ (p : Nat) [Fact p.Prime],
      (IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
        ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀) ∧
      (∃ Vp : Subring (RatFunc (RatFunc ℚ)),
        IsValSubring Vp ∧ HasDim1 Vp ∧
        Vp.comap constEmbedQ = padicSubring p ∧
        ∃ πp : Vp →+* RatFunc (RatFunc (ZMod p)), IsResidueMap Vp πp) ∧
      (∃ V₃ : Subring (RatFunc (RatFunc ℚ)),
        IsValSubring V₃ ∧ HasDim3 V₃ ∧
        V₃.comap constEmbedQ = padicSubring p)) :=
  ⟨⟨fun V π W hV hπ hW => pb_val V π W hV hπ hW,
    fun V π W hπ _ hV hW => pb_dim2 V π W hπ hV hW,
    fun V π W hπ _ hV hW => pb_dim3 V π W hπ hV hW⟩,
   ⟨fun F _ => zero_all F, fun p _ => part2b p⟩, fun p _ => part3 p⟩

end OMA.X195w6B

theorem OMA.solution : type_of% @OMA.S_mo_243973.main := OMA.X195w6B.solution'
