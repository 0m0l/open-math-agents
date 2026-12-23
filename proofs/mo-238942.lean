import OMAStatements.S_mo_238942

open OMA.S_mo_238942

namespace OMA.P_mo_238942

abbrev Vec := Multiplicative (ZMod 3 × ZMod 3)
abbrev Aut := MulAut Vec
abbrev Aff := Vec ⋊[MonoidHom.id Aut] Aut

def u : Aut := AddEquiv.toMultiplicative
  { toFun := fun x => (x.1 + x.2, x.2)
    invFun := fun x => (x.1 - x.2, x.2)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by rintro ⟨x,y⟩; simp
    map_add' := by rintro ⟨x,y⟩ ⟨z,t⟩; apply Prod.ext <;> simp <;> ring }

def v : Aut := AddEquiv.toMultiplicative
  { toFun := fun x => (x.1, x.2 - x.1)
    invFun := fun x => (x.1, x.2 + x.1)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by rintro ⟨x,y⟩; simp
    map_add' := by rintro ⟨x,y⟩ ⟨z,t⟩; apply Prod.ext <;> simp <;> ring }

def e : Vec := Multiplicative.ofAdd (1, 0)
def w : Aut := (u * v)^3

lemma u3 : u ^ 3 = 1 := by
  apply MulEquiv.ext
  exact (show ∀ x : Vec, (u ^ 3) x = x from by decide)

lemma v3 : v ^ 3 = 1 := by
  apply MulEquiv.ext
  exact (show ∀ x : Vec, (v ^ 3) x = x from by decide)

lemma w2 : w ^ 2 = 1 := by
  apply MulEquiv.ext
  exact (show ∀ x : Vec, (w ^ 2) x = x from by decide)

lemma we : w e ≠ e := by decide

lemma orbit (x : Vec) : x = 1 ∨ ∃ a : Aut, a e = x := by
  have h : ∀ x : Vec, x = 1 ∨ x = e ∨ x = v e ∨ x = (v^2) e ∨
      x = (u*v*u) e ∨ x = w e ∨ x = (w*v) e ∨ x = (w*v^2) e ∨
      x = (w*(u*v*u)) e := by decide
  rcases h x with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨1,h.symm⟩
  · exact Or.inr ⟨v,h.symm⟩
  · exact Or.inr ⟨v^2,h.symm⟩
  · exact Or.inr ⟨u*v*u,h.symm⟩
  · exact Or.inr ⟨w,h.symm⟩
  · exact Or.inr ⟨w*v,h.symm⟩
  · exact Or.inr ⟨w*v^2,h.symm⟩
  · exact Or.inr ⟨w*(u*v*u),h.symm⟩

abbrev i : Vec →* Aff := SemidirectProduct.inl
abbrev j : Aut →* Aff := SemidirectProduct.inr
abbrev H : Subgroup Aff := i.range

instance : H.Normal := by
  change (SemidirectProduct.inl (φ := MonoidHom.id Aut)).range.Normal
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

lemma hcard : Nat.card H = 9 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (f := i) SemidirectProduct.inl_injective).toEquiv]
  change Nat.card Vec = 9
  rw [Nat.card_eq_fintype_card]
  decide

lemma chief (K : Subgroup Aff) (hK : K.Normal) (hle : K ≤ H) :
    K = ⊥ ∨ K = H := by
  classical
  by_cases hb : K = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  obtain ⟨y, hy⟩ := hle x.property
  have hyne : y ≠ 1 := by
    intro h
    apply hx
    apply Subtype.ext
    simpa [h] using hy.symm
  obtain ⟨a, ha⟩ := (orbit y).resolve_left hyne
  have conjmem (b : Aut) (z : Vec) (hz : i z ∈ K) : i (b z) ∈ K := by
    have eq : i (b z) = j b * i z * (j b)⁻¹ := by
      simpa only [MonoidHom.id_apply, map_inv] using SemidirectProduct.inl_aut (φ := MonoidHom.id Aut) b z
    rw [eq]
    exact hK.conj_mem _ hz (j b)
  have he : i e ∈ K := by
    have ht := conjmem a⁻¹ y (hy ▸ x.property)
    rw [← ha] at ht
    simpa using ht
  apply le_antisymm hle
  rintro _ ⟨z, rfl⟩
  rcases orbit z with h | ⟨b,h⟩
  · simp [h]
  · rw [← h]
    exact conjmem b e he

lemma order_two_dvd {A : Type} [Group A] (x : A) (hx : x^2 = 1) (hn : x ≠ 1) :
    2 ∣ Nat.card A := by
  have h := orderOf_dvd_iff_pow_eq_one.mpr hx
  have ho : orderOf x = 2 := by
    have hp := Nat.dvd_prime Nat.prime_two |>.mp h
    rcases hp with hp | hp
    · exact (hn (orderOf_eq_one_iff.mp hp)).elim
    · exact hp
  exact ho ▸ orderOf_dvd_natCard x

lemma not_nil (C : Subgroup Aff) [C.Normal] (hc : j w ∉ C) :
    ¬ HasNormalTwoComplement (Aff ⧸ C) := by
  rintro ⟨K,hK,ho,hp⟩
  letI := hK
  let f : Aut →* Aff ⧸ C := (QuotientGroup.mk' C).comp j
  let g : Aut →* (Aff ⧸ C) ⧸ K := (QuotientGroup.mk' K).comp f
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm (a : Aut) (ha : a^3 = 1) : f a ∈ K := by
    apply (QuotientGroup.eq_one_iff (f a)).mp
    change g a = 1
    by_contra hn
    have h₂ := hp.dvd_orderOf hn
    have h₃ : orderOf (g a) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, ha, map_one])
    have hd := dvd_trans h₂ h₃
    norm_num at hd
  have hw : f w ∈ K := by
    rw [w, map_pow, map_mul]
    exact K.pow_mem (K.mul_mem (hm u u3) (hm v v3)) _
  apply ho
  refine order_two_dvd (⟨f w,hw⟩ : K) ?_ ?_
  · apply Subtype.ext
    change (f w)^2 = 1
    rw [← map_pow, w2, map_one]
  · intro hn
    apply hc
    apply (QuotientGroup.eq_one_iff (j w)).mp
    exact congrArg Subtype.val hn

end OMA.P_mo_238942

open OMA.P_mo_238942

theorem OMA.solution : type_of% @OMA.S_mo_238942.main := by
  haveI : Finite Aut := Finite.of_injective (fun a : Aut => (a : Vec → Vec)) DFunLike.coe_injective
  haveI : Finite Aff := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have he : e ≠ 1 := by decide
  have hw : w ≠ 1 := by
    intro h
    apply we
    rw [h, MulAut.one_apply]
  refine ⟨Aff, inferInstance, inferInstance, ?_, H, inferInstance, ?_, ?_, chief, 3, by decide, ?_, inferInstance, ?_⟩
  · apply order_two_dvd (j w)
    · rw [← map_pow, w2, map_one]
    · exact fun h => hw (SemidirectProduct.inr_injective (h.trans j.map_one.symm))
  · rw [hcard]; decide
  · intro h
    have : i e ∈ H := ⟨e,rfl⟩
    rw [h, Subgroup.mem_bot] at this
    exact he (SemidirectProduct.inl_injective (this.trans i.map_one.symm))
  · rw [hcard]; decide
  · apply not_nil
    intro hc
    have hh := Subgroup.mem_centralizer_iff.mp hc (i e) (show i e ∈ H from ⟨e,rfl⟩)
    have eq := congrArg SemidirectProduct.left hh
    apply we
    simpa [i,j] using eq.symm
