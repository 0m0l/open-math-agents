import OMAStatements.S_mo_66327

namespace OMA.P_mo_66327

open OMA.S_mo_66327 Subgroup
noncomputable section

variable (K : Type) [Field K] {G : Type} [Group G] [Finite G]

/-- Pullback along the map to left cosets of the cyclic subgroup. -/
def pull (h : G) : ((G ⧸ zpowers h) → K) →ₗ[K] fixed K h where
  toFun f := ⟨fun x => f (x : G ⧸ zpowers h), by
    intro x j
    apply congrArg f
    symm
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact zpow_mem_zpowers h j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_fixed (h : G) : Module.finrank K (fixed K h) * orderOf h = Nat.card G := by
  have bij : Function.Bijective (pull K h) := by
    constructor
    · intro f g he
      funext c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      exact congrArg (fun u : fixed K h => u.val x) he
    · rintro ⟨f, hf⟩
      have desc : ∀ a b : G, (a : G ⧸ zpowers h) = b → f a = f b := by
        intro a b he
        obtain ⟨j, hj⟩ := QuotientGroup.eq.mp he
        change h ^ j = a⁻¹ * b at hj
        have hv := hf a j
        rw [hj, mul_inv_cancel_left] at hv
        exact hv.symm
      exact ⟨Quotient.lift f (fun a b hab => desc a b (Quotient.sound hab)), rfl⟩
  let e := LinearEquiv.ofBijective (pull K h) bij
  let _ := Fintype.ofFinite (G ⧸ zpowers h)
  rw [← e.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    ← Nat.card_zpowers, ← card_eq_card_quotient_mul_card_subgroup]

omit [Finite G] in
theorem co_eq_fixed {E : Type} [Group E] (r : E →* G) (y : E) :
    coinvariants K r y = fixed K (r y) := by
  ext f
  constructor
  · intro hf x j
    have h := congrFun (hf x) (⟨y ^ j, zpow_mem_zpowers y j⟩ : zpowers y)
    change f (x * r (y ^ j)) = f x at h
    rw [map_zpow] at h
    exact h
  · intro hf x
    funext z
    change f (x * r z) = f x
    obtain ⟨j, hj⟩ := z.property
    change y ^ j = z.val at hj
    rw [← hj, map_zpow]
    exact hf x j

omit [Finite G] in
theorem q_surjective {E : Type} [Group E] (r : E →* G) (hr : Function.Injective r) (y : E) :
    Function.Surjective (qA K r y) := by
  have inj : Function.Injective (fun z : zpowers y => r z) := hr.comp Subtype.val_injective
  exact inj.surjective_comp_right

omit [Finite G] in
/-- Conjugation fixes the unique nonidentity element of an order two kernel. -/
lemma ker_central {H : Type} [Group H] (f : G →* H) (hk : Nat.card f.ker = 2) :
    f.ker ≤ center G := by
  intro x hx
  rw [mem_center_iff]
  intro y
  by_cases e : x = 1
  · simp [e]
  have hu := (Nat.card_eq_two_iff' (1 : f.ker)).mp hk
  let w : f.ker := ⟨y * x * y⁻¹, (inferInstance : f.ker.Normal).conj_mem x hx y⟩
  have hw : w ≠ 1 := by
    intro he
    have he' : y * x * y⁻¹ = 1 := congrArg Subtype.val he
    apply e
    apply mul_left_cancel (a := y)
    simpa using mul_inv_eq_iff_eq_mul.mp he'
  have hu' : (⟨x, hx⟩ : f.ker) ≠ 1 := fun he => e (congrArg Subtype.val he)
  exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hu.unique hw hu'))

/-- A group of order six with a nontrivial cubic character is cyclic. -/
theorem six_cyclic (hG : Nat.card G = 6) (f : G →* Kˣ)
    (hcube : ∀ x, f x ^ 3 = 1) (hne : f ≠ 1) : IsCyclic G := by
  have _ : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have hprod := f.ker.card_mul_index
  rw [index_ker, hG] at hprod
  have odd : ¬ 2 ∣ Nat.card f.range := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
    have hp : x ^ 3 = 1 := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := x.property
      change x.val ^ 3 = 1
      rw [← hy]
      exact hcube y
    have hd' := orderOf_dvd_iff_pow_eq_one.mpr hp
    rw [hx] at hd'
    exact (by decide : ¬ 2 ∣ 3) hd'
  have hr : Nat.card f.range = 3 := by
    have hd : Nat.card f.range ∣ 2 * 3 := ⟨Nat.card f.ker, (mul_comm ..).trans hprod |>.symm⟩
    have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
    apply (Nat.prime_three.eq_one_or_self_of_dvd _ (hcop.dvd_of_dvd_mul_left hd)).resolve_left
    intro hone
    exact hne (MonoidHom.range_eq_bot_iff.mp (f.range.eq_bot_of_card_eq hone))
  rw [hr] at hprod
  have hk : Nat.card f.ker = 2 := by omega
  have _ : IsCyclic f.range := isCyclic_of_prime_card hr
  have _ : IsCyclic f.ker := isCyclic_of_prime_card hk
  have hz : f.rangeRestrict.ker ≤ center G := by
    rw [MonoidHom.ker_rangeRestrict]
    exact ker_central f hk
  have hm := f.rangeRestrict.isMulCommutative_of_isCyclic_of_ker_le_center hz
  let _ : CommGroup G := { ‹Group G› with mul_comm := hm.is_comm.comm }
  exact Group.isCyclic_of_coprime_card_range_card_ker f (by rw [hk, hr]; decide)

variable {K}

/-- The two stabilizing identities force h to be central and χ(h) = 1.
Descend χ to an order-six quotient to contradict noncommutativity. -/
theorem no_three (hG : Nat.card G = 18) (hn : ¬ IsMulCommutative G)
    (χ : G →* Kˣ) (h : G) (hc : orderOf χ = 3) (hh : orderOf h = 3)
    (hs : Stabilizes K χ h) : False := by
  classical
  have hz : h ∈ center G := by
    rw [mem_center_iff]
    intro x
    have p := hs.1 (fun y => if y = x * h then 1 else 0) x
    by_contra ne
    simp [Ne.symm ne, (χ x).ne_zero] at p
  have hcube (x : G) : χ x ^ 3 = 1 := by
    rw [← MonoidHom.pow_apply, ← hc, pow_orderOf_eq_one]
    rfl
  have he : χ h = 1 := by
    obtain ⟨V, _, _, _, T, a, hT⟩ := hs.2
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have htv : T v ≠ 0 := by simpa using hv
    have ht := hT v
    rw [map_smul] at ht
    have eq := smul_left_injective K htv ht
    have sq : (χ h : K) ^ 2 = 1 := by
      apply mul_right_cancel₀ a.ne_zero
      rw [one_mul]
      exact eq.symm
    have cu : (χ h : K) ^ 3 = 1 := by
      simpa using congrArg Units.val (hcube h)
    apply Units.ext
    rw [pow_succ, sq, one_mul] at cu
    exact cu
  have hle : zpowers h ≤ center G := zpowers_le.mpr hz
  have _ : (zpowers h).Normal := by
    constructor
    intro x hx y
    rw [(mem_center_iff.mp (hle hx)) y, mul_inv_cancel_right]
    exact hx
  let φ := QuotientGroup.lift (zpowers h) χ (zpowers_le.mpr (χ.mem_ker.mpr he))
  have hq := card_eq_card_quotient_mul_card_subgroup (zpowers h)
  rw [hG, Nat.card_zpowers, hh] at hq
  have qc : ∀ x, φ x ^ 3 = 1 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact hcube y
  have qn : φ ≠ 1 := by
    intro heq
    have heq' : χ = 1 := by
      ext x
      exact congrArg Units.val (DFunLike.congr_fun heq (x : G ⧸ zpowers h))
    simp [heq'] at hc
  have _ : IsCyclic (G ⧸ zpowers h) := six_cyclic K (by omega) φ qc qn
  apply hn
  apply (QuotientGroup.mk' (zpowers h)).isMulCommutative_of_isCyclic_of_ker_le_center
  rw [QuotientGroup.ker_mk']
  exact hle

end
end OMA.P_mo_66327

open OMA.P_mo_66327

theorem OMA.solution : type_of% @OMA.S_mo_66327.main := by
  intro k _ G _ _
  constructor
  · intro E _ r y
    refine ⟨co_eq_fixed k r y, ?_⟩
    rw [co_eq_fixed]
    exact dim_fixed k (r y)
  intro hG hn E S _ _ _ _ r η g hd hk hη hg hS hs
  have hr : Function.Injective r := by
    apply (MonoidHom.ker_eq_bot_iff r).mp
    exact r.ker.eq_bot_of_card_eq ((Nat.prime_three.eq_one_or_self_of_dvd _ hd).resolve_right hk)
  have even : 2 ∣ Nat.card S := by
    by_contra nod
    have three : Nat.card S = 3 := by omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := S) 3 (by rw [three])
    apply no_three hG hn (g x) (r (η x)) _ _ (hs x hx)
    · rw [orderOf_injective g hg, hx]
    · rw [orderOf_injective r hr, orderOf_injective η hη, hx]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 even
  have hηx := (orderOf_injective η hη x).trans hx
  have hrx := (orderOf_injective r hr (η x)).trans hηx
  refine ⟨x, hx, hηx, hrx, q_surjective k r hr _, ?_⟩
  rw [co_eq_fixed]
  have hdim := dim_fixed k (r (η x))
  rw [hrx, hG] at hdim
  omega
