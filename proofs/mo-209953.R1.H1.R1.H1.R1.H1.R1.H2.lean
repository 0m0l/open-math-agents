import OMAReductions.R_mo_209953_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Every element of order prime to `p` has a centralizer whose index is not divisible by the square
of `p`, so it centralizes a subgroup of index at most `p` in the largest normal `p`-subgroup `V`.
Its prime order `r` can be chosen to divide `p - 2`. If the index were `p`, counting the fixed
points of its conjugation action on `V` would give `p ≡ 1` modulo `r`. So the element centralizes
all of `V`. This contradicts the Hall-Higman property of `V`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_209953_R1_H1_R1_H1_R1_H1_R1_H2

open Subgroup

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
/-- An element of `K` whose order satisfies `P` lies in the normal core of `M`, when every
element of `K` whose order satisfies `P` lies in `M`. -/
theorem mem_core (K : Subgroup G) [hK : K.Normal] (M : Subgroup K) (P : ℕ → Prop)
    (h : ∀ k : K, P (orderOf (k : G)) → k ∈ M) (k : G) (hk : k ∈ K) (hkP : P (orderOf k)) :
    k ∈ (M.map K.subtype).normalCore :=
  fun g => ⟨⟨_, hK.conj_mem k hk g⟩, h _ ((congrArg P ((MulAut.conj g).orderOf_eq k)).mpr hkP), rfl⟩

theorem isPGroup_of {p : ℕ} (hp : p.Prime) (K : Subgroup G)
    (h : ∀ k ∈ K, ¬ p ∣ orderOf k → k = 1) : IsPGroup p K := by
  intro k
  obtain ⟨a, m, hm, ha⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (k : G)).ne' p hp.ne_one
  refine ⟨a, Subtype.ext ?_⟩
  change (k : G) ^ p ^ a = 1
  apply h _ (K.pow_mem k.property _)
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (ha ▸ dvd_mul_right _ _), ha,
    Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  exact hm

theorem relIndex_dvd (V C : Subgroup G) [V.Normal] : C.relIndex V ∣ C.index := by
  have h1 := relIndex_mul_relIndex (V ⊓ C) V (V ⊔ C) inf_le_left le_sup_left
  have h2 := relIndex_mul_relIndex (V ⊓ C) C (V ⊔ C) inf_le_right le_sup_right
  rw [relIndex_sup_left, inf_relIndex_left] at h1
  rw [inf_relIndex_right, ← h1, mul_comm] at h2
  rw [← mul_right_cancel₀ index_ne_zero_of_finite h2]
  exact relIndex_dvd_index_of_le le_sup_right

theorem eq_one_of_pgroup {p : ℕ} (hp : p.Prime) {H : Type} [Group H] (hH : IsPGroup p H) (x : H)
    (hx : ¬ p ∣ orderOf x) : x = 1 := by
  have := Fact.mk hp
  by_contra h
  exact hx (hH.dvd_orderOf h)

theorem hall_higman {p : ℕ} (hp : p.Prime)
    (hsolv : ∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p)
    (hD : ∀ D : Subgroup G, D.Normal → 1 < Nat.card D → p ∣ Nat.card D)
    (P : Sylow p G) :
    centralizer (((P : Subgroup G).normalCore : Subgroup G) : Set G) ≤
      (P : Subgroup G).normalCore := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let V := (P : Subgroup G).normalCore
  have hVp : IsPGroup p V := P.isPGroup'.to_le (normalCore_le _)
  by_contra hCV
  let C := centralizer (V : Set G)
  let Z := C ⊓ V
  have hZp : IsPGroup p Z := hVp.to_le inf_le_right
  obtain ⟨K, hK⟩ := (Set.toFinite {K : Subgroup G | K.Normal ∧ Z < K ∧ K ≤ C}).exists_minimal
    ⟨C, inferInstance, lt_of_le_of_ne inf_le_left fun h => hCV (inf_eq_left.mp h), le_rfl⟩
  obtain ⟨hKn, hZK, hKC⟩ := hK.prop
  obtain ⟨M, hM⟩ := (Set.toFinite {M : Subgroup K | M.Normal ∧ Z.subgroupOf K ≤ M ∧ M ≠ ⊤}).exists_maximal
    ⟨Z.subgroupOf K, inferInstance, le_rfl, fun h => hZK.not_ge (subgroupOf_eq_top.mp h)⟩
  obtain ⟨hMn, hZM, hMt⟩ := hM.prop
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hsimple : IsSimpleGroup (K ⧸ M) := by
    have := QuotientGroup.nontrivial_iff.mpr hMt
    refine ⟨fun N hN => ?_⟩
    have hle : M ≤ N.comap π := (QuotientGroup.ker_mk' M).ge.trans (π.ker_le_comap N)
    rw [← map_comap_eq_self_of_surjective hπ N]
    by_cases ht : N.comap π = ⊤
    · exact .inr (by rw [ht, map_top_of_surjective _ hπ])
    · rw [← hM.eq_of_le ⟨hN.comap π, hZM.trans hle, ht⟩ hle]
      exact .inl (QuotientGroup.map_mk'_self M)
  have hNK := (normalCore_le (M.map K.subtype)).trans (map_subtype_le M)
  have hN : (M.map K.subtype).normalCore ≤ Z := by
    by_contra h
    have he := hK.eq_of_le (y := (M.map K.subtype).normalCore) ⟨inferInstance, lt_of_le_not_ge (normal_le_normalCore.mpr
      fun z hz => ⟨⟨z, hZK.le hz⟩, hZM hz, rfl⟩) h, hNK.trans hKC⟩ hNK
    exact hMt (eq_top_iff.mpr fun k _ => by
      obtain ⟨m, hm, hmk⟩ := normalCore_le _ (he.ge k.2)
      exact (Subtype.ext hmk : m = k) ▸ hm)
  have hNZ (k : G) (hk : k ∈ K) (hc : (orderOf k).Coprime (Nat.card (K ⧸ M))) : k ∈ Z :=
    hN (mem_core K M (·.Coprime (Nat.card (K ⧸ M))) (fun k' h => (QuotientGroup.eq_one_iff k').mp
      (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h (orderOf_coe k' ▸ orderOf_map_dvd π k')
        (orderOf_dvd_natCard _)))) k hk hc)
  refine hZK.not_ge (le_inf hKC (normal_le_normalCore.mpr
    ((isPGroup_of hp K fun k hk hko => ?_).le_sylow_of_normal P)))
  by_cases hd : p ∣ Nat.card (K ⧸ M)
  · exact congrArg Subtype.val (eq_one_of_pgroup hp hZp ⟨k, hNZ k hk
      (hsolv K hKn.isSubnormal (K ⧸ M) π hπ hd ▸ ((hp.coprime_iff_not_dvd).mpr hko).symm)⟩
      (by rwa [orderOf_mk]))
  · let R : Sylow p K := default
    have hRn : normalizer (R : Set K) ≤ centralizer (R : Set K) := by
      refine fun k _ => mem_centralizer_iff.mpr fun r hr => ?_
      obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.mp R.isPGroup' ⟨r, hr⟩
      rw [orderOf_mk] at ha
      exact Subtype.ext (mem_centralizer_iff.mp (hKC k.2) r (hNZ r r.2
        (by rw [orderOf_coe, ha]; exact .pow_left a ((hp.coprime_iff_not_dvd).mpr hd))).2)
    let τ := MonoidHom.transferSylow R hRn
    have hN1 : (τ.ker.map K.subtype).normalCore = ⊥ := by
      by_contra hne
      apply MonoidHom.not_dvd_card_ker_transferSylow R hRn
      have := (hD _ inferInstance ((one_lt_card_iff_ne_bot _).mpr hne)).trans
        (card_dvd_of_le (normalCore_le _))
      rwa [card_map_of_injective K.subtype_injective] at this
    exact mem_bot.mp (hN1 ▸ mem_core K τ.ker (¬ p ∣ ·) (fun k' hk' => MonoidHom.mem_ker.mpr
      (eq_one_of_pgroup hp R.isPGroup' _ fun h => hk' (orderOf_coe k' ▸ h.trans
        (orderOf_map_dvd τ k')))) k hk hko)

end OMA.P_mo_209953_R1_H1_R1_H1_R1_H1_R1_H2

open Subgroup OMA.P_mo_209953_R1_H1_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n p hn hp hpn hnp hmax G _ _ hc hN hprimes hsq hsolv hG hcomm hz hD
  have _ : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := hmax 7 (by norm_num) (by omega)
  obtain ⟨r, hr, hr2⟩ := Nat.exists_prime_and_dvd (n := p - 2) (by omega)
  have hrle : r ≤ p - 2 := Nat.le_of_dvd (by omega) hr2
  have _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) r ((hprimes r hr).mpr (by omega))
  let P : Sylow p G := default
  let V := (P : Subgroup G).normalCore
  have hVp : IsPGroup p V := P.isPGroup'.to_le (normalCore_le _)
  let W := (centralizer {x}).subgroupOf V
  have hWdvd : W.index ∣ (conjugatesOf x).ncard := by
    have h := (congrArg index (centralizer_eq_comap_stabilizer x)).trans
      (index_comap_of_surjective _ ConjAct.toConjAct.surjective)
    rw [MulAction.index_stabilizer, ConjAct.orbit_eq_carrier_conjClasses] at h
    exact (show (conjugatesOf x).ncard = _ from h.symm) ▸ relIndex_dvd V _
  have h1 := (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, MulEquiv.orderOf_eq, hx, pow_one]) :
    IsPGroup r (zpowers (ConjAct.toConjAct x))).card_modEq_card_fixedPoints V
  have h2 : MulAction.fixedPoints (zpowers (ConjAct.toConjAct x)) V = W := Set.ext fun v =>
    ⟨fun h => mem_subgroupOf.mpr (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp
      (congrArg Subtype.val (h ⟨_, mem_zpowers _⟩) : x * v * x⁻¹ = v)).symm),
    fun h ⟨g, hg⟩ => ((zpowers_le (H := MulAction.stabilizer (ConjAct G) v)).mpr (Subtype.ext
      (mul_inv_eq_of_eq_mul (mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp h)).symm) :
        ConjAct.toConjAct x • v = v) hg :)⟩
  obtain ⟨k, hk⟩ := hVp.index W
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hVp.to_subgroup W)
  rw [h2, SetLike.coe_sort_coe, ← W.index_mul_card, hk, hj] at h1
  rcases k with _ | _ | k
  · obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.mp hVp ⟨x, hall_higman hp hsolv hD P
      (mem_centralizer_iff.mpr fun v hv => mem_centralizer_singleton_iff.mp
        (subgroupOf_eq_top.mp (index_eq_one.mp (hk.trans (pow_zero p))) hv))⟩
    rw [orderOf_mk, hx] at ha
    have := (hr.pow_eq_iff.mp ha.symm).1
    omega
  · have h3 : p ≡ 1 [MOD r] := Nat.ModEq.cancel_right_of_coprime
      (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right j) (by simpa using h1)
    exact hr.not_dvd_one ((Nat.modEq_iff_dvd' (by norm_num)).mp
      (((Nat.modEq_iff_dvd' (by omega)).mpr hr2).trans h3).symm)
  · rw [hk] at hWdvd
    exact hsq x ((pow_dvd_pow p (by omega)).trans hWdvd)
