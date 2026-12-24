import OMAReductions.R_mo_209953_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Every element of order prime to `p` has a centralizer whose index is not divisible by the square
of `p`, so it centralizes a subgroup of index at most `p` in the largest normal `p`-subgroup `V`.
Its prime order `r` can be chosen to divide `p - 2`. Then `r` does not divide `p - 1`, and the
element centralizes all of `V`. This contradicts the Hall-Higman property of `V`.
-/

-- Credit: @bigdegenenergy

open Subgroup

namespace OMA.P_mo_209953_R1_H1_R1_H1_R1_H1_R1_H2

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem closure_le_map (K : Subgroup G) (M : Subgroup K) (Q : G → Prop)
    (hQ : ∀ g a : G, Q a → Q (g * a * g⁻¹)) [K.Normal] (h : ∀ k : K, Q k → k ∈ M) :
    normalClosure {g : G | g ∈ K ∧ Q g} ≤ M.map K.subtype := by
  rw [normalClosure, closure_le]
  intro x hx
  obtain ⟨a, ⟨haK, haQ⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  exact ⟨⟨g * a * g⁻¹, (inferInstance : K.Normal).conj_mem a haK g⟩, h _ (hQ g a haQ), rfl⟩

theorem core (Z K : Subgroup G) [Z.Normal] [K.Normal]
    (hmin : ∀ L : Subgroup G, L.Normal → Z < L → L ≤ K → L = K) (hZK : Z ≤ K)
    (M : Subgroup K) (hZM : Z.subgroupOf K ≤ M) (hM : M ≠ ⊤) (Q : G → Prop)
    (hQ : ∀ g a : G, Q a → Q (g * a * g⁻¹)) (h : ∀ k : K, Q k → k ∈ M) :
    ∀ k ∈ K, Q k → k ∈ Z := by
  have h1 := closure_le_map K M Q hQ h
  have h2 : Z ≤ M.map K.subtype := fun z hz => ⟨⟨z, hZK hz⟩, hZM hz, rfl⟩
  have h3 : normalClosure {g : G | g ∈ K ∧ Q g} ⊔ Z ≤ M.map K.subtype := sup_le h1 h2
  have h4 : normalClosure {g : G | g ∈ K ∧ Q g} ⊔ Z = Z := by
    by_contra hne
    have he := hmin _ inferInstance (lt_of_le_of_ne le_sup_right (Ne.symm hne))
      (h3.trans (map_subtype_le M))
    apply hM
    rw [eq_top_iff]
    intro k _
    obtain ⟨m, hm, hmk⟩ := h3 (he.ge k.property)
    have : m = k := Subtype.ext hmk
    exact this ▸ hm
  intro k hk hkQ
  rw [← h4]
  exact mem_sup_left (subset_normalClosure ⟨hk, hkQ⟩)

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
  have h3 : V.relIndex C ≠ 0 := index_ne_zero_of_finite
  rw [← Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h3) h2]
  exact relIndex_dvd_index_of_le le_sup_right

omit [Finite G] in
theorem order_conj (g a : G) : orderOf (g * a * g⁻¹) = orderOf a :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective a

theorem eq_one_of_pgroup {p : ℕ} (hp : p.Prime) {H : Type} [Group H] (hH : IsPGroup p H) (x : H)
    (hx : ¬ p ∣ orderOf x) : x = 1 := by
  obtain ⟨k, hk⟩ := hH x
  have h1 := orderOf_dvd_of_pow_eq_one hk
  have h2 : Nat.Coprime (orderOf x) (p ^ k) :=
    (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx)).symm
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h2 dvd_rfl h1)

theorem hall_higman {p : ℕ} (hp : p.Prime)
    (hsolv : ∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p)
    (hD : ∀ D : Subgroup G, D.Normal → 1 < Nat.card D → p ∣ Nat.card D)
    (P : Sylow p G) :
    centralizer (((P : Subgroup G).normalCore : Subgroup G) : Set G) ≤
      (P : Subgroup G).normalCore := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  set V := (P : Subgroup G).normalCore with hV
  have hVp : IsPGroup p V := P.isPGroup'.to_le (normalCore_le _)
  have hVmax : ∀ K : Subgroup G, K.Normal → IsPGroup p K → K ≤ V := by
    intro K hK hKp
    obtain ⟨Q, hQ⟩ := hKp.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q P
    apply normal_le_normalCore.mpr
    intro k hk
    have h1 := hQ (hK.conj_mem k hk g⁻¹)
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simpa [MulAut.smul_def] using h1
  by_contra hCV
  let C := centralizer (V : Set G)
  let Z := C ⊓ V
  have hZp : IsPGroup p Z := hVp.to_le inf_le_right
  have hZC : Z < C := lt_of_le_of_ne inf_le_left fun h => hCV (inf_eq_left.mp h)
  obtain ⟨K, ⟨hKn, hZK, hKC⟩, hKmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {K | K.Normal ∧ Z < K ∧ K ≤ C} ⟨C, inferInstance, hZC, le_rfl⟩
  have hmin : ∀ L : Subgroup G, L.Normal → Z < L → L ≤ K → L = K := by
    intro L hL h1 h2
    by_contra hne
    exact hKmin L ⟨hL, h1, h2.trans hKC⟩ (lt_of_le_of_ne h2 hne)
  -- `K` is not a `p`-group
  have hKnp : ¬ IsPGroup p K := fun h =>
    hZK.not_ge (le_inf hKC (hVmax K hKn h))
  have hZKtop : Z.subgroupOf K ≠ ⊤ := fun h => hZK.not_ge (subgroupOf_eq_top.mp h)
  obtain ⟨M, ⟨hMn, hZM, hMt⟩, hMmax⟩ := (wellFounded_gt (α := Subgroup K)).has_min
    {M | M.Normal ∧ Z.subgroupOf K ≤ M ∧ M ≠ ⊤} ⟨Z.subgroupOf K, inferInstance, le_rfl, hZKtop⟩
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hker (k : K) : π k = 1 ↔ k ∈ M := QuotientGroup.eq_one_iff k
  have hsimple : IsSimpleGroup (K ⧸ M) := by
    have hnt : Nontrivial (K ⧸ M) := by
      obtain ⟨k, hk⟩ : ∃ k, k ∉ M := by
        by_contra! h
        exact hMt (eq_top_iff.mpr fun k _ => h k)
      exact ⟨π k, 1, fun h => hk ((hker k).mp h)⟩
    refine ⟨fun N hN => ?_⟩
    have hle : M ≤ N.comap π := fun m hm => by
      rw [mem_comap, (hker m).mpr hm]; exact N.one_mem
    by_cases ht : N.comap π = ⊤
    · right
      rw [← map_comap_eq_self_of_surjective hπ N, ht, map_top_of_surjective _ hπ]
    · left
      have he : M = N.comap π := by
        by_contra hne
        exact hMmax _ ⟨hN.comap π, hZM.trans hle, ht⟩ (lt_of_le_of_ne hle hne)
      rw [eq_bot_iff]
      intro s hs
      obtain ⟨k, rfl⟩ := hπ s
      exact (hker k).mpr (he ▸ hs)
  by_cases hd : p ∣ Nat.card (K ⧸ M)
  · have hcard := hsolv K hKn.isSubnormal (K ⧸ M) π hπ hd
    apply hKnp
    apply isPGroup_of hp
    intro k hk hko
    have hkZ := core Z K hmin hZK.le M hZM hMt (fun g => ¬ p ∣ orderOf g)
      (fun g a h => by rwa [order_conj]) (fun k hk => by
        rw [← hker]
        apply orderOf_eq_one_iff.mp
        have h1 : orderOf (π k) ∣ p := hcard ▸ orderOf_dvd_natCard (π k)
        apply ((Nat.dvd_prime hp).mp h1).resolve_right
        intro h2
        apply hk
        rw [Subgroup.orderOf_coe]
        exact h2 ▸ orderOf_map_dvd π k) k hk hko
    have := eq_one_of_pgroup hp hZp ⟨k, hkZ⟩ (by rwa [← Subgroup.orderOf_coe])
    exact congrArg Subtype.val this
  · have hpZ := core Z K hmin hZK.le M hZM hMt (fun g => ∃ a, g ^ p ^ a = 1)
      (fun g a ⟨b, hb⟩ => ⟨b, by rw [conj_pow, hb]; simp⟩) (fun k ⟨a, ha⟩ => by
        rw [← hker]
        apply orderOf_eq_one_iff.mp
        have h1 : orderOf (π k) ∣ p ^ a := by
          apply orderOf_dvd_of_pow_eq_one
          rw [← map_pow, show k ^ p ^ a = 1 from Subtype.ext ha, map_one]
        obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp h1
        have h2 := orderOf_dvd_natCard (π k)
        rcases b with _ | b
        · simpa using hb
        · exact absurd ((hb ▸ dvd_pow_self p (Nat.succ_ne_zero b)).trans h2) hd)
    let R : Sylow p K := default
    have hRc : ∀ r ∈ R, ∀ k : K, r * k = k * r := by
      intro r hr k
      obtain ⟨a, ha⟩ := R.isPGroup' ⟨r, hr⟩
      have h1 : (r : G) ∈ Z := hpZ r r.property ⟨a, by
        have := congrArg (fun x : R => ((x : K) : G)) ha
        simpa using this⟩
      exact Subtype.ext (mem_centralizer_iff.mp (hKC k.property) r h1.2)
    have hRn : normalizer ((R : Subgroup K) : Set K) ≤ centralizer ((R : Subgroup K) : Set K) :=
      fun k _ => mem_centralizer_iff.mpr fun r hr => hRc r hr k
    let τ := MonoidHom.transferSylow R hRn
    have hτ : ¬ p ∣ Nat.card τ.ker := MonoidHom.not_dvd_card_ker_transferSylow R hRn
    let D := normalClosure {g : G | g ∈ K ∧ ¬ p ∣ orderOf g}
    have hDle : D ≤ τ.ker.map K.subtype :=
      closure_le_map K τ.ker (fun g => ¬ p ∣ orderOf g)
        (fun g a h => by rwa [order_conj]) (fun k hk => by
          rw [MonoidHom.mem_ker]
          apply eq_one_of_pgroup hp R.isPGroup'
          intro h
          apply hk
          rw [Subgroup.orderOf_coe]
          exact h.trans (orderOf_map_dvd τ k))
    have hDp : ¬ p ∣ Nat.card D := fun h => hτ (by
      have := h.trans (card_dvd_of_le hDle)
      rwa [card_map_of_injective K.subtype_injective] at this)
    have hD1 : D = ⊥ := by
      by_contra hne
      exact hDp (hD D inferInstance (one_lt_card_iff_ne_bot D |>.mpr hne))
    apply hKnp
    apply isPGroup_of hp
    intro k hk hko
    have : k ∈ D := subset_normalClosure ⟨hk, hko⟩
    rwa [hD1, mem_bot] at this

/-- An automorphism of prime order `r ∤ p - 1` of a `p`-group which fixes a subgroup of index
dividing `p` is trivial. -/
theorem auto_trivial {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p)
    (hr1 : ¬ r ∣ p - 1) {V : Type} [Group V] [Finite V] (hV : IsPGroup p V) (W : Subgroup V)
    (hW : W.index = p) (s : V →* V) (hs : ∀ v, s^[r] v = v) (hfix : ∀ w ∈ W, s w = w) :
    ∀ v, s v = v := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hWn : W.Normal := by
    apply normal_of_index_eq_minFac_card
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hV
    have hk0 : k ≠ 0 := by
      rintro rfl
      have := W.index_dvd_card
      rw [hW, hk, pow_zero] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [hW, hk, hp.pow_minFac hk0]
  have hcard : Nat.card (V ⧸ W) = p := hW
  have hcyc : IsCyclic (V ⧸ W) := isCyclic_of_prime_card hcard
  let σ : V ⧸ W →* V ⧸ W := QuotientGroup.map W W s fun w hw => by
    rw [mem_comap, hfix w hw]; exact hw
  have hσ (v : V) : σ v = (s v : V ⧸ W) := rfl
  obtain ⟨m, hm⟩ := σ.map_cyclic
  have hiter (j : ℕ) (v : V) : ((s^[j] v : V) : V ⧸ W) = (v : V ⧸ W) ^ (m ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ← hσ, hm, ih, ← zpow_mul, pow_succ]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := V ⧸ W)
  have hgo : orderOf g = p := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  obtain ⟨v0, rfl⟩ := QuotientGroup.mk_surjective g
  have hmr : (m : ZMod p) ^ r = 1 := by
    have h1 := hiter r v0
    rw [hs] at h1
    have h2 : ((v0 : V ⧸ W)) ^ (m ^ r - 1) = 1 := by
      rw [zpow_sub, ← h1, zpow_one, mul_inv_cancel]
    have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
    rw [hgo] at h3
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h3
    push_cast at h4
    exact sub_eq_zero.mp h4
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne_zero] at hmr
    exact zero_ne_one hmr
  have hm1 : (m : ZMod p) = 1 := by
    have h1 := orderOf_dvd_of_pow_eq_one hmr
    have h2 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hm0)
    apply orderOf_eq_one_iff.mp
    apply ((Nat.dvd_prime hr).mp h1).resolve_right
    intro h
    exact hr1 (h ▸ h2)
  have hσ1 (v : V) : ((s v : V) : V ⧸ W) = v := by
    rw [← hσ, hm]
    have h1 : (p : ℤ) ∣ m - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hm1, sub_self]
    have h2 : ((v : V ⧸ W)) ^ (m - 1) = 1 := by
      apply orderOf_dvd_iff_zpow_eq_one.mp
      exact (Int.natCast_dvd_natCast.mpr (hcard ▸ orderOf_dvd_natCard (v : V ⧸ W))).trans h1
    rwa [zpow_sub, zpow_one, mul_inv_eq_one] at h2
  intro v
  have hw : v⁻¹ * s v ∈ W := QuotientGroup.eq.mp (hσ1 v).symm
  set w := v⁻¹ * s v with hwdef
  have hsv : s v = v * w := by rw [hwdef, mul_inv_cancel_left]
  have hj (j : ℕ) : s^[j] v = v * w ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hfix w hw, hsv, mul_assoc,
        ← pow_succ']
  have hwr : w ^ r = 1 := by
    have := hj r
    rw [hs] at this
    exact (mul_eq_left.mp this.symm)
  have hw1 : w = 1 := by
    apply eq_one_of_pgroup hp hV
    intro h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (h.trans (orderOf_dvd_of_pow_eq_one hwr))).symm
  rw [hsv, hw1, mul_one]

end OMA.P_mo_209953_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_mo_209953_R1_H1_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n p hn hp hpn hnp hmax G _ _ hc hN hprimes hsq hsolv hG hcomm hz hD
  have _ : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := hmax 7 (by norm_num) (by omega)
  obtain ⟨r, hr, hr2⟩ := Nat.exists_prime_and_dvd (n := p - 2) (by omega)
  have hrle : r ≤ p - 2 := Nat.le_of_dvd (by omega) hr2
  have hr1 : ¬ r ∣ p - 1 := by
    intro h
    have h3 := Nat.dvd_sub h hr2
    rw [show p - 1 - (p - 2) = 1 by omega] at h3
    exact hr.one_lt.ne' (Nat.dvd_one.mp h3)
  have _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) r ((hprimes r hr).mpr (by omega))
  let P : Sylow p G := default
  let V := (P : Subgroup G).normalCore
  have hVp : IsPGroup p V := P.isPGroup'.to_le (normalCore_le _)
  have hidx : (conjugatesOf x).ncard = (centralizer {x}).index := by
    have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
      ConjAct.orbit_eq_carrier_conjClasses x
    have h := MulAction.index_stabilizer (ConjAct G) x
    rw [he] at h
    have h2 := Subgroup.nat_card_centralizer_nat_card_stabilizer x
    have h3 := (centralizer {x}).index_mul_card
    have h4 := (MulAction.stabilizer (ConjAct G) x).index_mul_card
    rw [← h]
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer {x}))
    rw [h3, h2, h4]
    rfl
  let W := (centralizer {x}).subgroupOf V
  have hWdvd : W.index ∣ (conjugatesOf x).ncard := by
    rw [hidx]
    exact relIndex_dvd V (centralizer {x})
  let s : V →* V := (MulAut.conjNormal x : MulAut V).toMonoidHom
  have hs (v : V) : ((s v : V) : G) = x * v * x⁻¹ := MulAut.conjNormal_apply x v
  have hfix : ∀ w ∈ W, s w = w := by
    intro w hw
    apply Subtype.ext
    rw [hs]
    have h1 : (w : G) * x = x * w := mem_centralizer_singleton_iff.mp hw
    rw [← h1, mul_inv_cancel_right]
  have hsr : ∀ v, s^[r] v = v := by
    have hj (j : ℕ) (v : V) : ((s^[j] v : V) : G) = x ^ j * v * (x ^ j)⁻¹ := by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', hs, ih, pow_succ']; group
    intro v
    apply Subtype.ext
    rw [hj, ← hx, pow_orderOf_eq_one]
    simp
  have htriv : ∀ v, s v = v := by
    obtain ⟨k, hk⟩ := hVp.index W
    have hk2 : k < 2 := by
      by_contra! h
      exact hsq x ((pow_dvd_pow p h).trans (hk ▸ hWdvd))
    interval_cases k
    · intro v
      apply hfix
      have hW1 : W = ⊤ := index_eq_one.mp (hk.trans (pow_zero p))
      rw [hW1]
      exact mem_top v
    · exact auto_trivial hp hr (by omega) hr1 hVp W (by simpa using hk) s hsr hfix
  have hxC : x ∈ centralizer (V : Set G) := by
    rw [mem_centralizer_iff]
    intro v hv
    have h1 := congrArg Subtype.val (htriv ⟨v, hv⟩)
    rw [hs] at h1
    exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  have hxV : x ∈ V := hall_higman hp hsolv hD P hxC
  have h1 := eq_one_of_pgroup hp hVp ⟨x, hxV⟩ (by
    rw [← Subgroup.orderOf_coe]
    change ¬ p ∣ orderOf x
    rw [hx]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    omega)
  have h2 : x = 1 := congrArg Subtype.val h1
  rw [h2, orderOf_one] at hx
  exact hr.one_lt.ne hx
