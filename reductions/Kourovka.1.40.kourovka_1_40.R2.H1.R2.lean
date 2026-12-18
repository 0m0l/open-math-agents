import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R2

-- Credit: @Wineondili
-- uses note #142999
/-!
# Maximal quotients for a marked pair in a product of normal Engel groups

The binomial and abelian-layer lemmas and the three-generator localization use
@witeg4's R2.H1.R1 (Apache-2.0). The commutator map and surjective-image lemmas
come from the parent R2. The maximal-quotient construction preserves the marked
pair, forces a faithful action on the overlap, and yields the two tests below.
-/

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R2

open Kourovka.«1.40» Subgroup
open scoped commutatorElement

section CentralLayer
variable {M : Type*} [AddCommGroup M]

/-- Elementwise binomial bound. Neither operator needs a global nilpotence bound. -/
theorem add_kills (A B : Module.End ℤ M) (hc : Commute A B) (x : M) (m n : ℕ)
    (ha : (A^m) x = 0) (hb : (B^n) x = 0) : ((A+B)^(m+n)) x = 0 := by
  rw [hc.add_pow', LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hs : i+j=m+n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hz : ((A^i)*(B^j)) x=0 := by
    by_cases h : n ≤ j
    · rw [Module.End.mul_apply, Module.End.pow_map_zero_of_le h hb, map_zero]
    · rw [((hc.pow_left i).pow_right j).eq, Module.End.mul_apply,
        Module.End.pow_map_zero_of_le (by omega : m ≤ i) ha, map_zero]
  simp only [LinearMap.smul_apply, hz, smul_zero]

theorem product_unipotent (S T : Module.End ℤ M) (hc : Commute S T) (x : M) (m n : ℕ)
    (hs : ((1-S)^m) x = 0) (ht : ((1-T)^n) x = 0) :
    ((1-S*T)^(m+n)) x = 0 := by
  have hst : Commute S (1-T) := (Commute.one_right _).sub_right hc
  have h₁ : Commute (1-S) S := (Commute.one_left _).sub_left (Commute.refl _)
  have h₂ : Commute (1-S) (1-T) := (Commute.one_left _).sub_left hst
  have hkill : ((S*(1-T))^n) x = 0 := by
    rw [hst.mul_pow, Module.End.mul_apply, ht, map_zero]
  have e : 1-S*T = (1-S)+S*(1-T) := by noncomm_ring
  rw [e]
  exact add_kills _ _ (h₁.mul_right h₂) _ _ _ hs hkill

open scoped IsMulCommutative
variable {G : Type*} [Group G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]

/-- On an abelian normal layer centralized by [h,k], ambient Engel elements h and k
have an Engel product on every element of the layer. -/
theorem kills_on_layer {h k : G} (hh : IsEngelElement h) (hk : IsEngelElement k)
    (hc : ⁅h,k⁆ ∈ centralizer (A : Set G)) (x : A) :
    ∃ n, engelCommutator (x:G) (h*k) n = 1 := by
  let conjOp (y : G) : Module.End ℤ (Additive A) :=
    ((MulAut.conjNormal (H := A) y).toMonoidHom.toAdditive).toIntLinearMap
  have act_mul (h k : G) : conjOp (h*k) = conjOp h * conjOp k := by
    apply LinearMap.ext
    intro x
    change MulAut.conjNormal (H := A) (h*k) x.toMul = _
    rw [map_mul]
    rfl

  have iteration (y : G) (x : Additive A) (n : ℕ) :
      (((((1-conjOp y)^n) x).toMul : A) : G) = engelCommutator (x.toMul:G) y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      let z := ((1-conjOp y)^n) x
      change (z.toMul : G) / (y * (z.toMul : G) * y⁻¹) = _
      change (z.toMul : G) = _ at ih
      rw [ih]
      simp [engelCommutator, commutatorElement_def, div_eq_mul_inv, mul_assoc]

  have act_commute {h k : G} (hc : ⁅h,k⁆ ∈ centralizer (A : Set G)) :
      Commute (conjOp h) (conjOp k) := by
    have tr : MulAut.conjNormal (H := A) ⁅h,k⁆ = 1 := by
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change ⁅h,k⁆ * (a:G) * ⁅h,k⁆⁻¹ = a
      rw [← mem_centralizer_iff.mp hc a a.property]
      simp only [mul_assoc,mul_inv_cancel,mul_one]
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at tr
    change conjOp h * conjOp k = conjOp k * conjOp h
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : MulAut A => f x.toMul) tr

  let z : Additive A := Additive.ofMul x
  have lift (y : G) (hy : IsEngelElement y) : ∃ n : ℕ, ((1-conjOp y)^n) z = 0 := by
    obtain ⟨n,hn⟩ := hy x
    refine ⟨n, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (iteration y z n).trans hn
  obtain ⟨m,hm⟩ := lift h hh
  obtain ⟨n,hn⟩ := lift k hk
  have kill := product_unipotent _ _ (act_commute hc) z m n hm hn
  rw [← act_mul] at kill
  refine ⟨m+n, (iteration (h*k) z (m+n)).symm.trans ?_⟩
  rw [kill]
  rfl
end CentralLayer

/-- Test the action only on the least nontrivial normal subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K M : Subgroup G) [H.Normal] [K.Normal] [M.Normal],
    IsEngelGroup H → IsEngelGroup K → M ≠ ⊥ → M ≤ H ⊓ K →
    (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → M ≤ L) →
    centralizer ((H ⊓ K : Subgroup G) : Set G) = ⊥ →
    ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K, closure ({h, k, z} : Set G) = ⊤ →
    ∀ a ∈ M, ∃ n, engelCommutator a (h * k) n = 1

/-- In the separating case, seek a uniform depth in the canonical quotients
by normal closures of the iterates. Each quotient already has its own depth. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal],
    IsEngelGroup H → IsEngelGroup K →
    centralizer ((H ⊓ K : Subgroup G) : Set G) = ⊥ →
    ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K, closure ({h, k, z} : Set G) = ⊤ →
    (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → ∃ n, engelCommutator z (h * k) n ∈ L) →
    (⨅ n : ℕ, normalClosure ({engelCommutator z (h * k) n} : Set G)) = ⊥ →
    ∃ r, ∀ n : ℕ, engelCommutator z (h * k) r ∈
      normalClosure ({engelCommutator z (h * k) n} : Set G)

variable {G : Type*} [Group G]

open OMA.R_Kourovka_1_40_kourovka_1_40_R2 (engel_map engel_of_surj)

private theorem iterate_add (x y : G) (m n : ℕ) :
    engelCommutator x y (m + n) = engelCommutator (engelCommutator x y m) y n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v => ⁅v, y⁆) ih

private theorem iterate_mem (N : Subgroup G) [N.Normal] {x : G} (hx : x ∈ N) (y : G) :
    ∀ n, engelCommutator x y n ∈ N
  | 0 => hx
  | n + 1 => (commutator_le_left N (⊤ : Subgroup G))
      (commutator_mem_commutator (iterate_mem N hx y n) (mem_top y))

private theorem factor_element (H : Subgroup G) [H.Normal] (eH : IsEngelGroup H)
    {h : G} (hh : h ∈ H) : IsEngelElement h := by
  intro x
  have inside : ⁅x, h⁆ ∈ H := (commutator_le_right (⊤ : Subgroup G) H)
    (commutator_mem_commutator (mem_top x) hh)
  obtain ⟨n, hn⟩ := eH ⟨h, hh⟩ ⟨⁅x, h⁆, inside⟩
  exact ⟨1 + n, by rw [iterate_add]; exact (engel_map H.subtype ⟨⁅x, h⁆, inside⟩
    ⟨h, hh⟩ n).symm.trans (by rw [hn, map_one])⟩

private theorem enter_factor (H K : Subgroup G) [K.Normal] (eH : IsEngelGroup H)
    (full : H ⊔ K = ⊤) (x y : G) : ∃ n, engelCommutator x y n ∈ K := by
  let q := QuotientGroup.mk' K
  have onto : Function.Surjective (q.comp H.subtype) := by
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨h, hh, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
      (show g ∈ H ⊔ K by rw [full]; exact mem_top g)
    have kill : q k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    refine ⟨⟨h, hh⟩, ?_⟩
    change q h = q (h * k)
    rw [map_mul, kill, mul_one]
  obtain ⟨n, hn⟩ := engel_of_surj (q.comp H.subtype) onto eH (q y) (q x)
  exact ⟨n, (QuotientGroup.eq_one_iff _).mp ((engel_map q x y n).trans hn)⟩

private theorem enter_overlap (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) (full : H ⊔ K = ⊤) (x y : G) :
    ∃ m, engelCommutator x y m ∈ H ⊓ K := by
  obtain ⟨i, hi⟩ := enter_factor H K eH full x y
  obtain ⟨j, hj⟩ := enter_factor K H eK (sup_comm K H ▸ full) x y
  refine ⟨i + j, ?_, ?_⟩
  · rw [Nat.add_comm, iterate_add]
    exact iterate_mem H hj y i
  · rw [iterate_add]
    exact iterate_mem K hi y j

/-- Pick a quotient in which the entire marked sequence survives and each
nontrivial normal subgroup captures at least one term. -/
theorem maximal_avoiding (f : ℕ → G) (hne : ∀ n, f n ≠ 1) :
    ∃ (N : Subgroup G) (_ : N.Normal), (∀ n, f n ∉ N) ∧
      ∀ L : Subgroup (G ⧸ N), L.Normal → L ≠ ⊥ →
        ∃ n, QuotientGroup.mk' N (f n) ∈ L := by
  classical
  let S : Set (Subgroup G) := {L | L.Normal ∧ ∀ n, f n ∉ L}
  have base : (⊥ : Subgroup G) ∈ S := ⟨inferInstance, fun n h => hne n (mem_bot.mp h)⟩
  obtain ⟨N, _, hN⟩ := zorn_le_nonempty₀ S (fun c hc hchain t ht => by
    refine ⟨sSup c, ⟨sSup_normal c (fun L hL => (hc hL).1), ?_⟩,
      fun L hL => le_sSup hL⟩
    intro n hn
    obtain ⟨L, hL, hmem⟩ := (mem_sSup_of_directedOn ⟨t, ht⟩ hchain.directedOn).mp hn
    exact (hc hL).2 n hmem) ⊥ base
  have : N.Normal := hN.1.1
  refine ⟨N, inferInstance, hN.1.2, ?_⟩
  intro L hL nontrivial
  by_contra! avoids
  let q := QuotientGroup.mk' N
  have le : N ≤ L.comap q := by
    simpa only [QuotientGroup.ker_mk'] using (MonoidHom.ker_le_comap (QuotientGroup.mk' N) L)
  have good : L.comap q ∈ S := ⟨inferInstance, avoids⟩
  have eqN : L.comap q = N := le_antisymm (hN.2 good le) le
  apply nontrivial
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) L,
    eqN, QuotientGroup.map_mk'_self]

/-- Every element in the center of the overlap terminates against a mixed product. -/
theorem kills_center_of_overlap (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) {h k z : G}
    (hh : h ∈ H) (hk : k ∈ K) (hz : z ∈ H ⊓ K)
    (hc : z ∈ centralizer ((H ⊓ K : Subgroup G) : Set G)) :
    ∃ n, engelCommutator z (h * k) n = 1 := by
  let I := H ⊓ K
  let A := I ⊓ centralizer (I : Set G)
  have : IsMulCommutative A := IsMulCommutative.of_setLike_mul_comm
    (fun a ha b hb => (mem_centralizer_iff.mp ha.2 b hb.1).symm)
  have comm : ⁅h, k⁆ ∈ I := (commutator_le_inf H K) (commutator_mem_commutator hh hk)
  have fixes : ⁅h, k⁆ ∈ centralizer (A : Set G) := by
    apply mem_centralizer_iff.mpr
    intro a ha
    exact (mem_centralizer_iff.mp ha.2 _ comm).symm
  exact kills_on_layer A (factor_element H eH hh) (factor_element K eK hk)
    fixes ⟨z, hz, hc⟩

/-- The conjugation action on the intersection detects the Engel property
of a product of normal Engel factors. The implication from right to left
allows arbitrary kernels of this action. -/
theorem engel_iff_quotient_centralizer (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) (full : H ⊔ K = ⊤) :
    IsEngelGroup G ↔ IsEngelGroup (G ⧸ centralizer ((H ⊓ K : Subgroup G) : Set G)) := by
  let C := centralizer ((H ⊓ K : Subgroup G) : Set G)
  let q := QuotientGroup.mk' C
  refine ⟨engel_of_surj q (QuotientGroup.mk'_surjective C), ?_⟩
  intro eqG y x
  obtain ⟨i, hi⟩ := enter_overlap H K eH eK full x y
  let z := engelCommutator x y i
  obtain ⟨j, hj⟩ := eqG (q y) (q z)
  have inC : engelCommutator z y j ∈ C :=
    (QuotientGroup.eq_one_iff _).mp ((engel_map q z y j).trans hj)
  have inI := iterate_mem (H ⊓ K) hi y j
  obtain ⟨h, hh, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
    (show y ∈ H ⊔ K by rw [full]; exact mem_top _)
  obtain ⟨n, hn⟩ := kills_center_of_overlap H K eH eK hh hk inI inC
  exact ⟨i + (j + n), (iterate_add x (h * k) i (j + n)).trans
    ((iterate_add z (h * k) j n).trans hn)⟩

/-- A maximal marked quotient acts faithfully on the overlap. -/
theorem faithful_overlap (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) {h k z : G}
    (hh : h ∈ H) (hk : k ∈ K) (hz : z ∈ H ⊓ K)
    (never : ∀ n, engelCommutator z (h * k) n ≠ 1)
    (hits : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → ∃ n, engelCommutator z (h * k) n ∈ L) :
    centralizer ((H ⊓ K : Subgroup G) : Set G) = ⊥ := by
  by_contra nontrivial
  obtain ⟨m, hm⟩ := hits _ inferInstance nontrivial
  obtain ⟨n, hn⟩ := kills_center_of_overlap H K eH eK hh hk (iterate_mem (H ⊓ K) hz _ m) hm
  exact never (m + n) ((iterate_add z (h * k) m n).trans hn)

private theorem marked_cases {Q : Type} [Group Q] (monolith : H1) (separating : H2)
    (H K : Subgroup Q) [H.Normal] [K.Normal] (eH : IsEngelGroup H) (eK : IsEngelGroup K)
    {h k z : Q} (hh : h ∈ H) (hk : k ∈ K) (hz : z ∈ H ⊓ K)
    (gen : closure ({h, k, z} : Set Q) = ⊤)
    (never : ∀ n, engelCommutator z (h * k) n ≠ 1)
    (hits : ∀ L : Subgroup Q, L.Normal → L ≠ ⊥ → ∃ n, engelCommutator z (h * k) n ∈ L) :
    False := by
  let term := engelCommutator z (h * k)
  let C (n : ℕ) := normalClosure ({term n} : Set Q)
  let M : Subgroup Q := ⨅ n, C n
  have : M.Normal := normal_iInf_normal (fun n => normalClosure_normal)
  have faithful := faithful_overlap H K eH eK hh hk hz never hits
  by_cases hausdorff : M = ⊥
  · obtain ⟨r, hr⟩ := separating Q H K eH eK faithful h hh k hk z hz gen hits hausdorff
    have inM : term r ∈ M := mem_iInf.mpr hr
    rw [hausdorff] at inM
    exact never r (mem_bot.mp inM)
  · have least (L : Subgroup Q) (hn : L.Normal) (hnz : L ≠ ⊥) : M ≤ L := by
      obtain ⟨n, hmem⟩ := hits L hn hnz
      exact (iInf_le C n).trans (normalClosure_le_normal (Set.singleton_subset_iff.mpr hmem))
    have inI : M ≤ H ⊓ K := (iInf_le C 0).trans
      (normalClosure_le_normal (Set.singleton_subset_iff.mpr hz))
    obtain ⟨m, hm⟩ := hits M inferInstance hausdorff
    obtain ⟨n, hn⟩ := monolith Q H K M eH eK hausdorff inI least faithful h hh k hk z hz gen
      (term m) hm
    exact never (m + n) ((iterate_add z (h * k) m n).trans hn)

private theorem test_triple {T : Type} [Group T] (monolith : H1) (separating : H2)
    (H K : Subgroup T) [H.Normal] [K.Normal] (eH : IsEngelGroup H) (eK : IsEngelGroup K)
    {h k z : T} (hh : h ∈ H) (hk : k ∈ K) (hz : z ∈ H ⊓ K)
    (gen : closure ({h, k, z} : Set T) = ⊤) : ∃ n, engelCommutator z (h * k) n = 1 := by
  classical
  by_contra! never
  obtain ⟨N, normal, avoids, hits⟩ := maximal_avoiding (engelCommutator z (h * k)) never
  let q := QuotientGroup.mk' N
  have onto := QuotientGroup.mk'_surjective N
  have : (H.map q).Normal := Subgroup.Normal.map inferInstance q onto
  have : (K.map q).Normal := Subgroup.Normal.map inferInstance q onto
  have genQ : closure ({q h, q k, q z} : Set (T ⧸ N)) = ⊤ := by
    have e := congrArg (fun U : Subgroup T => U.map q) gen
    simpa only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, map_top_of_surjective q onto]
      using e
  apply marked_cases monolith separating (H.map q) (K.map q)
    (engel_of_surj (q.subgroupMap H) (q.subgroupMap_surjective H) eH)
    (engel_of_surj (q.subgroupMap K) (q.subgroupMap_surjective K) eK)
    (mem_map_of_mem q hh) (mem_map_of_mem q hk) ⟨mem_map_of_mem q hz.1, mem_map_of_mem q hz.2⟩ genQ
  · intro n killed
    apply avoids n
    apply (QuotientGroup.eq_one_iff _).mp
    change q (engelCommutator z (h * k) n) = 1
    simpa only [engel_map, map_mul] using (show engelCommutator (q z) (q h * q k) n = 1 from killed)
  · intro L hL nontrivial
    obtain ⟨n, hn⟩ := hits L hL nontrivial
    exact ⟨n, by simpa only [engel_map, map_mul] using hn⟩

private theorem engel_restrict (H T : Subgroup G) (eH : IsEngelGroup H) :
    IsEngelGroup (H.comap T.subtype) := by
  let f : H.comap T.subtype →* H :=
    (T.subtype.comp (H.comap T.subtype).subtype).codRestrict H (fun x => x.property)
  intro y x
  obtain ⟨n, hn⟩ := eH (f y) (f x)
  have e : f (engelCommutator x y n) = f 1 := by rw [engel_map, hn, map_one]
  exact ⟨n, Subtype.ext (Subtype.ext (congrArg (fun v : H => (v : G)) e))⟩

private theorem local_test {G : Type} [Group G] (monolith : H1) (separating : H2)
    (H K : Subgroup G) [H.Normal] [K.Normal] (eH : IsEngelGroup H) (eK : IsEngelGroup K)
    {h k z : G} (hh : h ∈ H) (hk : k ∈ K) (hz : z ∈ H ⊓ K) :
    ∃ n, engelCommutator z (h * k) n = 1 := by
  let s : Set G := {h, k, z}
  let T := closure s
  let u : T := ⟨h, subset_closure (by simp [s])⟩
  let v : T := ⟨k, subset_closure (by simp [s])⟩
  let w : T := ⟨z, subset_closure (by simp [s])⟩
  have gen : closure ({u, v, w} : Set T) = ⊤ := by
    convert! closure_preimage_eq_top s using 2
    ext t
    simp only [s, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  obtain ⟨n, hn⟩ := test_triple monolith separating (H.comap T.subtype) (K.comap T.subtype)
    (engel_restrict H T eH) (engel_restrict K T eK) (h := u) (k := v) (z := w) hh hk hz gen
  exact ⟨n, (engel_map T.subtype w (u * v) n).symm.trans (by rw [hn, map_one])⟩

theorem main : H1 → H2 → OMA.R_Kourovka_1_40_kourovka_1_40_R2.H1 := by
  intro monolith separating G _ H K normalH normalK eH eK full _ _ _ y x
  obtain ⟨m, inBoth⟩ := enter_overlap H K eH eK full x y
  obtain ⟨h, hh, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
    (show y ∈ H ⊔ K by rw [full]; exact mem_top _)
  obtain ⟨n, hn⟩ := local_test monolith separating H K eH eK hh hk inBoth
  exact ⟨m + n, (iterate_add x (h * k) m n).trans hn⟩

end OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R2
