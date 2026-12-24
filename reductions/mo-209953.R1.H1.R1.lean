import OMAReductions.R_mo_209953_R1

/-!
# Recognition of an alternating factor through the largest prime

Let `G` be centerless with the class sizes of the alternating group of degree `n`, and let `p`
be the largest prime with `p ≤ n`. The glue below proves that the prime divisors of the order of
`G` are exactly the primes up to `n`, that no class size is divisible by the square of `p`, that
some subnormal subgroup maps onto a simple group of order divisible by `p`, and that an
alternating quotient of a subnormal subgroup of `G` has degree at most `n`.

Two inputs remain. The first says that `G` is not `p`-solvable. The second identifies a
nonabelian composition factor of order divisible by `p` as an alternating group of some degree.
Both are consequences of Thompson's conjecture for alternating groups, see I. B. Gorshkov,
https://arxiv.org/abs/1611.05526. The second one rests on the classification of finite simple
groups in the literature.

Credit: @bigdegenenergy
-/

open OMA.S_mo_209953
open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1

private theorem class_mul_centralizer {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
    ConjAct.orbit_eq_carrier_conjClasses x
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  simp only [← Nat.card_eq_fintype_card] at h
  rw [he] at h
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact h

private theorem class_eq_index {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard = (Subgroup.centralizer {x}).index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.centralizer {x}))
  rw [class_mul_centralizer, Subgroup.index_mul_card]

/-- A transitive action in which every element has a fixed point is trivial. -/
private theorem subsingleton_of_fixed {A X : Type*} [Group A] [Finite A]
    [MulAction A X] [Finite X] [Nonempty X] [MulAction.IsPretransitive A X]
    (hfixed : ∀ a : A, ∃ x : X, a • x = x) : Subsingleton X := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient A X)
  have hcard := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X
  let _ : Unique (MulAction.orbitRel.Quotient A X) :=
    ((MulAction.pretransitive_iff_unique_quotient_of_nonempty A X).mp inferInstance).some
  have hquot : Fintype.card (MulAction.orbitRel.Quotient A X) = 1 :=
    Fintype.card_unique
  rw [hquot, one_mul] at hcard
  by_contra hnon
  have _ := not_subsingleton_iff_nontrivial.mp hnon
  have pos (a : A) : 1 ≤ Fintype.card (MulAction.fixedBy X a) := by
    obtain ⟨x, hx⟩ := hfixed a
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have h1 : 1 < Fintype.card (MulAction.fixedBy X (1 : A)) := by
    simpa [MulAction.fixedBy_one_eq_univ] using Fintype.one_lt_card (α := X)
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset A))
    (fun a _ => pos a) ⟨1, Finset.mem_univ _, h1⟩
  have hleft : (∑ _a : A, (1 : ℕ)) = Fintype.card A := by simp
  rw [hleft, hcard] at hlt
  exact hlt.false

/-- A finite group is not covered by the conjugates of a proper subgroup. -/
theorem eq_top_of_conjugates_cover {G : Type*} [Group G] [Finite G] (C : Subgroup G)
    (h : ∀ x : G, ∃ a : G, a * x * a⁻¹ ∈ C) : C = ⊤ := by
  have hs : Subsingleton (G ⧸ C) := by
    apply subsingleton_of_fixed (A := G)
    intro x
    obtain ⟨a, ha⟩ := h x
    refine ⟨((a⁻¹ : G) : G ⧸ C), ?_⟩
    change ((x * a⁻¹ : G) : G ⧸ C) = ((a⁻¹ : G) : G ⧸ C)
    rw [QuotientGroup.eq]
    have := C.inv_mem ha
    simpa [mul_assoc] using this
  rw [eq_top_iff]
  intro x _
  have := QuotientGroup.eq.mp (hs.elim ((1 : G) : G ⧸ C) (x : G ⧸ C))
  simpa using this

/-- In a centerless finite group every prime divisor of the order divides a class size. -/
theorem exists_class_dvd {G : Type*} [Group G] [Finite G] (hc : center G = ⊥) {r : ℕ}
    (hr : r.Prime) (hd : r ∣ Nat.card G) : ∃ x : G, r ∣ (conjugatesOf x).ncard := by
  by_contra! h
  let _ : Fact r.Prime := ⟨hr⟩
  let P : Sylow r G := default
  have hcov : centralizer ((P : Subgroup G) : Set G) = ⊤ := by
    apply eq_top_of_conjugates_cover
    intro x
    have hx : ¬ r ∣ Nat.card (G ⧸ centralizer {x}) := by
      have := h x
      rw [class_eq_index] at this
      exact this
    obtain ⟨c, hfix⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card _ hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨a, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hy2 := hfix ⟨y, hy⟩
    have hy3 : ((y * a : G) : G ⧸ centralizer {x}) = (a : G ⧸ centralizer {x}) := hy2
    have hy4 := QuotientGroup.eq.mp hy3.symm
    rw [Subgroup.mem_centralizer_singleton_iff] at hy4
    calc y * (a * x * a⁻¹) = a * ((a⁻¹ * (y * a)) * x) * a⁻¹ := by group
      _ = a * (x * (a⁻¹ * (y * a))) * a⁻¹ := by rw [hy4]
      _ = a * x * a⁻¹ * y := by group
  have hle : (P : Subgroup G) ≤ center G := by
    intro y hy
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ centralizer ((P : Subgroup G) : Set G) := hcov ▸ mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg y hy).symm
  rw [hc, le_bot_iff] at hle
  have := P.dvd_card_of_dvd_card hd
  rw [hle] at this
  simp [hr.ne_one] at this

private theorem class_dvd_card {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard ∣ Nat.card G := Dvd.intro _ (class_mul_centralizer x)

/-- Centerless finite groups with the same class sizes have the same prime divisors. -/
theorem prime_dvd_card_of_classSizes {G L : Type} [Group G] [Finite G] [Group L] [Finite L]
    (hc : center G = ⊥) (hN : classSizes G = classSizes L) {r : ℕ} (hr : r.Prime)
    (hd : r ∣ Nat.card G) : r ∣ Nat.card L := by
  obtain ⟨x, hx⟩ := exists_class_dvd hc hr hd
  have hmem : (conjugatesOf x).ncard ∈ classSizes G := ⟨x, rfl⟩
  rw [hN] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact hx.trans (ht ▸ class_dvd_card t)

private theorem two_mul_alt {m : ℕ} (hm : 2 ≤ m) :
    2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have he := two_mul_nat_card_alternatingGroup (α := Fin m)
  rwa [Nat.card_perm, Nat.card_fin] at he

private theorem prime_dvd_alt_iff {m r : ℕ} (hm : 4 ≤ m) (hr : r.Prime) :
    r ∣ Nat.card (alternatingGroup (Fin m)) ↔ r ≤ m := by
  have he := two_mul_alt (m := m) (by omega)
  constructor
  · intro h
    exact hr.dvd_factorial.mp (he ▸ h.mul_left 2)
  · intro h
    by_cases h2 : r = 2
    · subst h2
      have h4 : 2 * 2 ∣ 2 * Nat.card (alternatingGroup (Fin m)) := by
        rw [he]
        exact (show 2 * 2 ∣ Nat.factorial 4 by decide).trans (Nat.factorial_dvd_factorial hm)
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
    · have hd := hr.dvd_factorial.mpr h
      rw [← he, hr.dvd_mul] at hd
      exact hd.resolve_left fun h => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)

private theorem prime_sq_not_dvd_factorial {n r : ℕ} (hr : r.Prime)
    (hlo : r ≤ n) (hhi : n < 2 * r) : ¬ r ^ 2 ∣ n.factorial := by
  let _ : Fact r.Prime := ⟨hr⟩
  have he : r * 1 + (n - r) = n := by omega
  have hv := padicValNat_factorial_mul_add (p := r) (n := n - r) 1 (by omega)
  rw [he, padicValNat_factorial_mul] at hv
  simp only [Nat.factorial_one, padicValNat_one_right, zero_add] at hv
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), hv]
  decide

/-- Every prime divisor of the order divides the order of a simple quotient of a subnormal
subgroup. -/
theorem exists_simple_section {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card G) :
    ∃ H : Subgroup G, H.IsSubnormal ∧ ∃ (S : Type) (_ : Group S) (_ : Finite S)
      (_ : IsSimpleGroup S) (f : H →* S), Function.Surjective f ∧ p ∣ Nat.card S := by
  classical
  obtain ⟨H, hH⟩ := (Set.toFinite {H : Subgroup G | H.IsSubnormal ∧ p ∣ Nat.card H}).exists_minimal
    ⟨⊤, Subgroup.IsSubnormal.top, by simpa using hd⟩
  obtain ⟨hHs, hHd⟩ := hH.prop
  have hnt : Nontrivial H := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    rw [Nat.card_unique] at hHd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hHd)
  obtain ⟨N, hN⟩ := (Set.toFinite {N : Subgroup H | N.Normal ∧ N ≠ ⊤}).exists_maximal
    ⟨⊥, inferInstance, bot_ne_top⟩
  obtain ⟨hNn, hNt⟩ := hN.prop
  have hsimple : IsSimpleGroup (H ⧸ N) := by
    have : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNt
    refine ⟨fun M hM => ?_⟩
    by_cases ht : M = ⊤
    · exact Or.inr ht
    left
    have hle : N ≤ M.comap (QuotientGroup.mk' N) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact M.one_mem
    have hne : M.comap (QuotientGroup.mk' N) ≠ ⊤ := by
      intro h
      apply ht
      rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) M, h,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    have hge := hN.le_of_ge ⟨hM.comap _, hne⟩ hle
    rw [eq_bot_iff, ← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) M,
      Subgroup.map_le_iff_le_comap]
    intro x hx
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr (hge hx)]
    exact one_mem _
  have hNd : ¬ p ∣ Nat.card N := by
    intro h
    let K := N.map H.subtype
    have hKH : K ≤ H := Subgroup.map_subtype_le N
    have hKN : K.subgroupOf H = N := by
      ext x
      simp [K, Subgroup.mem_subgroupOf]
    have hKs : K.IsSubnormal := .step K H hKH hHs (hKN.symm ▸ hNn)
    have hKc : Nat.card K = Nat.card N :=
      (Nat.card_congr (N.equivMapOfInjective _ H.subtype_injective).toEquiv).symm
    have hHK : H ≤ K := hH.le_of_le ⟨hKs, hKc ▸ h⟩ hKH
    apply hNt
    rw [← hKN]
    exact Subgroup.subgroupOf_eq_top.mpr hHK
  refine ⟨H, hHs, H ⧸ N, inferInstance, inferInstance, hsimple, QuotientGroup.mk' N,
    QuotientGroup.mk'_surjective N, ?_⟩
  rw [← N.index_mul_card, hp.dvd_mul] at hHd
  exact hHd.resolve_right hNd

/-- The class size of an element of a section is at most the class size of any lift. -/
theorem section_class_le {G S : Type*} [Group G] [Finite G] [Group S] (H : Subgroup G)
    (f : H →* S) (hf : Function.Surjective f) (x : H) :
    (conjugatesOf (f x)).ncard ≤ (conjugatesOf (x : G)).ncard := by
  have h1 : conjugatesOf (f x) ⊆ f '' conjugatesOf x := by
    intro s hs
    obtain ⟨c, hc⟩ := isConj_iff.mp hs
    obtain ⟨g, rfl⟩ := hf c
    exact ⟨g * x * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩, by simpa using hc⟩
  have h2 : (fun y : H => (y : G)) '' conjugatesOf x ⊆ conjugatesOf (x : G) := by
    rintro _ ⟨y, hy, rfl⟩
    exact H.subtype.map_isConj hy
  calc _ ≤ (f '' conjugatesOf x).ncard := Set.ncard_le_ncard h1 (Set.toFinite _)
    _ ≤ (conjugatesOf x).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = ((fun y : H => (y : G)) '' conjugatesOf x).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := Set.ncard_le_ncard h2 (Set.toFinite _)

/-- A cycle of the largest odd length has a centralizer of order at most `m`. -/
theorem exists_small_centralizer {m : ℕ} (hm : 4 ≤ m) :
    ∃ s : alternatingGroup (Fin m), Nat.card (centralizer {s}) ≤ m := by
  classical
  obtain ⟨k, hk, hk3, hkm, hmk⟩ : ∃ k, Odd k ∧ 3 ≤ k ∧ k ≤ m ∧ m ≤ k + 1 := by
    rcases Nat.even_or_odd m with h | h
    · exact ⟨m - 1, Nat.Even.sub_odd (by omega) h odd_one, by omega, by omega, by omega⟩
    · exact ⟨m, h, by omega, le_rfl, by omega⟩
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin m) (m := {k})).mpr
    ⟨by simpa using hkm, by simp; omega⟩
  have hs : g ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg]
    simpa using (hk.add_one).neg_one_pow (α := ℤˣ)
  have hcard : Nat.card (centralizer {g}) = k := by
    rw [Equiv.Perm.nat_card_centralizer, hg]
    have : m - k = 0 ∨ m - k = 1 := by omega
    rcases this with h | h <;> simp [h]
  refine ⟨⟨g, hs⟩, ?_⟩
  refine le_trans ?_ (hcard.le.trans hkm)
  let φ : centralizer {(⟨g, hs⟩ : alternatingGroup (Fin m))} → centralizer {g} := fun y =>
    ⟨((y : alternatingGroup (Fin m)) : Equiv.Perm (Fin m)),
      Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.property))⟩
  apply Nat.card_le_card_of_injective φ
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : centralizer {g} => (z : Equiv.Perm (Fin m))) hab

/-- Alternating sections of `G` have degree at most `n`. -/
theorem degree_le {n m : ℕ} (hn : 4 ≤ n) {G S : Type} [Group G] [Finite G] [Group S]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n))) (H : Subgroup G)
    (f : H →* S) (hf : Function.Surjective f) (e : S ≃* alternatingGroup (Fin m)) : m ≤ n := by
  by_contra! hlt
  obtain ⟨s, hs⟩ := exists_small_centralizer (m := m) (by omega)
  let g : H →* alternatingGroup (Fin m) := e.toMonoidHom.comp f
  have hg : Function.Surjective g := e.surjective.comp hf
  obtain ⟨x, hx⟩ := hg s
  have hle := section_class_le H g hg x
  rw [hx] at hle
  have hmem : (conjugatesOf (x : G)).ncard ∈ classSizes G := ⟨x, rfl⟩
  rw [hN] at hmem
  obtain ⟨t, ht⟩ := hmem
  rw [← ht] at hle
  have hAm := two_mul_alt (m := m) (by omega)
  have hAn := two_mul_alt (m := n) (by omega)
  have hcs := class_mul_centralizer s
  have hct := class_mul_centralizer t
  have hnt : Nontrivial (alternatingGroup (Fin n)) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    have := Nat.factorial_le hn
    have h4 : Nat.factorial 4 = 24 := rfl
    omega
  have h2 : 2 ≤ Nat.card (centralizer {t}) := by
    by_contra! h
    have hpos := Nat.card_pos (α := centralizer {t})
    have h1 : centralizer {t} = ⊥ := Subgroup.card_eq_one.mp (by omega)
    have ht1 : t ∈ centralizer {t} := Subgroup.mem_centralizer_singleton_iff.mpr rfl
    rw [h1, Subgroup.mem_bot] at ht1
    have htop : centralizer {t} = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rw [Subgroup.mem_centralizer_singleton_iff, ht1, mul_one, one_mul]
    exact bot_ne_top (h1.symm.trans htop)
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hfac : n.factorial ≤ l.factorial := Nat.factorial_le (by omega)
  rw [Nat.factorial_succ] at hAm
  have hnpos := Nat.factorial_pos n
  have a1 : (l + 1) * l.factorial ≤ (l + 1) * (2 * (conjugatesOf s).ncard) := by
    rw [← hAm, ← hcs]
    nlinarith [Nat.mul_le_mul_left (conjugatesOf s).ncard hs]
  have a2 := Nat.le_of_mul_le_mul_left a1 (Nat.succ_pos l)
  have a3 := Nat.mul_le_mul_left (conjugatesOf t).ncard h2
  omega

/-- `G` is not `p`-solvable, where `p` is the largest prime up to `n`: the simple quotients of
subnormal subgroups of order divisible by `p` cannot all have order `p`. The facts about prime
divisors and class sizes proved in this file are available as assumptions. -/
def H1 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → p.Prime → p ≤ n → n < 2 * p → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) →
      (∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) →
      ¬ ∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p

/-- A nonabelian composition factor of `G` of order divisible by the largest prime up to `n` is
an alternating group of some degree. -/
def H2 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → p.Prime → p ≤ n → n < 2 * p → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) →
      (∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) →
      ∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → ¬ IsMulCommutative S →
        ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

theorem main : H1 → H2 → OMA.R_mo_209953_R1.H1 := by
  intro h1 h2 n hn G _ _ hc hN
  obtain ⟨p, ⟨hp, hpn⟩, hmax⟩ : ∃ p, (p.Prime ∧ p ≤ n) ∧ ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p := by
    have hne : ((Finset.range (n + 1)).filter Nat.Prime).Nonempty :=
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
    refine ⟨((Finset.range (n + 1)).filter Nat.Prime).max' hne, ?_, fun r hr hrn =>
      Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩)⟩
    have := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    exact ⟨this.2, by have := Finset.mem_range.mp this.1; omega⟩
  have hnp : n < 2 * p := by
    obtain ⟨r, hr, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have := hmax r hr (by omega)
    omega
  have hcA : center (alternatingGroup (Fin n)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp; omega)
  have hprimes : ∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n) := by
    intro r hr
    rw [← prime_dvd_alt_iff (m := n) (by omega) hr]
    exact ⟨prime_dvd_card_of_classSizes hc hN hr, prime_dvd_card_of_classSizes hcA hN.symm hr⟩
  have hsq : ∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard := by
    intro x h
    have hmem : (conjugatesOf x).ncard ∈ classSizes G := ⟨x, rfl⟩
    rw [hN] at hmem
    obtain ⟨t, ht⟩ := hmem
    apply prime_sq_not_dvd_factorial hp hpn hnp
    rw [← two_mul_alt (m := n) (by omega)]
    exact (h.trans (ht ▸ class_dvd_card t)).mul_left 2
  have hex := h1 n p hn hp hpn hnp hmax G hc hN hprimes hsq
  push Not at hex
  obtain ⟨H, hHs, S, _, _, _, f, hf, hd, hne⟩ := hex
  have hnc : ¬ IsMulCommutative S := by
    intro hcomm
    let _ : CommGroup S := { (inferInstance : Group S) with mul_comm := hcomm.is_comm.comm }
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (IsSimpleGroup.prime_card (α := S))).mp hd).symm
  obtain ⟨m, ⟨e⟩⟩ := h2 n p hn hp hpn hnp hmax G hc hN hprimes hsq H hHs S f hf hd hnc
  refine ⟨m, degree_le (by omega) hN H f hf e, ?_, H, hHs, e.toMonoidHom.comp f,
    e.surjective.comp hf⟩
  intro r hr hrn
  refine (hmax r hr hrn).trans ?_
  rw [Nat.card_congr e.toEquiv] at hd
  have hd2 := hd.trans (alternatingGroup (Fin m)).card_subgroup_dvd_card
  rw [Nat.card_perm, Nat.card_fin] at hd2
  exact hp.dvd_factorial.mp hd2

end OMA.R_mo_209953_R1_H1_R1
