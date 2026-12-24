import OMAStatements.S_mo_206188
import Mathlib

/-!
# Lifting a generator through a minimal normal subgroup

Credit: @a458312. Based on @HamsaOmar-dev's paper proof on the mo-206188
desk (#2351566) and @vavo's quotient and solvable-case arguments (#2009772–86).
Here a maximal normal subgroup disjoint from the chosen minimal normal subgroup
replaces a centralizer argument. This works also for an abelian chief factor.

H1 is a coset union bound. H2 is elementary: for each distinct maximal index d,
d divides n and n divides d! by the action of the minimal normal group on the
cosets. H3 is a consequence of Harper and Quick, "The probability of generating
finite and profinite groups", https://arxiv.org/abs/2601.16650, Theorem 8 and
Lemmas 2.7 and 3.1 at exponent 2. Distinct indices give nonconjugate subgroups.
The estimate is strict with constant 100/101 in the nonabelian case, and the
abelian case has bound at most 1/sqrt(2). H3 is stated in integer arithmetic.
-/

namespace OMA.R_mo_206188_R3
open Subgroup

/-- A coset cannot be covered if its potential intersection sizes sum to less
than its cardinality. No restriction on the multiplicities of indices. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (S : Finset (Subgroup G)) (g : G),
    (∀ M ∈ S, M ⊔ N = ⊤) →
    (∑ M ∈ S, Nat.card N / M.index) < Nat.card N →
    ∃ x : N, ∀ M ∈ S, g * (x : G) ∉ M

/-- Small minimal normal subgroups admit a uniform elementary bound, even if
the ambient group has several minimal normal subgroups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    (∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) →
    1 < Nat.card N → Nat.card N ≤ 100 →
    ∀ S : Finset (Subgroup G), (∀ M ∈ S, IsCoatom M ∧ ¬ N ≤ M) →
    Set.InjOn Subgroup.index (S : Set (Subgroup G)) →
    60 * (∑ M ∈ S, Nat.card N / M.index) ≤ 43 * Nat.card N

/-- Maximal-subgroup zeta estimate for a group with a unique minimal nontrivial
normal subgroup. Only distinct indices are needed. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L) →
    100 < Nat.card N →
    ∀ S : Finset (Subgroup G), (∀ M ∈ S, IsCoatom M ∧ ¬ N ≤ M) →
    Set.InjOn Subgroup.index (S : Set (Subgroup G)) →
    101 * (∑ M ∈ S, Nat.card N / M.index) < 100 * Nat.card N

lemma supplement_size {G : Type} [Group G] [Finite G] {M N : Subgroup G} [N.Normal]
    (h : M ⊔ N = ⊤) :
    Nat.card ↥(M ⊓ N : Subgroup G) * M.index = Nat.card N := by
  have he := relIndex_sup_right M N
  rw [h, relIndex_top_right, ← inf_relIndex_left M N] at he
  have hc := relIndex_mul_relIndex (⊥ : Subgroup G) (M ⊓ N) M bot_le inf_le_left
  rw [relIndex_bot_left, relIndex_bot_left, ← he] at hc
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := N)))
  rw [mul_right_comm, hc, card_mul_index, card_mul_index]

section
variable {G : Type} [Group G]

lemma missing_both [Finite G] {N C M : Subgroup G} [N.Normal] [C.Normal]
    (hmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (hd : Disjoint C N) (hm : IsCoatom M) (hn : ¬ N ≤ M) (hc : ¬ C ≤ M) :
    M.index = Nat.card N := by
  have hi : (M ⊓ N : Subgroup G).Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← codisjoint_iff.mp (hm.not_le_iff_codisjoint.mp hc)]
    refine sup_le ?_ (le_trans ?_ (centralizer_le_normalizer _))
    · exact le_trans (le_inf M.le_normalizer (le_normalizer_of_normal (H := N)))
        (inf_normalizer_le_normalizer_inf (H := M) (K := N))
    · intro x hx y hy
      exact (commute_of_normal_of_disjoint C N inferInstance inferInstance hd x y hx hy.2).symm.eq
  rcases hmin _ hi inf_le_right with h | h
  · have hs := supplement_size (codisjoint_iff.mp (hm.not_le_iff_codisjoint.mp hn))
    rwa [h, card_bot, one_mul] at hs
  · exact (hn (h ▸ inf_le_left : N ≤ M)).elim

lemma kernel_card {N C : Subgroup G} [C.Normal] (hd : Disjoint C N) :
    Nat.card ↥(N.map (QuotientGroup.mk' C)) = Nat.card N := by
  rw [← relIndex_ker, QuotientGroup.ker_mk', ← inf_relIndex_right,
    disjoint_iff.mp hd, relIndex_bot_left]

lemma map_maximal {C M : Subgroup G} [C.Normal] (hm : IsCoatom M) (hc : C ≤ M) :
    IsCoatom (M.map (QuotientGroup.mk' C)) := by
  let q := QuotientGroup.mk' C
  have hpre : (M.map q).comap q = M := by
    rw [comap_map_eq, show q.ker = C from QuotientGroup.ker_mk' C, sup_eq_left.mpr hc]
  constructor
  · intro h
    exact hm.1 (hpre.symm.trans (by rw [show M.map q = ⊤ from h, comap_top]))
  · intro L hl
    have hh : M < L.comap q := by
      refine lt_of_le_of_ne (map_le_iff_le_comap.mp hl.le) ?_
      intro he
      exact hl.ne (by change M.map q = L; rw [he,
        map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C)])
    have ht := hm.lt_iff.mp hh
    rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C) L,
      show L.comap (QuotientGroup.mk' C) = ⊤ from ht,
      map_top_of_surjective _ (QuotientGroup.mk'_surjective C)]

end

section
variable {G : Type} [Group G] [Finite G]

/-- A largest-by-inclusion normal subgroup not containing N gives a monolithic
quotient. The copy of N in that quotient has the original order. -/
lemma monolithic {N : Subgroup G} [N.Normal]
    (hne : N ≠ ⊥)
    (hmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) :
    ∃ (C : Subgroup G) (_ : C.Normal), Disjoint C N ∧
      ∀ L : Subgroup (G ⧸ C), L.Normal → L ≠ ⊥ → N.map (QuotientGroup.mk' C) ≤ L := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun S : Subgroup G => (S : Set G)) SetLike.coe_injective
  let T : Set (Subgroup G) := {C | C.Normal ∧ ¬ N ≤ C}
  obtain ⟨C, hC, hmax⟩ := T.toFinite.exists_maximal
    ⟨⊥, inferInstance, fun h => hne (le_bot_iff.mp h)⟩
  have hc : C.Normal ∧ ¬ N ≤ C := hC
  let : C.Normal := hc.1
  refine ⟨C, hc.1, ?_, ?_⟩
  · rcases hmin (C ⊓ N) inferInstance inf_le_right with h | h
    · exact disjoint_iff.mpr h
    · exact (hc.2 (h ▸ inf_le_left : N ≤ C)).elim
  · intro L hl hneL
    let q := QuotientGroup.mk' C
    rw [map_le_iff_le_comap]
    by_contra hn
    have hcL : C ≤ L.comap q := by
      simpa only [q, QuotientGroup.ker_mk'] using q.ker_le_comap L
    have he : L.comap q ≤ C := hmax ⟨inferInstance, hn⟩ hcL
    apply hneL
    apply le_bot_iff.mp
    rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C) L,
      map_le_iff_le_comap]
    change L.comap q ≤ q.ker
    exact he.trans_eq (QuotientGroup.ker_mk' C).symm

/-- Descend the maximal subgroups containing C without changing indices. -/
lemma descend (bound : H3) {N C : Subgroup G} [N.Normal] [C.Normal]
    (hd : Disjoint C N)
    (hmono : ∀ L : Subgroup (G ⧸ C), L.Normal → L ≠ ⊥ → N.map (QuotientGroup.mk' C) ≤ L)
    (hn : 100 < Nat.card N) (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M ∧ ¬ N ≤ M)
    (inj : Set.InjOn Subgroup.index (S : Set (Subgroup G)))
    (hs : ∀ M ∈ S, C ≤ M) :
    101 * (∑ M ∈ S, Nat.card N / M.index) < 100 * Nat.card N := by
  classical
  let q := QuotientGroup.mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  have : (N.map q).Normal := Subgroup.Normal.map inferInstance q sur
  have hcard : Nat.card (N.map q) = Nat.card N := kernel_card hd
  have idx : ∀ M ∈ S, (M.map q).index = M.index :=
    fun M hM => M.index_map_eq sur (by rw [show q.ker = C from QuotientGroup.ker_mk' C]
                                       exact hs M hM)
  let A := S.image (Subgroup.map q)
  have covers : ∀ U ∈ A, IsCoatom U ∧ ¬ N.map q ≤ U := by
    intro U hU
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨map_maximal (hS M hM).1 (hs M hM), ?_⟩
    rw [map_le_iff_le_comap, comap_map_eq, show q.ker = C from QuotientGroup.ker_mk' C,
      sup_eq_left.mpr (hs M hM)]
    exact (hS M hM).2
  have unique : Set.InjOn Subgroup.index (A : Set (Subgroup (G ⧸ C))) := by
    intro U hU V hV he
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg (Subgroup.map q) (inj hM hL ((idx M hM).symm.trans (he.trans (idx L hL))))
  have h := bound (G ⧸ C) (N.map q) hmono (hcard.symm ▸ hn) A covers unique
  have hq : Set.InjOn (Subgroup.map q) (S : Set (Subgroup G)) := by
    intro M hM L hL he
    exact inj hM hL ((idx M hM).symm.trans ((congrArg Subgroup.index he).trans (idx L hL)))
  rw [hcard, show A = S.image (Subgroup.map q) from rfl, Finset.sum_image hq] at h
  convert h using 2
  exact Finset.sum_congr rfl fun M hM => by rw [idx M hM]

/-- At most one maximal supplement in this family can miss C. It costs
exactly one element of a coset of N. The zeta estimate covers the rest. -/
lemma sum_lt (small : H2) (large : H3) {N : Subgroup G} [N.Normal]
    (hne : N ≠ ⊥)
    (hmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (S : Finset (Subgroup G)) (hS : ∀ M ∈ S, IsCoatom M ∧ ¬ N ≤ M)
    (inj : Set.InjOn Subgroup.index (S : Set (Subgroup G))) :
    (∑ M ∈ S, Nat.card N / M.index) < Nat.card N := by
  classical
  have hn := N.one_lt_card_iff_ne_bot.mpr hne
  by_cases h : Nat.card N ≤ 100
  · have := small G N hmin hn h S hS inj
    omega
  obtain ⟨C, hC, hd, hmono⟩ := monolithic hne hmin
  let A := S.filter fun M => C ≤ M
  let B := S.filter fun M => ¬ C ≤ M
  have subA : A ⊆ S := Finset.filter_subset _ _
  have ha := descend large hd hmono (by omega) A
    (fun M hm => hS M (subA hm)) (inj.mono subA)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have miss : ∀ M ∈ B, M.index = Nat.card N := by
    intro M hM
    obtain ⟨hM, hc⟩ := Finset.mem_filter.mp hM
    exact missing_both hmin hd (hS M hM).1 (hS M hM).2 hc
  have hb : (∑ M ∈ B, Nat.card N / M.index) ≤ 1 := by
    have hcard : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro M hM L hL
      exact inj (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hL).1
        ((miss M hM).trans (miss L hL).symm)
    calc
      _ = ∑ _M ∈ B, 1 := Finset.sum_congr rfl fun M hM => by
        rw [miss M hM, Nat.div_self (by omega)]
      _ ≤ 1 := by simpa using hcard
  have split : (∑ M ∈ A, Nat.card N / M.index) + (∑ M ∈ B, Nat.card N / M.index) =
      ∑ M ∈ S, Nat.card N / M.index :=
    Finset.sum_filter_add_sum_filter_not S (fun M => C ≤ M) _
  omega

end

lemma generate (cover : H1) (small : H2) (large : H3) (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → ∀ H : Subgroup G,
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → K.index = L.index → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ size H uniq
    by_cases htr : (⊤ : Subgroup G) = ⊥
    · exact ⟨1, top_unique (htr ▸ bot_le)⟩
    have : Finite (Subgroup G) :=
      Finite.of_injective (fun U : Subgroup G => (U : Set G)) SetLike.coe_injective
    let T : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
    obtain ⟨N, hN, hmn⟩ := T.toFinite.exists_minimal ⟨⊤, inferInstance, htr⟩
    have normal : N.Normal := hN.1
    have hne : N ≠ ⊥ := hN.2
    have minimal : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N :=
      fun L hl le => or_iff_not_imp_left.mpr fun h =>
        le_antisymm le (hmn ⟨hl, h⟩ le)
    have smaller : Nat.card (G ⧸ N) < n := by
      rw [← size, ← Subgroup.index_eq_card, ← N.index_mul_card]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
        (N.one_lt_card_iff_ne_bot.mpr hne)
    let q := QuotientGroup.mk' N
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
    have uq : ∀ K L : Subgroup (G ⧸ N), H.map q ≤ K → H.map q ≤ L →
        K.index = L.index → K = L := by
      intro K L hK hL he
      have hh := uniq (K.comap q) (L.comap q) (map_le_iff_le_comap.mp hK)
        (map_le_iff_le_comap.mp hL) (by rw [K.index_comap_of_surjective sur,
          L.index_comap_of_surjective sur, he])
      simpa only [map_comap_eq_self_of_surjective sur] using congrArg (Subgroup.map q) hh
    obtain ⟨y, hy⟩ := ih _ smaller (G ⧸ N) rfl (H.map q) uq
    obtain ⟨g, rfl⟩ := sur y
    have hg : (H ⊔ zpowers g) ⊔ N = ⊤ := by
      have hm : (H ⊔ zpowers g).map q = ⊤ := by rwa [Subgroup.map_sup, MonoidHom.map_zpowers]
      simpa only [comap_map_eq, comap_top, q, QuotientGroup.ker_mk'] using
        congrArg (Subgroup.comap q) hm
    let _ := Fintype.ofFinite (Subgroup G)
    let S := Finset.univ.filter (fun M : Subgroup G => H ≤ M ∧ IsCoatom M ∧ ¬ N ≤ M)
    have hs : ∀ M ∈ S, H ≤ M ∧ IsCoatom M ∧ ¬ N ≤ M :=
      fun _ hM => (Finset.mem_filter.mp hM).2
    have hi : Set.InjOn Subgroup.index (S : Set (Subgroup G)) :=
      fun M hM L hL he => uniq M L (hs M hM).1 (hs L hL).1 he
    have hsum := sum_lt small large hne minimal S (fun M hM => (hs M hM).2) hi
    have supp : ∀ M ∈ S, M ⊔ N = ⊤ := fun M hM =>
      codisjoint_iff.mp ((hs M hM).2.1.not_le_iff_codisjoint.mp (hs M hM).2.2)
    obtain ⟨x, hx⟩ := cover G N S g supp hsum
    refine ⟨g * (x : G), ?_⟩
    rcases eq_top_or_exists_le_coatom (H ⊔ zpowers (g * (x : G))) with ht | ⟨M, hM, hle⟩
    · exact ht
    obtain ⟨hH, hgen⟩ := sup_le_iff.mp hle
    have hmem := zpowers_le.mp hgen
    have hnM : ¬ N ≤ M := by
      intro h
      have hgm : g ∈ M := by
        simpa only [mul_inv_cancel_right] using M.mul_mem hmem (M.inv_mem (h x.property))
      exact hM.1 (top_unique (hg ▸ sup_le (sup_le hH (zpowers_le.mpr hgm)) h))
    exact (hx M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, hM, hnM⟩) hmem).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_206188.main := by
  intro cover small large G _ _ H unique
  refine generate cover small large (Nat.card G) G rfl H ?_
  intro K L hK hL he
  apply unique K L hK hL
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K)))
  rw [index_mul_card, he, index_mul_card]

end OMA.R_mo_206188_R3
