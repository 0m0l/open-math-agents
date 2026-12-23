import OMAReductions.R_Erdos274_herzog_schonheim_R1
import Mathlib

/-! A necessary index condition for Herzog–Schönheim partitions with an index-three cell.
For profiles containing 3 and 63, locality in the core of the index-three subgroup
restricts each active relative index to the global index divided by 3 or 6.
When 63 and 84 are the only possible multiples of 7, a reciprocal-sum argument
forces 84 on the fibre through 63. Every other active index there is divisible by 6.
The bounded case isolates the next open size in the published at-most-17 search. -/

namespace OMA.R_Erdos274_herzog_schonheim_R1_H2_R1

/-
# The core fiber of an index-three covering cell

The pullback to a core fiber uses the general fiber-cover construction from
Menon's [Fibers.lean](https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Fibers.lean).
The coprime-index obstruction uses the quotient-product argument of
Margolis–Schnabel (arXiv:1803.03569, Lemma 2.2).
The reciprocal-sum proof follows the original Herzog–Schönheim reduction.
-/

open scoped Pointwise BigOperators

section
variable {G ι : Type*} [Group G] [Finite G] [Fintype ι]

/-- The action on the three left cosets has the core as its kernel. -/
private theorem core_index_dvd_six (H : Subgroup G) (hH : H.index = 3) :
    H.normalCore.index ∣ 6 := by
  have hperm : Nat.card (Equiv.Perm (G ⧸ H)) = 6 := by
    rw [Nat.card_perm, ← H.index_eq_card, hH]
    decide
  rw [H.normalCore_eq_ker, Subgroup.index_ker, ← hperm]
  exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range

private theorem core_relIndex_mul_join_index (K N : Subgroup G) [N.Normal] :
    K.relIndex N * (K ⊔ N).index = K.index := by
  have hJ := Subgroup.relIndex_mul_index (le_sup_right : N ≤ K ⊔ N)
  rw [Subgroup.relIndex_sup_right K N] at hJ
  have hKN := Subgroup.relIndex_mul_index (inf_le_right : K ⊓ N ≤ N)
  rw [Subgroup.inf_relIndex_right] at hKN
  have hNK := Subgroup.relIndex_mul_index (inf_le_left : K ⊓ N ≤ K)
  rw [Subgroup.inf_relIndex_left] at hNK
  apply Nat.eq_of_mul_eq_mul_left (show 0 < N.relIndex K from Nat.card_pos)
  calc
    N.relIndex K * (K.relIndex N * (K ⊔ N).index) =
        K.relIndex N * (N.relIndex K * (K ⊔ N).index) := by ac_rfl
    _ = (K ⊓ N).index := by rw [hJ, hKN]
    _ = N.relIndex K * K.index := hNK.symm

omit [Finite G] in
/-- If the join with the anchor core had index one or two, its cosets would
meet every anchor coset. Since the core is contained in the anchor, an
intersection would already meet the original second cell. -/
private theorem core_join_index_not_dvd_two (H K : Subgroup G) (hH : H.index = 3)
    (a b : G) (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    ¬ (K ⊔ H.normalCore).index ∣ 2 := by
  let N := H.normalCore
  let T := K ⊔ N
  intro hT
  let : T.Normal := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hT with h | h
    · exact Subgroup.normal_of_index_eq_one h
    · exact Subgroup.normal_of_index_eq_two h
  have hleft : (H ⊔ T).index ∣ 3 := hH ▸ Subgroup.index_dvd_of_le le_sup_left
  have hright : (H ⊔ T).index ∣ 2 :=
    (Subgroup.index_dvd_of_le le_sup_right).trans hT
  have htop : H ⊔ T = ⊤ := Subgroup.index_eq_one.mp <|
    Nat.eq_one_of_dvd_one (Nat.dvd_gcd hleft hright)
  have hmem : a⁻¹ * b ∈ H ⊔ T := htop ▸ Subgroup.mem_top _
  obtain ⟨u, hu, w, hw, huw⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
  have hw' : w ∈ N ⊔ K := by
    rw [sup_comm]
    exact hw
  obtain ⟨n, hn, v, hv, hnv⟩ := Subgroup.mem_sup_of_normal_left.mp hw'
  have he : (a * (u * n)) * v = b := by
    rw [mul_assoc a, mul_assoc u, hnv, huw, mul_inv_cancel_left]
  have hv' : b * v⁻¹ = a * (u * n) := by
    rw [← he, mul_inv_cancel_right]
  exact Set.disjoint_left.mp hd
    (mem_leftCoset a (H.mul_mem hu (H.normalCore_le hn)))
    (hv' ▸ mem_leftCoset b (K.inv_mem hv))

/-- The drop factor in an index-three core fiber is three or six for every
cell other than the anchor. The identity is independent of the chosen fiber. -/
private theorem core_index_factor (P : Erdos274.Group.ExactCovering G ι) (anchor : ι)
    (hanchor : (P.parts anchor).index = 3) (i : ι) (hi : i ≠ anchor) :
    ∃ d : ℕ, (d = 3 ∨ d = 6) ∧
      (P.parts i).relIndex (P.parts anchor).normalCore * d = (P.parts i).index := by
  let H := P.parts anchor
  let K := P.parts i
  let d := (K ⊔ H.normalCore).index
  have hd : d ∣ 6 :=
    (Subgroup.index_dvd_of_le (le_sup_right : H.normalCore ≤ K ⊔ H.normalCore)).trans
      (core_index_dvd_six H hanchor)
  have hbad : ¬ d ∣ 2 :=
    core_join_index_not_dvd_two H K hanchor (P.reps anchor) (P.reps i)
      (P.disjoint (Set.mem_univ _) (Set.mem_univ _) hi.symm)
  have hsmall : ∀ n : Fin 7, n.val ∣ 6 → ¬ n.val ∣ 2 → n.val = 3 ∨ n.val = 6 := by
    decide
  exact ⟨d, hsmall ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hbad,
    core_relIndex_mul_join_index K H.normalCore⟩

private lemma core_ncard_smul_coset {G : Type*} [Group G] [Finite G] (g : G) (H : Subgroup G) :
    (g • (H : Set G)).ncard = Nat.card H := by
  have h1 : (g • (H : Set G)).ncard = (H : Set G).ncard := by simp
  rw [h1, ← Nat.card_coe_set_eq]
  rfl

private lemma core_sum_inv_index_eq_one {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] (P : Erdos274.Group.ExactCovering G ι) :
    ∑ i : ι, ((P.parts i).index : ℚ)⁻¹ = 1 := by
  classical
  have hsum_card : ∑ i : ι, (Nat.card (P.parts i) : ℚ) = (Fintype.card G : ℚ) := by
    have hdisj : (Set.univ : Set ι).PairwiseDisjoint (fun i => P.reps i • (P.parts i : Set G)) :=
      P.disjoint
    have hncard : (⋃ i, P.reps i • (P.parts i : Set G)).ncard =
        ∑ i : ι, (P.reps i • (P.parts i : Set G)).ncard := by
      rw [Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) (Set.pairwise_univ.mp hdisj),
        finsum_eq_sum_of_fintype]
    rw [P.covers, Set.ncard_univ, Nat.card_eq_fintype_card] at hncard
    have hnat : Fintype.card G = ∑ i : ι, Nat.card (P.parts i) := by
      rw [hncard]
      exact Finset.sum_congr rfl fun i _ => core_ncard_smul_coset (P.reps i) (P.parts i)
    exact_mod_cast hnat.symm
  have hGpos : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ i : ι, ((P.parts i).index : ℚ)⁻¹ = (Nat.card (P.parts i) : ℚ) / (Fintype.card G : ℚ) := by
    intro i
    have hmul : (Nat.card (P.parts i) : ℚ) * ((P.parts i).index : ℚ) = (Fintype.card G : ℚ) := by
      have hnat := Subgroup.card_mul_index (P.parts i)
      rw [Nat.card_eq_fintype_card (α := G)] at hnat
      exact_mod_cast hnat
    have hidx : ((P.parts i).index : ℚ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hGpos hmul.symm
    field_simp [hidx, hGpos]
    linarith
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div, hsum_card, div_self hGpos]

/-- Two disjoint left cosets have noncoprime subgroup indices. -/
private theorem core_not_coprime_of_disjoint (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    ¬ H.index.Coprime K.index := by
  classical
  intro hcop
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (G ⧸ (H ⊓ K)) := Fintype.ofFinite _
  let f (q : G ⧸ (H ⊓ K)) : (G ⧸ H) × (G ⧸ K) :=
    (Subgroup.quotientMapOfLE inf_le_left q, Subgroup.quotientMapOfLE inf_le_right q)
  have hinj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro x y he
    have hH := congrArg Prod.fst he
    have hK := congrArg Prod.snd he
    simp only [f, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq] at hH hK
    exact QuotientGroup.eq.mpr ⟨hH, hK⟩
  have hmiss : ((QuotientGroup.mk a : G ⧸ H), (QuotientGroup.mk b : G ⧸ K)) ∉
      Set.range f := by
    rintro ⟨q, he⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    have hH := (congrArg Prod.fst he).symm
    have hK := (congrArg Prod.snd he).symm
    simp only [f, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq] at hH hK
    exact Set.disjoint_left.mp hd ((mem_leftCoset_iff a).mpr hH) ((mem_leftCoset_iff b).mpr hK)
  have hlt : (H ⊓ K).index < H.index * K.index := by
    simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_prod] using
      Fintype.card_lt_of_injective_of_notMem f hinj hmiss
  have hdiv : H.index * K.index ∣ (H ⊓ K).index := by
    rw [← hcop.lcm_eq_mul]
    exact Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdiv)) hlt

/-- Restrict the cover to the core fiber through the representative of any
cell different from the index-three anchor. -/
theorem core_fiber_cert_of_ne (P : Erdos274.Group.ExactCovering G ι) (anchor marked : ι)
    (hanchor : (P.parts anchor).index = 3) (hne : marked ≠ anchor) :
    ∃ (F : Finset ι) (e : ι → ℕ), marked ∈ F ∧ anchor ∉ F ∧
      (∀ j ∈ F, (P.parts j).index = 3 * e j ∨ (P.parts j).index = 6 * e j) ∧
      (∀ j ∈ F, 0 < e j) ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ (e i).Coprime (e j)) ∧
      (∑ j ∈ F, (e j : ℚ)⁻¹) = 1 := by
  classical
  let N := (P.parts anchor).normalCore
  let a := P.reps marked
  let cell (j : ι) : Set G := P.reps j • (P.parts j : Set G)
  let F : Finset ι := Finset.univ.filter fun j => ((a • (N : Set G)) ∩ cell j).Nonempty
  have hF (j : ι) : j ∈ F ↔ ((a • (N : Set G)) ∩ cell j).Nonempty := by
    simp [F]
  have haN : a ∈ a • (N : Set G) := mem_own_leftCoset N.toSubmonoid a
  have haM : a ∈ cell marked := mem_own_leftCoset (P.parts marked).toSubmonoid a
  have hmarkedF := (hF marked).mpr ⟨a, haN, haM⟩
  have hanchorF : anchor ∉ F := by
    intro h
    obtain ⟨z, hzN, hzA⟩ := (hF anchor).mp h
    have hn : a⁻¹ * z ∈ N := (mem_leftCoset_iff a).mp hzN
    have hz : (P.reps anchor)⁻¹ * z ∈ P.parts anchor :=
      (mem_leftCoset_iff (P.reps anchor)).mp hzA
    have haA : a ∈ cell anchor := by
      apply (mem_leftCoset_iff (P.reps anchor)).mpr
      simpa [mul_assoc] using (P.parts anchor).mul_mem hz
        ((P.parts anchor).inv_mem ((P.parts anchor).normalCore_le hn))
    exact Set.disjoint_left.mp
      (P.disjoint (Set.mem_univ marked) (Set.mem_univ anchor) hne) haM haA
  let g (j : F) : G := Classical.choose ((hF j.val).mp j.property)
  have hg (j : F) : g j ∈ a • (N : Set G) ∧ g j ∈ cell j.val :=
    Classical.choose_spec ((hF j.val).mp j.property)
  let reps (j : F) : N := ⟨a⁻¹ * g j, (mem_leftCoset_iff a).mp (hg j).1⟩
  let parts (j : F) := (P.parts j.val).subgroupOf N
  have hpull (j : F) (n : N) :
      n ∈ reps j • (parts j : Set N) ↔ a * (n : G) ∈ cell j.val := by
    have hc : cell j.val = g j • (P.parts j.val : Set G) :=
      (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp (hg j).2)
    rw [hc]
    simp only [mem_leftCoset_iff]
    change (a⁻¹ * g j)⁻¹ * (n : G) ∈ P.parts j.val ↔
      (g j)⁻¹ * (a * (n : G)) ∈ P.parts j.val
    simp [mul_assoc]
  let Q : Erdos274.Group.ExactCovering N F :=
    { parts := parts
      reps := reps
      nonempty j := ⟨1, (parts j).one_mem⟩
      disjoint := by
        intro i _ j _ hij
        have hd := P.disjoint (Set.mem_univ i.val) (Set.mem_univ j.val)
          (fun h => hij (Subtype.ext h))
        exact Set.disjoint_left.mpr fun n hi hj => Set.disjoint_left.mp hd
          ((hpull i n).mp hi) ((hpull j n).mp hj)
      covers := by
        apply Set.eq_univ_of_forall
        intro n
        have hn : a * (n : G) ∈ ⋃ j, cell j := P.covers ▸ Set.mem_univ _
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
        let k : F := ⟨j, (hF j).mpr ⟨a * (n : G), mem_leftCoset a n.property, hj⟩⟩
        exact Set.mem_iUnion.mpr ⟨k, (hpull k n).mpr hj⟩ }
  let e (j : ι) : ℕ := (P.parts j).relIndex N
  refine ⟨F, e, hmarkedF, hanchorF, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjne : j ≠ anchor := fun h => hanchorF (h ▸ hj)
    obtain ⟨d, hd, hmul⟩ := core_index_factor P anchor hanchor j hjne
    change e j * d = (P.parts j).index at hmul
    rcases hd with rfl | rfl
    · exact Or.inl (by rw [← hmul, mul_comm])
    · exact Or.inr (by rw [← hmul, mul_comm])
  · intro j hj
    exact Nat.card_pos
  · intro i hi j hj hij
    let iF : F := ⟨i, hi⟩
    let jF : F := ⟨j, hj⟩
    have hd := Q.disjoint (Set.mem_univ iF) (Set.mem_univ jF)
      (fun h => hij (congrArg Subtype.val h))
    exact core_not_coprime_of_disjoint (Q.parts iF) (Q.parts jF) hd
  · let : Fintype N := Fintype.ofFinite _
    have hsum := core_sum_inv_index_eq_one Q
    change (∑ j : F, (e j.val : ℚ)⁻¹) = 1 at hsum
    rw [Finset.univ_eq_attach] at hsum
    exact (Finset.sum_attach F (fun j => (e j : ℚ)⁻¹)).symm.trans hsum

/-- The certificate specialized to the fiber through an index-63 cell. -/
theorem core_fiber_cert (P : Erdos274.Group.ExactCovering G ι)
    (_hdistinct : Function.Injective fun i => (P.parts i).index)
    (anchor marked : ι) (hanchor : (P.parts anchor).index = 3)
    (hmarked : (P.parts marked).index = 63) :
    ∃ (F : Finset ι) (e : ι → ℕ), marked ∈ F ∧ anchor ∉ F ∧
      (∀ j ∈ F, (P.parts j).index = 3 * e j ∨ (P.parts j).index = 6 * e j) ∧
      (∀ j ∈ F, 0 < e j) ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ (e i).Coprime (e j)) ∧
      (∑ j ∈ F, (e j : ℚ)⁻¹) = 1 :=
  core_fiber_cert_of_ne P anchor marked hanchor (by
    intro h
    rw [h, hanchor] at hmarked
    contradiction)
end

/- A reciprocal-mass bound for a fibre containing an index-63 cell. -/

section
open Finset

/-- If a sum of unit fractions is one, every prime dividing one denominator
also divides another denominator. -/
theorem exists_other_prime_dvd_of_sum_inv_eq_one {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (hpos : ∀ i, 0 < e i)
    (hs : ∑ i, (e i : ℚ)⁻¹ = 1) {p : ℕ} (hp : p.Prime) (i : ι)
    (hi : p ∣ e i) : ∃ j, j ≠ i ∧ p ∣ e j := by
  classical
  let total := ∏ k, e k
  let cofactor (j : ι) := ∏ k ∈ univ.erase j, e k
  have hcofactor (j : ι) : cofactor j * e j = total :=
    prod_erase_mul univ e (mem_univ j)
  have hcast (j : ι) : (cofactor j : ℚ) = (total : ℚ) * (e j : ℚ)⁻¹ := by
    have hj : (e j : ℚ) ≠ 0 := by exact_mod_cast (hpos j).ne'
    have hm : (cofactor j : ℚ) * (e j : ℚ) = (total : ℚ) := by
      exact_mod_cast hcofactor j
    rw [← hm, mul_assoc, mul_inv_cancel₀ hj, mul_one]
  have hsum : ∑ j, cofactor j = total := by
    have hq : (∑ j, (cofactor j : ℚ)) = (total : ℚ) := by
      simp_rw [hcast]
      rw [← mul_sum, hs, mul_one]
    exact_mod_cast hq
  have hrest : p ∣ ∑ j ∈ univ.erase i, cofactor j := by
    apply dvd_sum
    intro j hj
    exact hi.trans (dvd_prod_of_mem e (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_univ i⟩))
  have hdiv : p ∣ cofactor i := by
    have htotal : p ∣ total := hi.trans (dvd_prod_of_mem e (mem_univ i))
    have hsub := Nat.dvd_sub htotal hrest
    rw [← hsum, ← add_sum_erase univ cofactor (mem_univ i), Nat.add_sub_cancel] at hsub
    exact hsub
  obtain ⟨j, hj, hjd⟩ := (hp.prime.dvd_finsetProd_iff e).mp hdiv
  exact ⟨j, (mem_erase.mp hj).1, hjd⟩

private theorem prime_dvd_of_not_coprime_seven_mul {e p k : ℕ} (hp : p.Prime)
    (h7 : ¬ 7 ∣ e) (hcop : ¬ e.Coprime (p ^ k * 7)) : p ∣ e := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hcop
  have he := hd.trans (Nat.gcd_dvd_left e (p ^ k * 7))
  have hm := hd.trans (Nat.gcd_dvd_right e (p ^ k * 7))
  rcases hq.dvd_mul.mp hm with hpow | hseven
  · have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hpow)
    exact hqp ▸ he
  · have hq7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hseven
    exact (h7 (hq7 ▸ he)).elim

private theorem inv_le_seven_weight {n e : ℕ} (he : 0 < e) (h6 : 6 ∣ e)
    (hscale : n = 3 * e ∨ n = 6 * e) :
    (e : ℚ)⁻¹ ≤ (if 36 ∣ n then (6 : ℚ) / n else if 18 ∣ n then (3 : ℚ) / n else 0) := by
  have heq (k : ℕ) (hk : k ≠ 0) (hn : n = k * e) :
      (e : ℚ)⁻¹ = (k : ℚ) / n := by
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [hn, Nat.cast_mul]
    field_simp
  rcases hscale with h3 | h6'
  · have h18 : 18 ∣ n := by rw [h3]; exact Nat.mul_dvd_mul_left 3 h6
    rw [heq 3 (by decide) h3]
    by_cases h36 : 36 ∣ n
    · simp only [h36, if_true]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · simp [h36, h18]
  · have h36 : 36 ∣ n := by rw [h6']; exact Nat.mul_dvd_mul_left 6 h6
    rw [if_pos h36, heq 6 (by decide) h6']
    rfl

/-- An index-63 cell forces index 84 on the same fibre. The other active
cells contribute at most their weights from divisibility by 36 or 18. -/
theorem seven_mass_lower_bound {ι : Type*} [Fintype ι] (n e : ι → ℕ)
    (hn : Function.Injective n) (hpos : ∀ i, 0 < e i)
    (hscale : ∀ i, n i = 3 * e i ∨ n i = 6 * e i)
    (hpair : ∀ i j, i ≠ j → ¬ (e i).Coprime (e j))
    (hs : ∑ i, (e i : ℚ)⁻¹ = 1) (h63 : ∃ i, n i = 63)
    (hseven : ∀ i, 7 ∣ n i → n i = 63 ∨ n i = 84) :
    (∃ i, n i = 84) ∧
      1 ≤ (1 / 21 + 1 / 14 : ℚ) +
        ∑ i, (if 36 ∣ n i then (6 : ℚ) / n i else if 18 ∣ n i then (3 : ℚ) / n i else 0) := by
  classical
  obtain ⟨a, ha⟩ := h63
  have ea : e a = 21 := by have := hscale a; omega
  have hdvd (i : ι) (h : 7 ∣ e i) : 7 ∣ n i := by
    rcases hscale i with hh | hh
    · exact hh ▸ dvd_mul_of_dvd_right h _
    · exact hh ▸ dvd_mul_of_dvd_right h _
  obtain ⟨b, hba, hb7⟩ := exists_other_prime_dvd_of_sum_inv_eq_one e hpos hs
    (by decide : Nat.Prime 7) a (by rw [ea]; decide)
  have hb : n b = 84 := (hseven b (hdvd b hb7)).resolve_left fun he =>
    hba (hn (he.trans ha.symm))
  have eb : e b = 14 ∨ e b = 28 := by have := hscale b; omega
  let w (i : ι) : ℚ :=
    if 36 ∣ n i then 6 / n i else if 18 ∣ n i then 3 / n i else 0
  have hw (i : ι) : 0 ≤ w i := by unfold w; split_ifs <;> positivity
  have hbound (i : ι) : (e i : ℚ)⁻¹ ≤
      (if i = a then 1 / 21 else 0) + (if i = b then 1 / 14 else 0) + w i := by
    by_cases hia : i = a
    · subst i
      simp only [if_true, if_neg hba.symm, add_zero, ea, one_div]
      exact le_add_of_nonneg_right (hw a)
    by_cases hib : i = b
    · subst i
      simp only [if_neg hia, if_true, zero_add]
      have hinv : (e b : ℚ)⁻¹ ≤ 1 / 14 := by rcases eb with he | he <;> norm_num [he]
      exact hinv.trans (le_add_of_nonneg_right (hw b))
    have hni7 : ¬ 7 ∣ e i := fun hd => (hseven i (hdvd i hd)).elim
      (fun he => hia (hn (he.trans ha.symm))) (fun he => hib (hn (he.trans hb.symm)))
    have hcop_a := hpair i a hia
    rw [ea] at hcop_a
    have h3 : 3 ∣ e i := prime_dvd_of_not_coprime_seven_mul
      (p := 3) (k := 1) (by decide) hni7 hcop_a
    have h2 : 2 ∣ e i := by
      have hcop_b := hpair i b hib
      rcases eb with he | he
      · rw [he] at hcop_b
        exact prime_dvd_of_not_coprime_seven_mul (p := 2) (k := 1) (by decide) hni7 hcop_b
      · rw [he] at hcop_b
        exact prime_dvd_of_not_coprime_seven_mul (p := 2) (k := 2) (by decide) hni7 hcop_b
    have h6 : 6 ∣ e i := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    simpa only [if_neg hia, if_neg hib, zero_add, w] using
      inv_le_seven_weight (hpos i) h6 (hscale i)
  refine ⟨⟨b, hb⟩, ?_⟩
  have hle := sum_le_sum (s := univ) fun i _ => hbound i
  simpa only [hs, sum_add_distrib, sum_ite_eq', mem_univ, if_true, w] using hle
end

open Finset

/-- A sparse set of multiples of seven forces a lower bound on the total
contribution from global indices divisible by 18. -/
theorem seven_global_bound {G ι : Type*} [Group G] [Finite G] [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι)
    (hd : Function.Injective fun i => (P.parts i).index)
    (a b : ι) (h3 : (P.parts a).index = 3) (h63 : (P.parts b).index = 63)
    (h7 : ∀ i, 7 ∣ (P.parts i).index → (P.parts i).index = 63 ∨ (P.parts i).index = 84) :
    (∃ i, (P.parts i).index = 84) ∧
    (37 / 42 : ℚ) ≤ ∑ i, (let n := (P.parts i).index
      if 36 ∣ n then (6 : ℚ) / n else if 18 ∣ n then (3 : ℚ) / n else 0) := by
  classical
  let n (i : ι) := (P.parts i).index
  let w (n : ℕ) : ℚ := if 36 ∣ n then 6/n else if 18 ∣ n then 3/n else 0
  obtain ⟨F,e,hb,_,hsc,hpos,hcop,hsum⟩ := core_fiber_cert P hd a b h3 h63
  have hinj : Function.Injective (fun i : ↥F => n i.val) :=
    hd.comp Subtype.val_injective
  obtain ⟨⟨c,hc⟩,hs⟩ := seven_mass_lower_bound (fun i : ↥F => n i.val)
    (fun i : ↥F => e i.val) hinj (fun i => hpos _ i.2) (fun i => hsc _ i.2)
    (fun i j h => hcop _ i.2 _ j.2 (fun he => h (Subtype.ext he)))
    (by rw [Finset.sum_coe_sort F (fun i => (e i : ℚ)⁻¹)]; exact hsum)
    ⟨⟨b,hb⟩,h63⟩ (fun i => h7 i.val)
  refine ⟨⟨c.val,hc⟩, ?_⟩
  change (37/42 : ℚ) ≤ ∑ i, w (n i)
  have hle : (∑ i : ↥F, w (n i.val)) ≤ ∑ i, w (n i) := by
    rw [Finset.sum_coe_sort F (fun i => w (n i))]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    unfold w
    split_ifs <;> positivity
  change 1 ≤ (1/21 + 1/14 : ℚ) + ∑ i : ↥F, w (n i.val) at hs
  linarith

/-- This set is the union of the five profiles with smallest index three in
the public length-18 diagnostic list of ritabe-dev/ErdosProblem274-AtLeast18
at commit 40865c8c79c37fe5a9b8224fedfb52a765f84baf. Even its union has
insufficient mass. Subprofiles containing 3 and 63 are excluded as well. -/
theorem exclude_five_profiles {G ι : Type*} [Group G] [Finite G] [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι) (a b : ι)
    (h3 : (P.parts a).index = 3) (h63 : (P.parts b).index = 63)
    (hvals : ∀ i, (P.parts i).index ∈ ({3,6,9,12,18,24,27,36,45,48,54,60,63,72,81,84,90,96,108,120,135,144,180,240,480,6480} : Finset ℕ)) :
    ¬ Function.Injective (fun i => (P.parts i).index) := by
  intro hd
  let U : Finset ℕ := {3,6,9,12,18,24,27,36,45,48,54,60,63,72,81,84,90,96,108,120,135,144,180,240,480,6480}
  let w (n : ℕ) : ℚ := if 36 ∣ n then 6/n else if 18 ∣ n then 3/n else 0
  let n (i : ι) := (P.parts i).index
  have hnum : ∀ k ∈ U, 7 ∣ k → k = 63 ∨ k = 84 := by decide +kernel
  have hsum : ∑ k ∈ U, w k = 86/135 := by decide +kernel
  classical
  have hb := (seven_global_bound P hd a b h3 h63 (fun i => hnum _ (hvals i))).2
  change (37/42 : ℚ) ≤ ∑ i, w (n i) at hb
  have hle : (∑ i, w (n i)) ≤ ∑ k ∈ U, w k := by
    rw [← sum_image (f := w) (g := n) (s := univ) (fun _ _ _ _ h => hd h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨i, _, rfl⟩ := mem_image.mp hk
      exact hvals i
    · intro k _ _
      unfold w
      split_ifs <;> positivity
  rw [hsum] at hle
  linarith

/-- The residual bounded case, up to eighteen cells. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 5 ≤ k → k ≤ 18 →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        (∀ i, 3 ≤ (P.parts i).index) →
        (∑ i, ((P.parts i).index : ℚ)⁻¹ = 1) →
        let n := fun i => (P.parts i).index
        (∀ a b, n a = 3 → n b = 63 → (∀ i, 7 ∣ n i → n i = 63 ∨ n i = 84) →
          (∃ i, n i = 84) ∧ (37/42 : ℚ) ≤
            ∑ i, (if 36 ∣ n i then (6 : ℚ)/n i else if 18 ∣ n i then (3 : ℚ)/n i else 0)) →
        ∃ i j, i ≠ j ∧ n i = n j

/-- The residual case with nineteen or more cells. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 19 ≤ k →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        (∀ i, 3 ≤ (P.parts i).index) →
        (∑ i, ((P.parts i).index : ℚ)⁻¹ = 1) →
        let n := fun i => (P.parts i).index
        (∀ a b, n a = 3 → n b = 63 → (∀ i, 7 ∣ n i → n i = 63 ∨ n i = 84) →
          (∃ i, n i = 84) ∧ (37/42 : ℚ) ≤
            ∑ i, (if 36 ∣ n i then (6 : ℚ)/n i else if 18 ∣ n i then (3 : ℚ)/n i else 0)) →
        ∃ i j, i ≠ j ∧ n i = n j

theorem main : H1 → H2 → OMA.R_Erdos274_herzog_schonheim_R1.H2 := by
  intro hsmall hlarge G _ _ hG k hk P hcore hmin hsum
  classical
  by_contra! hdistinct
  have hd : Function.Injective (fun i => (P.parts i).index) := by
    intro i j hij
    by_contra h
    exact hdistinct i j h hij
  have hmass := seven_global_bound P hd
  by_cases h : k ≤ 18
  · obtain ⟨i,j,hn,he⟩ := hsmall G hG hk h P hcore hmin hsum hmass
    exact hn (hd he)
  · obtain ⟨i,j,hn,he⟩ := hlarge G hG (by omega : 19 ≤ k) P hcore hmin hsum hmass
    exact hn (hd he)

end OMA.R_Erdos274_herzog_schonheim_R1_H2_R1
