-- Credit: @Qwert-ly
import OMAReductions.R_Erdos274_herzog_schonheim_R1_H2_R1
import Mathlib

open scoped Pointwise BigOperators
open Finset

namespace OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R4

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 16 ≤ k → k ≤ 18 →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        let n := fun i => (P.parts i).index
        Function.Injective n →
        (∀ i, 3 ∣ n i) →
        (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ i, n i ≠ 3 * p) →
        (∃ i, n i = 3) →
        (∑ i, (n i : ℚ)⁻¹ = 1) →
        (∀ a b, n a = 3 → n b = 63 → (∀ i, 7 ∣ n i → n i = 63 ∨ n i = 84) →
          (∃ i, n i = 84) ∧ (37/42 : ℚ) ≤
            ∑ i, (if 36 ∣ n i then (6 : ℚ)/n i else if 18 ∣ n i then (3 : ℚ)/n i else 0)) →
        False

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 15 ≤ k → k ≤ 18 →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        let n := fun i => (P.parts i).index
        Function.Injective n →
        (∃ i, n i = 4) → (∃ i, n i = 6) →
        (∀ i, 4 ∣ n i ∨ 6 ∣ n i) →
        (∑ i, (n i : ℚ)⁻¹ = 1) → False

section Helpers

variable {G : Type} [Group G] [Finite G]

private theorem strictIndex (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    (H ⊓ K).index < H.index * K.index := by
  classical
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
  exact hlt

private theorem commonIndex (H K : Subgroup G) :
    Nat.lcm H.index K.index ∣ (H ⊓ K).index :=
  Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)

private theorem incompatible (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    ¬ H.index.Coprime K.index := by
  intro hc
  have h := commonIndex H K
  rw [hc.lcm_eq_mul] at h
  exact (strictIndex H K hd).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h)

private theorem twiceRel (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G)))
    (hg : Nat.gcd H.index K.index = 2) :
    2 * (K.subgroupOf H).index = K.index := by
  have ht := strictIndex H K hd
  have he := Nat.gcd_mul_lcm H.index K.index
  rw [hg] at he
  have hp : 0 < (H ⊓ K).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨m, hm⟩ := commonIndex H K
  have h1 : m = 1 := by
    by_contra hn
    have h2 : 2 ≤ m := by
      by_cases hz : m = 0
      · rw [hz, mul_zero] at hm
        omega
      omega
    have := Nat.mul_le_mul_left (Nat.lcm H.index K.index) h2
    rw [mul_comm _ 2] at this
    omega
  rw [h1, mul_one] at hm
  apply mul_right_cancel₀ (show H.index ≠ 0 from Subgroup.index_ne_zero_of_finite)
  change 2 * K.relIndex H * H.index = _
  rw [mul_assoc, ← Subgroup.inf_relIndex_left H K, Subgroup.relIndex_mul_index inf_le_left,
    hm, he, mul_comm]

private theorem factorInside (H K L : Subgroup G)
    (hk : 2 * (K.subgroupOf H).index = K.index)
    (hl : 2 * (L.subgroupOf H).index = L.index)
    (hg : Nat.gcd K.index L.index = 2) (x : G) (hx : x ∈ H) :
    ∃ u ∈ K, ∃ v ∈ L, u * v = x := by
  have hc : (K.subgroupOf H).index.Coprime (L.subgroupOf H).index := by
    rw [← hk, ← hl, Nat.gcd_mul_left] at hg
    unfold Nat.Coprime
    omega
  let y : H := ⟨x, hx⟩
  have hd : ¬ Disjoint ((1 : H) • (K.subgroupOf H : Set H))
      (y • (L.subgroupOf H : Set H)) := fun h => incompatible _ _ h hc
  obtain ⟨z, hz, hw⟩ := Set.not_disjoint_iff.mp hd
  rw [one_smul] at hz
  have hw' : x⁻¹ * (z : G) ∈ L := (mem_leftCoset_iff y).mp hw
  exact ⟨z, hz, _, L.inv_mem hw', by group⟩

-- Switching either factor preserves the product.
private theorem switchLeft (H K L : Subgroup G)
    (h : ∀ x ∈ H, ∃ u ∈ L, ∃ v ∈ K, u * v = x) :
    (H : Set G) * (K : Set G) ⊆ (L : Set G) * (K : Set G) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := h x hx
  exact ⟨u,hu,_,K.mul_mem hv hy,(mul_assoc _ _ _).symm⟩

private theorem switchRight (H K L : Subgroup G)
    (h : ∀ x ∈ K, ∃ u ∈ H, ∃ v ∈ L, u * v = x) :
    (H : Set G) * (K : Set G) ⊆ (H : Set G) * (L : Set G) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := h y hy
  exact ⟨_,H.mul_mem hx hu,v,hv,mul_assoc _ _ _⟩

private theorem missesProduct (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    a⁻¹ * b ∉ (H : Set G) * (K : Set G) := by
  rintro ⟨u,hu,v,hv,he⟩
  apply Set.disjoint_left.mp hd ((mem_leftCoset_iff a).mpr
    (show a⁻¹ * (a * u) ∈ H by simpa using hu))
  apply (mem_leftCoset_iff b).mpr
  have : b⁻¹ * (a * u) = v⁻¹ := by
    calc
      _ = (a⁻¹ * b)⁻¹ * u := by group
      _ = _ := by rw [← he]; group
  rw [this]
  exact K.inv_mem hv

set_option maxHeartbeats 1200000 in
private theorem noTriangle (H K L : Subgroup G) {a b c : G}
    (d : Disjoint (a • (H : Set G)) (b • (K : Set G)))
    (e : Disjoint (a • (H : Set G)) (c • (L : Set G)))
    (f : Disjoint (b • (K : Set G)) (c • (L : Set G)))
    (r : Nat.gcd H.index K.index = 2) (s : Nat.gcd H.index L.index = 2)
    (t : Nat.gcd K.index L.index = 2) : False := by
  have r' := (Nat.gcd_comm _ _).trans r
  have s' := (Nat.gcd_comm _ _).trans s
  have t' := (Nat.gcd_comm _ _).trans t
  have hk := twiceRel H K d r
  have kh := twiceRel K H d.symm r'
  have hl := twiceRel H L e s
  have lh := twiceRel L H e.symm s'
  have kl := twiceRel K L f t
  have lk := twiceRel L K f.symm t'
  have p := switchLeft H K L (factorInside H L K hl hk t')
  have q := switchRight L K H (factorInside K L H kl kh s')
  have w := switchLeft L H K (factorInside L K H lk lh r')
  have i := switchRight K H L (factorInside H K L hk hl t)
  have j := switchLeft K L H (factorInside K H L kh kl s)
  have k := switchRight H L K (factorInside L H K lh lk r)
  have rev := p.trans (q.trans w)
  have back := i.trans (j.trans k)
  let D : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      one_mem' := ⟨1,H.one_mem,1,K.one_mem,one_mul _⟩
      inv_mem' := by
        rintro _ ⟨x,hx,y,hy,rfl⟩
        exact back ⟨_,K.inv_mem hy,_,H.inv_mem hx,(mul_inv_rev _ _).symm⟩
      mul_mem' := by
        rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩
        obtain ⟨m,hm,n,hn,he⟩ := back (show y * u ∈ (K : Set G) * (H : Set G)
          from ⟨y,hy,u,hu,rfl⟩)
        exact ⟨_,H.mul_mem hx hm,_,K.mul_mem hn hv,by
          dsimp only at he ⊢
          rw [mul_assoc x m, ← mul_assoc m, he]; simp only [mul_assoc]⟩ }
  have hH : H ≤ D := fun x hx => ⟨x,hx,1,K.one_mem,mul_one _⟩
  have hK : K ≤ D := fun x hx => ⟨1,H.one_mem,x,hx,one_mul _⟩
  have hd := Nat.dvd_gcd (Subgroup.index_dvd_of_le hH) (Subgroup.index_dvd_of_le hK)
  rw [r] at hd
  have hx : a⁻¹ * b ∉ D := missesProduct H K d
  have hy : a⁻¹ * c ∉ D := fun h => missesProduct H L e (j (i (rev h)))
  have htwo : D.index = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact (hx (by rw [Subgroup.index_eq_one.mp h]; trivial)).elim
    exact h
  have hz : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) ∈ D :=
    (Subgroup.mul_mem_iff_of_index_two htwo).mpr
      (iff_of_false (fun h => hx (D.inv_mem_iff.mp h)) hy)
  have hbc : b⁻¹ * c ∈ D := by
    rw [show b⁻¹ * c = (a⁻¹ * b)⁻¹ * (a⁻¹ * c) by group]
    exact hz
  exact missesProduct K L f (i (rev hbc))

private def mass (A : Finset ℕ) : ℚ := ∑ x ∈ A, (x : ℚ)⁻¹

private theorem cap (A : Finset ℕ) (m : ℕ) (w : ℕ → ℚ) (c : ℚ) (B : List ℕ)
    (hm : A.card ≤ m) (hc : 0 ≤ c) (hn : B.Nodup)
    (hout : ∀ x ∈ A, x ∉ B → w x ≤ c) :
    ∑ x ∈ A, w x ≤ m * c + (B.map fun x => max (w x - c) 0).sum := by
  let f (x : ℕ) := max (w x - c) 0
  have hsub : ∑ x ∈ A, f x ≤ ∑ x ∈ B.toFinset, f x := by
    calc
      _ = ∑ x ∈ A ∩ B.toFinset, f x := by
        symm
        apply sum_subset inter_subset_left
        intro x hx h
        have h' : x ∉ B := fun he => h (mem_inter.mpr ⟨hx,List.mem_toFinset.mpr he⟩)
        exact max_eq_right (sub_nonpos.mpr (hout x hx h'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => le_max_right _ _)
  rw [List.sum_toFinset f hn] at hsub
  calc
    _ ≤ ∑ x ∈ A, (c + f x) := sum_le_sum fun x _ => by
      have h : w x - c ≤ f x := le_max_left _ _
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc) hsub

private theorem reciprocalCap (A : Finset ℕ) (m D : ℕ) (B : List ℕ) (R : ℕ → Prop)
    (hm : A.card ≤ m) (hd : 0 < D) (hn : B.Nodup)
    (hr : ∀ x ∈ A, R x) (hB : ∀ i : Fin D, R i.val → i.val ∈ B) :
    mass A ≤ (m : ℚ) * (D : ℚ)⁻¹ +
      (B.map fun (x : ℕ) => max ((x : ℚ)⁻¹ - (D : ℚ)⁻¹) 0).sum := by
  apply cap A m (fun x => (x : ℚ)⁻¹) ((D : ℚ)⁻¹) B hm (by positivity) hn
  intro x hx hn'
  have : D ≤ x := le_of_not_gt fun h => hn' (hB ⟨x,h⟩ (hr x hx))
  exact inv_anti₀ (by positivity) (by exact_mod_cast this)

private abbrev threeOK (x : ℕ) : Prop :=
  3 ≤ x ∧ 3 ∣ x ∧ x ≠ 15 ∧ x ≠ 21 ∧ x ≠ 33 ∧ x ≠ 39 ∧ x ≠ 51 ∧ x ≠ 57

private abbrev fourOK (x : ℕ) : Prop := 4 ≤ x ∧ (4 ∣ x ∨ 6 ∣ x)

set_option maxHeartbeats 1600000 in
private theorem cap_small (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 0 < x) : mass A ≤ 4 := by
  refine (reciprocalCap A 18 18 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] (fun x =>
    0 < x) hm (by decide) (by decide) hr (by decide)).trans ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_nine (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 6 ≤ x ∧ 3 ∣ x) : mass A < 1 := by
  refine (reciprocalCap A 18 57 [6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54] (fun x =>
    6 ≤ x ∧ 3 ∣ x) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_ten (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 7 ≤ x ∧ ¬ Nat.Coprime 10 x) : mass A < 1 := by
  refine (reciprocalCap A 18 36 [8,10,12,14,15,16,18,20,22,24,25,26,28,30,32,34,35] (fun x =>
    7 ≤ x ∧ ¬ Nat.Coprime 10 x) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_both (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 6 ≤ x ∧ 2 ∣ x ∧ x ≠ 14 ∧ x ≠ 22) : mass A < 1 := by
  refine (reciprocalCap A 18 44 [6,8,10,12,16,18,20,24,26,28,30,32,34,36,38,40,42] (fun x =>
    6 ≤ x ∧ 2 ∣ x ∧ x ≠ 14 ∧ x ≠ 22) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_noEight (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 6 ≤ x ∧ ¬ Nat.Coprime 10 x ∧ x ≠ 8 ∧ x ≠ 14 ∧ x ≠ 22) : mass A < 1 := by
  refine (reciprocalCap A 18 40 [6,10,12,15,16,18,20,24,25,26,28,30,32,34,35,36,38] (fun x =>
    6 ≤ x ∧ ¬ Nat.Coprime 10 x ∧ x ≠ 8 ∧ x ≠ 14 ∧ x ≠ 22) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_eight (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 6 ≤ x ∧ 2 ∣ x ∧ x ≠ 10) : mass A < 1 := by
  refine (reciprocalCap A 18 42 [6,8,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40] (fun x =>
    6 ≤ x ∧ 2 ∣ x ∧ x ≠ 10) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_composite (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 5 ≤ x ∧ ¬ Nat.Prime x ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10) : mass A < 1 := by
  refine (reciprocalCap A 18 34 [6,12,14,15,16,18,20,21,22,24,25,26,27,28,30,32,33] (fun x =>
    5 ≤ x ∧ ¬ Nat.Prime x ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_with10 (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ (4 ∣ x ∨ Nat.gcd 10 x ≠ 2)) : mass A < 1 := by
  refine (reciprocalCap A 18 60 [4,8,10,12,16,20,24,28,30,32,36,40,44,48,50,52,56] (fun x =>
    4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ (4 ∣ x ∨ Nat.gcd 10 x ≠ 2)) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_with14 (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ x ≠ 10 ∧ (4 ∣ x ∨ Nat.gcd 14 x ≠ 2)) : mass A < 1 := by
  refine (reciprocalCap A 18 64 [4,8,12,14,16,20,24,28,32,36,40,42,44,48,52,56,60] (fun x =>
    4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ x ≠ 10 ∧ (4 ∣ x ∨ Nat.gcd 14 x ≠ 2)) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_with18 (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ x ≠ 10 ∧ x ≠ 14 ∧ (4 ∣ x ∨ Nat.gcd 18 x ≠ 2)) : mass A < 1 := by
  refine (reciprocalCap A 18 56 [4,8,12,16,18,20,24,28,30,32,36,40,42,44,48,52,54] (fun x =>
    4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ x ≠ 10 ∧ x ≠ 14 ∧ (4 ∣ x ∨ Nat.gcd 18 x ≠ 2)) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_none (A : Finset ℕ) (hm : A.card ≤ 18)
    (hr : ∀ x ∈ A, 4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ x ≠ 10 ∧ x ≠ 14 ∧ x ≠ 18) : mass A < 1 := by
  refine (reciprocalCap A 18 46 [4,8,12,16,20,22,24,26,28,30,32,34,36,38,40,42,44] (fun x =>
    4 ≤ x ∧ 2 ∣ x ∧ x ≠ 6 ∧ x ≠ 10 ∧ x ≠ 14 ∧ x ≠ 18) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_four (A : Finset ℕ) (hm : A.card ≤ 13)
    (hr : ∀ x ∈ A, fourOK x) : mass A ≤ 3319 / 3360 := by
  refine (reciprocalCap A 13 40 [4,6,8,12,16,18,20,24,28,30,32,36] (fun x =>
    fourOK x) hm (by decide) (by decide) hr (by decide)).trans ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_omit28 (A : Finset ℕ) (hm : A.card ≤ 14)
    (hr : ∀ x ∈ A, fourOK x ∧ x ≠ 28) : mass A < 1 := by
  refine (reciprocalCap A 14 44 [4,6,8,12,16,18,20,24,30,32,36,40,42] (fun x =>
    fourOK x ∧ x ≠ 28) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_three (A : Finset ℕ) (hm : A.card ≤ 14)
    (hr : ∀ x ∈ A, threeOK x) : mass A ≤ 4999 / 5040 := by
  refine (reciprocalCap A 14 60 [3,6,9,12,18,24,27,30,36,42,45,48,54] (fun x =>
    threeOK x) hm (by decide) (by decide) hr (by decide)).trans ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_omit42 (A : Finset ℕ) (hm : A.card ≤ 15)
    (hr : ∀ x ∈ A, threeOK x ∧ x ≠ 42) : mass A < 1 := by
  refine (reciprocalCap A 15 66 [3,6,9,12,18,24,27,30,36,45,48,54,60,63] (fun x =>
    threeOK x ∧ x ≠ 42) hm (by decide) (by decide) hr (by decide)).trans_lt ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_short (A : Finset ℕ) (hm : A.card ≤ 13)
    (hr : ∀ x ∈ A, threeOK x) : mass A ≤ 4999 / 5040 - 1 / 60 := by
  refine (reciprocalCap A 13 60 [3,6,9,12,18,24,27,30,36,42,45,48,54] (fun x =>
    threeOK x) hm (by decide) (by decide) hr (by decide)).trans ?_
  norm_num [List.sum_cons, max_def]

set_option maxHeartbeats 1600000 in
private theorem cap_filled (A : Finset ℕ) (hm : A.card ≤ 15)
    (hr : ∀ x ∈ A, threeOK x ∧ x ≠ 63) : mass A ≤ 4999 / 5040 + 1 / 66 := by
  refine (reciprocalCap A 15 66 [3,6,9,12,18,24,27,30,36,42,45,48,54,60] (fun x =>
    threeOK x ∧ x ≠ 63) hm (by decide) (by decide) hr (by decide)).trans ?_
  norm_num [List.sum_cons, max_def]

private def weight (x : ℕ) : ℚ :=
  if 2 ∣ x then 2 / (x : ℚ) else 1 / (x : ℚ)

set_option maxHeartbeats 1600000 in
private theorem weightCap (A : Finset ℕ) (hm : A.card ≤ 17) (hp : ∀ x ∈ A, 0 < x) :
    ∑ x ∈ A, weight x < 5 := by
  let B : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,14,16,18,20]
  have hout : ∀ x ∈ A, x ∉ B → weight x ≤ 1 / 11 := by
    intro x hx h
    have hpos := hp x hx
    have hb : 22 ≤ x ∨ (11 ≤ x ∧ ¬ 2 ∣ x) := by
      by_cases h22 : x < 22
      · have ht : ∀ i : Fin 22, 0 < i.val → i.val ∉ B →
            11 ≤ i.val ∧ ¬ 2 ∣ i.val := by unfold B; decide
        exact Or.inr (ht ⟨x,h22⟩ hpos h)
      exact Or.inl (by omega)
    unfold weight
    have hq : (11 : ℚ) ≤ x := by exact_mod_cast (show 11 ≤ x by omega)
    have hxp : (0 : ℚ) < x := by positivity
    split <;> apply (div_le_div_iff₀ hxp (show (0 : ℚ) < 11 by norm_num)).mpr
    · have hq' : (22 : ℚ) ≤ x := by exact_mod_cast (show 22 ≤ x by omega)
      linarith
    · linarith
  refine (cap A 17 weight (1 / 11) B hm (by norm_num) (by unfold B; decide) hout).trans_lt ?_
  norm_num [B, weight, List.sum_cons, max_def]

private theorem fiberTerm {p e n : ℕ} (hp : 0 < p) (he : 0 < e) (hd : p ∣ e)
    (hn : n = 3 * e ∨ n = 6 * e) :
    ∃ t : ℕ, 0 < t ∧ n = 3 * p * t ∧ (p : ℚ) * (e : ℚ)⁻¹ ≤ weight t := by
  obtain ⟨u,rfl⟩ := hd
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at he
  rcases hn with rfl | rfl
  · refine ⟨u,hu,by ring,?_⟩
    rw [Nat.cast_mul]
    unfold weight
    split <;> field_simp <;> norm_num
  · refine ⟨2 * u,by positivity,by ring,?_⟩
    rw [weight, if_pos (dvd_mul_right 2 u)]
    push_cast
    field_simp <;> norm_num

set_option maxHeartbeats 1200000 in
private theorem excludePrimeCell {k : ℕ} (hk : k ≤ 18)
    (P : Erdos274.Group.ExactCovering G (Fin k))
    (hi : Function.Injective (fun i => (P.parts i).index))
    (a : Fin k) (ha : (P.parts a).index = 3)
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (b : Fin k)
    (hb : (P.parts b).index = 3 * p) : False := by
  classical
  have hne : b ≠ a := by intro h; subst b; omega
  obtain ⟨F,e,hbF,haF,hfac,hpos,hcop,hs⟩ :=
    OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.core_fiber_cert_of_ne P a b ha hne
  have hodd : ¬ 2 ∣ p := fun h =>
    absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h) (by omega)
  have heb : e b = p := by have := hfac b hbF; omega
  have hd (i) (h : i ∈ F) : p ∣ e i := by
    by_cases h' : b = i
    · simp [← h', heb]
    by_contra hn
    apply hcop b hbF i h h'
    rw [heb]
    exact hp.coprime_iff_not_dvd.mpr hn
  have hex (i) (h : i ∈ F) := fiberTerm hp.pos (hpos i h) (hd i h) (hfac i h)
  choose! t ht hn hw using hex
  have hin : Set.InjOn t (↑F : Set (Fin k)) := by
    intro i h j g he
    apply hi
    exact (hn i h).trans (by rw [he]; exact (hn j g).symm)
  have hcard : (F.image t).card ≤ 17 := by
    have hlt := card_lt_card (ssubset_univ_iff.mpr
      (show F ≠ univ from fun h => haF (h.symm ▸ mem_univ a)))
    rw [card_univ, Fintype.card_fin] at hlt
    rw [card_image_of_injOn hin]
    omega
  have hcap := weightCap (F.image t) hcard (by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact ht i h)
  rw [sum_image hin] at hcap
  have hlt := (sum_le_sum hw).trans_lt hcap
  rw [← mul_sum, hs, mul_one] at hlt
  exact hlt.not_ge (by exact_mod_cast h5)

private theorem primeMass (A : Finset ℕ) (hm : A.card ≤ 18) (hs : mass A = 1)
    (hp : ∀ x ∈ A, 0 < x) (p : ℕ) (h5 : 5 ≤ p) (hd : ∀ x ∈ A, p ∣ x) : False := by
  let f := fun x : ℕ => x / p
  have hf (x) (h : x ∈ A) : p * f x = x := Nat.mul_div_cancel' (hd x h)
  have hin : Set.InjOn f (↑A : Set ℕ) := by
    intro x hx y hy h
    exact (hf x hx).symm.trans (by rw [h, hf y hy])
  have hcap := cap_small (A.image f) (card_image_le.trans hm) (by
    intro y hy
    obtain ⟨x,h,rfl⟩ := mem_image.mp hy
    exact Nat.pos_of_ne_zero fun he => by
      have := hf x h
      rw [he,mul_zero] at this
      exact (hp x h).ne this)
  have he : mass (A.image f) = p * mass A := by
    unfold mass
    rw [sum_image hin, mul_sum]
    apply sum_congr rfl
    intro x hx
    have he : (x : ℚ) = p * (f x : ℚ) := by exact_mod_cast (hf x hx).symm
    have hq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    conv_rhs => rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [he, hs, mul_one] at hcap
  have : (5 : ℚ) ≤ p := by exact_mod_cast h5
  linarith

private theorem clearMass (A : Finset ℕ) (M : ℕ) (hp : ∀ x ∈ A, 0 < x)
    (hd : ∀ x ∈ A, x ∣ M) :
    (M : ℚ) * mass A = ((∑ x ∈ A, M / x : ℕ) : ℚ) := by
  unfold mass
  rw [mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast (hp x hx).ne'
  rw [← div_eq_mul_inv, div_eq_iff hx']
  exact_mod_cast (Nat.div_mul_cancel (hd x hx)).symm

private theorem seven (A T : Finset ℕ) (M : ℕ) (hs : mass A = 1)
    (hp : ∀ x ∈ A, 0 < x) (hm : 7 ∣ M)
    (ht : ∀ x ∈ T, 7 ∣ x ∧ x ∣ M)
    (hc : ∀ x ∈ A, 7 ∣ x → x ∈ T) :
    7 ∣ ∑ x ∈ T, if x ∈ A then M / x else 0 := by
  let U := A.filter (fun x => 7 ∣ x)
  let V := A.filter (fun x => ¬ 7 ∣ x)
  let Q := ∏ x ∈ V, x
  let B := ∑ x ∈ U, M / x
  let C := ∑ x ∈ V, Q / x
  have hu : (M : ℚ) * mass U = B :=
    clearMass U M (fun x h => hp x (mem_filter.mp h).1) (fun x h =>
      (ht x (hc x (mem_filter.mp h).1 (mem_filter.mp h).2)).2)
  have hv : (Q : ℚ) * mass V = C :=
    clearMass V Q (fun x h => hp x (mem_filter.mp h).1)
      (fun _ h => dvd_prod_of_mem (fun x => x) h)
  have hs' : mass U + mass V = 1 := by
    unfold mass U V
    rw [sum_filter_add_sum_filter_not]
    exact hs
  have he : Q * B + M * C = Q * M := by
    have hq : (Q : ℚ) * B + M * (C : ℚ) = (Q : ℚ) * M := by
      rw [← hu, ← hv]
      linear_combination (Q : ℚ) * M * hs'
    exact_mod_cast hq
  have hd : 7 ∣ Q * B := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hm Q) (dvd_mul_of_dvd_left hm C)
    rw [← he, Nat.add_sub_cancel] at h
    exact h
  have h7 : Nat.Prime 7 := by decide
  have hn : ¬ 7 ∣ Q := by
    intro h
    obtain ⟨x,hx,h7x⟩ := (h7.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp h
    exact (mem_filter.mp hx).2 h7x
  have heq : T.filter (fun x => x ∈ A) = U := by
    ext x
    simp only [U,mem_filter]
    exact ⟨fun h => ⟨h.2,(ht x h.1).1⟩,fun h => ⟨hc x h.1 h.2,h.1⟩⟩
  rw [← sum_filter, heq]
  exact (h7.dvd_mul.mp hd).resolve_left hn

private theorem eraseMass (A : Finset ℕ) {x : ℕ} (hx : x ∈ A) :
    (x : ℚ)⁻¹ + mass (A.erase x) = mass A :=
  add_sum_erase A (fun i => (i : ℚ)⁻¹) hx

set_option maxHeartbeats 1200000 in
private theorem fourSize (A : Finset ℕ) (hs : mass A = 1)
    (hr : ∀ x ∈ A, fourOK x) : 15 ≤ A.card := by
  by_contra! h
  have h28 : 28 ∈ A := by
    by_contra hn
    exact (cap_omit28 A (by omega) (fun x hx => ⟨hr x hx,by rintro rfl; contradiction⟩)).ne hs
  have hb (x) (hx : x ∈ A) : x < 82 := by
    have he := cap_four (A.erase x) (by rw [card_erase_of_mem hx]; omega)
      (fun y hy => hr y (mem_erase.mp hy).2)
    have ht := eraseMass A hx
    by_contra! hn
    have hu : (x : ℚ)⁻¹ ≤ (82 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast hn)
    linarith
  have hd := seven A {28,42,56} 168 hs (fun x hx => by have := (hr x hx).1; omega)
    (by decide) (by decide) (by
      intro x hx h7
      have ht : ∀ i : Fin 82, fourOK i.val → 7 ∣ i.val → i.val ∈ ({28,42,56} : Finset ℕ) :=
        by decide
      exact ht ⟨x,hb x hx⟩ (hr x hx) h7)
  by_cases h42 : 42 ∈ A <;> by_cases h56 : 56 ∈ A <;>
    norm_num [Finset.sum_insert, h28, h42, h56] at hd

set_option maxHeartbeats 1200000 in
private theorem threePattern (A : Finset ℕ) (hs : mass A = 1)
    (hr : ∀ x ∈ A, threeOK x) (h : A.card < 16) : 105 ∈ A ∧ (63 ∈ A → 84 ∈ A) := by
  have h42 : 42 ∈ A := by
    by_contra hn
    exact (cap_omit42 A (by omega) (fun x hx => ⟨hr x hx,by rintro rfl; contradiction⟩)).ne hs
  have hb (x) (hx : x ∈ A) : x < 123 := by
    have he := cap_three (A.erase x) (by rw [card_erase_of_mem hx]; omega)
      (fun y hy => hr y (mem_erase.mp hy).2)
    have ht := eraseMass A hx
    by_contra! hn
    have hu : (x : ℚ)⁻¹ ≤ (123 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast hn)
    linarith
  have hd := seven A {42,63,84,105} 1260 hs (fun x hx => by have := (hr x hx).1; omega)
    (by decide) (by decide) (by
      intro x hx h7
      have ht : ∀ i : Fin 123, threeOK i.val → 7 ∣ i.val →
          i.val ∈ ({42,63,84,105} : Finset ℕ) := by decide
      exact ht ⟨x,hb x hx⟩ (hr x hx) h7)
  by_cases h63 : 63 ∈ A <;> by_cases h84 : 84 ∈ A <;> by_cases h105 : 105 ∈ A
  all_goals
    try (norm_num [Finset.sum_insert, h42, h63, h84, h105] at hd)
    try exact ⟨h105, fun _ => h84⟩
    try exact ⟨h105, fun h => (h63 h).elim⟩

set_option maxHeartbeats 1200000 in
private theorem threeSize (A : Finset ℕ) (hs : mass A = 1)
    (hr : ∀ x ∈ A, threeOK x) : 16 ≤ A.card := by
  by_contra! h
  obtain ⟨h105,hopt⟩ := threePattern A hs hr h
  let E := A.erase 105
  have he : (105 : ℚ)⁻¹ + mass E = mass A := by simpa only [Nat.cast_ofNat] using eraseMass A h105
  have hE : E.card ≤ 14 := by unfold E; rw [card_erase_of_mem h105]; omega
  have hrE (x) (hx : x ∈ E) := hr x (mem_erase.mp hx).2
  have h63 : 63 ∉ A := by
    intro h'
    have h84 : 84 ∈ E := mem_erase.mpr ⟨by decide,hopt h'⟩
    have hl := cap_short (E.erase 84) (by rw [card_erase_of_mem h84]; omega)
      (fun y hy => hrE y (mem_erase.mp hy).2)
    have ht := eraseMass E h84
    norm_num at ht
    linarith
  have allSmall (x : ℕ) (hx : threeOK x) (hl : x ≤ 60) : x ∈ E := by
    by_contra hn
    have hu := cap_filled (insert x E) (by rw [card_insert_of_notMem hn]; omega) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨hx,by omega⟩
      exact ⟨hrE y hy,fun h' => h63 (h' ▸ (mem_erase.mp hy).2)⟩)
    have ht : mass (insert x E) = (x : ℚ)⁻¹ + mass E := by
      unfold mass
      rw [sum_insert hn]
    have hp := hx.1
    have hq : (60 : ℚ)⁻¹ ≤ (x : ℚ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hl)
    linarith
  let T : List ℕ := [3,6,9,12,18,24,27,30,36,42,45,48,54,60]
  have ht : T.toFinset ⊆ E := by
    have hc : ∀ x ∈ T.toFinset, threeOK x ∧ x ≤ 60 := by unfold T; decide
    intro x hx
    exact (hc x hx).elim (allSmall x)
  have hle : mass T.toFinset ≤ mass E :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
  have hm : mass T.toFinset = 4999 / 5040 := by
    unfold mass
    rw [List.sum_toFinset _ (show T.Nodup by unfold T; decide)]
    norm_num [T, List.sum_cons]
  linarith

private abbrev linked (A : Finset ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ Nat.Coprime a b

private abbrev triangleFree (A : Finset ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Nat.gcd a b = 2 → Nat.gcd a c = 2 → Nat.gcd b c ≠ 2

private theorem primePower {p x : ℕ} (hp : p.Prime) (k : ℕ)
    (h : ¬ Nat.Coprime (p ^ k) x) : p ∣ x := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
  have he := hq.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_left _ _))
  rw [← (Nat.prime_dvd_prime_iff_eq hq hp).mp he]
  exact hd.trans (Nat.gcd_dvd_right _ _)

private theorem evenGcd {a x : ℕ} (ha : a = 4 ∨ a = 6) (hx : 2 ∣ x)
    (hn : ¬ a ∣ x) : Nat.gcd a x = 2 := by
  have hd := Nat.gcd_dvd_left a x
  have ht := Nat.dvd_gcd (show 2 ∣ a by omega) hx
  have he : Nat.gcd a x ≠ a := by
    intro h
    have ht' := Nat.gcd_dvd_right a x
    rw [h] at ht'
    exact hn ht'
  have hl := Nat.le_of_dvd (show 0 < a by omega) hd
  have chk : ∀ i j : Fin 7, (i.val = 4 ∨ i.val = 6) → j.val ∣ i.val →
      2 ∣ j.val → j.val ≠ i.val → j.val = 2 := by decide
  exact chk ⟨a,by omega⟩ ⟨Nat.gcd a x,by omega⟩ ha hd ht he

set_option maxHeartbeats 1200000 in
private theorem fourBranch (A : Finset ℕ) (hm : A.card ≤ 18) (hs : mass A = 1)
    (hmin : ∀ x ∈ A, 4 ≤ x) (hp : linked A) (hn : triangleFree A) (h4 : 4 ∈ A) :
    6 ∈ A ∧ ∀ x ∈ A, fourOK x := by
  have he (x) (hx : x ∈ A) : 2 ∣ x := primePower Nat.prime_two 2 (hp 4 h4 x hx)
  have ht (a) (ha : a ∈ A) (hg : Nat.gcd 4 a = 2) (x) (hx : x ∈ A) :
      4 ∣ x ∨ Nat.gcd a x ≠ 2 := by
    by_cases h : 4 ∣ x
    · exact Or.inl h
    exact Or.inr (hn 4 h4 a ha x hx hg (evenGcd (Or.inl rfl) (he x hx) h))
  have h6 : 6 ∈ A := by
    by_contra h6
    by_cases h10 : 10 ∈ A
    · exact (cap_with10 A hm fun x hx =>
        ⟨hmin x hx, he x hx, ne_of_mem_of_not_mem hx h6, ht 10 h10 (by decide) x hx⟩).ne hs
    by_cases h14 : 14 ∈ A
    · exact (cap_with14 A hm fun x hx =>
        ⟨hmin x hx, he x hx, ne_of_mem_of_not_mem hx h6, ne_of_mem_of_not_mem hx h10,
          ht 14 h14 (by decide) x hx⟩).ne hs
    by_cases h18 : 18 ∈ A
    · exact (cap_with18 A hm fun x hx =>
        ⟨hmin x hx, he x hx, ne_of_mem_of_not_mem hx h6, ne_of_mem_of_not_mem hx h10,
          ne_of_mem_of_not_mem hx h14, ht 18 h18 (by decide) x hx⟩).ne hs
    exact (cap_none A hm fun x hx =>
      ⟨hmin x hx, he x hx, ne_of_mem_of_not_mem hx h6, ne_of_mem_of_not_mem hx h10,
        ne_of_mem_of_not_mem hx h14, ne_of_mem_of_not_mem hx h18⟩).ne hs
  refine ⟨h6,fun x hx => ⟨hmin x hx,?_⟩⟩
  rcases ht 6 h6 (by decide) x hx with h | h
  · exact Or.inl h
  exact Or.inr (Classical.byContradiction fun he' => h (evenGcd (Or.inr rfl) (he x hx) he'))

set_option maxHeartbeats 1200000 in
private theorem largeBranch (A : Finset ℕ) (hm : A.card ≤ 18) (hs : mass A = 1)
    (hmin : ∀ x ∈ A, 5 ≤ x) (hp : linked A) (hn : triangleFree A) : False := by
  have hc (x) (hx : x ∈ A) (h : Nat.Prime x) : False :=
    primeMass A hm hs (fun y hy => by have := hmin y hy; omega) x (hmin x hx)
      (fun y hy => Classical.byContradiction fun hd => hp x hx y hy (h.coprime_iff_not_dvd.mpr hd))
  have h6 (x) (hx : x ∈ A) : 6 ≤ x := by
    have := hmin x hx
    have h : x ≠ 5 := by rintro rfl; exact hc 5 hx (by decide)
    omega
  by_cases h9 : 9 ∈ A
  · exact (cap_nine A hm fun x hx =>
      ⟨h6 x hx,primePower (by decide : Nat.Prime 3) 2 (hp 9 h9 x hx)⟩).ne hs
  have he (h8 : 8 ∈ A) (x) (hx : x ∈ A) : 2 ∣ x :=
    primePower Nat.prime_two 3 (hp 8 h8 x hx)
  by_cases h10 : 10 ∈ A
  · by_cases ha : 6 ∈ A
    · have h14 : 14 ∉ A := fun h => hn 6 ha 10 h10 14 h (by decide) (by decide) (by decide)
      have h22 : 22 ∉ A := fun h => hn 6 ha 10 h10 22 h (by decide) (by decide) (by decide)
      by_cases h8 : 8 ∈ A
      · exact (cap_both A hm fun x hx => ⟨h6 x hx,he h8 x hx,
          ne_of_mem_of_not_mem hx h14,ne_of_mem_of_not_mem hx h22⟩).ne hs
      exact (cap_noEight A hm fun x hx => ⟨h6 x hx,hp 10 h10 x hx,
        ne_of_mem_of_not_mem hx h8,ne_of_mem_of_not_mem hx h14,ne_of_mem_of_not_mem hx h22⟩).ne hs
    exact (cap_ten A hm fun x hx =>
      ⟨by have := h6 x hx; have := ne_of_mem_of_not_mem hx ha; omega,hp 10 h10 x hx⟩).ne hs
  by_cases h8 : 8 ∈ A
  · exact (cap_eight A hm fun x hx =>
      ⟨h6 x hx,he h8 x hx,ne_of_mem_of_not_mem hx h10⟩).ne hs
  exact (cap_composite A hm fun x hx => ⟨hmin x hx,hc x hx,ne_of_mem_of_not_mem hx h8,
    ne_of_mem_of_not_mem hx h9,ne_of_mem_of_not_mem hx h10⟩).ne hs

set_option maxHeartbeats 1200000 in
private theorem restrict_indices {G : Type} [Group G] [Fintype G] {k : ℕ}
    (hk : k ≤ 18) (P : Erdos274.Group.ExactCovering G (Fin k)) :
    let n := fun i => (P.parts i).index
    Function.Injective n → (∀ i, 3 ≤ n i) →
    (∑ i, (n i : ℚ)⁻¹ = 1) →
    (16 ≤ k ∧ (∃ i, n i = 3) ∧ (∀ i, 3 ∣ n i) ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ i, n i ≠ 3 * p)) ∨
    (15 ≤ k ∧ (∃ i, n i = 4) ∧ (∃ i, n i = 6) ∧
      (∀ i, 4 ∣ n i ∨ 6 ∣ n i)) := by
  classical
  intro n hi hmin hs
  let A := univ.image n
  have hm : A.card = k := by
    unfold A
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hu : A.card ≤ 18 := hm.le.trans hk
  have hsum : mass A = 1 := by
    unfold mass A
    rw [sum_image hi.injOn]
    exact hs
  have mem (i) : n i ∈ A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have low (x) (hx : x ∈ A) : 3 ≤ x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hmin i
  have hp : linked A := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    by_cases he : i = j
    · subst j
      intro h
      change Nat.gcd (n i) (n i) = 1 at h
      have hdiv : n i ∣ Nat.gcd (n i) (n i) := Nat.dvd_gcd dvd_rfl dvd_rfl
      rw [h] at hdiv
      have hle := Nat.le_of_dvd (by decide) hdiv
      have := hmin i
      omega
    exact incompatible (P.parts i) (P.parts j)
      (P.disjoint (Set.mem_univ _) (Set.mem_univ _) he)
  by_cases h3 : 3 ∈ A
  · obtain ⟨a,_,ha⟩ := mem_image.mp h3
    have hd (i) : 3 ∣ n i :=
      Classical.byContradiction fun h => hp 3 h3 _ (mem i) ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h)
    have ex : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ i, n i ≠ 3 * p :=
      excludePrimeCell hk P hi a ha
    have hr : ∀ x ∈ A, threeOK x := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨hmin i,hd i,ex 5 (by decide) (by decide) i,ex 7 (by decide) (by decide) i,
        ex 11 (by decide) (by decide) i,ex 13 (by decide) (by decide) i,
        ex 17 (by decide) (by decide) i,ex 19 (by decide) (by decide) i⟩
    exact Or.inl ⟨(threeSize A hsum hr).trans hm.le,⟨a,ha⟩,hd,ex⟩
  have h4min (x) (hx : x ∈ A) : 4 ≤ x := by
    have := low x hx
    have := ne_of_mem_of_not_mem hx h3
    omega
  have hn : triangleFree A := by
    have diff (i j) (h : Nat.gcd (n i) (n j) = 2) : i ≠ j := by
      rintro rfl
      have hdiv : n i ∣ Nat.gcd (n i) (n i) := Nat.dvd_gcd dvd_rfl dvd_rfl
      rw [h] at hdiv
      have hle := Nat.le_of_dvd (by decide) hdiv
      have := hmin i
      omega
    intro x hx y hy z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    intro r s t
    exact noTriangle (P.parts i) (P.parts j) (P.parts l)
      (P.disjoint (Set.mem_univ _) (Set.mem_univ _) (diff i j r))
      (P.disjoint (Set.mem_univ _) (Set.mem_univ _) (diff i l s))
      (P.disjoint (Set.mem_univ _) (Set.mem_univ _) (diff j l t)) r s t
  by_cases h4 : 4 ∈ A
  · obtain ⟨h6,hr⟩ := fourBranch A hu hsum h4min hp hn h4
    obtain ⟨i,_,hi'⟩ := mem_image.mp h4
    obtain ⟨j,_,hj⟩ := mem_image.mp h6
    exact Or.inr ⟨(fourSize A hsum hr).trans hm.le,⟨i,hi'⟩,⟨j,hj⟩,fun l => (hr _ (mem l)).2⟩
  exact (largeBranch A hu hsum (fun x hx => by
    have := h4min x hx
    have := ne_of_mem_of_not_mem hx h4
    omega) hp hn).elim

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.H1 := by
  intro h1 h2 G _ _ hG k _ hk P hcore hmin hs n hspecial
  classical
  by_contra! hd
  have hi : Function.Injective n := by
    intro i j h
    by_contra hn
    exact hd i j hn h
  rcases restrict_indices hk P hi hmin hs with ⟨hl,ha,hdiv,hex⟩ | ⟨hl,ha,hb,hdiv⟩
  · exact h1 G hG hl hk P hcore hi hdiv hex ha hs hspecial
  · exact h2 G hG hl hk P hcore hi ha hb hdiv hs

end OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R4
