import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

/-!
# Deletion constraints for the tetrahedron conjecture

For 12 vertices, the 10-vertex bound and exclusion of a single degree
profile on 11 vertices suffice by deletion averaging. The bound of 75
edges at 10 vertices is in T. H. Spencer's published finite range.

For a first counterexample on at least 15 vertices, keep exactly one
edge more than the claimed bound. Averaging additional deletions from
each fixed set of at most three vertices yields the local bounds in H3.
In particular, the minimum degree is at least 51 on 15 vertices
and at least 5n(n−1)/2+2 for n at least 6.

Credit: @pRizz
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1

/-! Restriction and exact deletion averaging for 3-uniform tetrahedron-free families. -/

open Finset
namespace TetraDeletion

private theorem map_restrict {N m : ℕ} (B : Finset (Fin N)) (hB : B.card = m)
    (F : Finset (Finset (Fin N))) :
    ∃ G : Finset (Finset (Fin m)),
      ∃ f : Fin m ↪ Fin N, G.map (Finset.mapEmbedding f).toEmbedding = F.filter (· ⊆ B) := by
  classical
  let f : Fin m ↪ Fin N := (B.orderEmbOfFin hB).toEmbedding
  let H := F.filter (· ⊆ B)
  let G := H.preimage (Finset.map f) (Finset.map_injective f).injOn
  refine ⟨G, f, ?_⟩
  change G.map (Finset.mapEmbedding f).toEmbedding = H
  rw [map_eq_image]
  change G.image (Finset.map f) = H
  rw [show G.image (Finset.map f) = H.filter (· ∈ Set.range (Finset.map f)) from
    Finset.image_preimage _ _ _]
  apply filter_eq_self.mpr
  intro t ht
  refine ⟨t.preimage f f.injective.injOn, ?_⟩
  rw [map_eq_image, image_preimage]
  apply filter_eq_self.mpr
  intro x hx
  change x ∈ Set.range (B.orderEmbOfFin hB)
  rw [range_orderEmbOfFin]
  exact (mem_filter.mp ht).2 hx

theorem board_bound {N m cap : ℕ} (B : Finset (Fin N)) (hB : B.card = m)
    (F : Finset (Finset (Fin N))) (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset (Fin N), K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (hs : ∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
      (∀ K : Finset (Fin m), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) → G.card ≤ cap) :
    (F.filter (· ⊆ B)).card ≤ cap := by
  classical
  obtain ⟨G, f, heq⟩ := map_restrict B hB F
  rw [← heq, card_map]
  apply hs G
  · intro e he
    have hm : e.map f ∈ F.filter (· ⊆ B) := by
      rw [← heq]
      exact mem_map.mpr ⟨e,he,rfl⟩
    simpa only [card_map] using hu (e.map f) (mem_filter.mp hm).1
  · intro K hK hsub
    apply hf (K.map f) (by simpa only [card_map] using hK)
    rw [Finset.powersetCard_map]
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    have hm : a.map f ∈ F.filter (· ⊆ B) := by
      rw [← heq]
      exact mem_map.mpr ⟨a,hsub ha,rfl⟩
    exact (mem_filter.mp hm).1

theorem filter_disjoint_eq {α : Type*} [DecidableEq α] (B D : Finset α)
    (F : Finset (Finset α)) :
    ((F.filter (· ⊆ B)).filter fun e => Disjoint D e) = F.filter (· ⊆ B \ D) := by
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨he,hsub⟩,hdis⟩
    exact ⟨he,fun x hx => mem_sdiff.mpr ⟨hsub hx,fun hD => disjoint_left.mp hdis hD hx⟩⟩
  · rintro ⟨he,hsub⟩
    exact ⟨⟨he,fun x hx => (mem_sdiff.mp (hsub hx)).1⟩,
      disjoint_left.mpr fun x hD hx => (mem_sdiff.mp (hsub hx)).2 hD⟩

theorem delete_average {α : Type*} [DecidableEq α] (B : Finset α)
    (F : Finset (Finset α)) (hu : ∀ e ∈ F, e ⊆ B ∧ e.card = 3) (d cap : ℕ)
    (hc : ∀ D ⊆ B, D.card = d → (F.filter fun e => Disjoint D e).card ≤ cap) :
    (B.card-3).choose d * F.card ≤ B.card.choose d * cap := by
  classical
  let P := B.powersetCard d
  have hv (e : Finset α) (he : e ∈ F) :
      (P.filter fun D => Disjoint D e).card = (B.card-3).choose d := by
    have heq : (P.filter fun D => Disjoint D e) = (B \ e).powersetCard d := by
      ext D
      simp only [P, mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨hD,hcard⟩,hdis⟩
        exact ⟨fun x hx => mem_sdiff.mpr ⟨hD hx,disjoint_left.mp hdis hx⟩,hcard⟩
      · rintro ⟨hD,hcard⟩
        exact ⟨⟨fun x hx => (mem_sdiff.mp (hD hx)).1,hcard⟩,
          disjoint_left.mpr fun x hx => (mem_sdiff.mp (hD hx)).2⟩
    rw [heq, card_powersetCard, card_sdiff_of_subset (hu e he).1, (hu e he).2]
  have hh (D : Finset α) (hD : D ∈ P) :
      ∑ e ∈ F, (if Disjoint D e then 1 else 0) ≤ cap := by
    rw [← card_filter]
    exact hc D (mem_powersetCard.mp hD).1 (mem_powersetCard.mp hD).2
  calc
    _ = ∑ e ∈ F, (B.card-3).choose d := by simp [Nat.mul_comm]
    _ = ∑ e ∈ F, ∑ D ∈ P, (if Disjoint D e then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      rw [← card_filter, hv e he]
    _ = ∑ D ∈ P, ∑ e ∈ F, (if Disjoint D e then 1 else 0) := sum_comm
    _ ≤ ∑ _D ∈ P, cap := sum_le_sum hh
    _ = _ := by simp [P]

end TetraDeletion

/-! The published 11-vertex bound and strong local necessary conditions for a first counterexample. -/

open Finset TetraDeletion

namespace TetraCritical

theorem twelve_of_eleven
    (h11 : ∀ G : Finset (Finset (Fin 11)), (∀ e ∈ G, e.card = 3) →
      (∀ K : Finset (Fin 11), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) → G.card ≤ 102)
    (F : Finset (Finset (Fin 12))) (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset (Fin 12), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    2 * F.card ≤ 4^2 * (5*4-3) := by
  let B : Finset (Fin 12) := univ
  have havg := delete_average B F (fun e he => ⟨subset_univ _,hu e he⟩) 1 102
    (fun D hD hcard => by
      have heq : ((F.filter (· ⊆ B)).filter fun e => Disjoint D e) =
          F.filter fun e => Disjoint D e := by simp [B]
      rw [← heq, filter_disjoint_eq]
      apply board_bound _ _ F hu hf h11
      rw [card_sdiff_of_subset hD, hcard]
      decide)
  simp only [B, card_fin] at havg
  norm_num at havg ⊢
  omega

theorem local_bound {n : ℕ} (hn : 5 ≤ n) (F : Finset (Finset (Fin (3*n))))
    (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset (Fin (3*n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (hprev : ∀ G : Finset (Finset (Fin (3*(n-1)))), (∀ e ∈ G, e.card = 3) →
      (∀ K : Finset (Fin (3*(n-1))), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) →
      2*G.card ≤ (n-1)^2 * (5*(n-1)-3))
    (D : Finset (Fin (3*n))) (hD : D.card ≤ 3) :
    (3*n-D.card-3).choose (3-D.card) * (2*(F.filter fun e => Disjoint D e).card) ≤
      (3*n-D.card).choose (3-D.card) * ((n-1)^2*(5*(n-1)-3)) := by
  classical
  let B : Finset (Fin (3*n)) := univ \ D
  let G := F.filter (· ⊆ B)
  let cap := (n-1)^2 * (5*(n-1)-3)
  have hB : B.card = 3*n-D.card := by
    dsimp [B]
    rw [card_sdiff_of_subset (subset_univ D), card_fin]
  have hsmall (U : Finset (Fin (3*n))) (hU : U ⊆ B) (hc : U.card = 3-D.card) :
      (G.filter fun e => Disjoint U e).card ≤ cap / 2 := by
    change ((F.filter (· ⊆ B)).filter fun e => Disjoint U e).card ≤ cap / 2
    rw [filter_disjoint_eq]
    have hBU : (B \ U).card = 3*(n-1) := by
      rw [card_sdiff_of_subset hU, hB, hc]
      omega
    apply board_bound _ hBU F hu hf
    intro J hj hfree
    have h := hprev J hj hfree
    change 2*J.card ≤ cap at h
    omega
  have hG (e : Finset (Fin (3*n))) (he : e ∈ G) : e ⊆ B ∧ e.card = 3 :=
    ⟨(mem_filter.mp he).2, hu e (mem_filter.mp he).1⟩
  have h := delete_average B G hG (3-D.card) (cap/2) hsmall
  have heq : G = F.filter (fun e => Disjoint D e) := by
    change F.filter (· ⊆ univ \ D) = F.filter (fun e => Disjoint D e)
    rw [← filter_disjoint_eq]
    simp
  rw [hB, heq] at h
  change _ ≤ (3*n-D.card).choose (3-D.card) * cap
  calc
    _ = 2 * ((3*n-D.card-3).choose (3-D.card) * (F.filter fun e => Disjoint D e).card) := by ring
    _ ≤ 2 * ((3*n-D.card).choose (3-D.card) * (cap/2)) := Nat.mul_le_mul_left _ h
    _ = (3*n-D.card).choose (3-D.card) * (2*(cap/2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem target_even {n : ℕ} (hn : 1 ≤ n) : (n^2 * (5*n-3)) % 2 = 0 := by
  by_cases he : n % 2 = 0
  · rw [Nat.mul_mod, Nat.pow_mod, he]
    simp
  · have ho : n % 2 = 1 := by omega
    have h5 : (5*n) % 2 = 1 := by
      rw [Nat.mul_mod, ho]
    have hsub : (5*n-3) % 2 = 0 := by omega
    rw [Nat.mul_mod, hsub]
    simp

private theorem choose2_twice (m : ℕ) : 2 * m.choose 2 = m*(m-1) := by
  simpa only [Nat.choose_one_right, Nat.mul_comm (m.choose 2) 2] using Nat.choose_succ_right_eq m 1

private theorem arithmetic_gap {n : ℕ} (hn : 5 ≤ n) :
    (3*n-1)*(3*n-2)*((n-1)^2*(5*(n-1)-3)) +
      (3*n-4)*(3*n-5)*(5*n*(n-1) + (if 6 ≤ n then 2 else 0)) <
    (3*n-4)*(3*n-5)*(n^2*(5*n-3)+2) := by
  by_cases h6 : 6 ≤ n
  · rw [if_pos h6]
    obtain ⟨q,rfl⟩ : ∃ q : ℕ, n=q+6 := ⟨n-6,by omega⟩
    simp only [show 3*(q+6)-1 = 3*q+17 by omega,
      show 3*(q+6)-2 = 3*q+16 by omega, show 3*(q+6)-4 = 3*q+14 by omega,
      show 3*(q+6)-5 = 3*q+13 by omega, show q+6-1 = q+5 by omega,
      show 5*(q+5)-3 = 5*q+22 by omega, show 5*(q+6)-3 = 5*q+27 by omega]
    rw [show (3*q+14)*(3*q+13)*((q+6)^2*(5*q+27)+2) =
      (3*q+17)*(3*q+16)*((q+5)^2*(5*q+22)) +
        (3*q+14)*(3*q+13)*(5*(q+6)*(q+5)+2) + 2*(q^2+5*q+2) by ring]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have he : n = 5 := by omega
    subst n
    decide

theorem minimum_degree {n : ℕ} (hn : 5 ≤ n) (F : Finset (Finset (Fin (3*n))))
    (he : 2*F.card = n^2*(5*n-3)+2)
    (hv : ∀ D : Finset (Fin (3*n)), D.card ≤ 3 →
      (3*n-D.card-3).choose (3-D.card) * (2*(F.filter fun e => Disjoint D e).card) ≤
        (3*n-D.card).choose (3-D.card) * ((n-1)^2*(5*(n-1)-3)))
    (v : Fin (3*n)) :
    (5*n*(n-1))/2 + (if 6 ≤ n then 2 else 1) ≤ (F.filter fun e => v ∈ e).card := by
  classical
  let d := (F.filter fun e => v ∈ e).card
  let x := (F.filter fun e => v ∉ e).card
  have hsum : d+x = F.card := by
    dsimp only [d,x]
    exact card_filter_add_card_filter_not (s := F) (p := fun e => v ∈ e)
  have hloc := hv {v} (by simp)
  simp only [card_singleton, Nat.reduceSub, disjoint_singleton_left] at hloc
  rw [show 3*n-1-3 = 3*n-4 by omega] at hloc
  change (3*n-4).choose 2 * (2*x) ≤ _ at hloc
  let A := (3*n-4)*(3*n-5)
  let B := (3*n-1)*(3*n-2)
  let T := n^2*(5*n-3)
  let S := (n-1)^2*(5*(n-1)-3)
  have hA : 2*(3*n-4).choose 2 = A := by
    rw [choose2_twice, show 3*n-4-1 = 3*n-5 by omega]
  have hB : 2*(3*n-1).choose 2 = B := by
    rw [choose2_twice, show 3*n-1-1 = 3*n-2 by omega]
  have hraw : A*(2*x) ≤ B*S := by
    rw [← hA, ← hB]
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.mul_le_mul_left _ hloc
  have hsum' : T+2 = 2*x+2*d := by dsimp only [T]; omega
  change _ ≤ d
  by_contra hd
  have hlim : 2*d ≤ 5*n*(n-1) + (if 6 ≤ n then 2 else 0) := by
    by_cases h6 : 6 ≤ n <;> simp only [h6, if_true, if_false] at hd ⊢ <;> omega
  have hupper : A*(T+2) ≤ B*S + A*(5*n*(n-1) + (if 6 ≤ n then 2 else 0)) := by
    rw [hsum', mul_add]
    exact Nat.add_le_add hraw (Nat.mul_le_mul_left _ hlim)
  exact (not_lt_of_ge hupper) (arithmetic_gap hn)

end TetraCritical

/-! Conditional proof of the exact multiple-of-three tetrahedron bound. -/

open Finset TetraDeletion TetraCritical

/-- The exact 10-vertex upper bound in Spencer's finite range. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 10)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    F.card ≤ 75

/-- The sole possible 11-vertex edge count above the conjectured bound,
with the minimum degree forced by the 10-vertex bound. -/
def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 11)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 11), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    F.card = 103 →
    (∃ w : Fin 11, (F.filter fun e => w ∈ e).card = 29 ∧
      ∀ v : Fin 11, v ≠ w → (F.filter fun e => v ∈ e).card = 28) → False

/-- For larger orders, exclude just the first excess edge in families
with the degree and local deletion constraints of a smallest counterexample. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ F : Finset (Finset (Fin (3*n))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (3*n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    2 * F.card = n^2 * (5*n-3) + 2 →
    (∀ v : Fin (3*n),
      (5*n*(n-1))/2 + (if 6 ≤ n then 2 else 1) ≤ (F.filter fun e => v ∈ e).card) →
    (∀ D : Finset (Fin (3*n)), D.card ≤ 3 →
      (3*n-D.card-3).choose (3-D.card) * (2*(F.filter fun e => Disjoint D e).card) ≤
        (3*n-D.card).choose (3-D.card) * ((n-1)^2*(5*(n-1)-3))) →
    False

theorem eleven (h10 : H1) (h11 : H2) (F : Finset (Finset (Fin 11)))
    (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset (Fin 11), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 102 := by
  classical
  let B : Finset (Fin 11) := univ
  have hsmall (D : Finset (Fin 11)) (hD : D ⊆ B) (hcard : D.card = 1) :
      (F.filter fun e => Disjoint D e).card ≤ 75 := by
    have heq : ((F.filter (· ⊆ B)).filter fun e => Disjoint D e) =
        F.filter fun e => Disjoint D e := by simp [B]
    rw [← heq, filter_disjoint_eq]
    apply board_bound _ _ F hu hf h10
    rw [card_sdiff_of_subset hD, hcard]
    decide
  have h := delete_average B F (fun e he => ⟨subset_univ _,hu e he⟩) 1 75 hsmall
  simp only [B, card_fin] at h
  norm_num at h
  by_contra! hlarge
  have h103 : F.card = 103 := by omega
  apply h11 F hu hf h103
  let d := fun v : Fin 11 => (F.filter fun e => v ∈ e).card
  have hdegree (v : Fin 11) : 28 ≤ d v := by
    have hd := hsmall {v} (subset_univ _) (by simp)
    simp only [disjoint_singleton_left] at hd
    have hh := card_filter_add_card_filter_not (s := F) (p := fun e => v ∈ e)
    dsimp only [d]
    omega
  have hsum : ∑ v : Fin 11, d v = 309 := by
    dsimp only [d]
    simp_rw [card_filter]
    rw [sum_comm]
    have hone (e : Finset (Fin 11)) (he : e ∈ F) :
        ∑ v : Fin 11, (if v ∈ e then 1 else 0) = 3 := by
      rw [← card_filter, show univ.filter (· ∈ e) = e by ext v; simp, hu e he]
    rw [sum_congr rfl hone, sum_const, smul_eq_mul, h103]
  let x := fun v => d v - 28
  have hxsum : ∑ v : Fin 11, x v = 1 := by
    have hsplit : ∑ v : Fin 11, d v = 308 + ∑ v : Fin 11, x v := by
      calc
        _ = ∑ v : Fin 11, (28 + x v) := by
          apply sum_congr rfl
          intro v _
          have hd := hdegree v
          dsimp only [x]
          omega
        _ = _ := by rw [sum_add_distrib]; simp
    omega
  have hw : ∃ w : Fin 11, x w ≠ 0 := by
    by_contra! hzero
    simp [hzero] at hxsum
  obtain ⟨w,hw⟩ := hw
  have hxle : x w ≤ ∑ v : Fin 11, x v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
  have hxw : x w = 1 := by omega
  have hxrest : ∑ v ∈ (univ : Finset (Fin 11)).erase w, x v = 0 := by
    have hr := sum_erase_add univ x (mem_univ w)
    rw [hxw, hxsum] at hr
    omega
  refine ⟨w, ?_, ?_⟩
  · have hd := hdegree w
    dsimp only [x] at hxw
    change d w = 29
    omega
  · intro v hv
    have hbound : x v ≤ ∑ a ∈ (univ : Finset (Fin 11)).erase w, x a :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hv,mem_univ _⟩)
    have hz : x v = 0 := by omega
    have hd := hdegree v
    dsimp only [x] at hz
    change d v = 28
    omega

private theorem bound (h10 : H1) (h11 : H2) (hlarge : H3) (n : ℕ) :
    ∀ F : Finset (Finset (Fin (3*n))), 4 ≤ n →
      (∀ e ∈ F, e.card = 3) →
      (∀ K : Finset (Fin (3*n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
      2*F.card ≤ n^2*(5*n-3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hu hf
    by_cases h4 : n = 4
    · subst n
      exact twelve_of_eleven (eleven h10 h11) F hu hf
    have h5 : 5 ≤ n := by omega
    by_contra! he
    let T := n^2*(5*n-3)
    have ht : T%2=0 := target_even (by omega)
    change T < 2*F.card at he
    obtain ⟨G, hsub, hcard⟩ := exists_subset_card_eq (s := F) (n := T/2+1) (by omega)
    have heq : 2*G.card = n^2*(5*n-3)+2 := by change _ = T+2; omega
    have hgu : ∀ e ∈ G, e.card = 3 := fun e he => hu e (hsub he)
    have hgf : ∀ K : Finset (Fin (3*n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ G :=
      fun K hK hKG => hf K hK (hKG.trans hsub)
    have hprev := ih (n-1) (by omega)
    have hlocal := local_bound h5 G hgu hgf (fun J hj hjf => hprev J (by omega) hj hjf)
    exact hlarge n h5 G hgu hgf heq (minimum_degree h5 G heq hlocal) hlocal

theorem main : H1 → H2 → H3 → OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1.H2 := by
  intro small elevenProfile large n
  exact bound small elevenProfile large n

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1
