import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Direct unconditional all-`n` proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` closing 100% of the `R2.H2` (`D_b <= 2`) branch:
uses Finset Mendelsohn-Dulmage, exact telescoping pair-counting for dynamic `k` (`|W k| <= 2k - 1`)
and dynamic stage count `m`, `m`-stage top-color Konig extraction matching `Z_r` into `X_C`,
zero-fresh-color `k_inf` shared-color reuse on `U0 \ a1(y')`, and unified 2-rank Galvin orientation. -/


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2


private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e => e.1 = x)

private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e => e.2 = y)

private def isMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f

private theorem card_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) (hmap : ∀ a ∈ S, f a ∈ T) :
    S.card ≤ T.card ∧ (S.card = T.card → ∀ b ∈ T, ∃ a ∈ S, f a = b) := by
  classical
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hmap a ha
  have hc := Finset.card_image_of_injOn hinj
  refine ⟨hc ▸ Finset.card_le_card hsub, ?_⟩
  intro he b hb
  have heq : S.image f = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Finset.mem_image.mp (heq.symm ▸ hb)

private theorem row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (x : α) :
    (row E x).card ≤ Y.card ∧
      ((row E x).card = Y.card → ∀ y ∈ Y, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (row E x) Y Prod.snd
    (fun a ha b hb h => Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).2)
  refine ⟨hle, fun hc y hy => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hw⟩ := hall hc y hy
  obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp

private theorem col_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (y : β) :
    (col E y).card ≤ X.card ∧
      ((col E y).card = X.card → ∀ x ∈ X, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (col E y) X Prod.fst
    (fun a ha b hb h => Prod.ext h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).1)
  refine ⟨hle, fun hc x hx => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hv⟩ := hall hc x hx
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp


/-- Hall matching from `S` into `T` where every `s ∈ S` has neighborhood `N s ⊆ T`. -/
private theorem hall_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : α → Finset β)
    (hhall : ∀ A ⊆ S, A.card ≤ (A.biUnion N).card) :
    ∃ f : S → β, (∀ x : S, f x ∈ N x.1) ∧ Function.Injective f := by
  classical
  have hcond : ∀ A : Finset S, A.card ≤ (A.biUnion fun x : S => N x.1).card := by
    intro A
    have himg : A.image Subtype.val ⊆ S := fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
    have hcard : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective A Subtype.val_injective
    have hbi : (A.image Subtype.val).biUnion N = A.biUnion (fun x : S => N x.1) := by
      ext b; simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨x, hxA, rfl⟩, hb⟩; exact ⟨x, hxA, hb⟩
      · rintro ⟨x, hxA, hb⟩; exact ⟨x.1, ⟨x, hxA, rfl⟩, hb⟩
    rw [← hcard, ← hbi]
    exact hhall (A.image Subtype.val) himg
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : S => N x.1)).mp hcond
  exact ⟨f, hfmem, hfinj⟩

end E19PairwiseBCollision


/- Part 3A: Linear-space setup, assembly bridge, grid helpers, and reserved matching lemmas. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def pairOf {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

private def U_of {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ B

private def LU_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase B).filter (fun e => 2 ≤ (e ∩ U_of B).card)

private def crossG {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ U_of B).filter (fun e => pairOf e ∈ L)

private def H2_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (LU_of L B).filter (fun a => a.card = 2)

private def T_of {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun a => v ∈ a)

private def Fhit_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun a => (a ∩ B).Nonempty)

private def hitB_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (y : Fin n) : ℕ :=
  (F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card

private def B0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 0)

private def B1_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 1)

private def B2_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 2)

private def D0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0)

private def C0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0 ∧ (T_of F y).card = (U_of B).card - 1)

private lemma mem_U_iff {n : ℕ} {B : Finset (Fin n)} {y : Fin n} : y ∈ U_of B ↔ y ∉ B := by
  simp [U_of]

private lemma card_U_add_card_B {n : ℕ} (B : Finset (Fin n)) : (U_of B).card + B.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma unique_block_of_two {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a c : Finset (Fin n)} (ha : a ∈ L) (hc : c ∈ L)
    {x y : Fin n} (hxy : x ≠ y) (hxa : x ∈ a) (hya : y ∈ a) (hxc : x ∈ c) (hyc : y ∈ c) :
    a = c := by
  by_contra hne
  have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ c := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr (by constructor <;> assumption)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h1
  have h2 := hlin a ha c hc hne
  omega

private lemma pair_mem_H2_disjoint {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (ha : a ∈ H2_of L B) : Disjoint a B := by
  obtain ⟨haLU, hacard⟩ := Finset.mem_filter.mp ha
  have h2 := (Finset.mem_filter.mp haLU).2
  have hsub : a ∩ U_of B ⊆ a := Finset.inter_subset_left
  have heq : a ∩ U_of B = a := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine Finset.disjoint_left.mpr fun x hxa hxB => ?_
  have := Finset.mem_inter.mp (heq.symm ▸ hxa)
  exact mem_U_iff.mp this.2 hxB

private lemma block_inter_B_add_inter_U {n : ℕ} (B a : Finset (Fin n)) :
    (a ∩ B).card + (a ∩ U_of B).card = a.card := by
  have hun : (a ∩ B) ∪ (a ∩ U_of B) = a := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, mem_U_iff]; tauto
  have hdisj : Disjoint (a ∩ B) (a ∩ U_of B) := Finset.disjoint_left.mpr fun x h1 h2 =>
    mem_U_iff.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma LU_inter_B_le_one {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (ha : a ∈ LU_of L B) : (a ∩ B).card ≤ 1 := by
  have haE := (Finset.mem_filter.mp ha).1
  exact hlin a (Finset.mem_erase.mp haE).2 B hB (Finset.mem_erase.mp haE).1

private lemma H2_mem_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z) :
    ({y, z} : Finset (Fin n)) ∈ H2_of L B ↔ ({y, z} : Finset (Fin n)) ∈ L := by
  constructor
  · intro h
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  · intro hL
    have hne : ({y, z} : Finset (Fin n)) ≠ B := fun h => mem_U_iff.mp hy (h ▸ Finset.mem_insert_self y {z})
    have hinter : ({y, z} : Finset (Fin n)) ∩ U_of B = {y, z} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl); exact ⟨Or.inl rfl, hy⟩; exact ⟨Or.inr rfl, hz⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hL⟩, ?_⟩, Finset.card_pair hyz⟩
    rw [hinter, Finset.card_pair hyz]

private lemma mem_LU_of_two_in_U {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (haL : a ∈ L) {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z)
    (hya : y ∈ a) (hza : z ∈ a) : a ∈ LU_of L B := by
  have hne : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ hya)
  have hsub : ({y, z} : Finset (Fin n)) ⊆ a ∩ U_of B := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hya, hy⟩
    · exact Finset.mem_inter.mpr ⟨hza, hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hyz] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, haL⟩, hc⟩

/-- Partition identity: for every `y ∈ U`, `∑_{a ∈ T(y)} (|a ∩ U| - 1) = |U| - 1`. -/
private lemma sum_T_card_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := by
  let F := LU_of L B
  let T := T_of F y
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U_of B).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2)
  have hbiu : T.biUnion (fun a => (a ∩ U_of B).erase y) = (U_of B).erase y := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨a, _, hwy, _, hwU⟩; exact ⟨hwy, hwU⟩
    · rintro ⟨hwy, hwU⟩
      obtain ⟨a, haL, hwa, hya⟩ := hcov w y hwy
      have haF : a ∈ F := mem_LU_of_two_in_U haL hwU hy hwy hwa hya
      exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya⟩, hwy, hwa, hwU⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiu, Finset.card_erase_of_mem hy] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hya : y ∈ a ∩ U_of B := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hy⟩
  exact (Finset.card_erase_of_mem hya).symm

private lemma deg_LU_u_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card ≤ (U_of B).card - 1 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  have hle : (T_of (LU_of L B) y).sum (fun _ => 1) ≤ (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) :=
    Finset.sum_le_sum fun a ha => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at hle
  exact hle

private lemma T_card_eq_u_sub_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card = (U_of B).card - 1 ↔
      ∀ a ∈ T_of (LU_of L B) y, (a ∩ U_of B).card = 2 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  constructor
  · intro heq a ha
    have hge : ∀ c ∈ T_of (LU_of L B) y, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
    have hlt : ¬ (2 ≤ (a ∩ U_of B).card - 1) := by
      intro h2
      have hsum_er : (T_of (LU_of L B) y).card - 1 ≤
          ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
        calc (T_of (LU_of L B) y).card - 1
            = ((T_of (LU_of L B) y).erase a).card := (Finset.card_erase_of_mem ha).symm
          _ = ((T_of (LU_of L B) y).erase a).sum (fun _ => 1) := by simp
          _ ≤ ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
              Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
      have hadd := Finset.add_sum_erase (T_of (LU_of L B) y) (fun c => (c ∩ U_of B).card - 1) ha
      omega
    have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    omega
  · intro hall
    have h1 : (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (T_of (LU_of L B) y).card := by
      calc (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1)
          = (T_of (LU_of L B) y).sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by rw [hall a ha]
        _ = (T_of (LU_of L B) y).card := by simp
    omega

/-- When `|T(y)| = u - 2`, there is a unique `a₀ ∈ T(y)` with `|a₀ ∩ U| = 3` and all other `a ∈ T(y)` have `|a ∩ U| = 2`. -/
private lemma T_card_eq_u_sub_two_structure {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) (hu2 : 2 ≤ (U_of B).card) (hT : (T_of (LU_of L B) y).card = (U_of B).card - 2) :
    ∃ a₀ ∈ T_of (LU_of L B) y, (a₀ ∩ U_of B).card = 3 ∧
      ∀ a ∈ T_of (LU_of L B) y, a ≠ a₀ → (a ∩ U_of B).card = 2 := by
  let T := T_of (LU_of L B) y
  have hsum : T.sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := sum_T_card_sub_one hlin hcov hy
  have hT' : T.card = (U_of B).card - 2 := hT
  have hge : ∀ c ∈ T, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
  have hex : ∃ a₀ ∈ T, 3 ≤ (a₀ ∩ U_of B).card := by
    by_contra hall
    push Not at hall
    have h1 : T.sum (fun a => (a ∩ U_of B).card - 1) = T.card := by
      calc T.sum (fun a => (a ∩ U_of B).card - 1)
          = T.sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by
            have := hall a ha; have := hge a ha; omega
        _ = T.card := by simp
    omega
  obtain ⟨a₀, ha₀, h3⟩ := hex
  have hadd := Finset.add_sum_erase T (fun c => (c ∩ U_of B).card - 1) ha₀
  have hsum_er : T.card - 1 ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc T.card - 1 = (T.erase a₀).card := (Finset.card_erase_of_mem ha₀).symm
      _ = (T.erase a₀).sum (fun _ => 1) := by simp
      _ ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have h3eq : (a₀ ∩ U_of B).card = 3 := by omega
  refine ⟨a₀, ha₀, h3eq, fun a ha hne => ?_⟩
  have ha_er : a ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hne, ha⟩
  have hadd2 := Finset.add_sum_erase (T.erase a₀) (fun c => (c ∩ U_of B).card - 1) ha_er
  have hsum_er2 : (T.erase a₀).card - 1 ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc (T.erase a₀).card - 1 = ((T.erase a₀).erase a).card := (Finset.card_erase_of_mem ha_er).symm
      _ = ((T.erase a₀).erase a).sum (fun _ => 1) := by simp
      _ ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  have hce : (T.erase a₀).card = T.card - 1 := Finset.card_erase_of_mem ha₀
  have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hce_pos : 1 ≤ (T.erase a₀).card := Finset.card_pos.mpr ⟨a, ha_er⟩
  omega

/-- Exact column degree in `G`: `|col G y| + hitB y = |B|`. -/
private lemma col_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (col (crossG L B) y).card + hitB_of (LU_of L B) B y = B.card := by
  let F := LU_of L B
  let G := crossG L B
  let B_miss := B.filter (fun x => (x, y) ∉ G)
  let B_hit := B.filter (fun x => (x, y) ∈ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun x => (x, y) ∈ G)
  have hcol_eq : (col G y).card = B_hit.card := by
    have himg : B_hit.image (fun x => (x, y)) = col G y := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, B_hit, col]
      constructor
      · rintro ⟨x, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hey⟩
        have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
        exact ⟨e.1, ⟨hxB, hey ▸ hG⟩, Prod.ext rfl hey.symm⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hmiss_eq : B_miss.card = hitB_of F B y := by
    let Fhit_y := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
    refine Finset.card_bij (fun x hx => (hcov x y (fun h => mem_U_iff.mp hy (h ▸ (Finset.mem_filter.mp hx).1))).choose)
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxB, hnG⟩ := Finset.mem_filter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have ha := (hcov x y hxy).choose_spec
      set a := (hcov x y hxy).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ ha.2.2)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a ha.1 B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨ha.2.2, hy⟩⟩
        by_contra hlt
        have hcB : (a ∩ B).card = 1 := by omega
        have hcU : (a ∩ U_of B).card = 1 := by omega
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact ha.2.1; exact ha.2.2
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hy⟩, hpair ▸ ha.1⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, ha.1⟩, h2U⟩,
        ha.2.2, ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁B := (Finset.mem_filter.mp hx₁).1
      have hx₂B := (Finset.mem_filter.mp hx₂).1
      have h1 := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose_spec
      have h2 := (hcov x₂ y (fun h => mem_U_iff.mp hy (h ▸ hx₂B))).choose_spec
      set a := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ h1.2.2)
      have hle1 := hlin a h1.1 B hB haB
      have h1m : x₁ ∈ a ∩ B := Finset.mem_inter.mpr ⟨h1.2.1, hx₁B⟩
      have h2m : x₂ ∈ a ∩ B := Finset.mem_inter.mpr ⟨heq ▸ h2.2.1, hx₂B⟩
      exact Finset.card_le_one.mp hle1 _ h1m _ h2m
    · intro a ha
      obtain ⟨haF, hya, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxa, hxB⟩ := Finset.mem_inter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      have hnG : (x, y) ∉ G := by
        intro hG
        have hpL := (Finset.mem_filter.mp hG).2
        have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
        have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hnG⟩, ?_⟩
      have hsp := (hcov x y hxy).choose_spec
      exact unique_block_of_two hlin hsp.1 haL hxy hsp.2.1 hsp.2.2 hxa hya
  rw [hcol_eq, ← hmiss_eq]
  exact hpart

/-- Exact row degree in `G`: `|row G x| + ∑_{a ∈ T(x)} |a ∩ U| = |U|`. -/
private lemma row_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) = (U_of B).card := by
  let F := LU_of L B
  let G := crossG L B
  let U_hit := (U_of B).filter (fun y => (x, y) ∈ G)
  let U_miss := (U_of B).filter (fun y => (x, y) ∉ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := U_of B) (fun y => (x, y) ∈ G)
  have hrow_eq : (row G x).card = U_hit.card := by
    have himg : U_hit.image (fun y => (x, y)) = row G x := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, U_hit, row]
      constructor
      · rintro ⟨y, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hex⟩
        have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).2
        exact ⟨e.2, ⟨hyU, hex ▸ hG⟩, Prod.ext hex.symm rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hdisj : (T_of F x : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U_of B) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun y hya hyc => ?_
    have hyU := (Finset.mem_inter.mp hya).2
    have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hxy (Finset.mem_filter.mp ha).2 (Finset.mem_inter.mp hya).1
      (Finset.mem_filter.mp hc).2 (Finset.mem_inter.mp hyc).1)
  have hbiu : (T_of F x).biUnion (fun a => a ∩ U_of B) = U_miss := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, U_miss]
    constructor
    · rintro ⟨a, haT, hya, hyU⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      have haF := (Finset.mem_filter.mp haT).1
      have hxa := (Finset.mem_filter.mp haT).2
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      refine ⟨hyU, fun hG => ?_⟩
      have hpL := (Finset.mem_filter.mp hG).2
      have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
        (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hadd := block_inter_B_add_inter_U B a
      have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
      have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
      omega
    · rintro ⟨hyU, hnG⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
      have haB : a ≠ B := fun h => mem_U_iff.mp hyU (h ▸ hya)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a haL B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyU⟩⟩
        by_contra hlt
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hxa; exact hya
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyU⟩, hpair ▸ haL⟩)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, hxa⟩, hya, hyU⟩
  have hsum_eq : (T_of F x).sum (fun a => (a ∩ U_of B).card) = U_miss.card := by
    rw [← hbiu, Finset.card_biUnion hdisj]
  rw [hrow_eq, hsum_eq]
  exact hpart

private lemma row_crossG_le_sub_two_mul {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + 2 * (T_of (LU_of L B) x).card ≤ (U_of B).card := by
  have h := row_crossG_card hB hlin hcov hx
  have hle : 2 * (T_of (LU_of L B) x).card ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) := by
    calc 2 * (T_of (LU_of L B) x).card
        = (T_of (LU_of L B) x).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  omega

private lemma B0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B0_of (LU_of L B) B) {y : Fin n} (hy : y ∈ U_of B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hxB, hx0⟩ := Finset.mem_filter.mp hx
  have h := row_crossG_card hB hlin hcov hxB
  have hTempty : T_of (LU_of L B) x = ∅ := Finset.card_eq_zero.mp hx0
  rw [hTempty, Finset.sum_empty, add_zero] at h
  exact (row_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) x).2 h y hy

private lemma D0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ D0_of (LU_of L B) B) {x : Fin n} (hx : x ∈ B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hyU, hy0⟩ := Finset.mem_filter.mp hy
  have h := col_crossG_card hB hsize hlin hcov hyU
  rw [hy0, add_zero] at h
  exact (col_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) y).2 h x hx

/-- Partition of `B` into `B0 ⊔ B1 ⊔ B2` when `deg_F(x) ≤ 2` for all `x ∈ B`. -/
private lemma card_B_partition {n : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hdb : ∀ x ∈ B, (T_of F x).card ≤ 2) :
    (B0_of F B).card + (B1_of F B).card + (B2_of F B).card = B.card := by
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hun]

/-- Double counting `F_hit` by `B`: `|F_hit| = ∑_{x ∈ B} |T(x)| = |B1| + 2 * |B2|`. -/
private lemma card_Fhit_eq_sum_B {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) :
    (Fhit_of (LU_of L B) B).card = B.sum (fun x => (T_of (LU_of L B) x).card) := by
  let F := LU_of L B
  have hdisj : (B : Set (Fin n)).PairwiseDisjoint (fun x => T_of F x) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
    have haF := (Finset.mem_filter.mp ha₁).1
    have hle1 := LU_inter_B_le_one hB hlin haF
    exact hne (Finset.card_le_one.mp hle1 _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, hx₁⟩) _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂).2, hx₂⟩))
  have hbiu : B.biUnion (fun x => T_of F x) = Fhit_of F B := by
    ext a
    simp only [Finset.mem_biUnion, T_of, Fhit_of, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxB, haF, hxa⟩; exact ⟨haF, x, hxa, hxB⟩
    · rintro ⟨haF, x, hxa, hxB⟩; exact ⟨x, hxB, haF, hxa⟩
  rw [← hbiu, Finset.card_biUnion hdisj]

private lemma card_Fhit_eq_B1_add_two_B2 {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2) :
    (Fhit_of (LU_of L B) B).card = (B1_of (LU_of L B) B).card + 2 * (B2_of (LU_of L B) B).card := by
  let F := LU_of L B
  rw [card_Fhit_eq_sum_B hB hlin]
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h : (T_of F x).card ≤ 2 := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  have s0 : (B0_of F B).sum (fun x => (T_of F x).card) = 0 :=
    Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
  have s1 : (B1_of F B).sum (fun x => (T_of F x).card) = (B1_of F B).card := by
    calc (B1_of F B).sum (fun x => (T_of F x).card)
        = (B1_of F B).sum (fun _ => 1) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = (B1_of F B).card := by simp
  have s2 : (B2_of F B).sum (fun x => (T_of F x).card) = 2 * (B2_of F B).card := by
    calc (B2_of F B).sum (fun x => (T_of F x).card)
        = (B2_of F B).sum (fun _ => 2) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = 2 * (B2_of F B).card := by simp [mul_comm]
  calc B.sum (fun x => (T_of F x).card)
      = ((B0_of F B ∪ B1_of F B) ∪ B2_of F B).sum (fun x => (T_of F x).card) := by rw [hun]
    _ = (B0_of F B).sum (fun x => (T_of F x).card) + (B1_of F B).sum (fun x => (T_of F x).card) +
          (B2_of F B).sum (fun x => (T_of F x).card) := by rw [Finset.sum_union h012, Finset.sum_union h01]
    _ = (B1_of F B).card + 2 * (B2_of F B).card := by rw [s0, s1, s2, zero_add]

/-- Double counting `hitB` on `U \ D0`: `2 * |F_hit| ≤ ∑_{y ∈ U \ D0} hitB y`. -/
private lemma two_mul_Fhit_le_sum_hitB {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    2 * (Fhit_of (LU_of L B) B).card ≤ (U_of B \ D0_of (LU_of L B) B).sum (hitB_of (LU_of L B) B) := by
  let F := LU_of L B
  let Fh := Fhit_of F B
  let U1 := U_of B \ D0_of F B
  have h1 : 2 * Fh.card ≤ Fh.sum (fun a => (a ∩ U1).card) := by
    calc 2 * Fh.card = Fh.sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ Fh.sum (fun a => (a ∩ U1).card) := Finset.sum_le_sum fun a ha => by
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩⟩
          have h0 := (Finset.mem_filter.mp hyD).2
          have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          omega
        exact (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
  have h2 : Fh.sum (fun a => (a ∩ U1).card) = U1.sum (hitB_of F B) := by
    have lhs : Fh.sum (fun a => (a ∩ U1).card) = ((Fh ×ˢ U1).filter (fun p => p.2 ∈ p.1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp [Finset.mem_inter, and_comm]
    have rhs : U1.sum (hitB_of F B) = ((U1 ×ˢ Fh).filter (fun p => p.1 ∈ p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold hitB_of; congr 1; ext a; simp only [Fh, Fhit_of, Finset.mem_filter]; tauto
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        obtain ⟨hpP, hmem⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩)
      (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => by
        obtain ⟨hqP, hmem⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩, rfl⟩)
  exact h1.trans (le_of_eq h2)

/-- Pair-counting bound: any family `S ⊆ F_hit` disjoint from `Y_skip ⊆ U` satisfies
`2 * |S| ≤ m * (m - 1)` where `m = |(U \ D0) \ Y_skip|`. -/
private lemma two_mul_card_Fhit_disj_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) := by
  intro F Urem
  let S := (Fhit_of F B).filter (fun a => Disjoint a Y_skip)
  -- Each block a ∈ S has at least 2 distinct elements in Urem, hence at least 2 ordered pairs in Urem × Urem off-diagonal,
  -- and by hlin these ordered pairs are pairwise disjoint across a ∈ S!
  let pairs (a : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    ((a ∩ Urem) ×ˢ (a ∩ Urem)).filter (fun p => p.1 ≠ p.2)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun p hpa hpc => ?_
    obtain ⟨hpaP, hpne⟩ := Finset.mem_filter.mp hpa
    obtain ⟨hpcP, _⟩ := Finset.mem_filter.mp hpc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hpne
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).2).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).2).1)
  have hsub : S.biUnion pairs ⊆ (Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpP, hpne⟩ := Finset.mem_filter.mp hpa
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hpP).1).2,
       (Finset.mem_inter.mp (Finset.mem_product.mp hpP).2).2⟩, hpne⟩
  have hcard_off : ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card = Urem.card * (Urem.card - 1) := by
    have hdiag : ((Urem ×ˢ Urem).filter (fun p => p.1 = p.2)).card = Urem.card := by
      have himg : Urem.image (fun x => (x, x)) = (Urem ×ˢ Urem).filter (fun p => p.1 = p.2) := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hpart := Finset.card_filter_add_card_filter_not (s := Urem ×ˢ Urem) (fun p => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hpart
    cases h : Urem.card with
    | zero => rw [h] at hpart; simp at hpart ⊢; omega
    | succ k => rw [h] at hpart; simp [Nat.mul_succ, Nat.succ_mul] at hpart ⊢; omega
  have hge2 : ∀ a ∈ S, 2 ≤ (pairs a).card := by
    intro a ha
    obtain ⟨haFh, hadisj⟩ := Finset.mem_filter.mp ha
    obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
    have hsubU : a ∩ U_of B ⊆ a ∩ Urem := by
      intro y hy
      obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩,
        fun hyS => Finset.disjoint_left.mp hadisj hya hyS⟩⟩
      have h0 := (Finset.mem_filter.mp hyD).2
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ Urem).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsubU)
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ Urem).card)
    have hp2 : ({(y₁, y₂), (y₂, y₁)} : Finset (Fin n × Fin n)) ⊆ pairs a := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₂, hy₁⟩, hne.symm⟩
    have hc := Finset.card_le_card hp2
    rw [Finset.card_pair (fun h => hne (Prod.mk.inj h).1)] at hc
    exact hc
  calc 2 * S.card = S.sum (fun _ => 2) := by simp [mul_comm]
    _ ≤ S.sum (fun a => (pairs a).card) := Finset.sum_le_sum hge2
    _ = (S.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card := Finset.card_le_card hsub
    _ = Urem.card * (Urem.card - 1) := hcard_off

/-- Corollary: `|F_hit| ≤ |Urem| * (|Urem| - 1) / 2 + ∑_{y ∈ Y_skip} hitB y`. -/
private lemma card_Fhit_le_rem_pairs_add_skip {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    (Fhit_of F B).card ≤ Urem.card * (Urem.card - 1) / 2 + Y_skip.sum (hitB_of F B) := by
  intro F Urem
  have h1 : 2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) :=
    two_mul_card_Fhit_disj_le (B := B) hlin Y_skip
  have hpart := Finset.card_filter_add_card_filter_not (s := Fhit_of F B) (fun a => Disjoint a Y_skip)
  have hhit : ((Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip)).card ≤ Y_skip.sum (hitB_of F B) := by
    have hsub : (Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip) ⊆
        Y_skip.biUnion (fun y => F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) := by
      intro a ha
      obtain ⟨haFh, hnd⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
      obtain ⟨y, hya, hyS⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  omega

/-- Every `y ∈ U \ D0` satisfies `hitB y ≤ |U \ D0| - 1`. -/
private lemma hitB_le_U_sdiff_D0_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B \ D0_of (LU_of L B) B) :
    hitB_of (LU_of L B) B y ≤ (U_of B \ D0_of (LU_of L B) B).card - 1 := by
  let F := LU_of L B
  let U1 := U_of B \ D0_of F B
  let S := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U1).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2.1
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2.1)
  have hge1 : ∀ a ∈ S, 1 ≤ ((a ∩ U1).erase y).card := by
    intro a ha
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
      intro w hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_inter.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨hwU, fun hwD => ?_⟩⟩
      have h0 := (Finset.mem_filter.mp hwD).2
      have hpos : 0 < hitB_of F B w := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hwa, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ U1).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
    have her : ((a ∩ U1).erase y).card = (a ∩ U1).card - 1 := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hy⟩)
    omega
  have hsubU : S.biUnion (fun a => (a ∩ U1).erase y) ⊆ U1.erase y := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwy, hwi⟩ := Finset.mem_erase.mp hwa
    exact Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hwi).2⟩
  calc hitB_of F B y = S.sum (fun _ => 1) := by simp [hitB_of, S]
    _ ≤ S.sum (fun a => ((a ∩ U1).erase y).card) := Finset.sum_le_sum hge1
    _ = (S.biUnion (fun a => (a ∩ U1).erase y)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U1.erase y).card := Finset.card_le_card hsubU
    _ = U1.card - 1 := Finset.card_erase_of_mem hy

/-- Assembly bridge: given pairwise-disjoint `M ⊆ LU` disjoint from `B`, proper `d` on `LU \ M`,
and proper `cG` on `crossG` avoiding `d(R(x)) ∪ d(R(y))`, produces a proper `n`-coloring of `L`. -/
private theorem extend_from_coloring {n : ℕ} (hn : 1 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (M : Finset (Finset (Fin n))) (hMF : M ⊆ LU_of L B)
    (hMd : ∀ a ∈ M, Disjoint a B)
    (hMM : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → Disjoint a c)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B \ M, ∀ c ∈ LU_of L B \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (cG : Fin n × Fin n → Fin (n - 1))
    (hcGlist : ∀ e ∈ crossG L B,
      cG e ∉ ((LU_of L B \ M).filter (fun a => e.1 ∈ a)).image d ∪
             ((LU_of L B \ M).filter (fun a => e.2 ∈ a)).image d)
    (hcG : ∀ e ∈ crossG L B, ∀ f ∈ crossG L B, e ≠ f → adjacent e f → cG e ≠ cG f) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  let U := U_of B
  let F := LU_of L B
  let G := crossG L B
  have hxy : ∀ {x y : Fin n}, x ∈ B → y ∈ U → x ≠ y := fun hx hy h => mem_U_iff.mp hy (h ▸ hx)
  have hpairF : ∀ x ∈ B, ∀ y ∈ U, pairOf (x, y) ∉ F := by
    intro x hx y hy h
    have h2 : 2 ≤ (pairOf (x, y) ∩ U).card := (Finset.mem_filter.mp h).2
    have hsub : pairOf (x, y) ∩ U ⊆ {y} := by
      intro w hw
      obtain ⟨hwp, hwU⟩ := Finset.mem_inter.mp hw
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact (mem_U_iff.mp hwU hx).elim
      · exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hpairB : ∀ e ∈ G, pairOf e ≠ B := by
    intro e he h
    have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact mem_U_iff.mp hyU (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2))
  have hpairInj : ∀ e ∈ G, ∀ f ∈ G, pairOf e = pairOf f → e = f := by
    intro e he f hf h
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hf' := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have h₁ : e.1 ∈ pairOf f := h ▸ Finset.mem_insert_self _ _
    have h₂ : e.2 ∈ pairOf f := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2)) (h₂.resolve_left (hxy hf'.1 he'.2).symm)
  have hclass : ∀ a ∈ L, a ≠ B → a ∉ F → ∃ e ∈ G, a = pairOf e := by
    intro a ha hab haF
    have hcB := hlin a ha B hB hab
    have hcU : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact haF (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by change 2 ≤ (a ∩ U).card; omega⟩)
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have hs := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (a ∩ B).card = 1 by omega)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (a ∩ U).card = 1 by omega)
    have hxB := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hyU := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hxa := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
    have hya := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
    have hPair : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := by
        intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxa; exact hya
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [pairOf, Finset.card_pair (hxy hxB hyU)]; omega)).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, hPair ▸ ha⟩, hPair⟩
  let zero : Fin n := ⟨0, hn⟩
  let lift (a : Fin (n - 1)) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  have hLift : Function.Injective lift := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; change a.val + 1 = b.val + 1 at hv; omega)
  have hLiftZero : ∀ a, lift a ≠ zero := fun a h => by
    have hv := congrArg Fin.val h; change a.val + 1 = 0 at hv; omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a = B ∨ a ∈ M then zero
    else if a ∈ F then lift (d a)
    else if h : ∃ e ∈ G, a = pairOf e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a, a = B ∨ a ∈ M → color a = zero := fun a h => by simp [color, h]
  have hcolorF : ∀ a ∈ F \ M, color a = lift (d a) := by
    intro a ha
    obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp ha
    have haB : a ≠ B := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
    simp [color, haB, haM, haF]
  have hcolorG : ∀ e ∈ G, color (pairOf e) = lift (cG e) := by
    intro e he
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hnF := hpairF e.1 he'.1 e.2 he'.2
    have hn0 : ¬ (pairOf e = B ∨ pairOf e ∈ M) := fun h => h.elim (hpairB e he) (fun h => hnF (hMF h))
    have hex : ∃ f ∈ G, pairOf e = pairOf f := ⟨e, he, rfl⟩
    have hh := hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0, if_neg hnF, dif_pos hex, ← hh]
  have hkind : ∀ a ∈ L, (a = B ∨ a ∈ M) ∨ a ∈ F \ M ∨ ∃ e ∈ G, a = pairOf e := by
    intro a ha
    by_cases h : a = B ∨ a ∈ M
    · exact Or.inl h
    · by_cases hf : a ∈ F
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hf, fun hm => h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb => h (Or.inl hb)) hf))
  have hmix : ∀ a ∈ F \ M, ∀ e ∈ G, (a ∩ pairOf e).Nonempty → color a ≠ color (pairOf e) := by
    intro a ha e he hmeet h
    rw [hcolorF a ha, hcolorG e he] at h
    have hh := hLift h
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hwa, hwe⟩ := Finset.mem_inter.mp hw
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwe
    have hu' : d a ∈ ((F \ M).filter (fun c => e.1 ∈ c)).image d ∪
        ((F \ M).filter (fun c => e.2 ∈ c)).image d := by
      rcases hwe with hwe | hwe
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
    exact hcGlist e he (hh ▸ hu')
  refine ⟨fun a => color a.1, ?_⟩
  intro a c hac hmeet hcol
  have hne : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  change color a.1 = color c.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e, he, hae⟩ <;>
    rcases hkind c.1 c.2 with hc | hc | ⟨f, hf, hcf⟩
  · have hdisj : Disjoint a.1 c.1 := by
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hne (ha.trans hc.symm)).elim
      · exact ha.symm ▸ (hMd c.1 hc).symm
      · exact hc.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha c.1 hc hne
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha, hcolorF _ hc] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha, hcf, hcolorG _ hf] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · rw [hcolorF _ ha, hcolorF _ hc] at hcol; exact hd _ ha _ hc hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hcf ▸ hmeet) (hcf ▸ hcol)
  · rw [hae, hcolorG _ he, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · exact hmix _ hc e he (by rw [Finset.inter_comm, ← hae]; exact hmeet) (by rw [← hae]; exact hcol.symm)
  · rw [hae, hcf, hcolorG _ he, hcolorG _ hf] at hcol
    have hpne : e ≠ f := fun h => hne (hae.trans ((congrArg pairOf h).trans hcf.symm))
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    rw [hae] at hw₁; rw [hcf] at hw₂
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have h₁ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have h₂ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have hadj : adjacent e f := by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)

/-- Helper: vertex set covered by a matching `M ⊆ H₂`. -/
private def Vcov {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) := M.biUnion id

private lemma mem_Vcov_iff {n : ℕ} {M : Finset (Finset (Fin n))} {v : Fin n} :
    v ∈ Vcov M ↔ ∃ a ∈ M, v ∈ a := by
  simp [Vcov]

private lemma card_Vcov_two {n : ℕ} {M : Finset (Finset (Fin n))}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h2 : ∀ e ∈ M, e.card = 2) :
    (Vcov M).card = 2 * M.card := by
  rw [Vcov, Finset.card_biUnion hpd]
  calc M.sum (fun e => e.card) = M.sum (fun _ => 2) := Finset.sum_congr rfl h2
    _ = 2 * M.card := by simp [mul_comm]

private lemma matching_insert_pair {n : ℕ} {M : Finset (Finset (Fin n))} {u v : Fin n}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hu : u ∉ Vcov M) (hv : v ∉ Vcov M) :
    ((insert ({u, v} : Finset (Fin n)) M : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro a ha b hb hne
  have hdisj_new : ∀ c ∈ M, Disjoint ({u, v} : Finset (Fin n)) c := fun c hc =>
    Finset.disjoint_left.mpr fun w hw hwc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
      · exact hv (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact (hne rfl).elim
  · exact hdisj_new b hb'
  · exact (hdisj_new a ha').symm
  · exact hpd ha' hb' hne

/-- Given a pair `e ∈ M` with `e.card = 2`, extract its two distinct endpoints. -/
private lemma pair_eq_of_card_two {n : ℕ} {e : Finset (Fin n)} (h2 : e.card = 2) :
    ∃ a b : Fin n, a ≠ b ∧ e = {a, b} := Finset.card_eq_two.mp h2

/-- Short 25-line Dirac perfect matching lemma: if `V` has even cardinality and every `v ∈ V`
has `≥ |V| / 2` neighbors in `H` inside `V`, then `H` has a perfect matching on `V`. -/
private theorem dirac_perfect_matching {n : ℕ} (V : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (heven : Even V.card)
    (hdeg : ∀ v ∈ V, V.card ≤ 2 * (V.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ V ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands Finset.card hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ V := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv
    exact (hH2 e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2 e (hMH he)).1)
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  have hrem_add : (V \ Vcov M).card + (Vcov M).card = V.card := Finset.card_sdiff_add_card_eq_card hVcov_sub
  have hrem_pos : 0 < (V \ Vcov M).card := by
    have hlt : (Vcov M).card < V.card := by
      by_contra hge
      exact hnot (Finset.eq_of_subset_of_card_le hVcov_sub (by omega)).symm.subset
    omega
  have hrem_ge2 : 2 ≤ (V \ Vcov M).card := by
    obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (V \ Vcov M).card)
  obtain ⟨haV, haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbV, hbM⟩ := Finset.mem_sdiff.mp hb
  -- Every H-neighbor of a or b in V lies in Vcov M!
  have hna : ∀ w ∈ V, w ≠ a → ({a, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwa haw
    by_contra hwM
    let M' := insert ({a, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset haw hMH), matching_insert_pair hMpd haM hwM⟩
    have hnot_in : ({a, w} : Finset (Fin n)) ∉ M := fun hm => haM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  have hnb : ∀ w ∈ V, w ≠ b → ({b, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwb hbw
    by_contra hwM
    let M' := insert ({b, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbw hMH), matching_insert_pair hMpd hbM hwM⟩
    have hnot_in : ({b, w} : Finset (Fin n)) ∉ M := fun hm => hbM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  -- For every edge e ∈ M, |N(a) ∩ e| + |N(b) ∩ e| ≤ 2!
  let Na := V.filter (fun w => w ≠ a ∧ ({a, w} : Finset (Fin n)) ∈ H)
  let Nb := V.filter (fun w => w ≠ b ∧ ({b, w} : Finset (Fin n)) ∈ H)
  have hNa_sub : Na ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hna w hwV hne hmem
  have hNb_sub : Nb ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hnb w hwV hne hmem
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card ≤ 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    by_contra hgt
    have hno_aug : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Na → y ∈ Nb → False := by
      intro x y hxy hxNa hyNb
      have hax : ({a, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNa).2.2
      have hby : ({b, y} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hyNb).2.2
      have hxne : x ≠ y := by
        intro h; subst h; rw [Finset.pair_eq_singleton] at hxy
        have := congrArg Finset.card hxy; rw [Finset.card_singleton, Finset.card_pair huv] at this; omega
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hnotV : ∀ z : Fin n, z = a ∨ z = b ∨ z = x ∨ z = y → z ∉ Vcov (M.erase {u, v}) := by
        intro z hz hzin
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp hzin
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        rcases hz with hza | hzb | hzx | hzy
        · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hza ▸ hzf⟩)
        · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hzb ▸ hzf⟩)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) (hzx ▸ hzf)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (hzy ▸ hzf)
      let M1 := insert ({a, x} : Finset (Fin n)) (M.erase {u, v})
      have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
        matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV x (Or.inr (Or.inr (Or.inl rfl))))
      have hxb : x ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_self x {y}⟩)
      have hya : y ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
      have hb_not1 : b ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
          rcases hbf with rfl | rfl; exact hab rfl; exact hxb rfl
        · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
      have hy_not1 : y ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hyf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hyf
          rcases hyf with rfl | rfl; exact hya rfl; exact hxne rfl
        · exact hnotV y (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hyf⟩)
      let M2 := insert ({b, y} : Finset (Fin n)) M1
      have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hby (Finset.insert_subset hax ((Finset.erase_subset _ _).trans hMH))),
         matching_insert_pair hM1pd hb_not1 hy_not1⟩
      have h1not : ({a, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have h2not : ({b, y} : Finset (Fin n)) ∉ M1 := fun h =>
        hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hle := hMmax M2 hM2c
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem he] at hle
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      omega
    have hcard_pair_le : ∀ P : Fin n → Prop, [DecidablePred P] →
        (∀ w ∈ ({u, v} : Finset (Fin n)), ¬ P w) → (({u, v} : Finset (Fin n)).filter P).card = 0 :=
      fun P _ h => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h)
    have hcard_pair_le1 : ∀ P : Fin n → Prop, [DecidablePred P] → ∀ w₀ ∈ ({u, v} : Finset (Fin n)),
        ¬ P w₀ → (({u, v} : Finset (Fin n)).filter P).card ≤ 1 := by
      intro P _ w₀ hw₀ hnot
      have hsub : ({u, v} : Finset (Fin n)).filter P ⊆ ({u, v} : Finset (Fin n)).erase w₀ := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw₀, Finset.card_pair huv])
    have hcard_le2 : ∀ P : Fin n → Prop, [DecidablePred P] → (({u, v} : Finset (Fin n)).filter P).card ≤ 2 :=
      fun P _ => (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair huv])
    by_cases hua : u ∈ Na <;> by_cases hva : v ∈ Na
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Nb)).card = 0 := hcard_pair_le _ (fun w hw hwb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · exact hno_aug v u (Finset.pair_comm v u) hva (hwu ▸ hwb)
        · exact hno_aug u v rfl hua (hwv ▸ hwb))
      have := hcard_le2 (· ∈ Na); omega
    · have h1 := hcard_pair_le1 (· ∈ Na) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hva
      have h2 := hcard_pair_le1 (· ∈ Nb) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (fun hvb => hno_aug u v rfl hua hvb)
      omega
    · have h1 := hcard_pair_le1 (· ∈ Na) u (Finset.mem_insert_self u {v}) hua
      have h2 := hcard_pair_le1 (· ∈ Nb) u (Finset.mem_insert_self u {v}) (fun hub => hno_aug v u (Finset.pair_comm v u) hva hub)
      omega
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Na)).card = 0 := hcard_pair_le _ (fun w hw hwa => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv; exact hua (hwu ▸ hwa); exact hva (hwv ▸ hwa))
      have := hcard_le2 (· ∈ Nb); omega
  have hsum_Na : Na.card = M.sum (fun e => (e.filter (· ∈ Na)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Na)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Na)) = Na := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNa_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Na.card = (M.biUnion (fun e => e.filter (· ∈ Na))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Na)).card) := Finset.card_biUnion hdisj
  have hsum_Nb : Nb.card = M.sum (fun e => (e.filter (· ∈ Nb)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nb)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nb)) = Nb := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNb_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nb.card = (M.biUnion (fun e => e.filter (· ∈ Nb))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nb)).card) := Finset.card_biUnion hdisj
  have hsum_le : Na.card + Nb.card ≤ 2 * M.card := by
    rw [hsum_Na, hsum_Nb, ← Finset.sum_add_distrib]
    calc M.sum (fun e => (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card)
        ≤ M.sum (fun _ => 2) := Finset.sum_le_sum hedge
      _ = 2 * M.card := by simp [mul_comm]
  have hda : V.card ≤ 2 * Na.card := hdeg a haV
  have hdb : V.card ≤ 2 * Nb.card := hdeg b hbV
  omega

/-- Clean 5-line-idea lemma: if `S ⊆ V` and every `z ∈ S` has at least `|S|` neighbors in `H` inside `V`,
then `H` has a matching covering ALL of `S`! -/
private theorem exists_matching_covering_small_S {n : ℕ} (V S : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hSV : S ⊆ V) (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (hdeg : ∀ z ∈ S, S.card ≤ (V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ S ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hnot hall
  let Nz := V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)
  have hNz_sub : Nz ⊆ Vcov M := by
    intro w hw
    obtain ⟨_, hwz, hzw⟩ := Finset.mem_filter.mp hw
    by_contra hwM
    let M' := insert ({z, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzw hMH), matching_insert_pair hMpd hzM hwM⟩
    have hnot_in : ({z, w} : Finset (Fin n)) ∉ M := fun h => hzM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- For every e ∈ M, |e ∩ Nz| ≤ |e ∩ S|!
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Nz)).card ≤ (e.filter (· ∈ S)).card := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    have hswap : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Nz → y ∈ S := by
      intro x y hxy hxNz
      by_contra hyS
      have hzx : ({z, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNz).2.2
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hz_not : z ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
        exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
      have hx_not : x ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hxf⟩ := mem_Vcov_iff.mp h
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) hxf
      let M' := insert ({z, x} : Finset (Fin n)) (M.erase {u, v})
      have hM'c : M' ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzx ((Finset.erase_subset _ _).trans hMH)),
         matching_insert_pair hMe_pd hz_not hx_not⟩
      have hnot_in : ({z, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      have hc1 : M'.card = M.card := by
        rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem he]; omega
      have hsubS : insert z (Vcov M ∩ S) ⊆ Vcov M' ∩ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwz | hw'
        · rw [hwz]
          exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
        · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
          obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
          by_cases hfe : f = {u, v}
          · rw [hfe, ← hxy] at hwf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with hwx | hwy
            · rw [hwx]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩, hwx ▸ hwS⟩
            · exact (hyS (hwy ▸ hwS)).elim
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
      have hz_not_in : z ∉ Vcov M ∩ S := fun h => hzM (Finset.mem_inter.mp h).1
      have hsc := Finset.card_le_card hsubS
      rw [Finset.card_insert_of_notMem hz_not_in] at hsc
      have hle := hMmax M' hM'c
      dsimp only [score] at hle; rw [hc1] at hle; omega
    -- Map u ↦ v, v ↦ u on {u, v} injects {u, v} ∩ Nz into {u, v} ∩ S!
    refine Finset.card_le_card_of_injOn (fun w => if w = u then v else u) ?_ ?_
    · intro w hw
      obtain ⟨hwp, hwNz⟩ := Finset.mem_filter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with hwu | hwv
      · dsimp only; rw [hwu, if_pos rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hswap u v rfl (hwu ▸ hwNz)⟩
      · dsimp only; rw [hwv, if_neg huv.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hswap v u (Finset.pair_comm v u) (hwv ▸ hwNz)⟩
    · intro w₁ h₁ w₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).1
      have h₂' := (Finset.mem_filter.mp h₂).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
      dsimp only at heq
      rcases h₁' with h1u | h1v <;> rcases h₂' with h2u | h2v
      · exact h1u.trans h2u.symm
      · rw [h1u, h2v, if_pos rfl, if_neg huv.symm] at heq; exact (huv heq.symm).elim
      · rw [h1v, h2u, if_neg huv.symm, if_pos rfl] at heq; exact (huv heq).elim
      · exact h1v.trans h2v.symm
  have hsum_Nz : Nz.card = M.sum (fun e => (e.filter (· ∈ Nz)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nz)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nz)) = Nz := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNz_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nz.card = (M.biUnion (fun e => e.filter (· ∈ Nz))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nz)).card) := Finset.card_biUnion hdisj
  have hsum_S : (Vcov M ∩ S).card = M.sum (fun e => (e.filter (· ∈ S)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ S)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ S)) = Vcov M ∩ S := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter, mem_Vcov_iff]
      exact ⟨fun ⟨e, he, hwe, hwS⟩ => ⟨⟨e, he, hwe⟩, hwS⟩, fun ⟨⟨e, he, hwe⟩, hwS⟩ => ⟨e, he, hwe, hwS⟩⟩
    rw [← hbiu, Finset.card_biUnion hdisj]
  have hle1 : Nz.card ≤ (Vcov M ∩ S).card := by
    rw [hsum_Nz, hsum_S]; exact Finset.sum_le_sum hedge
  have hle2 : (Vcov M ∩ S).card ≤ S.card - 1 := by
    have hsub : Vcov M ∩ S ⊆ S.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => hzM (heq ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hzS])
  have hd : S.card ≤ Nz.card := hdeg z hzS
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
  omega

set_option maxHeartbeats 1600000 in
/-- Unified reserved-matching theorem for `R2.H2` (`7 ≤ u`, `∃ x ∈ B, 2 ≤ deg_F(x)`):
Let `S_all = {y ∈ U : (hitB y = 0 ∧ |T(y)| ≥ u - 2) ∨ (hitB y = 1 ∧ |T(y)| = u - 1)}`.
Then EITHER:
(1) `∃ M ⊆ LU(B)` pairwise disjoint, disjoint from `B`, covering ALL of `S_all`, OR
(2) `U = C0 ∪ D1`, `|D1| ≥ 4`, `|B0| ≥ |D0| + 2`, and `∃ z* ∈ D1, ∃ M ⊆ H2` pairwise disjoint covering `U \ {z*}`! -/
private theorem exists_reserved_matching {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card) :
    let U := U_of B
    let F := LU_of L B
    let S_all := U.filter (fun y =>
      (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
      (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1))
    (∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧ S_all ⊆ Vcov M) ∨
    (∃ z_star ∈ U, hitB_of F B z_star = 1 ∧ (D0_of F B).card + 2 ≤ (B0_of F B).card ∧
      ∃ M ⊆ H2_of L B, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ a ∈ M, Disjoint a B) ∧ U.erase z_star ⊆ Vcov M) := by
  intro U F S_all
  let H2 := H2_of L B
  have hH2_sub_F : H2 ⊆ F := Finset.filter_subset _ _
  have hH2_props : ∀ e ∈ H2, e.card = 2 ∧ e ⊆ U := by
    intro e he
    have hc2 := (Finset.mem_filter.mp he).2
    have hdisj := pair_mem_H2_disjoint he
    exact ⟨hc2, fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp hdisj hw)⟩
  -- Helper: non-neighbors of y ∈ S_all in H2 inside U \ {y}
  have hH2_nonnb_D1 : ∀ y ∈ U, hitB_of F B y = 1 → (T_of F y).card = U.card - 1 →
      ∃ a ∈ Fhit_of F B, y ∈ a ∧ (a ∩ U).card = 2 ∧
        ∀ w ∈ U, w ≠ y → w ∉ a → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < hitB_of F B y by omega)
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have ha2 : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT a (Finset.mem_filter.mpr ⟨haF, hya⟩)
    refine ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩, hya, ha2, fun w hwU hwy hwa => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c hcT
    have hca : c ≠ a := fun h => hwa (h ▸ hwc)
    have hc_disjB : Disjoint c B := by
      refine Finset.disjoint_left.mpr fun x hxc hxB => ?_
      have hc_in : c ∈ F.filter (fun e => y ∈ e ∧ (e ∩ B).Nonempty) :=
        Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩
      exact hca (Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _ hc_in _ ha)
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_C0 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 1 →
      ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT w hwU hwy
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_D0_3 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 2 →
      ∃ t ∈ F, y ∈ t ∧ t.card = 3 ∧ Disjoint t B ∧
        ∀ w ∈ U, w ≠ y → w ∉ t → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨t, htT, ht3U, htrest⟩ := T_card_eq_u_sub_two_structure hlin hcov hyU (by omega) hyT
    obtain ⟨htF, hyt⟩ := Finset.mem_filter.mp htT
    have ht_disjB : Disjoint t B := Finset.disjoint_left.mpr fun x hxt hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hyt, ⟨x, Finset.mem_inter.mpr ⟨hxt, hxB⟩⟩⟩⟩
      omega
    have htcard : t.card = 3 := by
      have hadd : (t ∩ B).card + (t ∩ U).card = t.card := block_inter_B_add_inter_U B t
      have ht3U' : (t ∩ U).card = 3 := ht3U
      have h0 : (t ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ht_disjB)
      omega
    refine ⟨t, htF, hyt, htcard, ht_disjB, fun w hwU hwy hwt => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hct : c ≠ t := fun h => hwt (h ▸ hwc)
    have hc2U : (c ∩ U).card = 2 := htrest c hcT hct
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  -- Every y ∈ S_all has at most 2 non-neighbors in U \ {y}!
  have hnonnb_le2 : ∀ y ∈ S_all, ((U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 := by
    intro y hyS
    obtain ⟨hyU, hcase⟩ := Finset.mem_filter.mp hyS
    have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
    · by_cases hTeq : (T_of F y).card = U.card - 1
      · have h0 : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w hw => by
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            exact not_not.mpr (hH2_nonnb_C0 y hyU hy0 hTeq w hwU hwy)
        rw [h0, Finset.card_empty]; omega
      · have hT2 : (T_of F y).card = U.card - 2 := by omega
        obtain ⟨t, _, hyt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 y hyU hy0 hT2
        have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ t.erase y := by
          intro w hw
          obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
          refine Finset.mem_erase.mpr ⟨hwy, ?_⟩
          by_contra hwt; exact hnotH (htmiss w hwU hwy hwt)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hyt, ht3])
    · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
      have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase y := by
        intro w hw
        obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
        refine Finset.mem_erase.mpr ⟨hwy, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
        by_contra hwa; exact hnotH (hamiss w hwU hwy hwa)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hyU⟩), ha2U]; omega)
  have hdegH2_ge : ∀ y ∈ S_all, U.card - 3 ≤ (U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2)).card := by
    intro y hyS
    have hyU := (Finset.mem_filter.mp hyS).1
    have hpart := Finset.card_filter_add_card_filter_not (s := U.erase y) (fun w => ({y, w} : Finset (Fin n)) ∈ H2)
    have h1 := hnonnb_le2 y hyS
    have heq : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∈ H2) =
        U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_of_mem hyU] at hpart
    omega
  -- Take M ⊆ H2 maximizing (n + 1) * |M| + |Vcov M ∩ S_all|
  let cands : Finset (Finset (Finset (Fin n))) :=
    H2.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S_all).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H2 := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ U := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv; exact (hH2_props e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2_props e (hMH he)).1)
  by_cases hcov_all : S_all ⊆ Vcov M
  · exact Or.inl ⟨M, hMH.trans hH2_sub_F, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), hcov_all⟩
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S_all, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hcov_all hall
  have hzU : z ∈ U := (Finset.mem_filter.mp hzS).1
  -- Helper: any H2-edge between two vertices outside Vcov M contradicts maximality!
  have hno_unc_edge : ∀ a b : Fin n, a ∉ Vcov M → b ∉ Vcov M → ({a, b} : Finset (Fin n)) ∉ H2 := by
    intro a b haM hbM hab
    let M' := insert ({a, b} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hab hMH), matching_insert_pair hMpd haM hbM⟩
    have hnot_in : ({a, b} : Finset (Fin n)) ∉ M := fun h => haM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no augmenting 3-edge path a — u — v — b with a ≠ b outside Vcov M and {u, v} ∈ M!
  have hno_aug : ∀ a b u v : Fin n, a ≠ b → a ∉ Vcov M → b ∉ Vcov M →
      ({u, v} : Finset (Fin n)) ∈ M → ({a, u} : Finset (Fin n)) ∈ H2 → ({b, v} : Finset (Fin n)) ∈ H2 → False := by
    intro a b u v hab haM hbM huv hau hbv
    have huv_ne : u ≠ v := by
      have hc := (hH2_props {u, v} (hMH huv)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hnotV : ∀ w : Fin n, w = a ∨ w = b ∨ w = u ∨ w = v → w ∉ Vcov (M.erase {u, v}) := by
      intro w hw hwin
      obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      rcases hw with hwa | hwb | hwu | hwv
      · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hwa ▸ hwf⟩)
      · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hwb ▸ hwf⟩)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_self u {v}) (hwu ▸ hwf)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (hwv ▸ hwf)
    let M1 := insert ({a, u} : Finset (Fin n)) (M.erase {u, v})
    have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV u (Or.inr (Or.inr (Or.inl rfl))))
    have hub : u ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_self u {v}⟩)
    have hva : v ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
    have hb_not1 : b ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
        rcases hbf with rfl | rfl; exact hab rfl; exact hub rfl
      · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
    have hv_not1 : v ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
        rcases hvf with rfl | rfl; exact hva rfl; exact huv_ne rfl
      · exact hnotV v (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hvf⟩)
    let M2 := insert ({b, v} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbv (Finset.insert_subset hau ((Finset.erase_subset _ _).trans hMH))),
       matching_insert_pair hM1pd hb_not1 hv_not1⟩
    have h1not : ({a, u} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
      hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({b, v} : Finset (Fin n)) ∉ M1 := fun h =>
      hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M2 hM2c
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, huv⟩
    have hc2 : M2.card = M.card + 1 := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem huv]; omega
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc2, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no 1-edge swap replacing {v, v'} ∈ M (with v ∉ S_all) by {z, v'}!
  have hno_swap1 : ∀ v v' : Fin n, ({v, v'} : Finset (Fin n)) ∈ M → v ∉ S_all → ({z, v'} : Finset (Fin n)) ∉ H2 := by
    intro v v' hvv' hvS hzv'
    have hMe_pd : ((M.erase {v, v'} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hz_not : z ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
      exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
    have hv'_not : v' ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      exact Finset.disjoint_left.mp (hMpd hvv' hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) hvf
    let M' := insert ({z, v'} : Finset (Fin n)) (M.erase {v, v'})
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzv' ((Finset.erase_subset _ _).trans hMH)),
       matching_insert_pair hMe_pd hz_not hv'_not⟩
    have hnot_in : ({z, v'} : Finset (Fin n)) ∉ M.erase {v, v'} := fun h =>
      hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{v, v'}, hvv'⟩
    have hc1 : M'.card = M.card := by
      rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem hvv']; omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M' ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
        by_cases hfe : f = {v, v'}
        · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩, hwv' ▸ hwS⟩
        · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M' hM'c
    dsimp only [score] at hle; rw [hc1] at hle; omega
  -- Helper: no 2-edge swap replacing {v, v'} ∈ M (v ∉ S_all) and {a₁, a₂} ∈ M by {v', a₁} and {z, a₂}!
  have hno_swap2 : ∀ v v' a₁ a₂ : Fin n,
      ({v, v'} : Finset (Fin n)) ∈ M → ({a₁, a₂} : Finset (Fin n)) ∈ M →
      ({v, v'} : Finset (Fin n)) ≠ {a₁, a₂} → v ∉ S_all →
      ({v', a₁} : Finset (Fin n)) ∈ H2 → ({z, a₂} : Finset (Fin n)) ∈ H2 → False := by
    intro v v' a₁ a₂ he hf hef hvS hv'a1 hza2
    have hdisj_ef : Disjoint ({v, v'} : Finset (Fin n)) {a₁, a₂} := hMpd he hf hef
    have ha12 : a₁ ≠ a₂ := by
      have hc := (hH2_props {a₁, a₂} (hMH hf)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    let M0 := (M.erase {v, v'}).erase {a₁, a₂}
    have hM0_sub : M0 ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hM0_pd : (M0 : Set (Finset (Fin n))).PairwiseDisjoint id := hMpd.subset hM0_sub
    have hnot0 : ∀ w : Fin n, w = z ∨ w = v' ∨ w = a₁ ∨ w = a₂ → w ∉ Vcov M0 := by
      intro w hw hwin
      obtain ⟨g, hg, hwg⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hgf, hg1⟩ := Finset.mem_erase.mp hg
      obtain ⟨hge, hgM⟩ := Finset.mem_erase.mp hg1
      rcases hw with hwz | hwv' | hwa1 | hwa2
      · exact hzM (mem_Vcov_iff.mpr ⟨g, hgM, hwz ▸ hwg⟩)
      · exact Finset.disjoint_left.mp (hMpd he hgM hge.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_self a₁ {a₂}) (hwa1 ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)) (hwa2 ▸ hwg)
    let M1 := insert ({v', a₁} : Finset (Fin n)) M0
    have hM1_pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hM0_pd (hnot0 v' (Or.inr (Or.inl rfl))) (hnot0 a₁ (Or.inr (Or.inr (Or.inl rfl))))
    have hzv' : z ≠ v' := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, he, h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
    have hza1 : z ≠ a₁ := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hf, h.symm ▸ Finset.mem_insert_self a₁ {a₂}⟩)
    have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp hdisj_ef (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    have hz_not1 : z ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, hzg⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
        rcases hzg with h1 | h2; exact hzv' h1; exact hza1 h2
      · exact hnot0 z (Or.inl rfl) (mem_Vcov_iff.mpr ⟨g, hg0, hzg⟩)
    have ha2_not1 : a₂ ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, ha2g⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha2g
        rcases ha2g with h1 | h2; exact ha2v' h1; exact ha12 h2.symm
      · exact hnot0 a₂ (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨g, hg0, ha2g⟩)
    let M2 := insert ({z, a₂} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hza2 (Finset.insert_subset hv'a1 (hM0_sub.trans hMH))),
       matching_insert_pair hM1_pd hz_not1 ha2_not1⟩
    have h1not : ({v', a₁} : Finset (Fin n)) ∉ M0 := fun h =>
      hnot0 v' (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({z, a₂} : Finset (Fin n)) ∉ M1 := fun h =>
      hz_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hf_in_er : ({a₁, a₂} : Finset (Fin n)) ∈ M.erase {v, v'} := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
    have hc2 : M2.card = M.card := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not,
        Finset.card_erase_of_mem hf_in_er, Finset.card_erase_of_mem he]
      have hMge2 : 2 ≤ M.card := by
        have hsub : ({({v, v'} : Finset (Fin n)), {a₁, a₂}} : Finset (Finset (Fin n))) ⊆ M := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl; exact he; exact hf
        exact (by rw [Finset.card_pair hef] : 2 = _).trans_le (Finset.card_le_card hsub)
      omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M2 ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨g, hgM, hwg⟩ := mem_Vcov_iff.mp hwM
        by_cases hge : g = {v, v'}
        · rw [hge] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
          rcases hwg with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_self _ _⟩, hwv' ▸ hwS⟩
        · by_cases hgf : g = {a₁, a₂}
          · rw [hgf] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
            rcases hwg with hwa1 | hwa2
            · rw [hwa1]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)⟩, hwa1 ▸ hwS⟩
            · rw [hwa2]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩, hwa2 ▸ hwS⟩
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨g,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge, hgM⟩⟩)), hwg⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M2 hM2c
    dsimp only [score] at hle; rw [hc2] at hle; omega
  -- Size lower bound: every H2-neighbor of z lies in Vcov M, so |Vcov M| ≥ u - 3 ≥ 4, |M| ≥ 2!
  have hNz_sub_Vcov : U.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H2) ⊆ Vcov M := by
    intro w hw
    by_contra hwM
    exact hno_unc_edge z w hzM hwM (Finset.mem_filter.mp hw).2.2
  have hVcov_ge : U.card - 3 ≤ (Vcov M).card := (hdegH2_ge z hzS).trans (Finset.card_le_card hNz_sub_Vcov)
  have hu7' : 7 ≤ U.card := hu7
  have hM_ge2 : 2 ≤ M.card := by omega
  -- CLAIM 1: z is the UNIQUE vertex of S_all outside Vcov M!
  have hS_unique : ∀ w ∈ S_all, w ≠ z → w ∈ Vcov M := by
    intro w hwS hwz
    by_contra hwM
    have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
    have hzw_not : ({z, w} : Finset (Fin n)) ∉ H2 := hno_unc_edge z w hzM hwM
    have hwz_not : ({w, z} : Finset (Fin n)) ∉ H2 := by rwa [Finset.pair_comm]
    -- Count misses of z and w on Vcov M: each edge e ∈ M has ≥ 2 misses combined!
    have hmiss_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert w ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hzw_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hwM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 z hzS; omega
    have hmiss_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert z ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase w).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz.symm, hzU⟩, hwz_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hwM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 w hwS; omega
    have hedge_m : ∀ e ∈ M, 2 ≤ (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH he)).1
      have hcard_eq2 : ∀ P : Fin n → Prop, [DecidablePred P] →
          (∀ x ∈ ({u, v} : Finset (Fin n)), P x) → (({u, v} : Finset (Fin n)).filter P).card = 2 := by
        intro P _ hall
        have heq : ({u, v} : Finset (Fin n)).filter P = {u, v} := Finset.filter_true_of_mem hall
        rw [heq, Finset.card_pair huv]
      by_cases hzu : ({z, u} : Finset (Fin n)) ∈ H2 <;> by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · have h2 : (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hwx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxu | hxv
            · exact hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv (hxu ▸ hwx)
            · exact hno_aug z w u v hwz.symm hzM hwM he hzu (hxv ▸ hwx))
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hzv⟩⟩
        have hwv : ({w, v} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w u v hwz.symm hzM hwM he hzu h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hwv⟩⟩
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hzu⟩⟩
        have hwu : ({w, u} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hwu⟩⟩
        omega
      · have h1 : (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hzx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hzu hzx; exact hzv hzx)
        omega
    have hsum_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hsum_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hge : 2 * M.card ≤ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      rw [hsum_z, hsum_w, ← Finset.sum_add_distrib]
      calc 2 * M.card = M.sum (fun _ => 2) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hedge_m
    omega
  -- CLAIM 2: Either we cover S_all immediately with a 3-block t*, OR Vcov M ⊆ S_all!
  by_cases hV_sub_S : Vcov M ⊆ S_all
  · -- Now S_all = Vcov M ∪ {z} (since z is the unique vertex of S_all outside Vcov M)!
    let W_unc := U \ insert z (Vcov M)
    by_cases hW_ne : W_unc.Nonempty
    · -- Subcase 3A: W_unc ≠ ∅! Derive a contradiction!
      exfalso
      -- Every w ∈ W_unc is NOT adjacent to z in H2!
      have hW_miss : W_unc ⊆ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
        intro w hw
        obtain ⟨hwU, hwnot⟩ := Finset.mem_sdiff.mp hw
        have hwz : w ≠ z := fun h => hwnot (h ▸ Finset.mem_insert_self _ _)
        have hwM : w ∉ Vcov M := fun h => hwnot (Finset.mem_insert_of_mem h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hno_unc_edge z w hzM hwM⟩
      have hW_le2 : W_unc.card ≤ 2 := (Finset.card_le_card hW_miss).trans (hnonnb_le2 z hzS)
      by_cases hW2 : W_unc.card = 2
      · -- |W_unc| = 2: z misses BOTH w1, w2 ∈ W_unc, so z is H2-adjacent to EVERY v ∈ Vcov M!
        -- Therefore NO v ∈ Vcov M is H2-adjacent to w1 or w2!
        -- Pick ANY y ∈ Vcov M ⊆ S_all: y misses BOTH w1, w2, so y ∈ D0 \ C0 and {y, w1, w2} ∈ F,
        -- while z ∈ D0 \ C0 also has {z, w1, w2} ∈ F, violating hlin!
        obtain ⟨w₁, w₂, hw12, hWeq⟩ := Finset.card_eq_two.mp hW2
        have hw1W : w₁ ∈ W_unc := hWeq ▸ Finset.mem_insert_self _ _
        have hw2W : w₂ ∈ W_unc := hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hmiss_eq : (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) = W_unc :=
          (Finset.eq_of_subset_of_card_le hW_miss (by have := hnonnb_le2 z hzS; omega)).symm
        have hz_all_V : ∀ v ∈ Vcov M, ({z, v} : Finset (Fin n)) ∈ H2 := by
          intro v hvM
          by_contra hnot
          have hv_in : v ∈ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          rw [hmiss_eq] at hv_in
          exact (Finset.mem_sdiff.mp hv_in).2 (Finset.mem_insert_of_mem hvM)
        have hno_V_W : ∀ v ∈ Vcov M, ∀ w ∈ W_unc, ({v, w} : Finset (Fin n)) ∉ H2 := by
          intro v hvM w hwW hvw
          obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
          obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hwz : w ≠ z := fun h => (Finset.mem_sdiff.mp hwW).2 (h ▸ Finset.mem_insert_self _ _)
          have hwM : w ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_insert_of_mem h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with hva | hvb
          · exact hno_aug w z a b hwz hwM hzM heM (by rw [Finset.pair_comm, ← hva]; exact hvw)
              (hz_all_V b (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩))
          · exact hno_aug w z b a hwz hwM hzM (by rwa [Finset.pair_comm]) (by rw [Finset.pair_comm, ← hvb]; exact hvw)
              (hz_all_V a (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_self a {b}⟩))
        -- Now z has 2 non-neighbors w1, w2, so z ∈ D0 \ C0 and {z, w1, w2} ∈ F!
        have hz_t : ∃ t ∈ F, z ∈ t ∧ t.card = 3 ∧ w₁ ∈ t ∧ w₂ ∈ t := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact ((Finset.mem_filter.mp (hW_miss hw1W)).2 (hH2_nonnb_C0 z hzU hz0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1)).elim
            · obtain ⟨t, htF, hzt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hw1t : w₁ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (htmiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
              have hw2t : w₂ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (htmiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
              exact ⟨t, htF, hzt, ht3, hw1t, hw2t⟩
          · obtain ⟨a, _, hza, ha2U, hamiss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hw1a : w₁ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
            have hsub3 : ({z, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza, hzU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
            have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
            rw [Finset.card_insert_of_notMem (by simp [hzw1, hzw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨tz, htzF, hztz, htz3, hw1tz, hw2tz⟩ := hz_t
        -- Pick ANY y ∈ Vcov M: y ∈ S_all, y misses BOTH w1 and w2, so y also has a 3-block ty containing {y, w1, w2}!
        obtain ⟨y, hyM⟩ := Finset.card_pos.mp (show 0 < (Vcov M).card by omega)
        have hyS : y ∈ S_all := hV_sub_S hyM
        have hyU : y ∈ U := hVcov_sub hyM
        have hyw1 : y ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw1W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hyw2 : y ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw2W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hy_t : ∃ ty ∈ F, y ∈ ty ∧ ty.card = 3 ∧ w₁ ∈ ty ∧ w₂ ∈ ty := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact (hno_V_W y hyM w₁ hw1W (hH2_nonnb_C0 y hyU hy0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm)).elim
            · obtain ⟨ty, htyF, hyty, hty3, _, htymiss⟩ := hH2_nonnb_D0_3 y hyU hy0 (by omega)
              have hw1t : w₁ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (htymiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
              have hw2t : w₂ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (htymiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
              exact ⟨ty, htyF, hyty, hty3, hw1t, hw2t⟩
          · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have hw1a : w₁ ∈ a := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
            have hsub3 : ({y, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hya, hyU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨ty, htyF, hyty, hty3, hw1ty, hw2ty⟩ := hy_t
        have htzL := (Finset.mem_erase.mp (Finset.mem_filter.mp htzF).1).2
        have htyL := (Finset.mem_erase.mp (Finset.mem_filter.mp htyF).1).2
        have heq_t : tz = ty := unique_block_of_two hlin htzL htyL hw12 hw1tz hw2tz hw1ty hw2ty
        have hy_in_tz : y ∈ tz := heq_t ▸ hyty
        have hsub4 : ({z, y, w₁, w₂} : Finset (Fin n)) ⊆ tz := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hzy : z ≠ y := fun h => hzM (h ▸ hyM)
        have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
        have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
        have hc4 := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem (by simp [hzy, hzw1, hzw2]),
            Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc4
        omega
      · -- |W_unc| = 1, say W_unc = {w0}!
        have hW1 : W_unc.card = 1 := by have := Finset.card_pos.mpr hW_ne; omega
        obtain ⟨w₀, hWeq⟩ := Finset.card_eq_one.mp hW1
        have hw₀W : w₀ ∈ W_unc := hWeq ▸ Finset.mem_singleton_self w₀
        have hw₀U : w₀ ∈ U := (Finset.mem_sdiff.mp hw₀W).1
        have hw₀z : w₀ ≠ z := fun h => (Finset.mem_sdiff.mp hw₀W).2 (h ▸ Finset.mem_insert_self _ _)
        have hw₀M : w₀ ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_insert_of_mem h)
        -- Use x ∈ B₂: two distinct blocks a₁, a₂ ∈ T(x) are disjoint on U, so at least one avoids w₀!
        obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
        have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
        obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
        have hdisj_U : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
          have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
          exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
            (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
            (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
        obtain ⟨a, haT, hw₀_not_a⟩ : ∃ a ∈ T_of F x₀, w₀ ∉ a := by
          by_cases h1 : w₀ ∈ a₁
          · exact ⟨a₂, ha₂T, fun h2 => Finset.disjoint_left.mp hdisj_U (Finset.mem_inter.mpr ⟨h1, hw₀U⟩) (Finset.mem_inter.mpr ⟨h2, hw₀U⟩)⟩
          · exact ⟨a₁, ha₁T, h1⟩
        have haF := (Finset.mem_filter.mp haT).1
        have hx₀a := (Finset.mem_filter.mp haT).2
        have haB : (a ∩ B).Nonempty := ⟨x₀, Finset.mem_inter.mpr ⟨hx₀a, hx₀B⟩⟩
        have ha2U : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haF).2
        -- First: z ∉ a! (If z ∈ a, then hitB(z) ≥ 1 ⇒ z ∈ D₁ ⇒ a is unique Fhit at z ⇒ {z, w₀} ∈ H2, contradiction!)
        have hz_not_a : z ∉ a := by
          intro hza
          have hz_hit_pos : 0 < hitB_of F B z := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hza, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          rcases hcase with ⟨hz0, _⟩ | ⟨hz1, hzT⟩
          · omega
          · obtain ⟨a', ha'Fh, hza', _, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B z ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hza', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hza, haB⟩)
            exact hno_unc_edge z w₀ hzM hw₀M (ha'miss w₀ hw₀U hw₀z (ha'_eq ▸ hw₀_not_a))
        -- Therefore a ∩ U ⊆ Vcov M (size ≥ 2), and EVERY y ∈ a ∩ U is in D₁ and H2-adjacent to w₀!
        have haU_sub_M : a ∩ U ⊆ Vcov M := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyz : y ≠ z := fun h => hz_not_a (h ▸ hya)
          have hyw : y ≠ w₀ := fun h => hw₀_not_a (h ▸ hya)
          by_contra hyM
          have hyW : y ∈ W_unc := Finset.mem_sdiff.mpr ⟨hyU, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'; exact hyz rfl; exact hyM h'⟩
          rw [hWeq] at hyW; exact hyw (Finset.mem_singleton.mp hyW)
        have haU_adj_w0 : ∀ y ∈ a ∩ U, ({w₀, y} : Finset (Fin n)) ∈ H2 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyS : y ∈ S_all := hV_sub_S (haU_sub_M hy)
          have hy_hit_pos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨hy1, hyT⟩
          · omega
          · obtain ⟨a', ha'Fh, hya', _, ha'miss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hya', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hya, haB⟩)
            rw [Finset.pair_comm]
            exact ha'miss w₀ hw₀U (fun h => hw₀_not_a (h ▸ hya)) (ha'_eq ▸ hw₀_not_a)
        -- Every y ∈ a ∩ U has its M-partner NOT H2-adjacent to z (else aug path w₀ — y — y' — z)!
        -- But z has AT MOST ONE non-neighbor in Vcov M (since w₀ is already a non-neighbor of z)!
        -- Contradiction since |a ∩ U| ≥ 2 ⇒ ≥ 2 distinct M-partners!
        have hz_miss_le1 : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert w₀ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with hvw | hv'
            · rw [hvw]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀z, hw₀U⟩, hno_unc_edge z w₀ hzM hw₀M⟩
            · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => hw₀M (Finset.mem_filter.mp h).1)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ U).card)
        have hpartner : ∀ y ∈ a ∩ U, ∃ p ∈ Vcov M, ({y, p} : Finset (Fin n)) ∈ M ∧ ({z, p} : Finset (Fin n)) ∉ H2 := by
          intro y hy
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp (haU_sub_M hy)
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · refine ⟨v, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, hyu.symm ▸ heM, fun hzv => ?_⟩
            exact hno_aug w₀ z u v hw₀z hw₀M hzM heM (haU_adj_w0 u (hyu ▸ hy)) hzv
          · refine ⟨u, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_self u {v}⟩, by rw [hyv, Finset.pair_comm]; exact heM, fun hzu => ?_⟩
            exact hno_aug w₀ z v u hw₀z hw₀M hzM (by rwa [Finset.pair_comm]) (haU_adj_w0 v (hyv ▸ hy)) hzu
        obtain ⟨p₁, hp₁M, he₁M, hp₁not⟩ := hpartner y₁ hy₁
        obtain ⟨p₂, hp₂M, he₂M, hp₂not⟩ := hpartner y₂ hy₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_le1 _
          (Finset.mem_filter.mpr ⟨hp₁M, hp₁not⟩) _ (Finset.mem_filter.mpr ⟨hp₂M, hp₂not⟩)
        subst hp12
        -- Since p₁ ∈ {y₁, p₁} ∈ M and p₁ ∈ {y₂, p₁} ∈ M, by pairwise-disjointness of M, {y₁, p₁} = {y₂, p₁} ⇒ y₁ = y₂!
        have heqM : ({y₁, p₁} : Finset (Fin n)) = {y₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd he₁M he₂M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hy₁_in : y₁ ∈ ({y₂, p₁} : Finset (Fin n)) := heqM ▸ Finset.mem_insert_self _ _
        have hy₁_ne_p₁ : y₁ ≠ p₁ := by
          have hc := (hH2_props {y₁, p₁} (hMH he₁M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in
        exact hy12 (hy₁_in.resolve_right hy₁_ne_p₁)
    · -- Subcase 3B: W_unc = ∅, so U = insert z (Vcov M), u = 2|M| + 1 (odd), S_all = U!
      have hU_eq : U = insert z (Vcov M) := by
        ext w; constructor
        · intro hwU; by_contra hn; exact hW_ne ⟨w, Finset.mem_sdiff.mpr ⟨hwU, hn⟩⟩
        · intro hw; rcases Finset.mem_insert.mp hw with rfl | hwM; exact hzU; exact hVcov_sub hwM
      have hS_eq_U : S_all = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [hU_eq, Finset.card_insert_of_notMem hzM]
        have hsub : insert z (Vcov M) ⊆ S_all := Finset.insert_subset hzS hV_sub_S
        have hc := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hzM] at hc)
      -- Count D₁ = U \ D₀: from x₀ ∈ B₂, |D₁| ≥ 4!
      obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
      have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
      obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
      have hdisj_a12 : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
        have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
        have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
        exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
          (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
          (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
      have hU1_ge4 : 4 ≤ (U \ D0_of F B).card := by
        have hsub : (a₁ ∩ U) ∪ (a₂ ∩ U) ⊆ U \ D0_of F B := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy1
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₁T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁T).2, hx₀B⟩⟩⟩⟩
            omega
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy2
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₂T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂T).2, hx₀B⟩⟩⟩⟩
            omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_a12] at hc
        have h1 : 2 ≤ (a₁ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).2
        have h2 : 2 ≤ (a₂ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).2
        omega
      by_cases hD03 : ∃ y₀ ∈ D0_of F B, (T_of F y₀).card = U.card - 2
      · -- Case 3B-i: Some y₀ ∈ D0 \ C0 has a 3-block t₀ ∈ F disjoint from B!
        -- Take U' = U \ t₀ (even size u - 3 ≥ 4), apply dirac_perfect_matching to H2[U'], and add t₀!
        obtain ⟨y₀, hy₀D, hy₀T⟩ := hD03
        obtain ⟨hy₀U, hy₀0⟩ := Finset.mem_filter.mp hy₀D
        obtain ⟨t₀, ht₀F, hy₀t₀, ht₀3, ht₀_disjB, _⟩ := hH2_nonnb_D0_3 y₀ hy₀U hy₀0 hy₀T
        have ht₀_sub_U : t₀ ⊆ U := fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp ht₀_disjB hw)
        let U' := U \ t₀
        have hU'_card : U'.card = U.card - 3 := by
          have h := Finset.card_sdiff_add_card_eq_card ht₀_sub_U
          change U'.card + t₀.card = U.card at h; omega
        have hU'_even : Even U'.card := by
          have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
          refine ⟨M.card - 1, ?_⟩; omega
        -- Every y ∈ t₀ has |T(y)| ≤ u - 2 (since t₀ has 3 points in U), so y ∈ D0 (since S_all = U)!
        -- Therefore U \ D0 ⊆ U'!
        have hU1_sub_U' : U \ D0_of F B ⊆ U' := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyU, fun hyt₀ => ?_⟩
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          have hyT_le : (T_of F y).card ≤ U.card - 2 := by
            by_contra hgt
            have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
            have hTeq : (T_of F y).card = U.card - 1 := by omega
            have h2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hTeq t₀ (Finset.mem_filter.mpr ⟨ht₀F, hyt₀⟩)
            have ht₀inter : t₀ ∩ U = t₀ := Finset.inter_eq_left.mpr ht₀_sub_U
            rw [ht₀inter, ht₀3] at h2; omega
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨_, hyT1⟩
          · exact hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)
          · omega
        let H2' := H2.filter (fun e => e ⊆ U')
        have hdirac : ∀ v ∈ U', U'.card ≤ 2 * (U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2')).card := by
          intro v hvU'
          have hvU : v ∈ U := (Finset.mem_sdiff.mp hvU').1
          have hvS : v ∈ S_all := hS_eq_U ▸ hvU
          have heq_f : U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2') =
              (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∈ H2) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_erase, H2']
            constructor
            · rintro ⟨hwU', hwv, hwH, _⟩; exact ⟨⟨hwv, hwU'⟩, hwH⟩
            · rintro ⟨⟨hwv, hwU'⟩, hwH⟩
              refine ⟨hwU', hwv, hwH, fun x hx => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact hvU'; exact hwU'
          rw [heq_f]
          have hpart := Finset.card_filter_add_card_filter_not (s := U'.erase v) (fun w => ({v, w} : Finset (Fin n)) ∈ H2)
          rw [Finset.card_erase_of_mem hvU'] at hpart
          by_cases hu9 : 9 ≤ U.card
          · have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase v Finset.sdiff_subset))).trans (hnonnb_le2 v hvS)
            omega
          · -- U.card = 7 (since odd and ≥ 7 and < 9), so U'.card = 4!
            -- Since |U \ D0| ≥ 4 and U \ D0 ⊆ U', U' = U \ D0, so v ∈ U \ D0 ⇒ hitB v = 1 ⇒ misses ≤ 1 vertex!
            have hU7 : U.card = 7 := by
              have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
              have hu7' : 7 ≤ U.card := hu7
              omega
            have hU'4 : U'.card = 4 := by omega
            have hU'_eq : U \ D0_of F B = U' := Finset.eq_of_subset_of_card_le hU1_sub_U' (by omega)
            have hvU1 : v ∈ U \ D0_of F B := hU'_eq.symm ▸ hvU'
            have hv_hit : hitB_of F B v ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hvU1).2 (Finset.mem_filter.mpr ⟨hvU, h0⟩)
            obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hvS
            rcases hcase with ⟨hv0, _⟩ | ⟨hv1, hvT⟩
            · exact (hv_hit hv0).elim
            · obtain ⟨a, _, hva, ha2U, hamiss⟩ := hH2_nonnb_D1 v hvU hv1 hvT
              have hsub : (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase v := by
                intro w hw
                obtain ⟨hwer, hnotH⟩ := Finset.mem_filter.mp hw
                obtain ⟨hwv, hwU'⟩ := Finset.mem_erase.mp hwer
                have hwU := (Finset.mem_sdiff.mp hwU').1
                refine Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
                by_contra hwa; exact hnotH (hamiss w hwU hwv hwa)
              have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 :=
                (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hva, hvU⟩), ha2U])
              omega
        obtain ⟨M', hM'H, hM'pd, hM'cov⟩ := dirac_perfect_matching U' H2'
          (fun e he => ⟨(hH2_props e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩) hU'_even hdirac
        have hM'H2 : M' ⊆ H2 := hM'H.trans (Finset.filter_subset _ _)
        refine Or.inl ⟨insert t₀ M', Finset.insert_subset ht₀F (hM'H2.trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro a ha b hb hne
          have hdisj_t0 : ∀ c ∈ M', Disjoint t₀ c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hM'H hc)).2 hwc)).2 hwt
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hne rfl).elim
          · exact hdisj_t0 b hb'
          · exact (hdisj_t0 a ha').symm
          · exact hM'pd ha' hb' hne
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ht₀_disjB
          · exact pair_mem_H2_disjoint (hM'H2 ha')
        · intro w hwS
          have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
          by_cases hwt : w ∈ t₀
          · exact mem_Vcov_iff.mpr ⟨t₀, Finset.mem_insert_self _ _, hwt⟩
          · obtain ⟨e, heM', hwe⟩ := mem_Vcov_iff.mp (hM'cov (Finset.mem_sdiff.mpr ⟨hwU, hwt⟩))
            exact mem_Vcov_iff.mpr ⟨e, Finset.mem_insert_of_mem heM', hwe⟩
      · -- Case 3B-ii: NO y₀ ∈ D0 has |T(y₀)| = u - 2! So U = C0 ⊔ D1!
        -- Every y ∈ U \ D0 has hitB(y) = 1 and |T(y)| = u - 1, so every a ∈ F_hit has |a ∩ U| = 2 and a ∩ U ⊆ U \ D0!
        -- Therefore 2 * |F_hit| = |U \ D0| = u - |D0| ≥ 4, so |B0| ≥ b - |F_hit| ≥ |D0| + 2!
        have hU_C0_D1 : ∀ y ∈ U, (hitB_of F B y = 0 ∧ (T_of F y).card = U.card - 1) ∨
            (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1) := by
          intro y hyU
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact Or.inl ⟨hy0, hTeq⟩
            · exact (hD03 ⟨y, Finset.mem_filter.mpr ⟨hyU, hy0⟩, by omega⟩).elim
          · exact Or.inr ⟨hy1, hyT⟩
        -- Sum of hitB on U \ D0 is EXACTLY |U \ D0| (since every y ∈ U \ D0 has hitB = 1)!
        have hhit_D1 : ∀ y ∈ U \ D0_of F B, hitB_of F B y = 1 := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          rcases hU_C0_D1 y hyU with ⟨hy0, _⟩ | ⟨hy1, _⟩
          · exact (hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)).elim
          · exact hy1
        have hFhit_le : 2 * (Fhit_of F B).card ≤ (U \ D0_of F B).card := by
          have h2 := two_mul_Fhit_le_sum_hitB (L := L) (B := B)
          have hsum : (U \ D0_of F B).sum (hitB_of F B) = (U \ D0_of F B).card := by
            calc (U \ D0_of F B).sum (hitB_of F B)
                = (U \ D0_of F B).sum (fun _ => 1) := Finset.sum_congr rfl hhit_D1
              _ = (U \ D0_of F B).card := by simp
          exact h2.trans (le_of_eq hsum)
        have hB0_ge : (D0_of F B).card + 2 ≤ (B0_of F B).card := by
          have hBpart : (B0_of F B).card + (B1_of F B).card + (B2_of F B).card = B.card := card_B_partition hdb
          have hFh : (Fhit_of F B).card = (B1_of F B).card + 2 * (B2_of F B).card := card_Fhit_eq_B1_add_two_B2 hB hlin hdb
          have hUpart : (U \ D0_of F B).card + (D0_of F B).card = U.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hub' : U.card ≤ B.card := hub
          omega
        -- Ensure the uncovered vertex z_star is in D1 (if z ∈ C0, swap with any y ∈ U \ D0)!
        by_cases hz1 : hitB_of F B z = 1
        · refine Or.inr ⟨z, hzU, hz1, hB0_ge, M, hMH, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), ?_⟩
          intro w hw
          obtain ⟨hwz, hwU⟩ := Finset.mem_erase.mp hw
          rw [hU_eq] at hwU
          exact (Finset.mem_insert.mp hwU).resolve_left hwz
        · -- z ∈ C0! Pick any y ∈ U \ D0 (nonempty since |U \ D0| ≥ 4); y ∈ Vcov M, say {y, y'} ∈ M.
          -- Since z ∈ C0, {z, y'} ∈ H2, so M' = insert {z, y'} (M.erase {y, y'}) leaves y ∈ D1 uncovered!
          have hz0 : hitB_of F B z = 0 := by rcases hU_C0_D1 z hzU with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact (hz1 h).elim
          have hzT : (T_of F z).card = U.card - 1 := by rcases hU_C0_D1 z hzU with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          obtain ⟨y, hyU1⟩ := Finset.card_pos.mp (show 0 < (U \ D0_of F B).card by omega)
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyU1).1
          have hy1 : hitB_of F B y = 1 := hhit_D1 y hyU1
          have hyz : y ≠ z := fun h => by rw [h] at hy1; omega
          have hyM : y ∈ Vcov M := by rw [hU_eq] at hyU; exact (Finset.mem_insert.mp hyU).resolve_left hyz
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp hyM
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hswap_C0 : ∀ p : Fin n, ({y, p} : Finset (Fin n)) ∈ M →
              ∃ M' ⊆ H2, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                (∀ a ∈ M', Disjoint a B) ∧ U.erase y ⊆ Vcov M' := by
            intro p hypM
            have hpU : p ∈ U := (hH2_props {y, p} (hMH hypM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
            have hpz : p ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{y, p}, hypM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩)
            have hzpH2 : ({z, p} : Finset (Fin n)) ∈ H2 := hH2_nonnb_C0 z hzU hz0 hzT p hpU hpz
            have hMe_pd : ((M.erase {y, p} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
              hMpd.subset (Finset.erase_subset _ _)
            have hz_not : z ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
              exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
            have hp_not : p ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hpf⟩ := mem_Vcov_iff.mp h
              obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
              exact Finset.disjoint_left.mp (hMpd hypM hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self p)) hpf
            let M' := insert ({z, p} : Finset (Fin n)) (M.erase {y, p})
            refine ⟨M', Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH),
              matching_insert_pair hMe_pd hz_not hp_not, fun a ha => pair_mem_H2_disjoint (Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH) ha), ?_⟩
            intro w hw
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            by_cases hwz : w = z
            · exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, hwz ▸ Finset.mem_insert_self _ _⟩
            · have hwM : w ∈ Vcov M := by rw [hU_eq] at hwU; exact (Finset.mem_insert.mp hwU).resolve_left hwz
              obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
              by_cases hfe : f = {y, p}
              · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
                rcases hwf with hwy' | hwp'
                · exact (hwy hwy').elim
                · rw [hwp']
                  exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩
              · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 v (hyu ▸ heM)
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 u (hyv ▸ (by rwa [Finset.pair_comm] : ({v, u} : Finset (Fin n)) ∈ M))
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
  · -- CLAIM 2 NEGATIVE: ∃ v ∈ Vcov M with v ∉ S_all!
    -- Show this forces z ∈ D0 \ C0 with 3-block t* = {z, v, v'} where {v, v'} ∈ M, giving Case 1 immediately!
    obtain ⟨v, hvM, hvS⟩ : ∃ v ∈ Vcov M, v ∉ S_all := by
      by_contra hall; push Not at hall; exact hV_sub_S hall
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
    obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
    have hkill : ∀ v' : Fin n, v ≠ v' → ({v, v'} : Finset (Fin n)) ∈ M →
        ∃ M' ⊆ F, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (∀ c ∈ M', Disjoint c B) ∧ S_all ⊆ Vcov M' := by
      intro v' hvv' hvv'M
      have hv'U : v' ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      have hvU : v ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_self v {v'})
      have hzv'_not : ({z, v'} : Finset (Fin n)) ∉ H2 := hno_swap1 v v' hvv'M hvS
      have hzv'_ne : v' ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
      have hzv_ne : v ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_self v {v'}⟩)
      -- If z is NOT H2-adjacent to v either, then z has 2 non-neighbors v, v', so z ∈ D0 \ C0 has 3-block t* = {z, v, v'}!
      by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · -- z IS H2-adjacent to v!
        exfalso
        -- First: v' ∈ S_all (else swap {v, v'} for {z, v}!)
        have hv'S : v' ∈ S_all := by
          by_contra hv'not
          exact hno_swap1 v' v (by rwa [Finset.pair_comm]) hv'not hzv
        -- Every H2-neighbor of v' in U \ {v'} must be:
        -- - NOT outside Vcov M (else aug path z — v — v' — w! Wait: for w = z, {v', z} ∉ H2 already!)
        -- - NOT in any edge f = {a₁, a₂} ∈ M \ {{v, v'}} where z is H2-adjacent to the partner of w in f (by hno_swap2)!
        -- How many vertices in Vcov M \ {v, v'} can z MISS? At most ONE (since v' is already a non-neighbor of z)!
        -- So at most ONE edge f_bad ∈ M \ {{v, v'}} contains a non-neighbor of z!
        -- Therefore every H2-neighbor of v' in U \ {v'} lies in {v} ∪ (at most 1 vertex from f_bad, namely the partner of z's non-neighbor, OR if z misses BOTH? No, z misses ≤ 1 vertex outside {v'}!)
        -- Wait: z misses at most 1 vertex p in U \ {z, v'}.
        -- So AT MOST 1 vertex in Vcov M \ {v, v'} has its M-partner NOT H2-adjacent to z (namely the M-partner of p)!
        -- Hence v' has AT MOST 2 H2-neighbors in U \ {v'} (v and the M-partner of p), contradicting deg_{H2}(v') ≥ u - 3 ≥ 4!
        have hz_miss_other : ((U.erase z).erase v' |>.filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert v' (((U.erase z).erase v').filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzv'_ne, hv'U⟩, hzv'_not⟩
            · obtain ⟨hwer, hnot⟩ := Finset.mem_filter.mp hw'
              exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwer, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        let Nv' := U.filter (fun w => w ≠ v' ∧ ({v', w} : Finset (Fin n)) ∈ H2)
        have hNv'_ge4 : 4 ≤ Nv'.card := by
          have h1 : U.card - 3 ≤ Nv'.card := hdegH2_ge v' hv'S
          have hu7' : 7 ≤ U.card := hu7
          omega
        -- Every w ∈ Nv' \ {v} lies in Vcov (M.erase {v, v'}) AND its M-partner misses z!
        have hNv'_sub_Vcov : Nv'.erase v ⊆ Vcov (M.erase {v, v'}) := by
          intro w hw
          obtain ⟨hwv, hwNv'⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwU, hwv', hv'w⟩ := Finset.mem_filter.mp hwNv'
          have hwz : w ≠ z := fun h => hzv'_not (by rw [Finset.pair_comm]; exact h ▸ hv'w)
          by_contra hnot
          have hwM : w ∉ Vcov M := by
            intro h; obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp h
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl; exact hwv rfl; exact hwv' rfl
            · exact hnot (mem_Vcov_iff.mpr ⟨f, Finset.mem_erase.mpr ⟨hfe, hfM⟩, hwf⟩)
          exact hno_aug z w v v' hwz.symm hzM hwM hvv'M hzv (by rwa [Finset.pair_comm])
        have hNv'_er_ge3 : 3 ≤ (Nv'.erase v).card := by
          have := Finset.card_erase_le (a := v) (s := Nv')
          by_cases h : v ∈ Nv'
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nv'.erase v).card)
        have hpartner_miss : ∀ w ∈ Nv'.erase v, ∃ p ∈ ((U.erase z).erase v').filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2),
            ({w, p} : Finset (Fin n)) ∈ M.erase {v, v'} := by
          intro w hw
          obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp (hNv'_sub_Vcov hw)
          obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
          obtain ⟨a₁, a₂, ha12, rfl⟩ := pair_eq_of_card_two (hH2_props f (hMH hfM)).1
          have hv'w : ({v', w} : Finset (Fin n)) ∈ H2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwa1 | hwa2
          · have ha2U : a₂ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            have ha2z : a₂ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩)
            have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            refine ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha2v', Finset.mem_erase.mpr ⟨ha2z, ha2U⟩⟩,
              fun hza2 => hno_swap2 v v' a₁ a₂ hvv'M hfM hfne.symm hvS (hwa1 ▸ hv'w) hza2⟩, hwa1.symm ▸ hf⟩
          · have ha1U : a₁ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_self a₁ {a₂})
            have ha1z : a₁ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_self a₁ {a₂}⟩)
            have ha1v' : a₁ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_self a₁ {a₂})
            have hfne' : ({v, v'} : Finset (Fin n)) ≠ {a₂, a₁} := by rw [Finset.pair_comm a₂ a₁]; exact hfne.symm
            have hf' : ({w, a₁} : Finset (Fin n)) ∈ M.erase {v, v'} := by rw [hwa2, Finset.pair_comm a₂ a₁]; exact hf
            refine ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha1v', Finset.mem_erase.mpr ⟨ha1z, ha1U⟩⟩,
              fun hza1 => hno_swap2 v v' a₂ a₁ hvv'M (by rwa [Finset.pair_comm]) hfne' hvS (hwa2 ▸ hv'w) hza1⟩, hf'⟩
        obtain ⟨p₁, hp₁, hf₁⟩ := hpartner_miss w₁ hw₁
        obtain ⟨p₂, hp₂, hf₂⟩ := hpartner_miss w₂ hw₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_other _ hp₁ _ hp₂
        subst hp12
        have hf1M := Finset.mem_of_mem_erase hf₁
        have hf2M := Finset.mem_of_mem_erase hf₂
        have heqf : ({w₁, p₁} : Finset (Fin n)) = {w₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd hf1M hf2M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hw1_in : w₁ ∈ ({w₂, p₁} : Finset (Fin n)) := heqf ▸ Finset.mem_insert_self _ _
        have hw1_ne_p1 : w₁ ≠ p₁ := by
          have hc := (hH2_props {w₁, p₁} (hMH hf1M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
        exact hw12 (hw1_in.resolve_right hw1_ne_p1)
      · -- z misses BOTH v and v'! So z ∈ D0 \ C0 and t* = {z, v, v'} ∈ F disjoint from B!
        have ht_ex : ∃ t ∈ F, t = {z, v, v'} ∧ Disjoint t B := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact (hzv (hH2_nonnb_C0 z hzU hz0 hTeq v hvU hzv_ne)).elim
            · obtain ⟨t, htF, hzt, ht3, ht_disjB, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hvt : v ∈ t := by by_contra hn; exact hzv (htmiss v hvU hzv_ne hn)
              have hv't : v' ∈ t := by by_contra hn; exact hzv'_not (htmiss v' hv'U hzv'_ne hn)
              have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ t := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              have hteq : t = {z, v, v'} := (Finset.eq_of_subset_of_card_le hsub3 (by
                rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv']; omega)).symm
              exact ⟨t, htF, hteq, ht_disjB⟩
          · obtain ⟨a', _, hza', ha'2U, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hva' : v ∈ a' := by by_contra hn; exact hzv (ha'miss v hvU hzv_ne hn)
            have hv'a' : v' ∈ a' := by by_contra hn; exact hzv'_not (ha'miss v' hv'U hzv'_ne hn)
            have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ a' ∩ U := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza', hzU⟩
              · exact Finset.mem_inter.mpr ⟨hva', hvU⟩
              · exact Finset.mem_inter.mpr ⟨hv'a', hv'U⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv'] at hc3
            omega
        obtain ⟨t, htF, hteq, ht_disjB⟩ := ht_ex
        let M' := insert t (M.erase {v, v'})
        refine ⟨M', Finset.insert_subset htF (((Finset.erase_subset _ _).trans hMH).trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro c₁ hc₁ c₂ hc₂ hne
          have hdisj_t : ∀ c ∈ M.erase {v, v'}, Disjoint t c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => by
              rw [hteq] at hwt; simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
              obtain ⟨hcne, hcM⟩ := Finset.mem_erase.mp hc
              rcases hwt with hwz | hwv | hwv'
              · exact hzM (mem_Vcov_iff.mpr ⟨c, hcM, hwz ▸ hwc⟩)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_self v {v'}) (hwv ▸ hwc)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwc)
          rcases Finset.mem_insert.mp hc₁ with rfl | h1' <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact hdisj_t c₂ h2'
          · exact (hdisj_t c₁ h1').symm
          · exact hMpd (Finset.mem_of_mem_erase h1') (Finset.mem_of_mem_erase h2') hne
        · intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ht_disjB
          · exact pair_mem_H2_disjoint (hMH (Finset.mem_of_mem_erase hc'))
        · intro w hwS
          by_cases hwz : w = z
          · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ hwz ▸ Finset.mem_insert_self _ _⟩
          · obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp (hS_unique w hwS hwz)
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with hva | hvb
    · exact Or.inl (hkill b (hva.trans_ne hab) (hva ▸ heM))
    · exact Or.inl (hkill a (hvb.trans_ne hab.symm) (hvb ▸ (by rwa [Finset.pair_comm] : ({b, a} : Finset (Fin n)) ∈ M)))

end E19PairwiseBCollision



/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`, `kernel₂`, `color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀ ∪ B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/

open Finset
open scoped Classical

namespace E19H2R1H1

open E19PairwiseBCollision

/-- Orientation of `L(E)` from independent row preference `r₁` and column preference `r₂`
(smaller rank = more preferred). -/
private def directs₂ {α β : Type*} (r₁ r₂ : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ r₁ f < r₁ e) ∨ (e.2 = f.2 ∧ r₂ f < r₂ e)

/-- Gale-Shapley kernel existence for arbitrary independent row/column ranks `r₁, r₂`. -/
private theorem kernel₂ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → r₁ e ≤ r₁ f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ r₂ e < r₂ f
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, h'.trans hlt⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          rcases hadj with h | h
          · have hdiff := hr₁ e (hTE (hA he)) f (hTE (hA hf)) hne h
            have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · have hdiff := hr₂ e (hTE (hA he)) f (hTE (hA hf)) hne h
            rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S r₁ ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr₁ e (hTE he) f (hTE hfT) hne hfe.symm
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

/-- Bondy-Boppana-Siegel / Galvin list edge-coloring from two independent row/column ranks `r₁, r₂`. -/
private theorem color_from_two_ranks {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ) (defaultColor : γ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs₂ r₁ r₂ e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs₂ r₁ r₂ e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel₂ E r₁ r₂ hr₁ hr₂ W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        let ls' : α × β → Finset γ := fun f => (ls f).erase a
        have hRls : ∀ f ∈ R, (R.filter (directs₂ r₁ r₂ f)).card < (ls' f).card := by
          intro f hfR
          have hfT : f ∈ T := hR hfR
          have hfK : f ∉ K := (Finset.mem_sdiff.mp hfR).2
          have hfbound := hs f hfT
          by_cases ha_in : a ∈ ls f
          · have hfW : f ∈ W := Finset.mem_filter.mpr ⟨hfT, ha_in⟩
            obtain ⟨g, hgK, hdir⟩ := hkd f hfW hfK
            have hgT : g ∈ T := hKT hgK
            have hg_in_Tfilt : g ∈ T.filter (directs₂ r₁ r₂ f) := Finset.mem_filter.mpr ⟨hgT, hdir⟩
            have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ (T.filter (directs₂ r₁ r₂ f)).erase g := by
              intro u hu
              obtain ⟨huR, hud⟩ := Finset.mem_filter.mp hu
              refine Finset.mem_erase.mpr ⟨fun hug => (Finset.mem_sdiff.mp huR).2 (hug ▸ hgK),
                Finset.mem_filter.mpr ⟨hR huR, hud⟩⟩
            have hc1 : (R.filter (directs₂ r₁ r₂ f)).card ≤ ((T.filter (directs₂ r₁ r₂ f)).erase g).card :=
              Finset.card_le_card hsub
            have hc2 := Finset.card_erase_add_one hg_in_Tfilt
            have hc3 := Finset.card_erase_add_one ha_in
            dsimp only [ls']; omega
          · have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ T.filter (directs₂ r₁ r₂ f) :=
              Finset.filter_subset_filter _ hR
            have hc1 := Finset.card_le_card hsub
            have hc2 : (ls' f).card = (ls f).card := by
              dsimp only [ls']; rw [Finset.erase_eq_of_notMem ha_in]
            omega
        obtain ⟨cR, hcR_mem, hcR_prop⟩ := ih R (hR.trans hTE) hRc ls' hRls
        let c : α × β → γ := fun f => if f ∈ K then a else cR f
        refine ⟨c, ?_, ?_⟩
        · intro f hfT
          by_cases hfK : f ∈ K
          · dsimp only [c]; rw [if_pos hfK]; exact (Finset.mem_filter.mp (hKW hfK)).2
          · dsimp only [c]; rw [if_neg hfK]
            exact Finset.mem_of_mem_erase (hcR_mem f (Finset.mem_sdiff.mpr ⟨hfT, hfK⟩))
        · intro f₁ hf₁ f₂ hf₂ hne hadj
          by_cases h1 : f₁ ∈ K <;> by_cases h2 : f₂ ∈ K
          · exact (hki f₁ h1 f₂ h2 hne hadj).elim
          · dsimp only [c]; rw [if_pos h1, if_neg h2]
            have hmem := hcR_mem f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩)
            exact (Finset.mem_erase.mp hmem).1.symm
          · dsimp only [c]; rw [if_neg h1, if_pos h2]
            have hmem := hcR_mem f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩)
            exact (Finset.mem_erase.mp hmem).1
          · dsimp only [c]; rw [if_neg h1, if_neg h2]
            exact hcR_prop f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩) f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩) hne hadj
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
  exact aux E.card E Subset.rfl le_rfl lists hl

/-- Universal greedy bipartite matching: if every `p ∈ P` has `≥ P.card` neighbors in `Q`,
there is an injective map `f : P → Q` picking a neighbor for each `p ∈ P`. -/
private lemma greedy_match_into {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (P : Finset α) (Q : Finset β) (adj : α → β → Prop)
    (hdeg : ∀ p ∈ P, P.card ≤ (Q.filter (fun q => adj p q)).card) :
    ∃ f : α → β, (∀ p ∈ P, f p ∈ Q ∧ adj p (f p)) ∧ Set.InjOn f P := by
  classical
  have aux : ∀ (S : Finset α), S ⊆ P →
      ∃ f : α → β, (∀ p ∈ S, f p ∈ Q ∧ adj p (f p)) ∧ Set.InjOn f S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      by_cases hQ : Q.Nonempty
      · obtain ⟨q0, _⟩ := hQ
        exact ⟨fun _ => q0, by simp, by simp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hQ
        by_cases hP : P.Nonempty
        · obtain ⟨p0, hp0⟩ := hP
          have h := hdeg p0 hp0
          rw [hQ, Finset.filter_empty, Finset.card_empty] at h
          have : 0 < P.card := Finset.card_pos.mpr ⟨p0, hp0⟩
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hP
          exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
    | @insert x s hx ih =>
      intro hsub
      have hsP : s ⊆ P := (Finset.subset_insert x s).trans hsub
      obtain ⟨f, hf_mem, hf_inj⟩ := ih hsP
      have hxP : x ∈ P := hsub (Finset.mem_insert_self x s)
      let used := s.image f
      have hused_lt : used.card < (Q.filter (fun q => adj x q)).card := by
        have h1 : used.card ≤ s.card := Finset.card_image_le
        have h2 : s.card + 1 = (insert x s).card := (Finset.card_insert_of_notMem hx).symm
        have h3 : (insert x s).card ≤ P.card := Finset.card_le_card hsub
        have h4 := hdeg x hxP
        omega
      have hpos : 0 < ((Q.filter (fun q => adj x q)) \ used).card := by
        have h := Finset.card_sdiff_add_card_inter (Q.filter (fun q => adj x q)) used
        have hi : ((Q.filter (fun q => adj x q)) ∩ used).card ≤ used.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      obtain ⟨hqF, hq_not⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqQ, hq_adj⟩ := Finset.mem_filter.mp hqF
      refine ⟨fun p => if p = x then q else f p, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hps
        · simp [hqQ, hq_adj]
        · have hne : p ≠ x := fun h => hx (h ▸ hps)
          simp [hne, hf_mem p hps]
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hp1 : p₁ ∈ insert x s := Finset.mem_coe.mp hp₁
        have hp2 : p₂ ∈ insert x s := Finset.mem_coe.mp hp₂
        rcases Finset.mem_insert.mp hp1 with h1eq | h1 <;>
        rcases Finset.mem_insert.mp hp2 with h2eq | h2
        · exact h1eq.trans h2eq.symm
        · have hne : p₂ ≠ x := fun h => hx (h ▸ h2)
          rw [if_pos h1eq, if_neg hne] at heq
          exact (hq_not (Finset.mem_image.mpr ⟨p₂, h2, heq.symm⟩)).elim
        · have hne : p₁ ≠ x := fun h => hx (h ▸ h1)
          rw [if_neg hne, if_pos h2eq] at heq
          exact (hq_not (Finset.mem_image.mpr ⟨p₁, h1, heq⟩)).elim
        · have hne1 : p₁ ≠ x := fun h => hx (h ▸ h1)
          have hne2 : p₂ ≠ x := fun h => hx (h ▸ h2)
          rw [if_neg hne1, if_neg hne2] at heq
          exact hf_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) heq
  exact aux P Subset.rfl

/-- Fixed-point-free permutation (cyclic shift) on any finite set `D` with `2 ≤ D.card`. -/
private lemma exists_derangement {α : Type*} [DecidableEq α] (D : Finset α) (hD : 2 ≤ D.card) :
    ∃ σ : α → α, (∀ y ∈ D, σ y ∈ D ∧ σ y ≠ y) ∧ Set.InjOn σ D := by
  classical
  let m := D.card
  let e : {y : α // y ∈ D} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  have hm : 2 ≤ m := hD
  let shift (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro i j heq
    have hv := congrArg Fin.val heq
    dsimp only [shift] at hv
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val + 1 < m <;> by_cases h2 : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · have hj' : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt h1, hj', Nat.mod_self] at hv; omega
    · have hi' : i.val + 1 = m := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · exact Fin.ext (by omega)
  have hshift_ne : ∀ i : Fin m, shift i ≠ i := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp only [shift] at hv
    have hi := i.isLt
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hi' : i.val + 1 = m := by omega
      rw [hi', Nat.mod_self] at hv; omega
  let σ (y : α) : α := if h : y ∈ D then (e.symm (shift (e ⟨y, h⟩))).1 else y
  refine ⟨σ, ?_, ?_⟩
  · intro y hy
    dsimp only [σ]; rw [dif_pos hy]
    refine ⟨(e.symm (shift (e ⟨y, hy⟩))).2, fun heq => ?_⟩
    have hsub : e.symm (shift (e ⟨y, hy⟩)) = ⟨y, hy⟩ := Subtype.ext heq
    have hfin : shift (e ⟨y, hy⟩) = e ⟨y, hy⟩ := by
      have := congrArg e hsub; simpa using this
    exact hshift_ne _ hfin
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy1 : y₁ ∈ D := Finset.mem_coe.mp hy₁
    have hy2 : y₂ ∈ D := Finset.mem_coe.mp hy₂
    dsimp only [σ] at heq; rw [dif_pos hy1, dif_pos hy2] at heq
    have hsub : e.symm (shift (e ⟨y₁, hy1⟩)) = e.symm (shift (e ⟨y₂, hy2⟩)) := Subtype.ext heq
    have hfin := hshift_inj (e.symm.injective hsub)
    exact congrArg Subtype.val (e.injective hfin)

/-- Construct injective `φ : D0 → B` covering `B01` such that either `φ(C0) ⊆ B01` (if `|C0| ≤ |B01|`)
or `B01 ⊆ φ(C0)` (if `|B01| < |C0|`). -/
private lemma exists_top_matching_phi {n : ℕ} (B B01 D0 C0 : Finset (Fin n))
    (hB01_sub : B01 ⊆ B) (hC0_sub : C0 ⊆ D0)
    (hB01_lt : B01.card < D0.card) (hD0_le : D0.card ≤ B.card) :
    ∃ φ : Fin n → Fin n,
      (∀ y ∈ D0, φ y ∈ B) ∧ Set.InjOn φ D0 ∧ B01 ⊆ D0.image φ ∧
      (C0.card ≤ B01.card → C0.image φ ⊆ B01) ∧
      (B01.card < C0.card → B01 ⊆ C0.image φ) := by
  classical
  let eB01 : {x : Fin n // x ∈ B01} ≃ Fin B01.card := Fintype.equivFinOfCardEq (Fintype.card_coe B01)
  let eB2 : {x : Fin n // x ∈ B \ B01} ≃ Fin (B \ B01).card := Fintype.equivFinOfCardEq (Fintype.card_coe (B \ B01))
  let eC0 : {y : Fin n // y ∈ C0} ≃ Fin C0.card := Fintype.equivFinOfCardEq (Fintype.card_coe C0)
  let eD0C : {y : Fin n // y ∈ D0 \ C0} ≃ Fin (D0 \ C0).card := Fintype.equivFinOfCardEq (Fintype.card_coe (D0 \ C0))
  have hB_split : (B \ B01).card + B01.card = B.card := Finset.card_sdiff_add_card_eq_card hB01_sub
  have hD_split : (D0 \ C0).card + C0.card = D0.card := Finset.card_sdiff_add_card_eq_card hC0_sub
  -- Map D0 into Fin D0.card with C0 first (0..|C0|-1) and D0\C0 second (|C0|..|D0|-1)
  let idxD (y : Fin n) (hy : y ∈ D0) : Fin D0.card :=
    if hc : y ∈ C0 then
      ⟨(eC0 ⟨y, hc⟩).val, by have := (eC0 ⟨y, hc⟩).isLt; omega⟩
    else
      ⟨C0.card + (eD0C ⟨y, Finset.mem_sdiff.mpr ⟨hy, hc⟩⟩).val,
        by have := (eD0C ⟨y, Finset.mem_sdiff.mpr ⟨hy, hc⟩⟩).isLt; omega⟩
  have hidxD_inj : ∀ y₁ (h1 : y₁ ∈ D0) y₂ (h2 : y₂ ∈ D0), idxD y₁ h1 = idxD y₂ h2 → y₁ = y₂ := by
    intro y₁ h1 y₂ h2 heq
    have hv := congrArg Fin.val heq
    dsimp only [idxD] at hv
    by_cases c1 : y₁ ∈ C0 <;> by_cases c2 : y₂ ∈ C0
    · simp only [dif_pos c1, dif_pos c2] at hv
      exact congrArg Subtype.val (eC0.injective (Fin.ext hv))
    · simp only [dif_pos c1, dif_neg c2] at hv
      have := (eC0 ⟨y₁, c1⟩).isLt; omega
    · simp only [dif_neg c1, dif_pos c2] at hv
      have := (eC0 ⟨y₂, c2⟩).isLt; omega
    · simp only [dif_neg c1, dif_neg c2] at hv
      have hfin : eD0C ⟨y₁, Finset.mem_sdiff.mpr ⟨h1, c1⟩⟩ =
          eD0C ⟨y₂, Finset.mem_sdiff.mpr ⟨h2, c2⟩⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eD0C.injective hfin)
  -- Map Fin D0.card into B with B01 first (0..|B01|-1) and B\B01 second (|B01|..|D0|-1)
  let valB (i : Fin D0.card) : Fin n :=
    if h : i.val < B01.card then
      (eB01.symm ⟨i.val, h⟩).1
    else
      (eB2.symm ⟨i.val - B01.card, by have := i.isLt; omega⟩).1
  have hvalB_mem : ∀ i : Fin D0.card, valB i ∈ B := by
    intro i; dsimp only [valB]
    by_cases h : i.val < B01.card
    · rw [dif_pos h]; exact hB01_sub (eB01.symm ⟨i.val, h⟩).2
    · rw [dif_neg h]; exact (Finset.mem_sdiff.mp (eB2.symm ⟨i.val - B01.card, by have := i.isLt; omega⟩).2).1
  have hvalB_inj : Function.Injective valB := by
    intro i j heq
    dsimp only [valB] at heq
    by_cases h1 : i.val < B01.card <;> by_cases h2 : j.val < B01.card
    · rw [dif_pos h1, dif_pos h2] at heq
      have hfin := eB01.symm.injective (Subtype.ext heq)
      have hv := congrArg Fin.val hfin
      dsimp only at hv; exact Fin.ext hv
    · rw [dif_pos h1, dif_neg h2] at heq
      have hmem1 := (eB01.symm ⟨i.val, h1⟩).2
      have hmem2 := (Finset.mem_sdiff.mp (eB2.symm ⟨j.val - B01.card, by have := j.isLt; omega⟩).2).2
      exact (hmem2 (heq ▸ hmem1)).elim
    · rw [dif_neg h1, dif_pos h2] at heq
      have hmem2 := (eB01.symm ⟨j.val, h2⟩).2
      have hmem1 := (Finset.mem_sdiff.mp (eB2.symm ⟨i.val - B01.card, by have := i.isLt; omega⟩).2).2
      exact (hmem1 (heq.symm ▸ hmem2)).elim
    · rw [dif_neg h1, dif_neg h2] at heq
      have hfin := eB2.symm.injective (Subtype.ext heq)
      have hv := congrArg Fin.val hfin
      dsimp only at hv; exact Fin.ext (by omega)
  let φ (y : Fin n) : Fin n := if hy : y ∈ D0 then valB (idxD y hy) else y
  have hidxD_surj : ∀ i : Fin D0.card, ∃ y, ∃ hy : y ∈ D0, idxD y hy = i := by
    intro i
    by_cases hi : i.val < C0.card
    · let y := (eC0.symm ⟨i.val, hi⟩).1
      have hyC : y ∈ C0 := (eC0.symm ⟨i.val, hi⟩).2
      have hyD : y ∈ D0 := hC0_sub hyC
      refine ⟨y, hyD, ?_⟩
      apply Fin.ext; dsimp only [idxD]; rw [dif_pos hyC]; simp [y]
    · let y := (eD0C.symm ⟨i.val - C0.card, by have := i.isLt; omega⟩).1
      have hyDC : y ∈ D0 \ C0 := (eD0C.symm ⟨i.val - C0.card, by have := i.isLt; omega⟩).2
      have hyD : y ∈ D0 := (Finset.mem_sdiff.mp hyDC).1
      have hyC : y ∉ C0 := (Finset.mem_sdiff.mp hyDC).2
      refine ⟨y, hyD, ?_⟩
      apply Fin.ext; dsimp only [idxD]; rw [dif_neg hyC]; dsimp only
      have hsub : eD0C ⟨y, Finset.mem_sdiff.mpr ⟨hyD, hyC⟩⟩ =
          ⟨i.val - C0.card, by have := i.isLt; omega⟩ := by
        have h1 : (⟨y, Finset.mem_sdiff.mpr ⟨hyD, hyC⟩⟩ : {z // z ∈ D0 \ C0}) =
            eD0C.symm ⟨i.val - C0.card, by have := i.isLt; omega⟩ := Subtype.ext rfl
        rw [h1, Equiv.apply_symm_apply]
      rw [hsub]; dsimp only; omega
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; dsimp only [φ]; rw [dif_pos hy]; exact hvalB_mem _
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy1 : y₁ ∈ D0 := Finset.mem_coe.mp hy₁
    have hy2 : y₂ ∈ D0 := Finset.mem_coe.mp hy₂
    dsimp only [φ] at heq; rw [dif_pos hy1, dif_pos hy2] at heq
    exact hidxD_inj y₁ hy1 y₂ hy2 (hvalB_inj heq)
  · intro x hx
    let i : Fin D0.card := ⟨(eB01 ⟨x, hx⟩).val, by have := (eB01 ⟨x, hx⟩).isLt; omega⟩
    obtain ⟨y, hyD, hiy⟩ := hidxD_surj i
    refine Finset.mem_image.mpr ⟨y, hyD, ?_⟩
    dsimp only [φ]; rw [dif_pos hyD, hiy]
    dsimp only [valB]; rw [dif_pos (eB01 ⟨x, hx⟩).isLt]; simp [i]
  · intro hle x hx
    obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp hx
    have hyD : y ∈ D0 := hC0_sub hyC
    dsimp only [φ]; rw [dif_pos hyD]
    have hlt : (idxD y hyD).val < B01.card := by
      dsimp only [idxD]; rw [dif_pos hyC]; dsimp only; have := (eC0 ⟨y, hyC⟩).isLt; omega
    dsimp only [valB]; rw [dif_pos hlt]; exact (eB01.symm _).2
  · intro hlt x hx
    have hxi : (eB01 ⟨x, hx⟩).val < C0.card := by have := (eB01 ⟨x, hx⟩).isLt; omega
    let y := (eC0.symm ⟨(eB01 ⟨x, hx⟩).val, hxi⟩).1
    have hyC : y ∈ C0 := (eC0.symm ⟨(eB01 ⟨x, hx⟩).val, hxi⟩).2
    have hyD : y ∈ D0 := hC0_sub hyC
    refine Finset.mem_image.mpr ⟨y, hyC, ?_⟩
    dsimp only [φ]; rw [dif_pos hyD]
    have hidx : (idxD y hyD).val = (eB01 ⟨x, hx⟩).val := by
      dsimp only [idxD]; rw [dif_pos hyC]; simp [y]
    dsimp only [valB]; rw [dif_pos (by rw [hidx]; exact (eB01 ⟨x, hx⟩).isLt)]
    have hfin : (⟨(idxD y hyD).val, by rw [hidx]; exact (eB01 ⟨x, hx⟩).isLt⟩ : Fin B01.card) =
        eB01 ⟨x, hx⟩ := Fin.ext hidx
    rw [hfin]; simp

/-- Injective relabeling of `Fin m` pushing a subset `S` into `{0, ..., S.card - 1}`. -/
private lemma exists_push_low_inj {m : ℕ} (S : Finset (Fin m)) :
    ∃ π : Fin m → Fin m, Function.Injective π ∧ ∀ k ∈ S, (π k).val < S.card := by
  have hSc : S.card + (Finset.univ \ S).card = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h; omega
  let eS : {k : Fin m // k ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let eSc : {k : Fin m // k ∈ Finset.univ \ S} ≃ Fin (m - S.card) :=
    Fintype.equivFinOfCardEq (by simp)
  let π (k : Fin m) : Fin m :=
    if h : k ∈ S then ⟨(eS ⟨k, h⟩).val, by have := (eS ⟨k, h⟩).isLt; omega⟩
    else ⟨S.card + (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).val,
      by have := (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).isLt; omega⟩
  refine ⟨π, ?_, ?_⟩
  · intro k₁ k₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [π] at hv
    by_cases h1 : k₁ ∈ S <;> by_cases h2 : k₂ ∈ S
    · simp only [dif_pos h1, dif_pos h2] at hv
      exact congrArg Subtype.val (eS.injective (Fin.ext hv))
    · simp only [dif_pos h1, dif_neg h2] at hv
      have := (eS ⟨k₁, h1⟩).isLt; omega
    · simp only [dif_neg h1, dif_pos h2] at hv
      have := (eS ⟨k₂, h2⟩).isLt; omega
    · simp only [dif_neg h1, dif_neg h2] at hv
      have hsc : (eSc ⟨k₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₁, h1⟩⟩) =
          (eSc ⟨k₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₂, h2⟩⟩) := Fin.ext (by omega)
      exact congrArg Subtype.val (eSc.injective hsc)
  · intro k hk
    dsimp only [π]; rw [dif_pos hk]; exact (eS ⟨k, hk⟩).isLt

/-- Greedy coloring of a list of extra blocks `es` extending a proper coloring `d₀` of `F₀`,
provided each `e ∈ es` intersects strictly fewer than `n - 1` other blocks in `F₀ ∪ es.toFinset`. -/
private lemma greedy_color_extra_blocks {n : ℕ}
    (F₀ : Finset (Finset (Fin n))) (d₀ : Finset (Fin n) → Fin (n - 1))
    (hd₀ : ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₀ a ≠ d₀ c)
    (es : List (Finset (Fin n))) (hnd : es.Nodup) (hdisj : ∀ e ∈ es, e ∉ F₀)
    (hdeg : ∀ e ∈ es, (((F₀ ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F₀, d a = d₀ a) ∧
      (∀ a ∈ F₀ ∪ es.toFinset, ∀ c ∈ F₀ ∪ es.toFinset, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) := by
  classical
  induction es with
  | nil =>
    exact ⟨d₀, fun _ _ => rfl, by simpa using hd₀⟩
  | cons e rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have he_not_r : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hdisj_r : ∀ a ∈ rest, a ∉ F₀ := fun a ha => hdisj a (List.mem_cons_of_mem e ha)
    have hsub_tot : F₀ ∪ rest.toFinset ⊆ F₀ ∪ (e :: rest).toFinset :=
      Finset.union_subset_union_right (fun a ha => List.mem_toFinset.mpr
        (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hdeg_r : ∀ a ∈ rest,
        (((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty)).card < n - 1 := by
      intro a ha
      have h1 := hdeg a (List.mem_cons_of_mem e ha)
      have hsub : ((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) ⊆
          ((F₀ ∪ (e :: rest).toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) :=
        Finset.filter_subset_filter _ (Finset.erase_subset_erase a hsub_tot)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) h1
    obtain ⟨d, hd_F0, hd_prop⟩ := ih hnd_r hdisj_r hdeg_r
    let neigh := (F₀ ∪ rest.toFinset).filter (fun a => (a ∩ e).Nonempty)
    have hneigh_sub : neigh ⊆ ((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty) := by
      intro a ha
      obtain ⟨haU, hmeet⟩ := Finset.mem_filter.mp ha
      have hae : a ≠ e := fun h => by
        rw [h] at haU
        rcases Finset.mem_union.mp haU with h1 | h2
        · exact hdisj e List.mem_cons_self h1
        · exact he_not_r (List.mem_toFinset.mp h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae, hsub_tot haU⟩, hmeet⟩
    have hforb_lt : (neigh.image d).card < (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc (neigh.image d).card ≤ neigh.card := Finset.card_image_le
        _ ≤ (((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card :=
            Finset.card_le_card hneigh_sub
        _ < n - 1 := hdeg e List.mem_cons_self
    obtain ⟨col, hcol_mem⟩ := Finset.card_pos.mp (by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neigh.image d))
      omega : 0 < ((Finset.univ : Finset (Fin (n - 1))) \ neigh.image d).card)
    have hcol_not : col ∉ neigh.image d := (Finset.mem_sdiff.mp hcol_mem).2
    let d' (a : Finset (Fin n)) : Fin (n - 1) := if a = e then col else d a
    have he_not_F0 : e ∉ F₀ := hdisj e List.mem_cons_self
    refine ⟨d', ?_, ?_⟩
    · intro a ha
      have hae : a ≠ e := fun h => he_not_F0 (h ▸ ha)
      dsimp only [d']; rw [if_neg hae]; exact hd_F0 a ha
    · intro a ha c hc hne hmeet
      have hunion_eq : F₀ ∪ (e :: rest).toFinset = insert e (F₀ ∪ rest.toFinset) := by
        ext z; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        tauto
      rw [hunion_eq] at ha hc
      rcases Finset.mem_insert.mp ha with rfl | har <;>
      rcases Finset.mem_insert.mp hc with rfl | hcr
      · exact (hne rfl).elim
      · have hce : c ≠ a := hne.symm
        dsimp only [d']; rw [if_pos rfl, if_neg hce]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨hcr, by rwa [Finset.inter_comm]⟩, h.symm⟩)
      · have hae : a ≠ c := hne
        dsimp only [d']; rw [if_neg hae, if_pos rfl]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨har, hmeet⟩, h⟩)
      · have hae : a ≠ e := fun h => by
          rw [h] at har
          rcases Finset.mem_union.mp har with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        have hce : c ≠ e := fun h => by
          rw [h] at hcr
          rcases Finset.mem_union.mp hcr with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        dsimp only [d']; rw [if_neg hae, if_neg hce]
        exact hd_prop a har c hcr hne hmeet


/-- Self-contained Finset Mendelsohn-Dulmage theorem: if a bipartite edge set `E ⊆ L ×ˢ R` has a
matching `f₁` covering `A ⊆ L` and a matching `g₂` covering `C ⊆ R`, then `E` has a single
matching `N ⊆ E` simultaneously covering both `A` and `C`. -/
private lemma mendelsohn_dulmage {n : ℕ} (L R A C : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hA_sub : A ⊆ L) (_hC_sub : C ⊆ R)
    (f₁ : Fin n → Fin n) (hf₁_mem : ∀ x ∈ A, f₁ x ∈ R ∧ (x, f₁ x) ∈ E) (hf₁_inj : Set.InjOn f₁ A)
    (g₂ : Fin n → Fin n) (hg₂_mem : ∀ y ∈ C, g₂ y ∈ L ∧ (g₂ y, y) ∈ E) (hg₂_inj : Set.InjOn g₂ C) :
    ∃ N ⊆ E,
      (∀ e ∈ N, ∀ f ∈ N, e ≠ f → ¬ adjacent e f) ∧
      (∀ x ∈ A, ∃ e ∈ N, e.1 = x) ∧
      (∀ y ∈ C, ∃ e ∈ N, e.2 = y) := by
  classical
  let step : Finset (Fin n) → Finset (Fin n) := fun S =>
    S ∪ (((S ∩ A).image f₁) ∩ C).image g₂
  have hstep_sub : ∀ S : Finset (Fin n), S ⊆ step S := fun _ => Finset.subset_union_left
  have hstep_L : ∀ S : Finset (Fin n), S ⊆ L → step S ⊆ L := fun S hSL =>
    Finset.union_subset hSL fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (hg₂_mem y (Finset.mem_inter.mp hy).2).1
  let S₀ : Finset (Fin n) := A \ C.image g₂
  have hS0_sub_L : S₀ ⊆ L := Finset.sdiff_subset.trans hA_sub
  have hiter_L : ∀ k, (step^[k] S₀) ⊆ L := by
    intro k; induction k with
    | zero => exact hS0_sub_L
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_L _ ih
  have hiter_mono : ∀ k, (step^[k] S₀) ⊆ (step^[k + 1] S₀) := fun k => by
    rw [Function.iterate_succ_apply']; exact hstep_sub _
  have hiter_fix : ∀ k, step (step^[k] S₀) = step^[k] S₀ → ∀ j, step^[k + j] S₀ = step^[k] S₀ := by
    intro k hk j; induction j with
    | zero => simp
    | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by omega, Function.iterate_succ_apply', ih, hk]
  have hfix : step (step^[L.card] S₀) = step^[L.card] S₀ := by
    by_contra hne
    have hstrict : ∀ k ≤ L.card, (step^[k] S₀).card + 1 ≤ (step^[k + 1] S₀).card := by
      intro k hk
      have hne_k : step^[k] S₀ ≠ step^[k + 1] S₀ := fun heq => by
        have hfk : step (step^[k] S₀) = step^[k] S₀ := (Function.iterate_succ_apply' step k S₀).symm.trans heq.symm
        have := hiter_fix k hfk (L.card - k)
        rw [Nat.add_sub_cancel' hk] at this
        exact hne (by rw [this, hfk])
      have hss : step^[k] S₀ ⊂ step^[k + 1] S₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hiter_mono k, hne_k⟩
      exact Finset.card_lt_card hss
    have hgrow : ∀ k ≤ L.card + 1, k ≤ (step^[k] S₀).card := by
      intro k; induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega); omega
    have hcard : L.card + 1 ≤ (step^[L.card + 1] S₀).card := hgrow (L.card + 1) (le_refl _)
    have hle : (step^[L.card + 1] S₀).card ≤ L.card := Finset.card_le_card (hiter_L (L.card + 1))
    omega
  let RL := step^[L.card] S₀
  let RR := (RL ∩ A).image f₁
  have hS0_sub_RL : S₀ ⊆ RL := by
    have h : ∀ k, S₀ ⊆ step^[k] S₀ := by
      intro k; induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (hiter_mono k)
    exact h L.card
  have hRL_closed : ∀ y ∈ RR ∩ C, g₂ y ∈ RL := fun y hy => by
    have hmem : g₂ y ∈ step RL := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    rwa [hfix] at hmem
  have hRL_char : ∀ x ∈ RL, x ∈ S₀ ∨ ∃ y ∈ RR ∩ C, g₂ y = x := by
    have hgen : ∀ k, ∀ x ∈ step^[k] S₀, x ∈ S₀ ∨ ∃ y ∈ (((step^[k] S₀) ∩ A).image f₁) ∩ C, g₂ y = x := by
      intro k; induction k with
      | zero => intro x hx; exact Or.inl hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases ih x h1 with h0 | ⟨y, hy, hyx⟩
          · exact Or.inl h0
          · refine Or.inr ⟨y, Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hy).2⟩, hyx⟩
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
            exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hiter_mono k (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
          refine Or.inr ⟨y, Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hy).2⟩, rfl⟩
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
          exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hiter_mono k (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩, rfl⟩
    exact hgen L.card
  let N₁ := (RL ∩ A).image (fun x => (x, f₁ x))
  let N₂ := (C \ RR).image (fun y => (g₂ y, y))
  let N := N₁ ∪ N₂
  have hN_sub : N ⊆ E := Finset.union_subset
    (fun e he => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he; exact (hf₁_mem x (Finset.mem_inter.mp hx).2).2)
    (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hg₂_mem y (Finset.mem_sdiff.mp hy).1).2)
  refine ⟨N, hN_sub, ?_, ?_, ?_⟩
  · intro e he f hf hne hadj
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hf1
      rcases hadj with h1 | h2
      · exact hne (by dsimp only at h1; subst h1; rfl)
      · exact hne (by have := hf₁_inj (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2 h2; subst this; rfl)
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      rcases hadj with h1 | h2
      · dsimp only at h1
        have hy2C : y₂ ∈ C := (Finset.mem_sdiff.mp hy₂).1
        rcases hRL_char x₁ (Finset.mem_inter.mp hx₁).1 with h0 | ⟨y', hy', hgy'⟩
        · exact (Finset.mem_sdiff.mp h0).2 (Finset.mem_image.mpr ⟨y₂, hy2C, h1.symm⟩)
        · have hy_eq : y' = y₂ := hg₂_inj (Finset.mem_inter.mp hy').2 hy2C (hgy'.trans h1)
          exact (Finset.mem_sdiff.mp hy₂).2 (hy_eq ▸ (Finset.mem_inter.mp hy').1)
      · dsimp only at h2
        exact (Finset.mem_sdiff.mp hy₂).2 (h2 ▸ Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩)
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hf1
      rcases hadj with h1 | h2
      · dsimp only at h1
        have hy1C : y₁ ∈ C := (Finset.mem_sdiff.mp hy₁).1
        rcases hRL_char x₂ (Finset.mem_inter.mp hx₂).1 with h0 | ⟨y', hy', hgy'⟩
        · exact (Finset.mem_sdiff.mp h0).2 (Finset.mem_image.mpr ⟨y₁, hy1C, h1⟩)
        · have hy_eq : y' = y₁ := hg₂_inj (Finset.mem_inter.mp hy').2 hy1C (hgy'.trans h1.symm)
          exact (Finset.mem_sdiff.mp hy₁).2 (hy_eq ▸ (Finset.mem_inter.mp hy').1)
      · dsimp only at h2
        exact (Finset.mem_sdiff.mp hy₁).2 (h2.symm ▸ Finset.mem_image.mpr ⟨x₂, hx₂, rfl⟩)
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      rcases hadj with h1 | h2
      · exact hne (by have := hg₂_inj (Finset.mem_sdiff.mp hy₁).1 (Finset.mem_sdiff.mp hy₂).1 h1; subst this; rfl)
      · exact hne (by dsimp only at h2; subst h2; rfl)
  · intro x hxA
    by_cases hxRL : x ∈ RL
    · exact ⟨(x, f₁ x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxRL, hxA⟩, rfl⟩), rfl⟩
    · have hximg : x ∈ C.image g₂ := by
        by_contra hnot; exact hxRL (hS0_sub_RL (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩))
      obtain ⟨y, hyC, hgy⟩ := Finset.mem_image.mp hximg
      have hy_notRR : y ∉ RR := fun hyRR => hxRL (hgy ▸ hRL_closed y (Finset.mem_inter.mpr ⟨hyRR, hyC⟩))
      exact ⟨(g₂ y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyC, hy_notRR⟩, rfl⟩), hgy⟩
  · intro y hyC
    by_cases hyRR : y ∈ RR
    · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hyRR
      exact ⟨(x, f₁ x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩), hfx⟩
    · exact ⟨(g₂ y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyC, hyRR⟩, rfl⟩), rfl⟩

/-- Partition a Finset `S` into `m` pairwise-disjoint buckets `X 0, ..., X (m - 1)` where the first
`m - 1` buckets have exact sizes `cap 0, ..., cap (m - 2)` and the last bucket gets the remainder. -/
private lemma partition_finset_by_caps {α : Type*} [DecidableEq α] (S : Finset α) (cap : ℕ → ℕ) (m : ℕ)
    (hm1 : 1 ≤ m)
    (hprev : (Finset.range (m - 1)).sum cap < S.card)
    (hfull : S.card ≤ (Finset.range m).sum cap) :
    ∃ X : ℕ → Finset α,
      (∀ r < m, X r ⊆ S) ∧
      (∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂)) ∧
      (Finset.range m).biUnion X = S ∧
      (∀ r < m - 1, (X r).card = cap r) ∧
      1 ≤ (X (m - 1)).card ∧ (X (m - 1)).card ≤ cap (m - 1) := by
  classical
  have hrec : ∀ k ≤ m - 1,
      ∃ X : ℕ → Finset α,
        (∀ r < k, X r ⊆ S) ∧
        (∀ r₁ < k, ∀ r₂ < k, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂)) ∧
        (∀ r < k, (X r).card = cap r) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hkm
      obtain ⟨X, hXsub, hXdisj, hXcard⟩ := ih (by omega)
      let U := (Finset.range k).biUnion X
      have hU_sub : U ⊆ S := Finset.biUnion_subset.mpr fun r hr => hXsub r (Finset.mem_range.mp hr)
      have hU_card : U.card = (Finset.range k).sum cap := by
        rw [Finset.card_biUnion (fun a ha b hb hne => hXdisj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne)]
        exact Finset.sum_congr rfl fun r hr => hXcard r (Finset.mem_range.mp hr)
      have hsum_le : (Finset.range (k + 1)).sum cap ≤ (Finset.range (m - 1)).sum cap :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hkm)
      rw [Finset.sum_range_succ] at hsum_le
      change (Finset.range k).sum cap + cap k ≤ (Finset.range (m - 1)).sum cap at hsum_le
      have hsd := Finset.card_sdiff_add_card_eq_card hU_sub
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (show cap k ≤ (S \ U).card by omega)
      refine ⟨fun r => if r = k then A else X r, ?_, ?_, ?_⟩
      · intro r hr; dsimp only; split_ifs with h
        · exact hA_sub.trans Finset.sdiff_subset
        · exact hXsub r (by omega)
      · intro r₁ h1 r₂ h2 hne; dsimp only; split_ifs with ha hb
        · omega
        · exact Finset.disjoint_left.mpr fun x hxA hx2 =>
            (Finset.mem_sdiff.mp (hA_sub hxA)).2 (Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_range.mpr (by omega), hx2⟩)
        · exact Finset.disjoint_right.mpr fun x hxA hx1 =>
            (Finset.mem_sdiff.mp (hA_sub hxA)).2 (Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_range.mpr (by omega), hx1⟩)
        · exact hXdisj r₁ (by omega) r₂ (by omega) hne
      · intro r hr; dsimp only; split_ifs with h
        · subst h; exact hA_card
        · exact hXcard r (by omega)
  obtain ⟨X, hXsub, hXdisj, hXcard⟩ := hrec (m - 1) (le_refl _)
  let U := (Finset.range (m - 1)).biUnion X
  have hU_sub : U ⊆ S := Finset.biUnion_subset.mpr fun r hr => hXsub r (Finset.mem_range.mp hr)
  have hU_card : U.card = (Finset.range (m - 1)).sum cap := by
    rw [Finset.card_biUnion (fun a ha b hb hne => hXdisj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne)]
    exact Finset.sum_congr rfl fun r hr => hXcard r (Finset.mem_range.mp hr)
  have hsd := Finset.card_sdiff_add_card_eq_card hU_sub
  have hfull' : (Finset.range m).sum cap = (Finset.range (m - 1)).sum cap + cap (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.sum_range_succ]
  let X' (r : ℕ) : Finset α := if r = m - 1 then S \ U else X r
  refine ⟨X', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; dsimp only [X']; split_ifs with h
    · exact Finset.sdiff_subset
    · exact hXsub r (by omega)
  · intro r₁ h1 r₂ h2 hne; dsimp only [X']; split_ifs with ha hb
    · omega
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_range.mpr (by omega), hx2⟩)
    · exact Finset.disjoint_right.mpr fun x hx2 hx1 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_range.mpr (by omega), hx1⟩)
    · exact hXdisj r₁ (by omega) r₂ (by omega) hne
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_range, X']
    constructor
    · rintro ⟨r, hr, hxr⟩; split_ifs at hxr with h
      · exact (Finset.mem_sdiff.mp hxr).1
      · exact hXsub r (by omega) hxr
    · intro hxS
      by_cases hxU : x ∈ U
      · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxU
        have hrm1 := Finset.mem_range.mp hr
        exact ⟨r, by omega, by rw [if_neg (by omega)]; exact hxr⟩
      · exact ⟨m - 1, by omega, by rw [if_pos rfl]; exact Finset.mem_sdiff.mpr ⟨hxS, hxU⟩⟩
  · intro r hr; dsimp only [X']; rw [if_neg (by omega)]; exact hXcard r hr
  · dsimp only [X']; rw [if_pos rfl]; omega
  · dsimp only [X']; rw [if_pos rfl]; omega

/-- Exact telescoping pair-count bound for arbitrary threshold `k ≥ 3` when `∀ x ∈ B, (T_of F x).card ≤ 2`. -/
private lemma pair_count_gen {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (k : ℕ)
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2) (hk3 : 3 ≤ k) :
    let U := U_of B
    let F := LU_of L B
    let D0 := D0_of F B
    let W := fun j => U.filter (fun y => j ≤ hitB_of F B y)
    let B01 := B.filter (fun x => (T_of F x).card ≤ 1)
    4 * (B.card - B01.card) + 2 * (k - 1) * (W k).card ≤
      4 * (U.card - D0.card) + 2 * (Finset.Ico 3 k).sum (fun j => (W j).card) +
      (W k).card * ((W k).card - 1) := by
  intro U F D0 W B01
  let Fhit := Fhit_of F B
  let B2 := B2_of F B
  let Vrem := (U \ D0) \ W k
  have haB_le1 : ∀ a ∈ F, (a ∩ B).card ≤ 1 := fun a ha => LU_inter_B_le_one hB hlin ha
  have haU_ge2 : ∀ a ∈ F, 2 ≤ (a ∩ U).card := fun a ha => (Finset.mem_filter.mp ha).2
  have hB2_card : B2.card = B.card - B01.card := by
    have hdisj : Disjoint B01 B2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : B01 ∪ B2 = B := by
      ext x; simp only [Finset.mem_union, B01, B2, B2_of, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; have h : (T_of F x).card ≤ 2 := hdb x hx
        by_cases h1 : (T_of F x).card ≤ 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hsum; omega
  have h2B2_le_Fhit : 2 * B2.card ≤ Fhit.card := by
    have hbi : B2.biUnion (T_of F) ⊆ Fhit := by
      intro a ha
      obtain ⟨x, hxB2, ha_in⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨haF, hxa⟩ := Finset.mem_filter.mp ha_in
      exact Finset.mem_filter.mpr ⟨haF, ⟨x, Finset.mem_inter.mpr ⟨hxa, (Finset.mem_filter.mp hxB2).1⟩⟩⟩
    have hdisj : (B2 : Set (Fin n)).PairwiseDisjoint (T_of F) := by
      intro x₁ hx₁ x₂ hx₂ hne
      refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
      have hx1a := (Finset.mem_filter.mp ha1).2
      have hx2a := (Finset.mem_filter.mp ha2).2
      have haF := (Finset.mem_filter.mp ha1).1
      have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ B := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx1a, (Finset.mem_filter.mp hx₁).1⟩
        · exact Finset.mem_inter.mpr ⟨hx2a, (Finset.mem_filter.mp hx₂).1⟩
      have h2 : 2 ≤ (a ∩ B).card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
      have h1 := haB_le1 a haF; omega
    have hcard := Finset.card_biUnion hdisj
    have hsum : B2.sum (fun x => (T_of F x).card) = 2 * B2.card := by
      have h1 : B2.sum (fun x => (T_of F x).card) = B2.sum (fun _ => 2) :=
        Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle := Finset.card_le_card hbi; omega
  let F_in := Fhit.filter (fun a => 2 ≤ (a ∩ W k).card)
  let F_out := Fhit \ F_in
  have hFhit_eq : Fhit.card = F_in.card + F_out.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun a => 2 ≤ (a ∩ W k).card) Fhit)
    dsimp only [F_in, F_out]; omega
  have hFin_bound : 2 * F_in.card ≤ (W k).card * ((W k).card - 1) := by
    let P_Wk := (W k).offDiag
    have hPWk_card : P_Wk.card = (W k).card * ((W k).card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hbi : F_in.biUnion (fun a => (a ∩ W k).offDiag) ⊆ P_Wk := fun p hp => by
      obtain ⟨a, _, hp_in⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp_in
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2, hne⟩
    have hdisj : (F_in : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ W k).offDiag) := by
      intro a₁ ha₁ a₂ ha₂ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨h11, h12, hpne⟩ := Finset.mem_offDiag.mp hp1
      obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp2
      have ha1L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1).1).2
      have ha2L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1).1).2
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h11).1, (Finset.mem_inter.mp h21).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp h22).1⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hpne).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hlin a₁ ha1L a₂ ha2L hne; omega
    have hsum : 2 * F_in.card ≤ F_in.sum (fun a => ((a ∩ W k).offDiag).card) := by
      calc 2 * F_in.card = F_in.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ F_in.sum (fun a => ((a ∩ W k).offDiag).card) := Finset.sum_le_sum fun a ha => by
          have hge2 : 2 ≤ (a ∩ W k).card := (Finset.mem_filter.mp ha).2
          rw [Finset.offDiag_card]
          have hsub : 2 + (a ∩ W k).card ≤ (a ∩ W k).card * (a ∩ W k).card := by
            calc 2 + (a ∩ W k).card ≤ (a ∩ W k).card + (a ∩ W k).card := by omega
              _ = 2 * (a ∩ W k).card := by omega
              _ ≤ (a ∩ W k).card * (a ∩ W k).card := Nat.mul_le_mul_right _ hge2
          omega
    rw [← Finset.card_biUnion hdisj] at hsum
    exact hsum.trans ((Finset.card_le_card hbi).trans (le_of_eq hPWk_card))
  have hFout_bound : F_out.card ≤ Vrem.sum (fun y => hitB_of F B y) := by
    have hhit : ∀ a ∈ F_out, ∃ y ∈ Vrem, y ∈ a := by
      intro a ha
      obtain ⟨haHit, ha_notIn⟩ := Finset.mem_sdiff.mp ha
      have haF : a ∈ F := (Finset.mem_filter.mp haHit).1
      have haB : (a ∩ B).Nonempty := (Finset.mem_filter.mp haHit).2
      have h2U : 2 ≤ (a ∩ U).card := haU_ge2 a haF
      have hle1 : (a ∩ W k).card ≤ 1 := by by_contra hgt; exact ha_notIn (Finset.mem_filter.mpr ⟨haHit, by omega⟩)
      have hpos : 0 < ((a ∩ U) \ W k).card := by
        have h := Finset.card_sdiff_add_card_inter (a ∩ U) (W k)
        have hi : ((a ∩ U) ∩ W k).card ≤ (a ∩ W k).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_left)
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hyaU, hy_notW⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hyaU
      have hy_notD0 : y ∉ D0 := fun hyD => by
        have h0 := (Finset.mem_filter.mp hyD).2
        have hpos' : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
        omega
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy_notD0⟩, hy_notW⟩, hya⟩
    have hsub : F_out ⊆ Vrem.biUnion (fun y => F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) := by
      intro a ha
      obtain ⟨y, hyV, hya⟩ := hhit a ha
      have haHit := (Finset.mem_sdiff.mp ha).1
      exact Finset.mem_biUnion.mpr ⟨y, hyV, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haHit).1, hya, (Finset.mem_filter.mp haHit).2⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have htelesc : Vrem.sum (fun y => hitB_of F B y) + (k - 1) * (W k).card =
      (Finset.Ico 1 k).sum (fun j => (W j).card) := by
    have h1 : ∀ y ∈ U,
        (if y ∈ Vrem then hitB_of F B y else 0) + (if y ∈ W k then k - 1 else 0) =
        (Finset.Ico 1 k).sum (fun j => if y ∈ W j then 1 else 0) := by
      intro y hyU
      have hcard_eq : (Finset.Ico 1 k).sum (fun j => if y ∈ W j then 1 else 0) =
          ((Finset.Ico 1 k).filter (fun j => j ≤ hitB_of F B y)).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Ico, W, hyU, true_and]
      rw [hcard_eq]
      by_cases hyWk : y ∈ W k
      · have hge : k ≤ hitB_of F B y := (Finset.mem_filter.mp hyWk).2
        have hnotV : y ∉ Vrem := fun h => (Finset.mem_sdiff.mp h).2 hyWk
        rw [if_neg hnotV, if_pos hyWk, zero_add]
        have hfeq : (Finset.Ico 1 k).filter (fun j => j ≤ hitB_of F B y) = Finset.Ico 1 k :=
          Finset.filter_true_of_mem fun j hj => by have := (Finset.mem_Ico.mp hj).2; omega
        rw [hfeq, Nat.card_Ico]
      · have hlt : hitB_of F B y < k := by by_contra hge; exact hyWk (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
        rw [if_neg hyWk, add_zero]
        have hfeq : (Finset.Ico 1 k).filter (fun j => j ≤ hitB_of F B y) = Finset.Ico 1 (hitB_of F B y + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfeq, Nat.card_Ico]
        by_cases hyD0 : y ∈ D0
        · have h0 := (Finset.mem_filter.mp hyD0).2
          have hnotV : y ∉ Vrem := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hyD0
          rw [if_neg hnotV]; omega
        · have hyV : y ∈ Vrem := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hyD0⟩, hyWk⟩
          rw [if_pos hyV]; omega
    have hsumU := Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsumU
    have hL1 : U.sum (fun y => if y ∈ Vrem then hitB_of F B y else 0) = Vrem.sum (fun y => hitB_of F B y) := by
      rw [← Finset.sum_filter]
      congr 1; ext y; simp only [Finset.mem_filter, Vrem, Finset.mem_sdiff]; tauto
    have hL2 : U.sum (fun y => if y ∈ W k then k - 1 else 0) = (k - 1) * (W k).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2; ext y; simp only [Finset.mem_filter, W]; tauto
    have hR : (Finset.Ico 1 k).sum (fun j => U.sum (fun y => if y ∈ W j then 1 else 0)) =
        (Finset.Ico 1 k).sum (fun j => (W j).card) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext y; simp only [Finset.mem_filter, W]; tauto
    rw [hL1, hL2, hR] at hsumU; exact hsumU
  have hsplit_Ico : (Finset.Ico 1 k).sum (fun j => (W j).card) =
      (W 1).card + (W 2).card + (Finset.Ico 3 k).sum (fun j => (W j).card) := by
    have h12 : Finset.Ico 1 k = insert 1 (insert 2 (Finset.Ico 3 k)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h12, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
  have hW_le_UD0 : ∀ j, 1 ≤ j → (W j).card ≤ U.card - D0.card := fun j hj => by
    have hsub : W j ⊆ U \ D0 := fun y hy =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, fun hyD => by
        have := (Finset.mem_filter.mp hy).2; have := (Finset.mem_filter.mp hyD).2; omega⟩
    have hsd : (U \ D0).card + D0.card = U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => hitB_of F B y = 0) U)
    exact (Finset.card_le_card hsub).trans (by omega)
  have hW1 := hW_le_UD0 1 (by omega)
  have hW2 := hW_le_UD0 2 (by omega)
  have hmul_eq : 2 * (k - 1) * (W k).card = 2 * ((k - 1) * (W k).card) := by ring
  omega

set_option maxHeartbeats 1600000 in
/-- Unbounded-`m` inductive top-color König `(b - 2)`-coloring of `G''`:
for every `r < m`, row-set `X r` avoids color `b - 3 - r`, AND for every `r < m - 2`,
every column `y ∈ Z r := (Ico (r + 2) m).biUnion Y` is matched at color `b - 3 - r` to a row in `X_C`! -/
private lemma konig_kinf_avoiding_XC {n : ℕ}
    (B U D0 X_C : Finset (Fin n)) (W X Y : ℕ → Finset (Fin n)) (G'' : Finset (Fin n × Fin n)) (m : ℕ)
    (hn0 : 0 < n) (hm4 : 4 ≤ m) (hm_u : m + 6 ≤ U.card) (hub : U.card ≤ B.card)
    (hG''_sub : ∀ e ∈ G'', e.1 ∈ B ∧ e.2 ∈ U)
    (hD0_sub : D0 ⊆ U) (hXC_sub : X_C ⊆ B)
    (hW_sub : ∀ r < m, W r ⊆ U \ D0)
    (hW_anti : ∀ r, r + 1 < m → W (r + 1) ⊆ W r)
    (hW_ge : ∀ r < m, 2 * (r + 3) ≤ (W r).card)
    (hX_sub : ∀ r < m, X r ⊆ X_C)
    (hX_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂))
    (hY_sub : ∀ r < m, Y r ⊆ D0)
    (hY_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (Y r₁) (Y r₂))
    (hXY_card : ∀ r < m, (Y r).card = (X r).card)
    (hX_eq_cap : ∀ r < m - 1, (X r).card = (B.card - U.card) + (W r).card)
    (hX_last : (X (m - 1)).card ≤ (B.card - U.card) + (W (m - 1)).card)
    (hD0_ge : 2 * m + 4 ≤ D0.card)
    (hrow_le : ∀ x ∈ B, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 2)
    (hcol_le : ∀ y ∈ U, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 2)
    (hrow_XC : ∀ x ∈ X_C, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 6)
    (hcol_W : ∀ r < m, ∀ y ∈ W r, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 3 - r)
    (hcol_U_miss0 : ∀ y ∈ U \ W 0, B.card - 2 ≤ (G''.filter (fun e => e.2 = y)).card)
    (hcol_W_diff : ∀ r, r + 1 < m → ∀ y ∈ W r \ W (r + 1), B.card - 3 - r ≤ (G''.filter (fun e => e.2 = y)).card)
    (hrow_D0_miss : ∀ x ∈ B, D0.card - 2 ≤ (D0.filter (fun y => (x, y) ∈ G'')).card) :
    ∃ c'' : Fin n × Fin n → Fin (B.card - 2),
      (∀ e ∈ G'', ∀ f ∈ G'', e ≠ f → adjacent e f → c'' e ≠ c'' f) ∧
      (∀ r < m, ∀ e ∈ G'', e.1 ∈ X r → (c'' e).val ≠ B.card - 3 - r) ∧
      (∀ r < m - 2, ∀ y ∈ (Finset.Ico (r + 2) m).biUnion Y,
        ∃ e ∈ G'', e.1 ∈ X_C ∧ e.2 = y ∧ (c'' e).val = B.card - 3 - r) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let Z (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion Y
  let PX (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion X
  have hW_mono : ∀ a b, a ≤ b → b < m → W b ⊆ W a := by
    intro a b hab hbm
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Subset.rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Subset.rfl
      · exact (hW_anti b hbm).trans (ih (by omega) (by omega))
  have hZ_sub_D0 : ∀ r, Z r ⊆ D0 := fun r y hy => by
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    exact hY_sub j (Finset.mem_Ico.mp hj).2 hyj
  have hPX_sub_XC : ∀ r, PX r ⊆ X_C := fun r x hx => by
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hX_sub j (Finset.mem_Ico.mp hj).2 hxj
  have hZ_card_eq_PX : ∀ r, (Z r).card = (PX r).card := fun r => by
    rw [Finset.card_biUnion (fun a ha b hb hne => hY_disj a (Finset.mem_Ico.mp ha).2 b (Finset.mem_Ico.mp hb).2 hne),
      Finset.card_biUnion (fun a ha b hb hne => hX_disj a (Finset.mem_Ico.mp ha).2 b (Finset.mem_Ico.mp hb).2 hne)]
    exact Finset.sum_congr rfl fun j hj => hXY_card j (Finset.mem_Ico.mp hj).2
  have hrec : ∀ s ≤ m,
      ∃ H : Finset (Fin n × Fin n), ∃ cTop : Fin n × Fin n → Fin (B.card - 2),
        H ⊆ G'' ∧
        (∀ e ∈ G'' \ H, B.card - 2 - s ≤ (cTop e).val) ∧
        (∀ e ∈ G'' \ H, ∀ f ∈ G'' \ H, e ≠ f → adjacent e f → cTop e ≠ cTop f) ∧
        (∀ r < s, ∀ e ∈ G'' \ H, e.1 ∈ X r → (cTop e).val ≠ B.card - 3 - r) ∧
        (∀ r < s, r < m - 2 → ∀ y ∈ Z r, ∃ e ∈ G'' \ H, e.1 ∈ X_C ∧ e.2 = y ∧ (cTop e).val = B.card - 3 - r) ∧
        (∀ e ∈ G'' \ H, ∀ r < m, s ≤ r → e.2 ∉ W r) ∧
        (∀ x ∈ B, (H.filter (fun e => e.1 = x)).card ≤ B.card - 2 - s) ∧
        (∀ y ∈ U, (H.filter (fun e => e.2 = y)).card ≤ B.card - 2 - s) ∧
        (∀ j < m, s ≤ j → ∀ x ∈ X j, (H.filter (fun e => e.1 = x)).card ≤ B.card - 6 - min s (min (j - 1) (m - 3))) ∧
        (s < m → ∀ y ∈ U \ W s, B.card - 2 - s ≤ (H.filter (fun e => e.2 = y)).card) ∧
        (∀ x ∈ B, D0.card - (s + 2) ≤ (D0.filter (fun y => (x, y) ∈ H)).card) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨G'', fun _ => ⟨0, by omega⟩, Subset.rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; simp at he
      · intro e he; simp at he
      · intro r hr; omega
      · intro r hr; omega
      · intro e he; simp at he
      · simpa using hrow_le
      · simpa using hcol_le
      · intro j hj _ x hx; simp only [Nat.zero_min, Nat.sub_zero]; exact hrow_XC x (hX_sub j hj hx)
      · intro _; simpa using hcol_U_miss0
      · simpa using hrow_D0_miss
    | succ s ih =>
      intro hsm
      obtain ⟨H, cTop, hH_sub, hcTop_ge, hcTop_prop, hcTop_avoid, hcTop_Z, hcTop_notW,
        hH_row, hH_col, hH_Xdeg, hH_colC, hH_D0⟩ := ih (by omega)
      have hsm_lt : s < m := by omega
      have hDelta_pos : 0 < B.card - 2 - s := by omega
      have hH_colW : ∀ y ∈ W s, (H.filter (fun e => e.2 = y)).card ≤ B.card - 3 - s := fun y hy =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hH_sub)).trans (hcol_W s hsm_lt y hy)
      have hH_colC_s := hH_colC hsm_lt
      have hD0_sub_C : D0 ⊆ U \ W s := fun y hy =>
        Finset.mem_sdiff.mpr ⟨hD0_sub hy, fun hyW => (Finset.mem_sdiff.mp (hW_sub s hsm_lt hyW)).2 hy⟩
      have hcol_B_miss : ∀ y ∈ U \ W s, ∀ S : Finset (Fin n), S ⊆ B →
          S.card - (s + 2) ≤ (S.filter (fun x => (x, y) ∈ H)).card := by
        intro y hyC S hSB
        have htot : (B.filter (fun x => (x, y) ∈ H)).card = (H.filter (fun e => e.2 = y)).card := by
          refine Finset.card_bij (fun x _ => (x, y))
            (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
            (fun e he => ?_)
          obtain ⟨heH, he2⟩ := Finset.mem_filter.mp he
          exact ⟨e.1, Finset.mem_filter.mpr ⟨(hG''_sub e (hH_sub heH)).1, by rwa [← he2]⟩, Prod.ext rfl he2.symm⟩
        have hmissB : (B \ B.filter (fun x => (x, y) ∈ H)).card ≤ s + 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ H) B)
          have h2 := hH_colC_s y hyC; omega
        have hmissS : (S \ S.filter (fun x => (x, y) ∈ H)).card ≤ s + 2 := by
          refine (Finset.card_le_card (fun x hx => ?_)).trans hmissB
          obtain ⟨hxS, hnot⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hSB hxS, fun h => hnot (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp h).2⟩)⟩
        have hsp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ H) S); omega
      have hrow_D0_sub_miss : ∀ x ∈ B, ∀ S : Finset (Fin n), S ⊆ D0 →
          S.card - (s + 2) ≤ (S.filter (fun y => (x, y) ∈ H)).card := by
        intro x hxB S hSD
        have hmissD : (D0 \ D0.filter (fun y => (x, y) ∈ H)).card ≤ s + 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ H) D0)
          have h2 := hH_D0 x hxB; omega
        have hmissS : (S \ S.filter (fun y => (x, y) ∈ H)).card ≤ s + 2 := by
          refine (Finset.card_le_card (fun y hy => ?_)).trans hmissD
          obtain ⟨hyS, hnot⟩ := Finset.mem_sdiff.mp hy
          exact Finset.mem_sdiff.mpr ⟨hSD hyS, fun h => hnot (Finset.mem_filter.mpr ⟨hyS, (Finset.mem_filter.mp h).2⟩)⟩
        have hsp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ H) S); omega
      -- Step 1: Build forced matching N_pre ⊆ H for Qs := (if s < m - 2 then Z s else ∅)!
      let Qs : Finset (Fin n) := if s < m - 2 then Z s else ∅
      have hQs_sub_D0 : Qs ⊆ D0 := by dsimp only [Qs]; split_ifs; exact hZ_sub_D0 s; exact Finset.empty_subset _
      have hNpre_ex : ∃ (Ps : Finset (Fin n)) (N_pre : Finset (Fin n × Fin n)),
          Ps ⊆ X_C ∧ Disjoint Ps (X s) ∧
          (s + 3 < m → Ps = PX s) ∧
          Ps.card = Qs.card ∧
          N_pre ⊆ H ∧
          (∀ e ∈ N_pre, e.1 ∈ Ps ∧ e.2 ∈ Qs) ∧
          (∀ e ∈ N_pre, ∀ f ∈ N_pre, e ≠ f → ¬ adjacent e f) ∧
          (∀ x ∈ Ps, ∃ e ∈ N_pre, e.1 = x) ∧
          (∀ y ∈ Qs, ∃ e ∈ N_pre, e.2 = y) ∧
          (∀ x ∈ Ps, (H.filter (fun e => e.1 = x)).card < B.card - 2 - s) := by
        by_cases hs2 : s < m - 2
        · have hQs_eq : Qs = Z s := if_pos hs2
          by_cases hs3 : s + 3 < m
          · have hY2_sub : Y (s + 2) ⊆ Z s := fun y hy =>
              Finset.mem_biUnion.mpr ⟨s + 2, Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩, hy⟩
            have hZ_ge : 2 * s + 10 ≤ (Z s).card := by
              have h1 := Finset.card_le_card hY2_sub
              have h2 := hXY_card (s + 2) (by omega)
              have h3 := hX_eq_cap (s + 2) (by omega)
              have h4 := hW_ge (s + 2) (by omega); omega
            have hPX_disj : Disjoint (PX s) (X s) := Finset.disjoint_left.mpr fun x hxP hxS => by
              obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxP
              exact Finset.disjoint_left.mp (hX_disj j (Finset.mem_Ico.mp hj).2 s hsm_lt (by have := (Finset.mem_Ico.mp hj).1; omega)) hxj hxS
            have hhall_pre : ∀ S ⊆ Z s, S.card ≤ (S.biUnion fun y => (PX s).filter (fun x => (x, y) ∈ H)).card := by
              intro S hSZ
              by_cases hS0 : S = ∅
              · simp [hS0]
              by_cases hsmall : S.card ≤ (PX s).card - (s + 2)
              · obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
                have hsub : (PX s).filter (fun x => (x, y) ∈ H) ⊆ S.biUnion fun z => (PX s).filter (fun x => (x, z) ∈ H) :=
                  Finset.subset_biUnion_of_mem (fun z => (PX s).filter (fun x => (x, z) ∈ H)) hyS
                have hdeg := hcol_B_miss y (hD0_sub_C (hZ_sub_D0 s (hSZ hyS))) (PX s) ((hPX_sub_XC s).trans hXC_sub)
                exact hsmall.trans (hdeg.trans (Finset.card_le_card hsub))
              · have hS_le : S.card ≤ (PX s).card := (Finset.card_le_card hSZ).trans (le_of_eq (hZ_card_eq_PX s))
                have hS_ge : s + 3 ≤ S.card := by have := hZ_card_eq_PX s; omega
                have hall : PX s ⊆ S.biUnion fun y => (PX s).filter (fun x => (x, y) ∈ H) := by
                  intro x hxP
                  have hdeg := hrow_D0_sub_miss x (hXC_sub (hPX_sub_XC s hxP)) S (hSZ.trans (hZ_sub_D0 s))
                  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun y => (x, y) ∈ H)).card)
                  obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
                  exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hxP, hxy⟩⟩
                exact hS_le.trans (Finset.card_le_card hall)
            obtain ⟨f_sub, hf_mem, hf_inj⟩ := hall_inj (Z s) (fun y => (PX s).filter (fun x => (x, y) ∈ H)) hhall_pre
            let fP (y : Fin n) : Fin n := if hy : y ∈ Z s then f_sub ⟨y, hy⟩ else y
            have hfP_mem : ∀ y ∈ Z s, fP y ∈ PX s ∧ (fP y, y) ∈ H := fun y hy => by
              dsimp only [fP]; rw [dif_pos hy]; exact Finset.mem_filter.mp (hf_mem ⟨y, hy⟩)
            have hfP_inj : Set.InjOn fP (Z s) := fun y₁ hy₁ y₂ hy₂ heq => by
              have h1 := Finset.mem_coe.mp hy₁; have h2 := Finset.mem_coe.mp hy₂
              dsimp only [fP] at heq; rw [dif_pos h1, dif_pos h2] at heq
              exact congrArg Subtype.val (hf_inj heq)
            have hfP_surj : (Z s).image fP = PX s :=
              Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (hfP_mem y hy).1)
                (by rw [Finset.card_image_of_injOn hfP_inj, hZ_card_eq_PX s])
            let Np := (Z s).image (fun y => (fP y, y))
            refine ⟨PX s, Np, hPX_sub_XC s, hPX_disj, fun _ => rfl,
              by rw [hQs_eq, hZ_card_eq_PX s],
              fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hfP_mem y hy).2,
              fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact ⟨(hfP_mem y hy).1, hQs_eq.symm ▸ hy⟩,
              ?_, ?_, ?_, ?_⟩
            · intro e he f hf hne hadj
              obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
              rcases hadj with h1 | h2
              · exact hne (by have := hfP_inj hy₁ hy₂ h1; subst this; rfl)
              · exact hne (by dsimp only at h2; subst h2; rfl)
            · intro x hxP
              obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp (hfP_surj.symm ▸ hxP)
              exact ⟨(fP y, y), Finset.mem_image.mpr ⟨y, hy, rfl⟩, hfy⟩
            · intro y hyQ; rw [hQs_eq] at hyQ
              exact ⟨(fP y, y), Finset.mem_image.mpr ⟨y, hyQ, rfl⟩, rfl⟩
            · intro x hxP
              obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxP
              have hdeg := hH_Xdeg j (Finset.mem_Ico.mp hj).2 (by have := (Finset.mem_Ico.mp hj).1; omega) x hxj
              have hj1 := (Finset.mem_Ico.mp hj).1; omega
          · have hs_eq : s = m - 3 := by omega
            let T := X (m - 2) ∪ X (m - 1)
            have hT_sub_XC : T ⊆ X_C := Finset.union_subset (hX_sub (m - 2) (by omega)) (hX_sub (m - 1) (by omega))
            have hT_disj_Xs : Disjoint T (X s) := Finset.disjoint_union_left.mpr
              ⟨hX_disj (m - 2) (by omega) s hsm_lt (by omega), hX_disj (m - 1) (by omega) s hsm_lt (by omega)⟩
            have hT_card : T.card = (X (m - 2)).card + (X (m - 1)).card :=
              Finset.card_union_of_disjoint (hX_disj (m - 2) (by omega) (m - 1) (by omega) (by omega))
            have hQs_eq' : Qs = Y (m - 1) := by
              rw [hQs_eq]; ext y; simp only [Z, Finset.mem_biUnion, Finset.mem_Ico]
              constructor
              · rintro ⟨j, ⟨h1, h2⟩, hy⟩
                have : j = m - 1 := by omega
                subst this; exact hy
              · intro hy; exact ⟨m - 1, ⟨by omega, by omega⟩, hy⟩
            have hXm2_ge : 2 * m + 2 ≤ (X (m - 2)).card := by
              have h1 := hX_eq_cap (m - 2) (by omega); have h2 := hW_ge (m - 2) (by omega); omega
            have hdeg_T : ∀ y ∈ Qs, Qs.card ≤ (T.filter (fun x => (x, y) ∈ H)).card := by
              intro y hyQ
              have h1 := hcol_B_miss y (hD0_sub_C (hQs_sub_D0 hyQ)) T (hT_sub_XC.trans hXC_sub)
              have h2 := hXY_card (m - 1) (by omega); rw [hQs_eq'] at *; omega
            obtain ⟨fQ, hfQ_mem, hfQ_inj⟩ := greedy_match_into Qs T (fun y x => (x, y) ∈ H)
              (fun y hy => by convert hdeg_T y hy)
            let Ps := Qs.image fQ
            let Np := Qs.image (fun y => (fQ y, y))
            have hPs_sub_T : Ps ⊆ T := fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (hfQ_mem y hy).1
            refine ⟨Ps, Np, hPs_sub_T.trans hT_sub_XC, Finset.disjoint_of_subset_left hPs_sub_T hT_disj_Xs,
              fun h => by omega, Finset.card_image_of_injOn hfQ_inj,
              fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hfQ_mem y hy).2,
              fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, hy⟩,
              ?_, ?_, ?_, ?_⟩
            · intro e he f hf hne hadj
              obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
              rcases hadj with h1 | h2
              · exact hne (by have := hfQ_inj hy₁ hy₂ h1; subst this; rfl)
              · exact hne (by dsimp only at h2; subst h2; rfl)
            · intro x hxP; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxP
              exact ⟨(fQ y, y), Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩
            · intro y hyQ; exact ⟨(fQ y, y), Finset.mem_image.mpr ⟨y, hyQ, rfl⟩, rfl⟩
            · intro x hxP
              rcases Finset.mem_union.mp (hPs_sub_T hxP) with h1 | h2
              · have := hH_Xdeg (m - 2) (by omega) (by omega) x h1; omega
              · have := hH_Xdeg (m - 1) (by omega) (by omega) x h2; omega
        · have hQs_e : Qs = ∅ := if_neg hs2
          refine ⟨∅, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun h => by omega, by simp [hQs_e], Finset.empty_subset _, by simp, by simp, by simp,
            by simp [hQs_e], by simp⟩
      obtain ⟨Ps, N_pre, hPs_sub_XC, hPs_disj_Xs, hPs_eq_PX, hPs_card, hNpre_sub, hNpre_ends,
        hNpre_match, hNpre_covP, hNpre_covQ, hPs_deg_lt⟩ := hNpre_ex
      -- Step 2: Set up reduced graph H' on B' := B \ (X s ∪ Ps), U' := U \ Qs!
      let A := B.filter (fun x => (H.filter (fun e => e.1 = x)).card = B.card - 2 - s)
      let Cs := U \ W s
      let B' := B \ (X s ∪ Ps)
      let U' := U \ Qs
      let C' := Cs \ Qs
      let H' := H.filter (fun e => e.1 ∈ B' ∧ e.2 ∈ U')
      have hA_sub_B' : A ⊆ B' := fun x hxA => by
        obtain ⟨hxB, hdeg⟩ := Finset.mem_filter.mp hxA
        refine Finset.mem_sdiff.mpr ⟨hxB, fun hU => ?_⟩
        rcases Finset.mem_union.mp hU with hxX | hxP
        · have := hH_Xdeg s hsm_lt (le_refl s) x hxX; omega
        · have := hPs_deg_lt x hxP; omega
      have hC'_sub_U' : C' ⊆ U' := Finset.sdiff_subset_sdiff Finset.sdiff_subset Subset.rfl
      have hB'_sub_B : B' ⊆ B := Finset.sdiff_subset
      have hU'_sub_U : U' ⊆ U := Finset.sdiff_subset
      have hB'_card : B'.card = B.card - (X s).card - Qs.card := by
        have hsub : X s ∪ Ps ⊆ B := Finset.union_subset ((hX_sub s hsm_lt).trans hXC_sub) (hPs_sub_XC.trans hXC_sub)
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have h2 := Finset.card_union_of_disjoint hPs_disj_Xs.symm
        dsimp only [B']; omega
      have hC'_card : C'.card = U.card - (W s).card - Qs.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card ((hW_sub s hsm_lt).trans Finset.sdiff_subset)
        have h2 := Finset.card_sdiff_add_card_eq_card (hQs_sub_D0.trans hD0_sub_C)
        dsimp only [C', Cs] at *; omega
      have hC'_le_B' : C'.card ≤ B'.card := by
        by_cases hlt : s < m - 1
        · have := hX_eq_cap s hlt; omega
        · have heq : s = m - 1 := by omega
          subst heq; omega
      -- Step 2a: Hall matching g2 covering C' into B' inside H'!
      have hD0_sdiff_Qs_ge : 2 * s + 4 ≤ (D0 \ Qs).card := by
        by_cases hs2 : s < m - 2
        · have hQs_eq : Qs = Z s := if_pos hs2
          have hsub : (Finset.Ico 0 (s + 2)).biUnion Y ⊆ D0 \ Qs := fun y hy => by
            obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
            have hj2 : j < s + 2 := (Finset.mem_Ico.mp hj).2
            refine Finset.mem_sdiff.mpr ⟨hY_sub j (by omega) hyj, fun hyQ => ?_⟩
            rw [hQs_eq] at hyQ
            obtain ⟨j', hj', hyj'⟩ := Finset.mem_biUnion.mp hyQ
            exact Finset.disjoint_left.mp (hY_disj j (by omega) j' (Finset.mem_Ico.mp hj').2
              (by have := (Finset.mem_Ico.mp hj').1; omega)) hyj hyj'
          have hcard_bi : ((Finset.Ico 0 (s + 2)).biUnion Y).card = (Finset.Ico 0 (s + 2)).sum (fun j => (Y j).card) :=
            Finset.card_biUnion fun a ha b hb hne => hY_disj a (by have := (Finset.mem_Ico.mp ha).2; omega)
              b (by have := (Finset.mem_Ico.mp hb).2; omega) hne
          have hsum_ge : 2 * (s + 2) ≤ (Finset.Ico 0 (s + 2)).sum (fun j => (Y j).card) := by
            calc 2 * (s + 2) = (Finset.Ico 0 (s + 2)).sum (fun _ => 2) := by
                  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]; simp
              _ ≤ (Finset.Ico 0 (s + 2)).sum (fun j => (Y j).card) := Finset.sum_le_sum fun j hj => by
                  have hj2 := (Finset.mem_Ico.mp hj).2
                  have := hXY_card j (by omega); have := hX_eq_cap j (by omega); have := hW_ge j (by omega); omega
          have hle := Finset.card_le_card hsub; omega
        · have hQs_e : Qs = ∅ := if_neg hs2
          rw [hQs_e, Finset.sdiff_empty]; omega
      have hhall_C' : ∀ S ⊆ C', S.card ≤ (S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H')).card := by
        intro S hSC'
        have hfilt_eq : ∀ y ∈ C', B'.filter (fun x => (x, y) ∈ H') = B'.filter (fun x => (x, y) ∈ H) := fun y hy => by
          ext x; simp only [H', Finset.mem_filter]; exact ⟨fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h1, hC'_sub_U' hy⟩⟩
        by_cases hS0 : S = ∅
        · simp [hS0]
        by_cases hsmall : S.card ≤ B'.card - (s + 2)
        · obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
          have hsub : B'.filter (fun x => (x, y) ∈ H') ⊆ S.biUnion fun z => B'.filter (fun x => (x, z) ∈ H') :=
            Finset.subset_biUnion_of_mem (fun z => B'.filter (fun x => (x, z) ∈ H')) hyS
          rw [hfilt_eq y (hSC' hyS)] at hsub
          have hdeg := hcol_B_miss y (Finset.sdiff_subset (hSC' hyS)) B' hB'_sub_B
          exact hsmall.trans (hdeg.trans (Finset.card_le_card hsub))
        · have hS_le : S.card ≤ C'.card := Finset.card_le_card hSC'
          have hC'_sdiff : (C' \ S).card ≤ s + 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hSC'; omega
          have hSD0_ge : s + 3 ≤ (S ∩ (D0 \ Qs)).card := by
            have hsub : D0 \ Qs ⊆ (S ∩ (D0 \ Qs)) ∪ (C' \ S) := fun y hy => by
              by_cases hyS : y ∈ S
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyS, hy⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset_sdiff hD0_sub_C Subset.rfl hy, hyS⟩)
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
          have hall : B' ⊆ S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H') := by
            intro x hxB'
            have hdeg := hrow_D0_sub_miss x (hB'_sub_B hxB') (S ∩ (D0 \ Qs)) (Finset.inter_subset_right.trans Finset.sdiff_subset)
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S ∩ (D0 \ Qs)).filter (fun y => (x, y) ∈ H)).card)
            obtain ⟨hySD, hxy⟩ := Finset.mem_filter.mp hy
            have hyS := (Finset.mem_inter.mp hySD).1
            exact Finset.mem_biUnion.mpr ⟨y, hyS, by rw [hfilt_eq y (hSC' hyS)]; exact Finset.mem_filter.mpr ⟨hxB', hxy⟩⟩
          exact (hS_le.trans hC'_le_B').trans (Finset.card_le_card hall)
      obtain ⟨g2_sub, hg2_sub_mem, hg2_sub_inj⟩ := hall_inj C' (fun y => B'.filter (fun x => (x, y) ∈ H')) hhall_C'
      let g2 (y : Fin n) : Fin n := if hy : y ∈ C' then g2_sub ⟨y, hy⟩ else y
      have hg2_mem : ∀ y ∈ C', g2 y ∈ B' ∧ (g2 y, y) ∈ H' := fun y hy => by
        dsimp only [g2]; rw [dif_pos hy]; exact Finset.mem_filter.mp (hg2_sub_mem ⟨y, hy⟩)
      have hg2_inj : Set.InjOn g2 C' := fun y₁ hy₁ y₂ hy₂ heq => by
        have h1 := Finset.mem_coe.mp hy₁; have h2 := Finset.mem_coe.mp hy₂
        dsimp only [g2] at heq; rw [dif_pos h1, dif_pos h2] at heq
        exact congrArg Subtype.val (hg2_sub_inj heq)
      -- Step 2b: Construct N' ⊆ H' covering A and C' (for s < m - 1, g2 alone is a bijection C' ↔ B' never hitting W s;
      -- for s = m - 1, use König double-counting + mendelsohn_dulmage)!
      have hN'_ex : ∃ N' ⊆ H',
          (∀ e ∈ N', ∀ f ∈ N', e ≠ f → ¬ adjacent e f) ∧
          (∀ x ∈ A, ∃ e ∈ N', e.1 = x) ∧
          (∀ y ∈ C', ∃ e ∈ N', e.2 = y) ∧
          (s < m - 1 → ∀ e ∈ N', e.2 ∈ Cs) := by
        by_cases hs_last : s < m - 1
        · have hC'_eq_B' : C'.card = B'.card := by have := hX_eq_cap s hs_last; omega
          have hg2_surj : C'.image g2 = B' :=
            Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (hg2_mem y hy).1)
              (by rw [Finset.card_image_of_injOn hg2_inj, hC'_eq_B'])
          let N' := C'.image (fun y => (g2 y, y))
          refine ⟨N', fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hg2_mem y hy).2, ?_, ?_, ?_, ?_⟩
          · intro e he f hf hne hadj
            obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
            rcases hadj with h1 | h2
            · exact hne (by have := hg2_inj hy₁ hy₂ h1; subst this; rfl)
            · exact hne (by dsimp only at h2; subst h2; rfl)
          · intro x hxA
            obtain ⟨y, hy, hgy⟩ := Finset.mem_image.mp (hg2_surj.symm ▸ hA_sub_B' hxA)
            exact ⟨(g2 y, y), Finset.mem_image.mpr ⟨y, hy, rfl⟩, hgy⟩
          · intro y hyC'; exact ⟨(g2 y, y), Finset.mem_image.mpr ⟨y, hyC', rfl⟩, rfl⟩
          · intro _ e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact Finset.sdiff_subset hy
        · have hQs_e : Qs = ∅ := if_neg (by omega)
          have hU'_eq : U' = U := by dsimp only [U']; rw [hQs_e, Finset.sdiff_empty]
          have hhall_A : ∀ S ⊆ A, S.card ≤ (S.biUnion fun x => U'.filter (fun y => (x, y) ∈ H')).card := by
            intro S hSA
            let NS := S.biUnion fun x => U'.filter (fun y => (x, y) ∈ H')
            let E_S := H.filter (fun e => e.1 ∈ S)
            have hLHS : E_S.card = S.card * (B.card - 2 - s) := by
              have hbi : E_S = S.biUnion (fun x => H.filter (fun e => e.1 = x)) := by
                ext e; simp only [E_S, Finset.mem_filter, Finset.mem_biUnion]
                exact ⟨fun ⟨h1, h2⟩ => ⟨e.1, h2, h1, rfl⟩, fun ⟨_, ha, h1, h2⟩ => ⟨h1, h2 ▸ ha⟩⟩
              rw [hbi, Finset.card_biUnion (fun x₁ _ x₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
              rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp (hSA hx)).2), Finset.sum_const, smul_eq_mul]
            have hsub : E_S ⊆ NS.biUnion (fun y => H.filter (fun e => e.2 = y)) := by
              intro e he
              obtain ⟨heH, he1S⟩ := Finset.mem_filter.mp he
              have he2U : e.2 ∈ U := (hG''_sub e (hH_sub heH)).2
              have he2U' : e.2 ∈ U' := hU'_eq.symm ▸ he2U
              have heH' : e ∈ H' := Finset.mem_filter.mpr ⟨heH, hA_sub_B' (hSA he1S), he2U'⟩
              have he2NS : e.2 ∈ NS := Finset.mem_biUnion.mpr ⟨e.1, he1S, Finset.mem_filter.mpr ⟨he2U', heH'⟩⟩
              exact Finset.mem_biUnion.mpr ⟨e.2, he2NS, Finset.mem_filter.mpr ⟨heH, rfl⟩⟩
            have hRHS : E_S.card ≤ NS.card * (B.card - 2 - s) := by
              calc E_S.card ≤ (NS.biUnion (fun y => H.filter (fun e => e.2 = y))).card := Finset.card_le_card hsub
                _ ≤ NS.sum (fun y => (H.filter (fun e => e.2 = y)).card) := Finset.card_biUnion_le
                _ ≤ NS.sum (fun _ => B.card - 2 - s) := Finset.sum_le_sum fun y hy => by
                    have hyU : y ∈ U := hU'_sub_U (by
                      obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp hy').1)
                    exact hH_col y hyU
                _ = NS.card * (B.card - 2 - s) := by rw [Finset.sum_const, smul_eq_mul]
            exact Nat.le_of_mul_le_mul_right (hLHS ▸ hRHS) hDelta_pos
          obtain ⟨f1_sub, hf1_sub_mem, hf1_sub_inj⟩ := hall_inj A (fun x => U'.filter (fun y => (x, y) ∈ H')) hhall_A
          let f1 (x : Fin n) : Fin n := if hx : x ∈ A then f1_sub ⟨x, hx⟩ else x
          have hf1_mem : ∀ x ∈ A, f1 x ∈ U' ∧ (x, f1 x) ∈ H' := fun x hx => by
            dsimp only [f1]; rw [dif_pos hx]; exact Finset.mem_filter.mp (hf1_sub_mem ⟨x, hx⟩)
          have hf1_inj : Set.InjOn f1 A := fun x₁ hx₁ x₂ hx₂ heq => by
            have h1 := Finset.mem_coe.mp hx₁; have h2 := Finset.mem_coe.mp hx₂
            dsimp only [f1] at heq; rw [dif_pos h1, dif_pos h2] at heq
            exact congrArg Subtype.val (hf1_sub_inj heq)
          obtain ⟨N', hN'_sub, hN'_m, hN'_A, hN'_C'⟩ :=
            mendelsohn_dulmage B' U' A C' H' hA_sub_B' hC'_sub_U' f1 hf1_mem hf1_inj g2 hg2_mem hg2_inj
          exact ⟨N', hN'_sub, hN'_m, hN'_A, hN'_C', fun h => (hs_last h).elim⟩
      obtain ⟨N', hN'_sub_H', hN'_match, hN'_covA, hN'_covC', hN'_colCs⟩ := hN'_ex
      -- Step 3: Glue N := N_pre ∪ N' and advance H' := H \ N!
      let N := N_pre ∪ N'
      have hN'_sub_H : N' ⊆ H := hN'_sub_H'.trans (Finset.filter_subset _ _)
      have hN_sub_H : N ⊆ H := Finset.union_subset hNpre_sub hN'_sub_H
      have hN_match : ∀ e ∈ N, ∀ f ∈ N, e ≠ f → ¬ adjacent e f := by
        intro e he f hf hne hadj
        rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
        · exact hNpre_match e he1 f hf1 hne hadj
        · have h1 := hNpre_ends e he1; have h2 := (Finset.mem_filter.mp (hN'_sub_H' hf2)).2
          rcases hadj with ha | hb
          · exact (Finset.mem_sdiff.mp h2.1).2 (Finset.mem_union_right _ (ha ▸ h1.1))
          · exact (Finset.mem_sdiff.mp h2.2).2 (hb ▸ h1.2)
        · have h1 := (Finset.mem_filter.mp (hN'_sub_H' he2)).2; have h2 := hNpre_ends f hf1
          rcases hadj with ha | hb
          · exact (Finset.mem_sdiff.mp h1.1).2 (Finset.mem_union_right _ (ha.symm ▸ h2.1))
          · exact (Finset.mem_sdiff.mp h1.2).2 (hb.symm ▸ h2.2)
        · exact hN'_match e he2 f hf2 hne hadj
      have hN_avoid : ∀ e ∈ N, e.1 ∉ X s := fun e he hx => by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact Finset.disjoint_left.mp hPs_disj_Xs (hNpre_ends e h1).1 hx
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hN'_sub_H' h2)).2.1).2 (Finset.mem_union_left _ hx)
      have hN_covCs : ∀ y ∈ Cs, ∃ e ∈ N, e.2 = y := fun y hyCs => by
        by_cases hyQ : y ∈ Qs
        · obtain ⟨e, he, he2⟩ := hNpre_covQ y hyQ; exact ⟨e, Finset.mem_union_left _ he, he2⟩
        · obtain ⟨e, he, he2⟩ := hN'_covC' y (Finset.mem_sdiff.mpr ⟨hyCs, hyQ⟩); exact ⟨e, Finset.mem_union_right _ he, he2⟩
      have hN_colCs : s < m - 1 → ∀ e ∈ N, e.2 ∈ Cs := fun hs_lt e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hD0_sub_C (hQs_sub_D0 (hNpre_ends e h1).2)
        · exact hN'_colCs hs_lt e h2
      have hN_row_le1 : ∀ x : Fin n, (N.filter (fun e => e.1 = x)).card ≤ 1 := fun x =>
        Finset.card_le_one.mpr fun e he f hf => by
          by_contra hne
          exact hN_match e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne
            (Or.inl ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      have hN_col_le1 : ∀ y : Fin n, (N.filter (fun e => e.2 = y)).card ≤ 1 := fun y =>
        Finset.card_le_one.mpr fun e he f hf => by
          by_contra hne
          exact hN_match e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne
            (Or.inr ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      let Hnext := H \ N
      let cTop' (e : Fin n × Fin n) : Fin (B.card - 2) :=
        if e ∈ N then ⟨B.card - 3 - s, by omega⟩ else cTop e
      have hHnext_sub : Hnext ⊆ G'' := Finset.sdiff_subset.trans hH_sub
      have hsplit_sdiff : ∀ e ∈ G'' \ Hnext, e ∈ N ∨ e ∈ G'' \ H := fun e he => by
        obtain ⟨heG, he_not⟩ := Finset.mem_sdiff.mp he
        by_cases hH : e ∈ H
        · by_cases hN : e ∈ N
          · exact Or.inl hN
          · exact (he_not (Finset.mem_sdiff.mpr ⟨hH, hN⟩)).elim
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨heG, hH⟩)
      refine ⟨Hnext, cTop', hHnext_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases hsplit_sdiff e he with heN | heOld
        · dsimp only [cTop']; rw [if_pos heN]; dsimp only; omega
        · have he_notN : e ∉ N := fun h => (Finset.mem_sdiff.mp heOld).2 (hN_sub_H h)
          dsimp only [cTop']; rw [if_neg he_notN]; have := hcTop_ge e heOld; omega
      · intro e he f hf hne hadj heq
        have hv := congrArg Fin.val heq; dsimp only [cTop'] at hv
        rcases hsplit_sdiff e he with heN | heOld <;> rcases hsplit_sdiff f hf with hfN | hfOld
        · exact hN_match e heN f hfN hne hadj
        · have hf_notN : f ∉ N := fun h => (Finset.mem_sdiff.mp hfOld).2 (hN_sub_H h)
          rw [if_pos heN, if_neg hf_notN] at hv; dsimp only at hv; have := hcTop_ge f hfOld; omega
        · have he_notN : e ∉ N := fun h => (Finset.mem_sdiff.mp heOld).2 (hN_sub_H h)
          rw [if_neg he_notN, if_pos hfN] at hv; dsimp only at hv; have := hcTop_ge e heOld; omega
        · have he_notN : e ∉ N := fun h => (Finset.mem_sdiff.mp heOld).2 (hN_sub_H h)
          have hf_notN : f ∉ N := fun h => (Finset.mem_sdiff.mp hfOld).2 (hN_sub_H h)
          rw [if_neg he_notN, if_neg hf_notN] at hv
          exact hcTop_prop e heOld f hfOld hne hadj (Fin.ext hv)
      · intro r hr e he hx
        rcases hsplit_sdiff e he with heN | heOld
        · dsimp only [cTop']; rw [if_pos heN]; dsimp only
          by_cases hrs : r = s
          · subst hrs; exact (hN_avoid e heN hx).elim
          · omega
        · have he_notN : e ∉ N := fun h => (Finset.mem_sdiff.mp heOld).2 (hN_sub_H h)
          dsimp only [cTop']; rw [if_neg he_notN]
          by_cases hrs : r = s
          · subst hrs; have := hcTop_ge e heOld; omega
          · exact hcTop_avoid r (by omega) e heOld hx
      · intro r hr hrm2 y hyZ
        by_cases hrs : r = s
        · subst hrs
          have hyQ : y ∈ Qs := by dsimp only [Qs]; rw [if_pos hrm2]; exact hyZ
          obtain ⟨e, heNp, he2⟩ := hNpre_covQ y hyQ
          have heN : e ∈ N := Finset.mem_union_left _ heNp
          exact ⟨e, Finset.mem_sdiff.mpr ⟨hH_sub (hNpre_sub heNp), fun h => (Finset.mem_sdiff.mp h).2 heN⟩,
            hPs_sub_XC (hNpre_ends e heNp).1, he2, by dsimp only [cTop']; rw [if_pos heN]⟩
        · obtain ⟨e, heOld, he1X, he2, hv⟩ := hcTop_Z r (by omega) hrm2 y hyZ
          have he_notN : e ∉ N := fun h => (Finset.mem_sdiff.mp heOld).2 (hN_sub_H h)
          exact ⟨e, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp heOld).1, fun h => (Finset.mem_sdiff.mp heOld).2 (Finset.sdiff_subset h)⟩,
            he1X, he2, by dsimp only [cTop']; rw [if_neg he_notN]; exact hv⟩
      · intro e he r hrm hsr hyWr
        rcases hsplit_sdiff e he with heN | heOld
        · exact (Finset.mem_sdiff.mp (hN_colCs (by omega) e heN)).2 (hW_mono s r (by omega) hrm hyWr)
        · exact hcTop_notW e heOld r hrm (by omega) hyWr
      · intro x hxB
        by_cases hxA : x ∈ A
        · obtain ⟨e₀, he₀N', he₀1⟩ := hN'_covA x hxA
          have he₀N : e₀ ∈ N := Finset.mem_union_right _ he₀N'
          have he₀H : e₀ ∈ H.filter (fun e => e.1 = x) := Finset.mem_filter.mpr ⟨hN_sub_H he₀N, he₀1⟩
          have hsub : Hnext.filter (fun e => e.1 = x) ⊆ (H.filter (fun e => e.1 = x)).erase e₀ := fun e he => by
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he; obtain ⟨heH', he_notN⟩ := Finset.mem_sdiff.mp he1
            exact Finset.mem_erase.mpr ⟨fun h => he_notN (h ▸ he₀N), Finset.mem_filter.mpr ⟨heH', he2⟩⟩
          have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one he₀H; have h3 := hH_row x hxB; omega
        · have h1 : (Hnext.filter (fun e => e.1 = x)).card ≤ (H.filter (fun e => e.1 = x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hne : (H.filter (fun e => e.1 = x)).card ≠ B.card - 2 - s := fun h => hxA (Finset.mem_filter.mpr ⟨hxB, h⟩)
          have h3 := hH_row x hxB; omega
      · intro y hyU
        by_cases hyC : y ∈ Cs
        · obtain ⟨e₀, he₀N, he₀2⟩ := hN_covCs y hyC
          have he₀H : e₀ ∈ H.filter (fun e => e.2 = y) := Finset.mem_filter.mpr ⟨hN_sub_H he₀N, he₀2⟩
          have hsub : Hnext.filter (fun e => e.2 = y) ⊆ (H.filter (fun e => e.2 = y)).erase e₀ := fun e he => by
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he; obtain ⟨heH', he_notN⟩ := Finset.mem_sdiff.mp he1
            exact Finset.mem_erase.mpr ⟨fun h => he_notN (h ▸ he₀N), Finset.mem_filter.mpr ⟨heH', he2⟩⟩
          have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one he₀H; have h3 := hH_col y hyU; omega
        · have hyW : y ∈ W s := by by_contra hnot; exact hyC (Finset.mem_sdiff.mpr ⟨hyU, hnot⟩)
          exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (by have := hH_colW y hyW; omega)
      · intro j hjm hsj x hxj
        have hprev := hH_Xdeg j hjm (by omega) x hxj
        by_cases hcov_step : s + 2 ≤ j ∧ s + 3 < m
        · have hxPs : x ∈ Ps := by
            rw [hPs_eq_PX hcov_step.2]
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hcov_step.1, hjm⟩, hxj⟩
          obtain ⟨e₀, he₀Np, he₀1⟩ := hNpre_covP x hxPs
          have he₀N : e₀ ∈ N := Finset.mem_union_left _ he₀Np
          have he₀H : e₀ ∈ H.filter (fun e => e.1 = x) := Finset.mem_filter.mpr ⟨hN_sub_H he₀N, he₀1⟩
          have hsub : Hnext.filter (fun e => e.1 = x) ⊆ (H.filter (fun e => e.1 = x)).erase e₀ := fun e he => by
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he; obtain ⟨heH', he_notN⟩ := Finset.mem_sdiff.mp he1
            exact Finset.mem_erase.mpr ⟨fun h => he_notN (h ▸ he₀N), Finset.mem_filter.mpr ⟨heH', he2⟩⟩
          have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one he₀H; omega
        · have hle : (Hnext.filter (fun e => e.1 = x)).card ≤ (H.filter (fun e => e.1 = x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          omega
      · intro hs1m y hyC
        obtain ⟨hyU, hy_notW1⟩ := Finset.mem_sdiff.mp hyC
        by_cases hyWs : y ∈ W s
        · have hfilt_eq : Hnext.filter (fun e => e.2 = y) = G''.filter (fun e => e.2 = y) := by
            ext e; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨heHn, he2⟩; exact ⟨hHnext_sub heHn, he2⟩
            · rintro ⟨heG, he2⟩
              refine ⟨?_, he2⟩
              by_contra hnot
              have heS : e ∈ G'' \ Hnext := Finset.mem_sdiff.mpr ⟨heG, hnot⟩
              rcases hsplit_sdiff e heS with heN | heOld
              · exact (Finset.mem_sdiff.mp (hN_colCs (by omega) e heN)).2 (he2 ▸ hyWs)
              · exact hcTop_notW e heOld s hsm_lt (le_refl s) (he2 ▸ hyWs)
          rw [hfilt_eq]; have := hcol_W_diff s hs1m y (Finset.mem_sdiff.mpr ⟨hyWs, hy_notW1⟩); omega
        · have hsub : H.filter (fun e => e.2 = y) ⊆ Hnext.filter (fun e => e.2 = y) ∪ N.filter (fun e => e.2 = y) := fun e he => by
            obtain ⟨heH, he2⟩ := Finset.mem_filter.mp he
            by_cases hN : e ∈ N
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hN, he2⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heH, hN⟩, he2⟩)
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := hN_col_le1 y; have h3 := hH_colC_s y (Finset.mem_sdiff.mpr ⟨hyU, hyWs⟩); omega
      · intro x hxB
        have hsub : D0.filter (fun y => (x, y) ∈ H) ⊆
            D0.filter (fun y => (x, y) ∈ Hnext) ∪ (N.filter (fun e => e.1 = x)).image Prod.snd := fun y hy => by
          obtain ⟨hyD, hxyH⟩ := Finset.mem_filter.mp hy
          by_cases hN : (x, y) ∈ N
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hN, rfl⟩, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyD, Finset.mem_sdiff.mpr ⟨hxyH, hN⟩⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : ((N.filter (fun e => e.1 = x)).image Prod.snd).card ≤ 1 := Finset.card_image_le.trans (hN_row_le1 x)
        have h3 := hH_D0 x hxB; omega
  obtain ⟨H, cTop, hH_sub, hcTop_ge, hcTop_prop, hcTop_avoid, hcTop_Z, _, hH_row, hH_col, _, _, _⟩ :=
    hrec m (le_refl m)
  have hrow_all : ∀ x : Fin n, (H.filter (fun e => e.1 = x)).card ≤ B.card - 2 - m := fun x => by
    by_cases hxB : x ∈ B
    · exact hH_row x hxB
    · have : H.filter (fun e => e.1 = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hxB (h ▸ (hG''_sub e (hH_sub he)).1)
      rw [this, Finset.card_empty]; omega
  have hcol_all : ∀ y : Fin n, (H.filter (fun e => e.2 = y)).card ≤ B.card - 2 - m := fun y => by
    by_cases hyU : y ∈ U
    · exact hH_col y hyU
    · have : H.filter (fun e => e.2 = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hyU (h ▸ (hG''_sub e (hH_sub he)).2)
      rw [this, Finset.card_empty]; omega
  obtain ⟨cBot_sub, hcBotL, hcBotR⟩ := E19AsympBlock.bipartite_edge_coloring H (B.card - 2 - m) hrow_all hcol_all
  let cBot (e : Fin n × Fin n) : Fin (B.card - 2 - m) :=
    if h : e ∈ H then cBot_sub ⟨e, h⟩ else ⟨0, by omega⟩
  have hcBot : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → adjacent e f → cBot e ≠ cBot f := by
    intro e he f hf hne hadj
    dsimp only [cBot]; rw [dif_pos he, dif_pos hf]
    rcases hadj with h1 | h2
    · exact hcBotL ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h1
    · exact hcBotR ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h2
  let c'' (e : Fin n × Fin n) : Fin (B.card - 2) :=
    if e ∈ H then ⟨(cBot e).val, by have := (cBot e).isLt; omega⟩ else cTop e
  refine ⟨c'', ?_, ?_, ?_⟩
  · intro e he f hf hne hadj heq
    have hv := congrArg Fin.val heq; dsimp only [c''] at hv
    by_cases heH : e ∈ H <;> by_cases hfH : f ∈ H
    · rw [if_pos heH, if_pos hfH] at hv; dsimp only at hv; exact hcBot e heH f hfH hne hadj (Fin.ext hv)
    · rw [if_pos heH, if_neg hfH] at hv; dsimp only at hv
      have := (cBot e).isLt; have := hcTop_ge f (Finset.mem_sdiff.mpr ⟨hf, hfH⟩); omega
    · rw [if_neg heH, if_pos hfH] at hv; dsimp only at hv
      have := (cBot f).isLt; have := hcTop_ge e (Finset.mem_sdiff.mpr ⟨he, heH⟩); omega
    · rw [if_neg heH, if_neg hfH] at hv
      exact hcTop_prop e (Finset.mem_sdiff.mpr ⟨he, heH⟩) f (Finset.mem_sdiff.mpr ⟨hf, hfH⟩) hne hadj (Fin.ext hv)
  · intro r hrm e he hx
    by_cases heH : e ∈ H
    · dsimp only [c'']; rw [if_pos heH]; dsimp only; have := (cBot e).isLt; omega
    · dsimp only [c'']; rw [if_neg heH]; exact hcTop_avoid r hrm e (Finset.mem_sdiff.mpr ⟨he, heH⟩) hx
  · intro r hrm2 y hyZ
    obtain ⟨e, heOld, he1X, he2, hv⟩ := hcTop_Z r (by omega) hrm2 y hyZ
    have heH : e ∉ H := (Finset.mem_sdiff.mp heOld).2
    exact ⟨e, (Finset.mem_sdiff.mp heOld).1, he1X, he2, by dsimp only [c'']; rw [if_neg heH]; exact hv⟩

set_option maxHeartbeats 1600000 in
/-- Zero-fresh-color `k_inf` shared-color extension: produces a proper `(n - 1)`-edge-coloring `d` of `F \ M`
using ONLY `q0 + 2 * Y_C.card ≤ n - 1` colors such that:
(1) for every `y ∈ Y_C`, `R (ψ y)` and `R y` share TWO distinct colors (`c₁ ≠ c₂`), AND
(2) for every reuse request `(y, y') ∈ P_req` (`y, y' ∈ Y_C`, `y ≠ y'`), `R (ψ y')` and `R y` share `c₁(y')`!
Requires only `2 * m - 1 ≤ (U0.card + 1) / 2` and row/col degree `≤ m - 2` on `P_req`. -/
private theorem kinf_shared_color_extension {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hu92 : 92 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (h5c : 5 * (C0_of (LU_of L B) B).card ≤ 3 * (U_of B).card + 1)
    (M : Finset (Finset (Fin n)))
    (hMF : M ⊆ LU_of L B) (hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hMd : ∀ a ∈ M, Disjoint a B) (hC0_cov : C0_of (LU_of L B) B ⊆ Vcov M)
    (Y_C : Finset (Fin n)) (hYC_sub : Y_C ⊆ C0_of (LU_of L B) B)
    (ψ : Fin n → Fin n) (hψ_B2 : ∀ y ∈ Y_C, ψ y ∈ B2_of (LU_of L B) B)
    (hψ_inj : Set.InjOn ψ Y_C)
    (m : ℕ) (hm4 : 4 ≤ m)
    (hm_room : 2 * m - 1 ≤ ((U_of B \ C0_of (LU_of L B) B).card + 1) / 2)
    (P_req : Finset (Fin n × Fin n))
    (hP_sub : ∀ p ∈ P_req, p.1 ∈ Y_C ∧ p.2 ∈ Y_C ∧ p.1 ≠ p.2)
    (hP_row : ∀ y ∈ Y_C, (P_req.filter (fun p => p.1 = y)).card ≤ m - 2)
    (hP_col : ∀ y' ∈ Y_C, (P_req.filter (fun p => p.2 = y')).card ≤ m - 2) :
    let F := LU_of L B
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F \ M, ∀ c ∈ F \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) ∧
      (∀ y ∈ Y_C, ∃ c₁ c₂ : Fin (n - 1), c₁ ≠ c₂ ∧
        c₁ ∈ ((F \ M).filter (fun a => ψ y ∈ a)).image d ∧
        c₁ ∈ ((F \ M).filter (fun a => y ∈ a)).image d ∧
        c₂ ∈ ((F \ M).filter (fun a => ψ y ∈ a)).image d ∧
        c₂ ∈ ((F \ M).filter (fun a => y ∈ a)).image d) ∧
      (∀ p ∈ P_req, ∃ c₃ : Fin (n - 1),
        c₃ ∈ ((F \ M).filter (fun a => ψ p.2 ∈ a)).image d ∧
        c₃ ∈ ((F \ M).filter (fun a => p.1 ∈ a)).image d) := by
  classical
  intro F
  set U := U_of B
  set C0 := C0_of F B
  set U0 := U \ C0
  set B2 := B2_of F B
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hC0_sub_U : C0 ⊆ U := Finset.filter_subset _ _
  have hU0_card : U0.card + C0.card = U.card := Finset.card_sdiff_add_card_eq_card hC0_sub_U
  have hU0_ge37 : 37 ≤ U0.card := by omega
  have hYC_le_C0 : Y_C.card ≤ C0.card := Finset.card_le_card hYC_sub
  have hC0_pair_in_H2 : ∀ y ∈ C0, ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2_of L B := by
    intro y hyC w hwU hwy
    have hyU := (Finset.mem_filter.mp hyC).1
    have hyhit := (Finset.mem_filter.mp hyC).2.1
    have hyT := (Finset.mem_filter.mp hyC).2.2
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 :=
      (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
    have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hpickM : ∀ y ∈ C0, ∀ S : Finset (Fin n), S ⊆ U0 → 2 ≤ S.card →
      ∃ w ∈ S, ({y, w} : Finset (Fin n)) ∉ M := by
    intro y hyC S hSU0 hS2
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases hm1 : ({y, u₁} : Finset (Fin n)) ∉ M
    · exact ⟨u₁, hu₁, hm1⟩
    · push Not at hm1
      refine ⟨u₂, hu₂, fun hm2 => ?_⟩
      have hne : ({y, u₁} : Finset (Fin n)) ≠ {y, u₂} := fun heq => by
        have hmem : u₁ ∈ ({y, u₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | h
        · exact (Finset.mem_sdiff.mp (hSU0 hu₁)).2 hyC
        · exact hu12 h
      exact Finset.disjoint_left.mp (hMpd hm1 hm2 hne) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  let F0 := F.filter (fun a => Disjoint a C0)
  have hTB_F0 : ∀ x ∈ B, ∀ a ∈ T_of F x, a ∈ F0 := by
    intro x hxB a haT
    have haF := (Finset.mem_filter.mp haT).1
    have hxa := (Finset.mem_filter.mp haT).2
    refine Finset.mem_filter.mpr ⟨haF, Finset.disjoint_left.mpr fun z hza hzC => ?_⟩
    have h0 := (Finset.mem_filter.mp hzC).2.1
    have hpos : 0 < hitB_of F B z := Finset.card_pos.mpr
      ⟨a, Finset.mem_filter.mpr ⟨haF, hza, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
    omega
  have hTB_notM : ∀ x ∈ B, ∀ a ∈ T_of F x, a ∉ M := fun x hxB a haT hM =>
    Finset.disjoint_left.mp (hMd a hM) (Finset.mem_filter.mp haT).2 hxB
  have hTB_unique_x : ∀ x₁ ∈ B, ∀ x₂ ∈ B, ∀ a ∈ T_of F x₁, a ∈ T_of F x₂ → x₁ = x₂ := by
    intro x₁ hx1 x₂ hx2 a h1 h2
    by_contra hne
    have haF := (Finset.mem_filter.mp h1).1
    have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ B := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, hx1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, hx2⟩
    have h2c : 2 ≤ (a ∩ B).card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have h1c := LU_inter_B_le_one hB hlin haF; omega
  -- Step 1: Chang-Lawler coloring of F0 with q0 = 3 * U0.card / 2 colors!
  let q0 := 3 * U0.card / 2
  have hcolor_budget : q0 + 2 * Y_C.card ≤ n - 1 := by dsimp only [q0]; omega
  have hd0_ex : ∃ d0 : Finset (Fin n) → Fin q0,
      ∀ a ∈ F0, ∀ c ∈ F0, a ≠ c → (a ∩ c).Nonempty → d0 a ≠ d0 c := by
    let V0 : Finset (Fin n) := Finset.univ \ C0
    let n0 := V0.card
    let eV : {v : Fin n // v ∈ V0} ≃ Fin n0 := Fintype.equivFinOfCardEq (by simp [n0])
    let proj (a : Finset (Fin n)) : Finset (Fin n0) := Finset.univ.filter (fun i => (eV.symm i).1 ∈ a)
    have hproj_mem : ∀ a i, i ∈ proj a ↔ (eV.symm i).1 ∈ a := fun a i => by simp [proj]
    have hproj_inter : ∀ a c, proj (a ∩ c) = proj a ∩ proj c := fun a c => by ext i; simp [hproj_mem]
    have hproj_card : ∀ a : Finset (Fin n), Disjoint a C0 → (proj a).card = a.card := by
      intro a ha
      refine Finset.card_bij (fun i _ => (eV.symm i).1)
        (fun i hi => (hproj_mem a i).mp hi)
        (fun _ _ _ _ heq => eV.symm.injective (Subtype.ext heq))
        (fun x hx => ?_)
      have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp ha hx⟩
      exact ⟨eV ⟨x, hxV⟩, (hproj_mem a _).mpr (by simpa using hx), by simp⟩
    have hproj_inj : ∀ a c : Finset (Fin n), Disjoint a C0 → Disjoint c C0 → proj a = proj c → a = c := by
      intro a c ha hc heq
      ext x; constructor
      · intro hxa
        have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp ha hxa⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj a := (hproj_mem a _).mpr (by simpa using hxa)
        rw [heq] at h1; simpa using (hproj_mem c _).mp h1
      · intro hxc
        have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hc hxc⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj c := (hproj_mem c _).mpr (by simpa using hxc)
        rw [← heq] at h1; simpa using (hproj_mem a _).mp h1
    have hB_disjC0 : Disjoint B C0 := Finset.disjoint_left.mpr fun x hxB hxC => (mem_U_iff.mp (hC0_sub_U hxC)) hxB
    let L0 := (L.filter (fun a => Disjoint a C0)).image proj
    let B' := proj B
    have hB'L0 : B' ∈ L0 := Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hB_disjC0⟩, rfl⟩
    have hU'_eq : Finset.univ \ B' = proj U0 := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hproj_mem, B', U0, U, mem_U_iff]
      have hiC : (eV.symm i).1 ∉ C0 := (Finset.mem_sdiff.mp (eV.symm i).2).2
      tauto
    have hU'_card : (Finset.univ \ B').card = U0.card := by rw [hU'_eq, hproj_card U0 Finset.sdiff_disjoint]
    have hlin0 : ∀ a' ∈ L0, ∀ c' ∈ L0, a' ≠ c' → (a' ∩ c').card ≤ 1 := by
      intro a' ha' c' hc' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha; obtain ⟨hcL, hcC⟩ := Finset.mem_filter.mp hc
      have hac : a ≠ c := fun h => hne (congrArg proj h)
      rw [← hproj_inter, hproj_card (a ∩ c) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC)]
      exact hlin a haL c hcL hac
    have hLU0_eq : ∀ a ∈ F0, proj a ∈ (L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card) := by
      intro a ha
      obtain ⟨haF, haC⟩ := Finset.mem_filter.mp ha
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have haB := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have hne' : proj a ≠ B' := fun h => haB (hproj_inj a B haC hB_disjC0 h)
      have haU_eq : a ∩ U0 = a ∩ U := by
        ext w; simp only [Finset.mem_inter, U0, Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp haC h1⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hne', Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, haC⟩, rfl⟩⟩, ?_⟩
      rw [hU'_eq, ← hproj_inter,
        hproj_card (a ∩ U0) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC), haU_eq]
      exact (Finset.mem_filter.mp haF).2
    have hdb0 : ∀ i ∈ B', (((L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter
        (fun e => i ∈ e)).card ≤ 1 + 1 := by
      intro i hiB'
      have hxB : (eV.symm i).1 ∈ B := (hproj_mem B i).mp hiB'
      have hsub : ((L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter (fun e => i ∈ e) ⊆
          (T_of F (eV.symm i).1).image proj := by
        intro a' ha'
        obtain ⟨ha'LU, hia'⟩ := Finset.mem_filter.mp ha'
        obtain ⟨ha'er, ha'2⟩ := Finset.mem_filter.mp ha'LU
        obtain ⟨hne', ha'L0⟩ := Finset.mem_erase.mp ha'er
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'L0
        obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
        have haB : a ≠ B := fun h => hne' (congrArg proj h)
        have h2U : 2 ≤ (a ∩ U).card := by
          rw [hU'_eq, ← hproj_inter,
            hproj_card (a ∩ U0) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC)] at ha'2
          exact ha'2.trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, (hproj_mem a i).mp hia'⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hdb _ hxB))
    obtain ⟨c0_col, hc0_col⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := q0) L0 B' hB'L0 hlin0 hdb0
      (by rw [hU'_card]; omega)
      (by rw [hU'_card]; dsimp only [q0]; omega)
      (by rw [hU'_card]; dsimp only [q0]; omega)
    let zq : Fin q0 := ⟨0, by dsimp only [q0]; omega⟩
    refine ⟨fun a => if h : a ∈ F0 then c0_col ⟨proj a, hLU0_eq a h⟩ else zq, ?_⟩
    intro a ha c hc hne hmeet heq
    simp only [dif_pos ha, dif_pos hc] at heq
    have haC := (Finset.mem_filter.mp ha).2; have hcC := (Finset.mem_filter.mp hc).2
    have hne' : proj a ≠ proj c := fun h => hne (hproj_inj a c haC hcC h)
    have hmeet' : (proj a ∩ proj c).Nonempty := by
      obtain ⟨w, hw⟩ := hmeet
      have hwa := (Finset.mem_inter.mp hw).1; have hwc := (Finset.mem_inter.mp hw).2
      have hwV : w ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_left.mp haC hwa⟩
      exact ⟨eV ⟨w, hwV⟩, Finset.mem_inter.mpr ⟨(hproj_mem a _).mpr (by simpa using hwa),
        (hproj_mem c _).mpr (by simpa using hwc)⟩⟩
    exact hc0_col ⟨proj a, hLU0_eq a ha⟩ ⟨proj c, hLU0_eq c hc⟩
      (fun h => hne' (congrArg Subtype.val h)) hmeet' heq
  obtain ⟨d0, hd0⟩ := hd0_ex
  -- Step 2: For each y ∈ Y_C, choose a1, a2 ∈ T_of F (ψ y) with (U0.card + 1) / 2 ≤ (U0 \ a1).card!
  have hchoice2 : ∀ y ∈ Y_C, ∃ a₁ a₂ : Finset (Fin n), ∃ w₁ w₂ : Fin n,
      a₁ ∈ T_of F (ψ y) ∧ a₂ ∈ T_of F (ψ y) ∧ a₁ ≠ a₂ ∧
      (U0.card + 1) / 2 ≤ (U0 \ a₁).card ∧
      w₁ ∈ U0 ∧ w₂ ∈ U0 ∧ w₁ ≠ w₂ ∧ w₁ ∉ a₁ ∧ w₂ ∉ a₂ ∧
      ({y, w₁} : Finset (Fin n)) ∉ M ∧ ({y, w₂} : Finset (Fin n)) ∉ M := by
    intro y hyY
    have hxB2 := hψ_B2 y hyY
    have hxB : ψ y ∈ B := (Finset.mem_filter.mp hxB2).1
    have hxT2 : (T_of F (ψ y)).card = 2 := (Finset.mem_filter.mp hxB2).2
    obtain ⟨b₁, b₂, hb12, hTeq⟩ := Finset.card_eq_two.mp hxT2
    have hb1T : b₁ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_self b₁ {b₂}
    have hb2T : b₂ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    have hord : ∃ a₁ a₂ : Finset (Fin n), a₁ ∈ T_of F (ψ y) ∧ a₂ ∈ T_of F (ψ y) ∧ a₁ ≠ a₂ ∧
        (a₁ ∩ U0).card ≤ (a₂ ∩ U0).card := by
      by_cases hle : (b₁ ∩ U0).card ≤ (b₂ ∩ U0).card
      · exact ⟨b₁, b₂, hb1T, hb2T, hb12, hle⟩
      · exact ⟨b₂, b₁, hb2T, hb1T, hb12.symm, by omega⟩
    obtain ⟨a₁, a₂, ha1T, ha2T, ha12, ha1_le_a2⟩ := hord
    have ha1L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1T).1).1).2
    have ha2L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2T).1).1).2
    have ha1_disj_a2_U0 : Disjoint (a₁ ∩ U0) (a₂ ∩ U0) := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      have hwx : w ≠ ψ y := fun h => (mem_U_iff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).1) (h ▸ hxB)
      have hsub : ({ψ y, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1T).2, (Finset.mem_filter.mp ha2T).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwx.symm).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hlin a₁ ha1L a₂ ha2L ha12; omega
    have ha1_half : 2 * (a₁ ∩ U0).card ≤ U0.card := by
      have hu : (a₁ ∩ U0 ∪ a₂ ∩ U0).card ≤ U0.card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      rw [Finset.card_union_of_disjoint ha1_disj_a2_U0] at hu; omega
    have hU0_sdiff_a1 : (U0.card + 1) / 2 ≤ (U0 \ a₁).card := by
      have h := Finset.card_sdiff_add_card_inter U0 a₁; rw [Finset.inter_comm] at h; omega
    have ha_U0_ge2 : ∀ a ∈ T_of F (ψ y), 2 ≤ (a ∩ U0).card := fun a haT => by
      have haC0 := (Finset.mem_filter.mp (hTB_F0 (ψ y) hxB a haT)).2
      have haU_eq : a ∩ U0 = a ∩ U := by
        ext w; simp only [Finset.mem_inter, U0, Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp haC0 h1⟩⟩
      rw [haU_eq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp haT).1).2
    obtain ⟨w₁, hw1_in, hw1_notM⟩ := hpickM y (hYC_sub hyY) (a₂ ∩ U0) Finset.inter_subset_right (ha_U0_ge2 a₂ ha2T)
    obtain ⟨w₂, hw2_in, hw2_notM⟩ := hpickM y (hYC_sub hyY) (a₁ ∩ U0) Finset.inter_subset_right (ha_U0_ge2 a₁ ha1T)
    have hw1U0 : w₁ ∈ U0 := (Finset.mem_inter.mp hw1_in).2
    have hw2U0 : w₂ ∈ U0 := (Finset.mem_inter.mp hw2_in).2
    have hw12 : w₁ ≠ w₂ := fun h => Finset.disjoint_left.mp ha1_disj_a2_U0 (h ▸ hw2_in) hw1_in
    have hw1_not_a1 : w₁ ∉ a₁ := fun h => Finset.disjoint_left.mp ha1_disj_a2_U0 (Finset.mem_inter.mpr ⟨h, hw1U0⟩) hw1_in
    have hw2_not_a2 : w₂ ∉ a₂ := fun h => Finset.disjoint_left.mp ha1_disj_a2_U0 hw2_in (Finset.mem_inter.mpr ⟨h, hw2U0⟩)
    exact ⟨a₁, a₂, w₁, w₂, ha1T, ha2T, ha12, hU0_sdiff_a1, hw1U0, hw2U0, hw12, hw1_not_a1, hw2_not_a2, hw1_notM, hw2_notM⟩
  let eYC : {y : Fin n // y ∈ Y_C} ≃ Fin Y_C.card := Fintype.equivFinOfCardEq (by simp)
  let a1_of (y : Fin n) : Finset (Fin n) := if h : y ∈ Y_C then (hchoice2 y h).choose else ∅
  let a2_of (y : Fin n) : Finset (Fin n) := if h : y ∈ Y_C then (hchoice2 y h).choose_spec.choose else ∅
  let w1_of (y : Fin n) : Fin n := if h : y ∈ Y_C then (hchoice2 y h).choose_spec.choose_spec.choose else y
  let w2_of (y : Fin n) : Fin n := if h : y ∈ Y_C then (hchoice2 y h).choose_spec.choose_spec.choose_spec.choose else y
  let e1_of (y : Fin n) : Finset (Fin n) := {y, w1_of y}
  let e2_of (y : Fin n) : Finset (Fin n) := {y, w2_of y}
  let c1_of (y : Fin n) (hy : y ∈ Y_C) : Fin (n - 1) :=
    ⟨q0 + 2 * (eYC ⟨y, hy⟩).val, by have := (eYC ⟨y, hy⟩).isLt; omega⟩
  let c2_of (y : Fin n) (hy : y ∈ Y_C) : Fin (n - 1) :=
    ⟨q0 + 2 * (eYC ⟨y, hy⟩).val + 1, by have := (eYC ⟨y, hy⟩).isLt; omega⟩
  have hspec : ∀ y (hy : y ∈ Y_C),
      a1_of y ∈ T_of F (ψ y) ∧ a2_of y ∈ T_of F (ψ y) ∧ a1_of y ≠ a2_of y ∧
      (U0.card + 1) / 2 ≤ (U0 \ a1_of y).card ∧
      w1_of y ∈ U0 ∧ w2_of y ∈ U0 ∧ w1_of y ≠ w2_of y ∧ w1_of y ∉ a1_of y ∧ w2_of y ∉ a2_of y ∧
      e1_of y ∉ M ∧ e2_of y ∉ M := fun y hy => by
    dsimp only [a1_of, a2_of, w1_of, w2_of, e1_of, e2_of]; simp only [dif_pos hy]
    exact (hchoice2 y hy).choose_spec.choose_spec.choose_spec.choose_spec
  -- Step 2b: Greedily pick w_req p ∈ U0 \ a1_of p.2 for every p ∈ P_req with ZERO fresh colors!
  have hwreq_ex : ∃ w_req : Fin n × Fin n → Fin n,
      (∀ p ∈ P_req, w_req p ∈ U0 ∧ w_req p ∉ a1_of p.2 ∧
        w_req p ≠ w1_of p.2 ∧ w_req p ≠ w1_of p.1 ∧ w_req p ≠ w2_of p.1 ∧
        ({p.1, w_req p} : Finset (Fin n)) ∉ M) ∧
      (∀ p₁ ∈ P_req, ∀ p₂ ∈ P_req, p₁ ≠ p₂ → p₁.1 = p₂.1 → w_req p₁ ≠ w_req p₂) ∧
      (∀ p₁ ∈ P_req, ∀ p₂ ∈ P_req, p₁ ≠ p₂ → p₁.2 = p₂.2 → w_req p₁ ≠ w_req p₂) := by
    have hind : ∀ L_req : List (Fin n × Fin n), L_req.Nodup → (∀ p ∈ L_req, p ∈ P_req) →
        ∃ w_req : Fin n × Fin n → Fin n,
          (∀ p ∈ L_req, w_req p ∈ U0 ∧ w_req p ∉ a1_of p.2 ∧
            w_req p ≠ w1_of p.2 ∧ w_req p ≠ w1_of p.1 ∧ w_req p ≠ w2_of p.1 ∧
            ({p.1, w_req p} : Finset (Fin n)) ∉ M) ∧
          (∀ p₁ ∈ L_req, ∀ p₂ ∈ L_req, p₁ ≠ p₂ → p₁.1 = p₂.1 → w_req p₁ ≠ w_req p₂) ∧
          (∀ p₁ ∈ L_req, ∀ p₂ ∈ L_req, p₁ ≠ p₂ → p₁.2 = p₂.2 → w_req p₁ ≠ w_req p₂) := by
      intro L_req; induction L_req with
      | nil => intro _ _; exact ⟨fun p => p.1, by simp, by simp, by simp⟩
      | cons p rest ih =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        obtain ⟨hp_not, hnd_r⟩ := hnd
        obtain ⟨w_old, hwo_ok, hwo_row, hwo_col⟩ := ih hnd_r (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        have hpP : p ∈ P_req := hsub p (List.mem_cons_self ..)
        obtain ⟨hp1Y, hp2Y, _⟩ := hP_sub p hpP
        let R := rest.toFinset
        have hR_sub : R ⊆ P_req.erase p := fun q hq =>
          Finset.mem_erase.mpr ⟨fun h => hp_not (h ▸ List.mem_toFinset.mp hq), hsub q (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq))⟩
        let Forb_row := (R.filter (fun q => q.1 = p.1)).image w_old
        let Forb_col := (R.filter (fun q => q.2 = p.2)).image w_old
        have hFr_le : Forb_row.card ≤ m - 3 := by
          have hsub1 : R.filter (fun q => q.1 = p.1) ⊆ (P_req.filter (fun q => q.1 = p.1)).erase p := fun q hq => by
            obtain ⟨hqR, hq1⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp (hR_sub hqR)
            exact Finset.mem_erase.mpr ⟨hqne, Finset.mem_filter.mpr ⟨hqP, hq1⟩⟩
          have h1 : Forb_row.card ≤ ((P_req.filter (fun q => q.1 = p.1)).erase p).card :=
            Finset.card_image_le.trans (Finset.card_le_card hsub1)
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpP, rfl⟩ : p ∈ P_req.filter (fun q => q.1 = p.1))
          have h3 := hP_row p.1 hp1Y; omega
        have hFc_le : Forb_col.card ≤ m - 3 := by
          have hsub1 : R.filter (fun q => q.2 = p.2) ⊆ (P_req.filter (fun q => q.2 = p.2)).erase p := fun q hq => by
            obtain ⟨hqR, hq2⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp (hR_sub hqR)
            exact Finset.mem_erase.mpr ⟨hqne, Finset.mem_filter.mpr ⟨hqP, hq2⟩⟩
          have h1 : Forb_col.card ≤ ((P_req.filter (fun q => q.2 = p.2)).erase p).card :=
            Finset.card_image_le.trans (Finset.card_le_card hsub1)
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpP, rfl⟩ : p ∈ P_req.filter (fun q => q.2 = p.2))
          have h3 := hP_col p.2 hp2Y; omega
        let Forb := ({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)) ∪ Forb_row ∪ Forb_col
        have hForb_le : Forb.card ≤ 2 * m - 3 := by
          have h3 : ({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
          have hu1 := Finset.card_union_le (({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)) ∪ Forb_row) Forb_col
          have hu2 := Finset.card_union_le ({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)) Forb_row
          dsimp only [Forb]; omega
        let S := (U0 \ a1_of p.2) \ Forb
        have hS_ge2 : 2 ≤ S.card := by
          have hroom := (hspec p.2 hp2Y).2.2.2.1
          have hsd := Finset.card_sdiff_add_card_inter (U0 \ a1_of p.2) Forb
          have hi : ((U0 \ a1_of p.2) ∩ Forb).card ≤ Forb.card := Finset.card_le_card Finset.inter_subset_right
          dsimp only [S]; omega
        obtain ⟨w₀, hw₀S, hw₀M⟩ := hpickM p.1 (hYC_sub hp1Y) S (Finset.sdiff_subset.trans Finset.sdiff_subset) hS_ge2
        obtain ⟨hw₀U, hw₀_notF⟩ := Finset.mem_sdiff.mp hw₀S
        obtain ⟨hw₀U0, hw₀_na1⟩ := Finset.mem_sdiff.mp hw₀U
        let w_new (q : Fin n × Fin n) : Fin n := if q = p then w₀ else w_old q
        refine ⟨w_new, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · dsimp only [w_new]; rw [if_pos rfl]
            refine ⟨hw₀U0, hw₀_na1, ?_, ?_, ?_, hw₀M⟩
            · intro h; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _)))
            · intro h; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            · intro h; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
          · have hne : q ≠ p := fun h => hp_not (h ▸ hqr)
            dsimp only [w_new]; rw [if_neg hne]; exact hwo_ok q hqr
        · intro q₁ h1 q₂ h2 hne hrow
          rcases List.mem_cons.mp h1 with h1e | h1r <;> rcases List.mem_cons.mp h2 with h2e | h2r
          · exact (hne (h1e.trans h2e.symm)).elim
          · subst h1e
            have hne2 : q₂ ≠ q₁ := fun h => hp_not (h ▸ h2r)
            dsimp only [w_new]; rw [if_pos rfl, if_neg hne2]
            intro heq; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2r, hrow.symm⟩, heq.symm⟩)))
          · subst h2e
            have hne1 : q₁ ≠ q₂ := fun h => hp_not (h ▸ h1r)
            dsimp only [w_new]; rw [if_neg hne1, if_pos rfl]
            intro heq; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1r, hrow⟩, heq⟩)))
          · have hne1 : q₁ ≠ p := fun h => hp_not (h ▸ h1r)
            have hne2 : q₂ ≠ p := fun h => hp_not (h ▸ h2r)
            dsimp only [w_new]; rw [if_neg hne1, if_neg hne2]; exact hwo_row q₁ h1r q₂ h2r hne hrow
        · intro q₁ h1 q₂ h2 hne hcol
          rcases List.mem_cons.mp h1 with h1e | h1r <;> rcases List.mem_cons.mp h2 with h2e | h2r
          · exact (hne (h1e.trans h2e.symm)).elim
          · subst h1e
            have hne2 : q₂ ≠ q₁ := fun h => hp_not (h ▸ h2r)
            dsimp only [w_new]; rw [if_pos rfl, if_neg hne2]
            intro heq; exact hw₀_notF (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2r, hcol.symm⟩, heq.symm⟩))
          · subst h2e
            have hne1 : q₁ ≠ q₂ := fun h => hp_not (h ▸ h1r)
            dsimp only [w_new]; rw [if_neg hne1, if_pos rfl]
            intro heq; exact hw₀_notF (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1r, hcol⟩, heq⟩))
          · have hne1 : q₁ ≠ p := fun h => hp_not (h ▸ h1r)
            have hne2 : q₂ ≠ p := fun h => hp_not (h ▸ h2r)
            dsimp only [w_new]; rw [if_neg hne1, if_neg hne2]; exact hwo_col q₁ h1r q₂ h2r hne hcol
    obtain ⟨w_req, h1, h2, h3⟩ := hind P_req.toList (Finset.nodup_toList P_req) (fun p hp => Finset.mem_toList.mp hp)
    exact ⟨w_req, fun p hp => h1 p (Finset.mem_toList.mpr hp),
      fun p₁ h1' p₂ h2' => h2 p₁ (Finset.mem_toList.mpr h1') p₂ (Finset.mem_toList.mpr h2'),
      fun p₁ h1' p₂ h2' => h3 p₁ (Finset.mem_toList.mpr h1') p₂ (Finset.mem_toList.mpr h2')⟩
  obtain ⟨w_req, hwreq_ok, hwreq_row, hwreq_col⟩ := hwreq_ex
  let ereq_of (p : Fin n × Fin n) : Finset (Fin n) := {p.1, w_req p}
  have ha1_F0 : ∀ y ∈ Y_C, a1_of y ∈ F0 := fun y hy => hTB_F0 (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).1
  have ha2_F0 : ∀ y ∈ Y_C, a2_of y ∈ F0 := fun y hy => hTB_F0 (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).2.1
  have ha1_notM : ∀ y ∈ Y_C, a1_of y ∉ M := fun y hy => hTB_notM (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).1
  have ha2_notM : ∀ y ∈ Y_C, a2_of y ∉ M := fun y hy => hTB_notM (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).2.1
  have hpair_F : ∀ y ∈ C0, ∀ w ∈ U0, ({y, w} : Finset (Fin n)) ∈ F := fun y hy w hw =>
    (Finset.mem_filter.mp (hC0_pair_in_H2 y hy w (Finset.mem_sdiff.mp hw).1
      (fun h => (Finset.mem_sdiff.mp hw).2 (h.symm ▸ hy)))).1
  have hpair_notF0 : ∀ y ∈ C0, ∀ w : Fin n, ({y, w} : Finset (Fin n)) ∉ F0 := fun y hy w h0 =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (Finset.mem_insert_self y _) hy
  have hpair_eq_y : ∀ y₁ ∈ C0, ∀ w₁ ∈ U0, ∀ y₂ ∈ C0, ∀ w₂ ∈ U0,
      ({y₁, w₁} : Finset (Fin n)) = {y₂, w₂} → y₁ = y₂ ∧ w₁ = w₂ := by
    intro y₁ hy1 w₁ hw1 y₂ hy2 w₂ hw2 heq
    have hmem1 : y₁ ∈ ({y₂, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self y₁ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
    have hy12 : y₁ = y₂ := hmem1.resolve_right (fun h => (Finset.mem_sdiff.mp hw2).2 (h ▸ hy1))
    subst hy12
    have hmem2 : w₁ ∈ ({y₁, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
    exact ⟨rfl, hmem2.resolve_left (fun h => (Finset.mem_sdiff.mp hw1).2 (h ▸ hy1))⟩
  have ha1_inj : Set.InjOn a1_of Y_C := fun y₁ hy₁ y₂ hy₂ heq =>
    hψ_inj hy₁ hy₂ (hTB_unique_x (ψ y₁) (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1 (ψ y₂)
      (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1 (a1_of y₁) (hspec y₁ hy₁).1 (heq ▸ (hspec y₂ hy₂).1))
  have ha2_inj : Set.InjOn a2_of Y_C := fun y₁ hy₁ y₂ hy₂ heq =>
    hψ_inj hy₁ hy₂ (hTB_unique_x (ψ y₁) (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1 (ψ y₂)
      (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1 (a2_of y₁) (hspec y₁ hy₁).2.1 (heq ▸ (hspec y₂ hy₂).2.1))
  have ha1_ne_a2 : ∀ y₁ ∈ Y_C, ∀ y₂ ∈ Y_C, a1_of y₁ ≠ a2_of y₂ := fun y₁ hy₁ y₂ hy₂ heq => by
    have hy12 := hψ_inj hy₁ hy₂ (hTB_unique_x (ψ y₁) (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1 (ψ y₂)
      (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1 (a1_of y₁) (hspec y₁ hy₁).1 (heq ▸ (hspec y₂ hy₂).2.1))
    subst hy12; exact (hspec y₁ hy₁).2.2.1 heq
  -- Step 3: Build d1 on F_init = (F0 \ M) ∪ E_shared and verify!
  let E_shared := Y_C.image e1_of ∪ Y_C.image e2_of ∪ P_req.image ereq_of
  let F_init := (F0 \ M) ∪ E_shared
  have hFinit_sub : F_init ⊆ F \ M := by
    refine Finset.union_subset (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl) ?_
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨hpair_F y (hYC_sub hy) _ (hspec y hy).2.2.2.2.1, (hspec y hy).2.2.2.2.2.2.2.2.2.1⟩
    · intro e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨hpair_F y (hYC_sub hy) _ (hspec y hy).2.2.2.2.2.1, (hspec y hy).2.2.2.2.2.2.2.2.2.2⟩
    · intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨hpair_F p.1 (hYC_sub (hP_sub p hp).1) _ (hwreq_ok p hp).1, (hwreq_ok p hp).2.2.2.2.2⟩
  let d1 (a : Finset (Fin n)) : Fin (n - 1) :=
    if h1 : ∃ y ∈ Y_C, a = a1_of y then c1_of h1.choose h1.choose_spec.1
    else if h2 : ∃ y ∈ Y_C, a = a2_of y then c2_of h2.choose h2.choose_spec.1
    else if h3 : ∃ y ∈ Y_C, a = e1_of y then c1_of h3.choose h3.choose_spec.1
    else if h4 : ∃ y ∈ Y_C, a = e2_of y then c2_of h4.choose h4.choose_spec.1
    else if h5 : ∃ p ∈ P_req, a = ereq_of p then c1_of h5.choose.2 (hP_sub h5.choose h5.choose_spec.1).2.1
    else ⟨(d0 a).val, by have := (d0 a).isLt; omega⟩
  have hc1_eq : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), y₁ = y₂ → c1_of y₁ h1 = c1_of y₂ h2 := by
    intro y₁ h1 y₂ h2 h; subst h; rfl
  have hc2_eq : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), y₁ = y₂ → c2_of y₁ h1 = c2_of y₂ h2 := by
    intro y₁ h1 y₂ h2 h; subst h; rfl
  have hd1_a1 : ∀ y (hy : y ∈ Y_C), d1 (a1_of y) = c1_of y hy := fun y hy => by
    have h1 : ∃ z ∈ Y_C, a1_of y = a1_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_pos h1]
    exact hc1_eq _ _ _ _ (ha1_inj h1.choose_spec.1 hy h1.choose_spec.2.symm)
  have hd1_a2 : ∀ y (hy : y ∈ Y_C), d1 (a2_of y) = c2_of y hy := fun y hy => by
    have h1 : ¬ ∃ z ∈ Y_C, a2_of y = a1_of z := fun ⟨z, hz, heq⟩ => ha1_ne_a2 z hz y hy heq.symm
    have h2 : ∃ z ∈ Y_C, a2_of y = a2_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_pos h2]
    exact hc2_eq _ _ _ _ (ha2_inj h2.choose_spec.1 hy h2.choose_spec.2.symm)
  have hd1_e1 : ∀ y (hy : y ∈ Y_C), d1 (e1_of y) = c1_of y hy := fun y hy => by
    have h1 : ¬ ∃ z ∈ Y_C, e1_of y = a1_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha1_F0 z hz)
    have h2 : ¬ ∃ z ∈ Y_C, e1_of y = a2_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha2_F0 z hz)
    have h3 : ∃ z ∈ Y_C, e1_of y = e1_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
    exact hc1_eq _ _ _ _ ((hpair_eq_y h3.choose (hYC_sub h3.choose_spec.1) _ (hspec _ h3.choose_spec.1).2.2.2.2.1
      y (hYC_sub hy) _ (hspec y hy).2.2.2.2.1 h3.choose_spec.2.symm).1)
  have hd1_e2 : ∀ y (hy : y ∈ Y_C), d1 (e2_of y) = c2_of y hy := fun y hy => by
    have h1 : ¬ ∃ z ∈ Y_C, e2_of y = a1_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha1_F0 z hz)
    have h2 : ¬ ∃ z ∈ Y_C, e2_of y = a2_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha2_F0 z hz)
    have h3 : ¬ ∃ z ∈ Y_C, e2_of y = e1_of z := fun ⟨z, hz, heq⟩ => by
      obtain ⟨hyz, hw⟩ := hpair_eq_y y (hYC_sub hy) _ (hspec y hy).2.2.2.2.2.1 z (hYC_sub hz) _ (hspec z hz).2.2.2.2.1 heq
      subst hyz; exact (hspec y hy).2.2.2.2.2.2.1 hw.symm
    have h4 : ∃ z ∈ Y_C, e2_of y = e2_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
    exact hc2_eq _ _ _ _ ((hpair_eq_y h4.choose (hYC_sub h4.choose_spec.1) _ (hspec _ h4.choose_spec.1).2.2.2.2.2.1
      y (hYC_sub hy) _ (hspec y hy).2.2.2.2.2.1 h4.choose_spec.2.symm).1)
  have hd1_req : ∀ p (hp : p ∈ P_req), d1 (ereq_of p) = c1_of p.2 (hP_sub p hp).2.1 := fun p hp => by
    have hp1C := hYC_sub (hP_sub p hp).1
    have h1 : ¬ ∃ z ∈ Y_C, ereq_of p = a1_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 p.1 hp1C _ (heq ▸ ha1_F0 z hz)
    have h2 : ¬ ∃ z ∈ Y_C, ereq_of p = a2_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 p.1 hp1C _ (heq ▸ ha2_F0 z hz)
    have h3 : ¬ ∃ z ∈ Y_C, ereq_of p = e1_of z := fun ⟨z, hz, heq⟩ => by
      obtain ⟨hyz, hw⟩ := hpair_eq_y p.1 hp1C _ (hwreq_ok p hp).1 z (hYC_sub hz) _ (hspec z hz).2.2.2.2.1 heq
      rw [← hyz] at hw; exact (hwreq_ok p hp).2.2.2.1 hw
    have h4 : ¬ ∃ z ∈ Y_C, ereq_of p = e2_of z := fun ⟨z, hz, heq⟩ => by
      obtain ⟨hyz, hw⟩ := hpair_eq_y p.1 hp1C _ (hwreq_ok p hp).1 z (hYC_sub hz) _ (hspec z hz).2.2.2.2.2.1 heq
      rw [← hyz] at hw; exact (hwreq_ok p hp).2.2.2.2.1 hw
    have h5 : ∃ q ∈ P_req, ereq_of p = ereq_of q := ⟨p, hp, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
    have hq_eq : h5.choose = p := by
      have hqP := h5.choose_spec.1
      obtain ⟨hq1, hqw⟩ := hpair_eq_y p.1 hp1C _ (hwreq_ok p hp).1 h5.choose.1 (hYC_sub (hP_sub _ hqP).1) _ (hwreq_ok _ hqP).1 h5.choose_spec.2
      by_contra hne; exact hwreq_row _ hqP p hp hne hq1.symm hqw.symm
    exact hc1_eq _ _ _ _ (congrArg Prod.snd hq_eq)
  have hd1_prop : ∀ a ∈ F_init, ∀ c ∈ F_init, a ≠ c → (a ∩ c).Nonempty → d1 a ≠ d1 c := by
    intro a ha c hc hne hmeet heq
    have hv := congrArg Fin.val heq
    have hcl : ∀ x ∈ F_init,
        (∃ y ∈ Y_C, x = a1_of y) ∨ (∃ y ∈ Y_C, x = a2_of y) ∨
        (∃ y ∈ Y_C, x = e1_of y) ∨ (∃ y ∈ Y_C, x = e2_of y) ∨
        (∃ p ∈ P_req, x = ereq_of p) ∨
        (x ∈ F0 ∧ (d1 x).val < q0) := by
      intro x hx
      by_cases h1 : ∃ y ∈ Y_C, x = a1_of y; · exact Or.inl h1
      by_cases h2 : ∃ y ∈ Y_C, x = a2_of y; · exact Or.inr (Or.inl h2)
      by_cases h3 : ∃ y ∈ Y_C, x = e1_of y; · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : ∃ y ∈ Y_C, x = e2_of y; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      by_cases h5 : ∃ p ∈ P_req, x = ereq_of p; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · rcases Finset.mem_union.mp hx with hF0M | hE
        · exact (Finset.mem_sdiff.mp hF0M).1
        · rcases Finset.mem_union.mp hE with h12 | hreq
          · rcases Finset.mem_union.mp h12 with h1' | h2'
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1'; exact (h3 ⟨y, hy, rfl⟩).elim
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2'; exact (h4 ⟨y, hy, rfl⟩).elim
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hreq; exact (h5 ⟨p, hp, rfl⟩).elim
      · dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5]; exact (d0 x).isLt
    have hc1_inj : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), (c1_of y₁ h1).val = (c1_of y₂ h2).val → y₁ = y₂ := by
      intro y₁ h1 y₂ h2 h; dsimp only [c1_of] at h
      have hv' : (eYC ⟨y₁, h1⟩).val = (eYC ⟨y₂, h2⟩).val := by omega
      exact congrArg Subtype.val (eYC.injective (Fin.ext hv'))
    have hc2_inj : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), (c2_of y₁ h1).val = (c2_of y₂ h2).val → y₁ = y₂ := by
      intro y₁ h1 y₂ h2 h; dsimp only [c2_of] at h
      have hv' : (eYC ⟨y₁, h1⟩).val = (eYC ⟨y₂, h2⟩).val := by omega
      exact congrArg Subtype.val (eYC.injective (Fin.ext hv'))
    have hmeet_pair_F0 : ∀ (y : Fin n) (hy : y ∈ C0) (w : Fin n) (b : Finset (Fin n)),
        b ∈ F0 → w ∉ b → ¬ (({y, w} : Finset (Fin n)) ∩ b).Nonempty := by
      intro y hy w b hb hwb ⟨z, hz⟩
      obtain ⟨hz1, hzb⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hb).2 hzb hy
      · exact hwb hzb
    have hmeet_pairs : ∀ (y₁ : Fin n) (hy₁ : y₁ ∈ C0) (w₁ : Fin n) (hw₁ : w₁ ∈ U0)
        (y₂ : Fin n) (hy₂ : y₂ ∈ C0) (w₂ : Fin n) (hw₂ : w₂ ∈ U0),
        y₁ ≠ y₂ → w₁ ≠ w₂ → ¬ (({y₁, w₁} : Finset (Fin n)) ∩ {y₂, w₂}).Nonempty := by
      intro y₁ hy₁ w₁ hw₁ y₂ hy₂ w₂ hw₂ hyne hwne ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hyne h
      · exact (Finset.mem_sdiff.mp hw₂).2 (h ▸ hy₁)
      · exact (Finset.mem_sdiff.mp hw₁).2 (h.symm ▸ hy₂)
      · exact hwne h
    rcases hcl a ha with ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨haF0, haq⟩ <;>
    rcases hcl c hc with ⟨y₂, hy₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | ⟨p₂, hp₂, rfl⟩ | ⟨hcF0, hcq⟩
    all_goals try (rw [hd1_a1 y₁ hy₁] at hv)
    all_goals try (rw [hd1_a2 y₁ hy₁] at hv)
    all_goals try (rw [hd1_e1 y₁ hy₁] at hv)
    all_goals try (rw [hd1_e2 y₁ hy₁] at hv)
    all_goals try (rw [hd1_req p₁ hp₁] at hv)
    all_goals try (rw [hd1_a1 y₂ hy₂] at hv)
    all_goals try (rw [hd1_a2 y₂ hy₂] at hv)
    all_goals try (rw [hd1_e1 y₂ hy₂] at hv)
    all_goals try (rw [hd1_e2 y₂ hy₂] at hv)
    all_goals try (rw [hd1_req p₂ hp₂] at hv)
    all_goals try (dsimp only [c1_of, c2_of] at hv; omega)
    -- Remaining same-color pairs:
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w1_of y₁) (a1_of y₁) (ha1_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.1 (by rwa [Finset.inter_comm])
    · have := hc1_inj y₁ hy₁ p₂.2 (hP_sub p₂ hp₂).2.1 hv; subst this
      exact hmeet_pair_F0 p₂.1 (hYC_sub (hP_sub p₂ hp₂).1) (w_req p₂) (a1_of p₂.2) (ha1_F0 _ (hP_sub p₂ hp₂).2.1) (hwreq_ok p₂ hp₂).2.1 (by rwa [Finset.inter_comm])
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w2_of y₁) (a2_of y₁) (ha2_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.2.1 (by rwa [Finset.inter_comm])
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w1_of y₁) (a1_of y₁) (ha1_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.1 hmeet
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc1_inj y₁ hy₁ p₂.2 (hP_sub p₂ hp₂).2.1 hv; subst this
      exact hmeet_pairs p₂.2 (hYC_sub (hP_sub p₂ hp₂).2.1) (w1_of p₂.2) (hspec _ (hP_sub p₂ hp₂).2.1).2.2.2.2.1
        p₂.1 (hYC_sub (hP_sub p₂ hp₂).1) (w_req p₂) (hwreq_ok p₂ hp₂).1 (hP_sub p₂ hp₂).2.2.symm (hwreq_ok p₂ hp₂).2.2.1.symm hmeet
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w2_of y₁) (a2_of y₁) (ha2_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.2.1 hmeet
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc1_inj p₁.2 (hP_sub p₁ hp₁).2.1 y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 p₁.1 (hYC_sub (hP_sub p₁ hp₁).1) (w_req p₁) (a1_of p₁.2) (ha1_F0 _ (hP_sub p₁ hp₁).2.1) (hwreq_ok p₁ hp₁).2.1 hmeet
    · have := hc1_inj p₁.2 (hP_sub p₁ hp₁).2.1 y₂ hy₂ hv; subst this
      exact hmeet_pairs p₁.1 (hYC_sub (hP_sub p₁ hp₁).1) (w_req p₁) (hwreq_ok p₁ hp₁).1
        p₁.2 (hYC_sub (hP_sub p₁ hp₁).2.1) (w1_of p₁.2) (hspec _ (hP_sub p₁ hp₁).2.1).2.2.2.2.1
        (hP_sub p₁ hp₁).2.2 (hwreq_ok p₁ hp₁).2.2.1 hmeet
    · have hp2eq : p₁.2 = p₂.2 := hc1_inj p₁.2 (hP_sub p₁ hp₁).2.1 p₂.2 (hP_sub p₂ hp₂).2.1 hv
      have hpne : p₁ ≠ p₂ := fun h => hne (congrArg ereq_of h)
      have hp1ne : p₁.1 ≠ p₂.1 := fun h1 => hpne (Prod.ext h1 hp2eq)
      exact hmeet_pairs p₁.1 (hYC_sub (hP_sub p₁ hp₁).1) (w_req p₁) (hwreq_ok p₁ hp₁).1
        p₂.1 (hYC_sub (hP_sub p₂ hp₂).1) (w_req p₂) (hwreq_ok p₂ hp₂).1 hp1ne (hwreq_col p₁ hp₁ p₂ hp₂ hpne hp2eq) hmeet
    · -- Both in F0 \ (a1 ∪ a2)
      have hna : (¬ ∃ y ∈ Y_C, a = a1_of y) ∧ (¬ ∃ y ∈ Y_C, a = a2_of y) ∧ (¬ ∃ y ∈ Y_C, a = e1_of y) ∧
          (¬ ∃ y ∈ Y_C, a = e2_of y) ∧ (¬ ∃ p ∈ P_req, a = ereq_of p) := by
        refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨p, hp, h⟩ => ?_⟩
        · rw [h, hd1_a1 y hy] at haq; dsimp only [c1_of] at haq; omega
        · rw [h, hd1_a2 y hy] at haq; dsimp only [c2_of] at haq; omega
        · rw [h, hd1_e1 y hy] at haq; dsimp only [c1_of] at haq; omega
        · rw [h, hd1_e2 y hy] at haq; dsimp only [c2_of] at haq; omega
        · rw [h, hd1_req p hp] at haq; dsimp only [c1_of] at haq; omega
      have hnc : (¬ ∃ y ∈ Y_C, c = a1_of y) ∧ (¬ ∃ y ∈ Y_C, c = a2_of y) ∧ (¬ ∃ y ∈ Y_C, c = e1_of y) ∧
          (¬ ∃ y ∈ Y_C, c = e2_of y) ∧ (¬ ∃ p ∈ P_req, c = ereq_of p) := by
        refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨p, hp, h⟩ => ?_⟩
        · rw [h, hd1_a1 y hy] at hcq; dsimp only [c1_of] at hcq; omega
        · rw [h, hd1_a2 y hy] at hcq; dsimp only [c2_of] at hcq; omega
        · rw [h, hd1_e1 y hy] at hcq; dsimp only [c1_of] at hcq; omega
        · rw [h, hd1_e2 y hy] at hcq; dsimp only [c2_of] at hcq; omega
        · rw [h, hd1_req p hp] at hcq; dsimp only [c1_of] at hcq; omega
      dsimp only [d1] at hv
      rw [dif_neg hna.1, dif_neg hna.2.1, dif_neg hna.2.2.1, dif_neg hna.2.2.2.1, dif_neg hna.2.2.2.2,
          dif_neg hnc.1, dif_neg hnc.2.1, dif_neg hnc.2.2.1, dif_neg hnc.2.2.2.1, dif_neg hnc.2.2.2.2] at hv
      exact hd0 a haF0 c hcF0 hne hmeet (Fin.ext hv)
  -- Step 4: Greedily extend d1 from F_init to all of F \ M!
  have hdeg_extra : ∀ e ∈ (F \ M) \ F_init, ((F \ M).filter (fun a => a ≠ e ∧ (e ∩ a).Nonempty)).card < n - 1 := by
    intro e he
    obtain ⟨heFM, he_notI⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heF, he_notM⟩ := Finset.mem_sdiff.mp heFM
    have he_notF0 : e ∉ F0 := fun h0 => he_notI (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, he_notM⟩))
    have he_hitC0 : ¬ Disjoint e C0 := fun hd => he_notF0 (Finset.mem_filter.mpr ⟨heF, hd⟩)
    rw [Finset.not_disjoint_iff] at he_hitC0
    obtain ⟨y, hye, hyC⟩ := he_hitC0
    have hyU := (Finset.mem_filter.mp hyC).1
    have hyhit := (Finset.mem_filter.mp hyC).2.1
    have hyT := (Finset.mem_filter.mp hyC).2.2
    have he2U : (e ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT e (Finset.mem_filter.mpr ⟨heF, hye⟩)
    have he_disjB : Disjoint e B := Finset.disjoint_left.mpr fun x hxe hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxB⟩⟩⟩⟩
      omega
    have he2 : e.card = 2 := by
      have h1 : (e ∩ B).card + (e ∩ U).card = e.card := block_inter_B_add_inter_U B e
      have h0 : (e ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp he_disjB); omega
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (show 0 < (e.erase y).card by rw [Finset.card_erase_of_mem hye]; omega)
    obtain ⟨hwy, hwe⟩ := Finset.mem_erase.mp hw_er
    have hwU : w ∈ U := mem_U_iff.mpr (Finset.disjoint_left.mp he_disjB hwe)
    have he_eq : e = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ e := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hye; exact hwe
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    have hsub : (F \ M).filter (fun a => a ≠ e ∧ (e ∩ a).Nonempty) ⊆
        ((F \ M).filter (fun a => y ∈ a)).erase e ∪ ((F \ M).filter (fun a => w ∈ a)).erase e := by
      intro a ha; obtain ⟨haFM, hane, ⟨z, hz⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hze, hza⟩ := Finset.mem_inter.mp hz; rw [he_eq] at hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hane, Finset.mem_filter.mpr ⟨haFM, hza⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hane, Finset.mem_filter.mpr ⟨haFM, hza⟩⟩)
    have hRy_le : ((F \ M).filter (fun a => y ∈ a)).card ≤ U.card - 2 := by
      obtain ⟨m0, hmM, hym⟩ := mem_Vcov_iff.mp (hC0_cov hyC)
      have hmT : m0 ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
      have hs : (F \ M).filter (fun a => y ∈ a) ⊆ (T_of F y).erase m0 := fun a ha => by
        obtain ⟨haFM, hya⟩ := Finset.mem_filter.mp ha; obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
        exact Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩
      have h1 := Finset.card_le_card hs; have h2 := Finset.card_erase_add_one hmT
      change (T_of F y).card = U.card - 1 at hyT; omega
    have hRw_le : ((F \ M).filter (fun a => w ∈ a)).card ≤ U.card - 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (deg_LU_u_le hlin hcov hwU)
    have he_in_y : e ∈ (F \ M).filter (fun a => y ∈ a) := Finset.mem_filter.mpr ⟨heFM, hye⟩
    have he_in_w : e ∈ (F \ M).filter (fun a => w ∈ a) := Finset.mem_filter.mpr ⟨heFM, hwe⟩
    have h1 := Finset.card_erase_add_one he_in_y; have h2 := Finset.card_erase_add_one he_in_w
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  let es := ((F \ M) \ F_init).toList
  have hes_eq : F_init ∪ es.toFinset = F \ M := by
    ext a; simp only [Finset.mem_union, List.mem_toFinset, es, Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun h1 => Finset.mem_sdiff.mp (hFinit_sub h1)) (fun h2 => h2.1),
      fun h => by by_cases hi : a ∈ F_init; exact Or.inl hi; exact Or.inr ⟨h, hi⟩⟩
  have hdeg_es : ∀ e ∈ es, (((F_init ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1 := by
    intro e he
    have he' : e ∈ (F \ M) \ F_init := Finset.mem_toList.mp he
    rw [hes_eq]
    have hsub : ((F \ M).erase e).filter (fun a => (a ∩ e).Nonempty) ⊆
        (F \ M).filter (fun a => a ≠ e ∧ (e ∩ a).Nonempty) := fun a ha => by
      obtain ⟨haer, hmeet⟩ := Finset.mem_filter.mp ha
      obtain ⟨hane, haFM⟩ := Finset.mem_erase.mp haer
      exact Finset.mem_filter.mpr ⟨haFM, hane, by rwa [Finset.inter_comm]⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg_extra e he')
  obtain ⟨d, hd_agree, hd_prop_u⟩ := greedy_color_extra_blocks F_init d1 hd1_prop es
    (Finset.nodup_toList _) (fun e he => (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).2) hdeg_es
  have hd_prop : ∀ a ∈ F \ M, ∀ c ∈ F \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
    rw [← hes_eq]; exact hd_prop_u
  refine ⟨d, hd_prop, ?_, ?_⟩
  · intro y hy
    have ha1_in : a1_of y ∈ F_init := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha1_F0 y hy, ha1_notM y hy⟩)
    have ha2_in : a2_of y ∈ F_init := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha2_F0 y hy, ha2_notM y hy⟩)
    have he1_in : e1_of y ∈ F_init := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
    have he2_in : e2_of y ∈ F_init := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
    refine ⟨c1_of y hy, c2_of y hy, fun heq => by have := congrArg Fin.val heq; dsimp only [c1_of, c2_of] at this; omega, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a1_of y, Finset.mem_filter.mpr ⟨hFinit_sub ha1_in, (Finset.mem_filter.mp (hspec y hy).1).2⟩, (hd_agree _ ha1_in).trans (hd1_a1 y hy)⟩
    · exact Finset.mem_image.mpr ⟨e1_of y, Finset.mem_filter.mpr ⟨hFinit_sub he1_in, Finset.mem_insert_self _ _⟩, (hd_agree _ he1_in).trans (hd1_e1 y hy)⟩
    · exact Finset.mem_image.mpr ⟨a2_of y, Finset.mem_filter.mpr ⟨hFinit_sub ha2_in, (Finset.mem_filter.mp (hspec y hy).2.1).2⟩, (hd_agree _ ha2_in).trans (hd1_a2 y hy)⟩
    · exact Finset.mem_image.mpr ⟨e2_of y, Finset.mem_filter.mpr ⟨hFinit_sub he2_in, Finset.mem_insert_self _ _⟩, (hd_agree _ he2_in).trans (hd1_e2 y hy)⟩
  · intro p hp
    have hp2Y := (hP_sub p hp).2.1
    have ha1_in : a1_of p.2 ∈ F_init := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha1_F0 p.2 hp2Y, ha1_notM p.2 hp2Y⟩)
    have her_in : ereq_of p ∈ F_init := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    exact ⟨c1_of p.2 hp2Y,
      Finset.mem_image.mpr ⟨a1_of p.2, Finset.mem_filter.mpr ⟨hFinit_sub ha1_in, (Finset.mem_filter.mp (hspec p.2 hp2Y).1).2⟩, (hd_agree _ ha1_in).trans (hd1_a1 p.2 hp2Y)⟩,
      Finset.mem_image.mpr ⟨ereq_of p, Finset.mem_filter.mpr ⟨hFinit_sub her_in, Finset.mem_insert_self _ _⟩, (hd_agree _ her_in).trans (hd1_req p hp)⟩⟩

end E19H2R1H1

open Finset E19PairwiseBCollision E19H2R1H1 in
open scoped Classical in
private lemma l1_m_bounds {u c0 d0 m : ℕ}
    (hu92 : 92 ≤ u) (hc55 : 55 ≤ c0) (hcd : c0 ≤ d0) (hdu : d0 ≤ u)
    (h5c : 5 * c0 ≤ 3 * u + 1) (hquad : (m - 1) * (m + 4) < c0) :
    2 * m - 1 ≤ (u - c0 + 1) / 2 ∧ 2 * m + 4 ≤ d0 ∧ m + 6 ≤ u := by
  have h1 : 2 * m - 1 ≤ (u - c0 + 1) / 2 := by
    by_cases hm9 : m ≤ 9
    · omega
    · have hm2 : m * m ≤ (m - 1) * (m + 4) := by
        have hsub : m = (m - 1) + 1 := by omega
        have hcalc : m * m + 4 ≤ (m - 1) * (m + 4) := by
          calc m * m + 4 = ((m - 1) + 1) * ((m - 1) + 1) + 4 := by rw [← hsub]
            _ = (m - 1) * (m - 1) + 2 * (m - 1) + 5 := by ring
            _ ≤ (m - 1) * (m - 1) + 5 * (m - 1) := by omega
            _ = (m - 1) * ((m - 1) + 5) := by ring
            _ = (m - 1) * (m + 4) := by congr 1; omega
        omega
      have h16m2 : (4 * m) * (4 * m) < 16 * c0 := by
        have hlt : 16 * (m * m) < 16 * c0 := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hm2 hquad) (by omega)
        calc (4 * m) * (4 * m) = 16 * (m * m) := by ring
          _ < 16 * c0 := hlt
      have hU0_sq : 16 * c0 ≤ (u - c0) * (u - c0) := by
        have hlin : 16 * c0 ≤ 25 * (u - c0) := by omega
        have hsq : 25 * (u - c0) ≤ (u - c0) * (u - c0) := Nat.mul_le_mul_right (u - c0) (by omega)
        omega
      have h4m_lt : 4 * m < u - c0 := by
        by_contra hge; push Not at hge
        have := Nat.mul_le_mul hge hge; omega
      omega
  have h2 : 2 * m + 4 ≤ d0 := by
    by_cases hm8 : m ≤ 8
    · omega
    · have h3 : 3 * (m + 4) ≤ (m - 1) * (m + 4) := Nat.mul_le_mul_right (m + 4) (by omega)
      omega
  exact ⟨h1, h2, by omega⟩

open Finset E19PairwiseBCollision E19H2R1H1 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
private lemma kinf_galvin_step {n : ℕ}
    (B U D0 C0 B01 W1 Y_C X_C : Finset (Fin n))
    (G M_C M_D M_1 G'' : Finset (Fin n × Fin n))
    (φ : Fin n → Fin n) (X Y : ℕ → Finset (Fin n)) (m : ℕ)
    (c'' : Fin n × Fin n → Fin (B.card - 2))
    (R : Fin n → Finset (Finset (Fin n))) (d : Finset (Fin n) → Fin (n - 1))
    (Tcard : Fin n → ℕ)
    (hn : 2 ≤ n) (hUn : U.card + B.card = n) (hub : U.card ≤ B.card)
    (hm_ge4 : 4 ≤ m) (hm_U : m + 6 ≤ U.card)
    (hG_sub : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ U)
    (hMC_eq : M_C = C0.image (fun y => (φ y, y)))
    (hMD_eq : M_D = (D0 \ C0).image (fun y => (φ y, y)))
    (hMC_disj_MD : Disjoint M_C M_D)
    (hM1_disj_Mtop : Disjoint M_1 (M_C ∪ M_D))
    (hG''_eq : G'' = (G \ (M_C ∪ M_D)) \ M_1)
    (hM1_col_DW : ∀ e ∈ M_1, e.2 ∈ D0 ∨ e.2 ∈ W1)
    (hMtop_row_le1 : ∀ e ∈ M_C ∪ M_D, ∀ f ∈ M_C ∪ M_D, e.1 = f.1 → e = f)
    (hMtop_col_le1 : ∀ e ∈ M_C ∪ M_D, ∀ f ∈ M_C ∪ M_D, e.2 = f.2 → e = f)
    (hM1_row_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.1 = f.1 → e = f)
    (hM1_col_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.2 = f.2 → e = f)
    (hYC_eq : Y_C = C0.filter (fun y => φ y ∉ B01))
    (hXC_eq : X_C = Y_C.image φ) (hXC_disj_B01 : Disjoint X_C B01)
    (_hX_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂))
    (hX_union : (Finset.range m).biUnion X = X_C)
    (hY_eq : ∀ r, Y r = Y_C.filter (fun y => φ y ∈ X r))
    (hc''_prop : ∀ e ∈ G'', ∀ f ∈ G'', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c'' e ≠ c'' f)
    (hc''_avoid : ∀ r < m, ∀ e ∈ G'', e.1 ∈ X r → (c'' e).val ≠ B.card - 3 - r)
    (hdb : ∀ x ∈ B, Tcard x ≤ 2)
    (hB01_T : ∀ x ∈ B01, Tcard x ≤ 1)
    (hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * Tcard x ≤ U.card)
    (hcol_G_le : ∀ y ∈ U, (G.filter (fun e => e.2 = y)).card ≤ B.card)
    (hRx_le : ∀ x ∈ B, (R x).card ≤ Tcard x)
    (hRy_le : ∀ y ∈ U,
      (y ∈ C0 → (R y).card ≤ U.card - 2) ∧
      (y ∈ D0 \ C0 → (R y).card ≤ U.card - 3) ∧
      (y ∈ W1 → (R y).card ≤ U.card - 2) ∧
      (R y).card ≤ U.card - 1)
    (hshared2 : ∀ y ∈ Y_C, ∃ c₁ c₂, c₁ ≠ c₂ ∧
      c₁ ∈ (R (φ y)).image d ∧ c₁ ∈ (R y).image d ∧
      c₂ ∈ (R (φ y)).image d ∧ c₂ ∈ (R y).image d)
    (hsharedZ : ∀ r < m - 2, ∀ e ∈ G'', e.2 ∈ (Finset.Ico (r + 2) m).biUnion Y →
      (c'' e).val = B.card - 3 - r →
      e.1 ∉ B01 ∧ ∃ c₁, c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d) :
    ∃ cG : Fin n × Fin n → Fin (n - 1),
      (∀ e ∈ G, cG e ∉ (R e.1).image d ∪ (R e.2).image d) ∧
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → cG e ≠ cG f) := by
  let Z (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion Y
  have hstage_ex : ∀ x ∈ X_C, ∃ j < m, x ∈ X j := fun x hx => by
    rw [← hX_union] at hx; obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx; exact ⟨j, Finset.mem_range.mp hj, hxj⟩
  let stage (x : Fin n) : ℕ := if h : x ∈ X_C then (hstage_ex x h).choose else 0
  have hstage_spec : ∀ x (hx : x ∈ X_C), stage x < m ∧ x ∈ X (stage x) := fun x hx => by
    dsimp only [stage]; rw [dif_pos hx]; exact (hstage_ex x hx).choose_spec
  have hG_part : ∀ e ∈ G, e ∈ M_C ∨ e ∈ M_D ∨ e ∈ M_1 ∨ e ∈ G'' := fun e heG => by
    by_cases htop : e ∈ M_C ∪ M_D
    · rcases Finset.mem_union.mp htop with hC | hD; exact Or.inl hC; exact Or.inr (Or.inl hD)
    · by_cases h1 : e ∈ M_1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (by rw [hG''_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, htop⟩, h1⟩)))
  let r₁ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_C then (if e.1 ∈ X_C then stage e.1 + 1 else 0)
    else if e ∈ M_D then 2 * B.card
    else if e ∈ M_1 then 2 * B.card + 1
    else (B.card - 2) - (c'' e).val
  let r₂ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_C then (if e.1 ∈ X_C ∧ 2 ≤ stage e.1 then 2 * (B.card - 2 - stage e.1) + 5 else 2 * B.card)
    else if e ∈ M_D then 0
    else if e ∈ M_1 then 2
    else 2 * (c'' e).val + 4
  have hr₁_MC : ∀ e ∈ M_C, r₁ e = if e.1 ∈ X_C then stage e.1 + 1 else 0 := fun e h => by dsimp only [r₁]; rw [if_pos h]
  have hr₁_MD : ∀ e ∈ M_D, r₁ e = 2 * B.card := fun e h => by
    dsimp only [r₁]; rw [if_neg (Finset.disjoint_right.mp hMC_disj_MD h), if_pos h]
  have hr₁_M1 : ∀ e ∈ M_1, r₁ e = 2 * B.card + 1 := fun e h => by
    have hnot : e ∉ M_C ∪ M_D := Finset.disjoint_left.mp hM1_disj_Mtop h
    rw [Finset.mem_union, not_or] at hnot
    dsimp only [r₁]; rw [if_neg hnot.1, if_neg hnot.2, if_pos h]
  have hr₁_G'' : ∀ e ∈ G'', r₁ e = (B.card - 2) - (c'' e).val := fun e h => by
    rw [hG''_eq] at h
    have hnot1 : e ∉ M_1 := (Finset.mem_sdiff.mp h).2
    have hnotT : e ∉ M_C ∪ M_D := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
    rw [Finset.mem_union, not_or] at hnotT
    dsimp only [r₁]; rw [if_neg hnotT.1, if_neg hnotT.2, if_neg hnot1]
  have hr₂_MC : ∀ e ∈ M_C, r₂ e = if e.1 ∈ X_C ∧ 2 ≤ stage e.1 then 2 * (B.card - 2 - stage e.1) + 5 else 2 * B.card := fun e h => by
    dsimp only [r₂]; rw [if_pos h]
  have hr₂_MD : ∀ e ∈ M_D, r₂ e = 0 := fun e h => by
    dsimp only [r₂]; rw [if_neg (Finset.disjoint_right.mp hMC_disj_MD h), if_pos h]
  have hr₂_M1 : ∀ e ∈ M_1, r₂ e = 2 := fun e h => by
    have hnot : e ∉ M_C ∪ M_D := Finset.disjoint_left.mp hM1_disj_Mtop h
    rw [Finset.mem_union, not_or] at hnot
    dsimp only [r₂]; rw [if_neg hnot.1, if_neg hnot.2, if_pos h]
  have hr₂_G'' : ∀ e ∈ G'', r₂ e = 2 * (c'' e).val + 4 := fun e h => by
    rw [hG''_eq] at h
    have hnot1 : e ∉ M_1 := (Finset.mem_sdiff.mp h).2
    have hnotT : e ∉ M_C ∪ M_D := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
    rw [Finset.mem_union, not_or] at hnotT
    dsimp only [r₂]; rw [if_neg hnotT.1, if_neg hnotT.2, if_neg hnot1]
  have hr₁_inj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f := by
    intro e he f hf hne h1 heq
    rcases hG_part e he with heC | heD | he1 | heG <;> rcases hG_part f hf with hfC | hfD | hf1 | hfG
    · exact hne (hMtop_row_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_left _ hfC) h1)
    · exact hne (hMtop_row_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_right _ hfD) h1)
    · rw [hr₁_MC e heC, hr₁_M1 f hf1] at heq; split_ifs at heq with hX
      have := (hstage_spec e.1 hX).1; omega
    · rw [hr₁_MC e heC, hr₁_G'' f hfG] at heq; split_ifs at heq with hX
      · obtain ⟨hs, hxs⟩ := hstage_spec e.1 hX
        have hlt := (c'' f).isLt; have hne_c := hc''_avoid (stage e.1) hs f hfG (h1 ▸ hxs); omega
      · have := (c'' f).isLt; omega
    · exact hne (hMtop_row_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_left _ hfC) h1)
    · exact hne (hMtop_row_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_right _ hfD) h1)
    · rw [hr₁_MD e heD, hr₁_M1 f hf1] at heq; omega
    · rw [hr₁_MD e heD, hr₁_G'' f hfG] at heq; have := (c'' f).isLt; omega
    · rw [hr₁_M1 e he1, hr₁_MC f hfC] at heq; split_ifs at heq with hX
      have := (hstage_spec f.1 hX).1; omega
    · rw [hr₁_M1 e he1, hr₁_MD f hfD] at heq; omega
    · exact hne (hM1_row_le1 e he1 f hf1 h1)
    · rw [hr₁_M1 e he1, hr₁_G'' f hfG] at heq; have := (c'' f).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_MC f hfC] at heq; split_ifs at heq with hX
      · obtain ⟨hs, hxs⟩ := hstage_spec f.1 hX
        have hlt := (c'' e).isLt; have hne_c := hc''_avoid (stage f.1) hs e heG (h1.symm ▸ hxs); omega
      · have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_MD f hfD] at heq; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_M1 f hf1] at heq; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_G'' f hfG] at heq; have := (c'' e).isLt; have := (c'' f).isLt
      exact hc''_prop e heG f hfG hne (Or.inl h1) (Fin.ext (by omega))
  have hr₂_inj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f := by
    intro e he f hf hne h2 heq
    rcases hG_part e he with heC | heD | he1 | heG <;> rcases hG_part f hf with hfC | hfD | hf1 | hfG
    · exact hne (hMtop_col_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_left _ hfC) h2)
    · exact hne (hMtop_col_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_right _ hfD) h2)
    · rw [hr₂_MC e heC, hr₂_M1 f hf1] at heq; split_ifs at heq with hX
      · have := (hstage_spec e.1 hX.1).1; omega
      · omega
    · rw [hr₂_MC e heC, hr₂_G'' f hfG] at heq; split_ifs at heq with hX
      · omega
      · have := (c'' f).isLt; omega
    · exact hne (hMtop_col_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_left _ hfC) h2)
    · exact hne (hMtop_col_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_right _ hfD) h2)
    · rw [hr₂_MD e heD, hr₂_M1 f hf1] at heq; omega
    · rw [hr₂_MD e heD, hr₂_G'' f hfG] at heq; omega
    · rw [hr₂_M1 e he1, hr₂_MC f hfC] at heq; split_ifs at heq with hX
      · have := (hstage_spec f.1 hX.1).1; omega
      · omega
    · rw [hr₂_M1 e he1, hr₂_MD f hfD] at heq; omega
    · exact hne (hM1_col_le1 e he1 f hf1 h2)
    · rw [hr₂_M1 e he1, hr₂_G'' f hfG] at heq; omega
    · rw [hr₂_G'' e heG, hr₂_MC f hfC] at heq; split_ifs at heq with hX
      · omega
      · have := (c'' e).isLt; omega
    · rw [hr₂_G'' e heG, hr₂_MD f hfD] at heq; omega
    · rw [hr₂_G'' e heG, hr₂_M1 f hf1] at heq; omega
    · rw [hr₂_G'' e heG, hr₂_G'' f hfG] at heq
      exact hc''_prop e heG f hfG hne (Or.inr h2) (Fin.ext (by omega))
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) := Finset.univ \ ((R e.1).image d ∪ (R e.2).image d)
  have hlists_ge : ∀ e ∈ G, (n - 1) - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le ((R e.1).image d) ((R e.2).image d)
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hlists_shared1 : ∀ e ∈ G,
      (∃ c₁, c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d) →
      (n - 1) + 1 - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _ ⟨c₁, hc11, hc12⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_add_card_inter ((R e.1).image d) ((R e.2).image d)
    have hi : 1 ≤ (((R e.1).image d) ∩ ((R e.2).image d)).card := Finset.card_pos.mpr ⟨c₁, Finset.mem_inter.mpr ⟨hc11, hc12⟩⟩
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hlists_shared2 : ∀ e ∈ G,
      (∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d ∧
        c₂ ∈ (R e.1).image d ∧ c₂ ∈ (R e.2).image d) →
      (n - 1) + 2 - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _ ⟨c₁, c₂, hne, hc11, hc12, hc21, hc22⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_add_card_inter ((R e.1).image d) ((R e.2).image d)
    have hsub : ({c₁, c₂} : Finset (Fin (n - 1))) ⊆ ((R e.1).image d) ∩ ((R e.2).image d) := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hc11, hc12⟩; exact Finset.mem_inter.mpr ⟨hc21, hc22⟩
    have hi : 2 ≤ (((R e.1).image d) ∩ ((R e.2).image d)).card :=
      (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hout_split : ∀ e ∈ G,
      (G.filter (directs₂ r₁ r₂ e)).card ≤
      (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card +
      (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card := by
    intro e _
    have hsub : G.filter (directs₂ r₁ r₂ e) ⊆
        G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ∪ G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) := by
      intro f hf; obtain ⟨hfG, hd⟩ := Finset.mem_filter.mp hf
      rcases hd with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hout_lt : ∀ e ∈ G, (G.filter (directs₂ r₁ r₂ e)).card < (lists e).card := by
    intro e heG
    obtain ⟨hxB, hyU⟩ := hG_sub e heG
    have hRx := hRx_le e.1 hxB; have hdbx := hdb e.1 hxB
    have ⟨hRyC, hRyDC, hRyW1, hRyAll⟩ := hRy_le e.2 hyU
    have hsplit := hout_split e heG
    rcases hG_part e heG with heC | heD | he1 | heG''
    · -- Case 1: e ∈ M_C
      obtain ⟨y, hyC, heq⟩ := Finset.mem_image.mp (hMC_eq ▸ heC)
      have he1 : e.1 = φ y := congrArg Prod.fst heq.symm
      have he2 : e.2 = y := congrArg Prod.snd heq.symm
      have hRy := hRyC (he2 ▸ hyC)
      by_cases hxXC : e.1 ∈ X_C
      · set j := stage e.1
        have hj_lt : j < m := (hstage_spec e.1 hxXC).1
        have hxB01 : e.1 ∉ B01 := Finset.disjoint_left.mp hXC_disj_B01 hxXC
        have hyYC : y ∈ Y_C := by rw [hYC_eq]; exact Finset.mem_filter.mpr ⟨hyC, he1 ▸ hxB01⟩
        have hsh := hshared2 y hyYC; rw [← he1, ← he2] at hsh
        have hL := hlists_shared2 e heG hsh
        have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ j := by
          rw [hr₁_MC e heC, if_pos hxXC]
          let S := (G.filter (fun f => f.1 = e.1 ∧ r₁ f < j + 1)).image r₁
          have hcard : S.card = (G.filter (fun f => f.1 = e.1 ∧ r₁ f < j + 1)).card :=
            Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq' => by
              have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
              have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
              by_contra hne; exact hr₁_inj f₁ h1.1 f₂ h2.1 hne (h1.2.1.trans h2.2.1.symm) heq'
          have hsub : S ⊆ Finset.Ico 1 (j + 1) := fun t ht => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht
            obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
            rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
            · have := hMtop_row_le1 f (Finset.mem_union_left _ hfC) e (Finset.mem_union_left _ heC) hf1
              subst this; rw [hr₁_MC f hfC, if_pos hxXC] at hlt; omega
            · rw [hr₁_MD f hfD] at hlt; omega
            · rw [hr₁_M1 f hf1'] at hlt; omega
            · rw [hr₁_G'' f hfG'] at hlt ⊢; have := (c'' f).isLt; exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
          rw [← hcard]; exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        by_cases hj2 : 2 ≤ j
        · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - j := by
            rw [hr₂_MC e heC, if_pos ⟨hxXC, hj2⟩]
            change (G.filter (fun f => f.2 = e.2 ∧ r₂ f < 2 * (B.card - 2 - j) + 5)).card ≤ B.card - j
            have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < 2 * (B.card - 2 - j) + 5) ⊆
                M_1.filter (fun f => f.2 = e.2) ∪ G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j) := by
              intro f hf; obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
              rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
              · have := hMtop_col_le1 f (Finset.mem_union_left _ hfC) e (Finset.mem_union_left _ heC) hf2
                subst this; rw [hr₂_MC f hfC, if_pos ⟨hxXC, hj2⟩] at hlt; omega
              · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD)
                dsimp only at hf2; exact ((Finset.mem_sdiff.mp hz).2 (hf2 ▸ he2 ▸ hyC)).elim
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩)
              · rw [hr₂_G'' f hfG'] at hlt
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
            have hM1_le : (M_1.filter (fun f => f.2 = e.2)).card ≤ 1 :=
              Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
                hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
                  ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
            have hG''_le : (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j)).card ≤ B.card - 1 - j := by
              let S := (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j)).image (fun f => (c'' f).val)
              have hcard : S.card = (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j)).card :=
                Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq' => by
                  have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
                  have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
                  by_contra hne; exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inr (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq')
              rw [← hcard]
              have hI : S ⊆ Finset.range (B.card - 1 - j) := fun k hk => by
                obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
              exact (Finset.card_le_card hI).trans (by rw [Finset.card_range])
            have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
          omega
        · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - 1 := by
            have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆ (G.filter (fun f => f.2 = e.2)).erase e :=
              fun f hf => by
                obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
                exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h2⟩⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.2 = e.2))
            have hcol := hcol_G_le e.2 hyU; omega
          omega
      · -- e.1 ∉ X_C => e.1 ∈ B01!
        have hxB01 : e.1 ∈ B01 := by
          by_contra hnot
          have : e.1 ∈ X_C := by
            rw [hXC_eq, hYC_eq]; exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyC, he1 ▸ hnot⟩, he1.symm⟩
          exact hxXC this
        have hTx1 : Tcard e.1 ≤ 1 := hB01_T e.1 hxB01
        have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card = 0 := by
          rw [hr₁_MC e heC, if_neg hxXC]
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
        have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - 1 := by
          have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆ (G.filter (fun f => f.2 = e.2)).erase e :=
            fun f hf => by
              obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
              exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h2⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.2 = e.2))
          have hcol := hcol_G_le e.2 hyU; omega
        have hL := hlists_ge e heG; omega
    · -- Case 2: e ∈ M_D
      have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
        rw [hr₂_MD e heD]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ B.card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.1 = e.1))
        have hrow := hrow_G_bound e.1 hxB; omega
      obtain ⟨y, hyDC, heq⟩ := Finset.mem_image.mp (hMD_eq ▸ heD)
      have hRy := hRyDC ((congrArg Prod.snd heq.symm) ▸ hyDC); have hL := hlists_ge e heG; omega
    · -- Case 3: e ∈ M_1
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card + 2 * Tcard e.1 ≤ U.card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.1 = e.1))
        have hrow := hrow_G_bound e.1 hxB; omega
      have hL := hlists_ge e heG
      by_cases hyDC : e.2 ∈ D0 \ C0
      · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ 1 := by
          rw [hr₂_M1 e he1]
          have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < 2) ⊆ M_D.filter (fun f => f.2 = e.2) := by
            intro f hf; obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
            rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
            · rw [hr₂_MC f hfC] at hlt; split_ifs at hlt with hX
              · have := (hstage_spec f.1 hX.1).1; omega
              · omega
            · exact Finset.mem_filter.mpr ⟨hfD, h2⟩
            · rw [hr₂_M1 f hf1] at hlt; omega
            · rw [hr₂_G'' f hfG'] at hlt; omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_col_le1 f₁ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₁).1)
              f₂ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
        have hRy := hRyDC hyDC; omega
      · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
          rw [hr₂_M1 e he1]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfG ⟨h2, hlt⟩ => ?_)
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · rw [hr₂_MC f hfC] at hlt; split_ifs at hlt with hX
            · have := (hstage_spec f.1 hX.1).1; omega
            · omega
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD); exact hyDC (h2 ▸ hy)
          · rw [hr₂_M1 f hf1] at hlt; omega
          · rw [hr₂_G'' f hfG'] at hlt; omega
        have hRy : (R e.2).card ≤ U.card - 2 := by
          rcases hM1_col_DW e he1 with hyD | hyW
          · by_cases hyC : e.2 ∈ C0; exact hRyC hyC; exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
          · exact hRyW1 hyW
        omega
    · -- Case 4: e ∈ G''
      set t := (c'' e).val
      have ht_lt : t < B.card - 2 := (c'' e).isLt
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤
          if e.1 ∈ B01 then (B.card - 2) - t else (B.card - 3) - t := by
        rw [hr₁_G'' e heG'']
        change (G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t)).card ≤ _
        let S := (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).image (fun f => (c'' f).val)
        have hS_eq : S.card = (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).card :=
          Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => by
            have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
            have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
            by_contra hne; exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inl (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq)
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t) ⊆
            M_C.filter (fun f => f.1 = e.1) ∪ G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val) := by
          intro f hf; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
          rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfC, hf1⟩)
          · rw [hr₁_MD f hfD] at hlt; omega
          · rw [hr₁_M1 f hf1'] at hlt; omega
          · rw [hr₁_G'' f hfG'] at hlt; have := (c'' f).isLt
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf1, by omega⟩)
        have hMC_le : (M_C.filter (fun f => f.1 = e.1)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_row_le1 f₁ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₁).1)
              f₂ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases hxB01 : e.1 ∈ B01
        · rw [if_pos hxB01]
          have hS_le : S.card ≤ (B.card - 3) - t := by
            have hI : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, (c'' f).isLt⟩
            exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
          omega
        · rw [if_neg hxB01]
          by_cases hxXC : e.1 ∈ X_C
          · obtain ⟨hs, hxs⟩ := hstage_spec e.1 hxXC
            have ht_ne : t ≠ B.card - 3 - stage e.1 := hc''_avoid (stage e.1) hs e heG'' hxs
            by_cases hgt : B.card - 3 - stage e.1 < t
            · have hsub' : G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t) ⊆
                  G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val) := by
                intro f hf; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
                rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
                · rw [hr₁_MC f hfC, if_pos (hf1.symm ▸ hxXC), hf1] at hlt; omega
                · rw [hr₁_MD f hfD] at hlt; omega
                · rw [hr₁_M1 f hf1'] at hlt; omega
                · rw [hr₁_G'' f hfG'] at hlt; have := (c'' f).isLt
                  exact Finset.mem_filter.mpr ⟨hfG', hf1, by omega⟩
              have hS_le : S.card ≤ (B.card - 3) - t := by
                have hI : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
                  exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, (c'' f).isLt⟩
                exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
              have hle' := Finset.card_le_card hsub'; omega
            · have hS_le : S.card ≤ (B.card - 4) - t := by
                have hI : S ⊆ (Finset.Ico (t + 1) (B.card - 2)).erase (B.card - 3 - stage e.1) := fun k hk => by
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨hfG, hf1, _⟩ := Finset.mem_filter.mp hf
                  exact Finset.mem_erase.mpr ⟨hc''_avoid (stage e.1) hs f hfG (hf1 ▸ hxs), Finset.mem_Ico.mpr ⟨by omega, (c'' f).isLt⟩⟩
                have hmem : B.card - 3 - stage e.1 ∈ Finset.Ico (t + 1) (B.card - 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                have her := Finset.card_erase_add_one hmem; rw [Nat.card_Ico] at her
                have hleI := Finset.card_le_card hI; omega
              omega
          · have hMC0 : (M_C.filter (fun f => f.1 = e.1)).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfC hf1 => by
                obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp (hMC_eq ▸ hfC); dsimp only at hf1
                have : e.1 ∈ X_C := by
                  rw [hXC_eq, hYC_eq]; exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyC, hf1.symm ▸ hxB01⟩, hf1⟩
                exact hxXC this)
            have hS_le : S.card ≤ (B.card - 3) - t := by
              have hI : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
                obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, (c'' f).isLt⟩
              exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
            omega
      have hout2_G'' : (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).card ≤ t := by
        let S := (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).image (fun f => (c'' f).val)
        have hcard_eq : S.card = (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).card :=
          Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => by
            have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
            have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
            by_contra hne; exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inr (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq)
        rw [← hcard_eq]
        have hsub : S ⊆ Finset.range t := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      set r := (B.card - 3) - t
      by_cases hhit : r < m - 2 ∧ e.2 ∈ Z r
      · obtain ⟨hrm2, hyZr⟩ := hhit
        have hyC : e.2 ∈ C0 := by
          obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyZr
          rw [hY_eq j, hYC_eq] at hyj; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyj).1).1
        have hRy := hRyC hyC
        have hout2_sub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆
            (M_C.filter (fun f => f.2 = e.2) ∪ M_1.filter (fun f => f.2 = e.2)) ∪
            G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t) := by
          intro f hf; obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
          rw [hr₂_G'' e heG''] at hlt
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfC, hf2⟩))
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD)
            dsimp only at hf2; exact ((Finset.mem_sdiff.mp hz).2 (hf2 ▸ hyC)).elim
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩))
          · rw [hr₂_G'' f hfG'] at hlt; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
        have hMC_col : (M_C.filter (fun f => f.2 = e.2)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_col_le1 f₁ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₁).1)
              f₂ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hM1_col : (M_1.filter (fun f => f.2 = e.2)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hout2_le := ((Finset.card_le_card hout2_sub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add (Finset.card_union_le _ _) hout2_G'')
        obtain ⟨hx_notB01, hsh⟩ := hsharedZ r hrm2 e heG'' hyZr (by dsimp only [r]; omega)
        have hL := hlists_shared1 e heG hsh
        rw [if_neg hx_notB01] at hout1; omega
      · have hout2_sub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆
            (M_D.filter (fun f => f.2 = e.2) ∪ M_1.filter (fun f => f.2 = e.2)) ∪
            G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t) := by
          intro f hf; obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
          rw [hr₂_G'' e heG''] at hlt
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · rw [hr₂_MC f hfC] at hlt
            split_ifs at hlt with hX
            · obtain ⟨hs, hxs⟩ := hstage_spec f.1 hX.1
              obtain ⟨z, hzC, rfl⟩ := Finset.mem_image.mp (hMC_eq ▸ hfC)
              dsimp only at hf2 hX hlt hs hxs
              have hzYC : z ∈ Y_C := by rw [hYC_eq]; exact Finset.mem_filter.mpr ⟨hzC, Finset.disjoint_left.mp hXC_disj_B01 hX.1⟩
              have hzY : z ∈ Y (stage (φ z)) := by rw [hY_eq]; exact Finset.mem_filter.mpr ⟨hzYC, hxs⟩
              have hrm2 : r < m - 2 := by dsimp only [r]; omega
              have hzZr : e.2 ∈ Z r := hf2 ▸ Finset.mem_biUnion.mpr ⟨stage (φ z), Finset.mem_Ico.mpr ⟨by dsimp only [r]; omega, hs⟩, hzY⟩
              exact (hhit ⟨hrm2, hzZr⟩).elim
            · omega
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfD, hf2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩))
          · rw [hr₂_G'' f hfG'] at hlt; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
        have hMD_col_le : (M_D.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0 \ C0 then 1 else 0 := by
          by_cases h : e.2 ∈ D0 \ C0
          · rw [if_pos h]
            exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
              hMtop_col_le1 f₁ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₁).1)
                f₂ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₂).1)
                ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
          · rw [if_neg h]
            exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfD hf2 => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD); exact h (hf2 ▸ hy)))
        have hM1_col_le : (M_1.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0 ∨ e.2 ∈ W1 then 1 else 0 := by
          by_cases h : e.2 ∈ D0 ∨ e.2 ∈ W1
          · rw [if_pos h]
            exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
              hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
                ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
          · rw [if_neg h]
            exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf1 hf2 =>
              h (hf2 ▸ hM1_col_DW f hf1)))
        have hout2_le := ((Finset.card_le_card hout2_sub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add (Finset.card_union_le _ _) hout2_G'')
        have hL := hlists_ge e heG
        by_cases hxB01 : e.1 ∈ B01
        · have hTx1 : Tcard e.1 ≤ 1 := hB01_T e.1 hxB01
          rw [if_pos hxB01] at hout1
          by_cases hyDC : e.2 ∈ D0 \ C0
          · rw [if_pos hyDC] at hMD_col_le; rw [if_pos (Or.inl (Finset.mem_sdiff.mp hyDC).1)] at hM1_col_le
            have hRy := hRyDC hyDC; omega
          · rw [if_neg hyDC] at hMD_col_le
            by_cases hyDW : e.2 ∈ D0 ∨ e.2 ∈ W1
            · rw [if_pos hyDW] at hM1_col_le
              have hRy : (R e.2).card ≤ U.card - 2 := by
                rcases hyDW with hyD | hyW
                · by_cases hyC : e.2 ∈ C0; exact hRyC hyC; exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
                · exact hRyW1 hyW
              omega
            · rw [if_neg hyDW] at hM1_col_le; omega
        · rw [if_neg hxB01] at hout1
          by_cases hyDC : e.2 ∈ D0 \ C0
          · rw [if_pos hyDC] at hMD_col_le; rw [if_pos (Or.inl (Finset.mem_sdiff.mp hyDC).1)] at hM1_col_le
            have hRy := hRyDC hyDC; omega
          · rw [if_neg hyDC] at hMD_col_le
            by_cases hyDW : e.2 ∈ D0 ∨ e.2 ∈ W1
            · rw [if_pos hyDW] at hM1_col_le
              have hRy : (R e.2).card ≤ U.card - 2 := by
                rcases hyDW with hyD | hyW
                · by_cases hyC : e.2 ∈ C0; exact hRyC hyC; exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
                · exact hRyW1 hyW
              omega
            · rw [if_neg hyDW] at hM1_col_le; omega
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨cG, hcG_mem, hcG_prop⟩ := color_from_two_ranks G r₁ r₂ z0 hr₁_inj hr₂_inj lists hout_lt
  exact ⟨cG, fun e heG => (Finset.mem_sdiff.mp (hcG_mem e heG)).2, hcG_prop⟩

open Finset E19PairwiseBCollision E19H2R1H1 in
open scoped Classical in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n L
  dsimp only
  intro hn184 hsize hlin hcov _hcore
  rintro ⟨B, hB, h2B, hu92_raw, hdb_raw, _hbu, _hspan, _hLUge, hd6_raw, hc55_raw, h5c_raw, hw3_18_raw, hw4_18_raw, hw5_18_raw, hcgt_raw, _hnot⟩
  clear _hcore _hbu _hspan _hLUge _hnot
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  set D0 := D0_of F B
  set C0 := C0_of F B
  set B0 := B0_of F B
  set B2 := B2_of F B
  set B01 := B.filter (fun x => (T_of F x).card ≤ 1)
  set W1 := U.filter (fun y => hitB_of F B y = 1)
  let W (j : ℕ) : Finset (Fin n) := U.filter (fun y => j ≤ hitB_of F B y)
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hub : U.card ≤ B.card := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hT_raw : ∀ v : Fin n,
      (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (v ∈ ·)).card = (T_of F v).card :=
    fun v => congrArg Finset.card (Finset.filter_congr_decidable F _ _)
  have hhb_raw : ∀ y : Fin n,
      (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card = hitB_of F B y :=
    fun y => congrArg Finset.card (Finset.filter_congr_decidable F _ _)
  have hD0_fc : ((Finset.univ \ B).filter fun y =>
      (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card = 0) = D0 := by
    ext y; simp only [Finset.mem_filter, D0, D0_of, U_of, hhb_raw]
  have hC0_fc : (((Finset.univ \ B).filter fun y =>
      (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card = 0).filter
      fun y => (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (y ∈ ·)).card = (Finset.univ \ B).card - 1) = C0 := by
    ext y
    rw [Finset.mem_filter, Finset.mem_filter]
    change _ ↔ y ∈ (U_of B).filter _
    rw [Finset.mem_filter]
    simp only [U_of, hhb_raw, hT_raw, and_assoc]
  have hW_fc : ∀ k : ℕ, ((Finset.univ \ B).filter fun y =>
      k ≤ (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) = W k := fun k => by
    ext y; simp only [Finset.mem_filter, W, U, U_of, hhb_raw]
  have hB01_fc : (B.filter fun x =>
      (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (x ∈ ·)).card ≤ 1) = B01 := by
    ext x; simp only [Finset.mem_filter, B01, hT_raw]
  have hu92 : 92 ≤ U.card := hu92_raw
  have hdb : ∀ x ∈ B, (T_of F x).card ≤ 2 := fun x hx => by rw [← hT_raw x]; convert hdb_raw x hx
  have hC0_sub_D0 : C0 ⊆ D0 := fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
  have hD0_sub_U : D0 ⊆ U := Finset.filter_subset _ _
  have hC0_sub_U : C0 ⊆ U := hC0_sub_D0.trans hD0_sub_U
  have hB0_sub_B01 : B0 ⊆ B01 := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
  have hB01_sub_B : B01 ⊆ B := Finset.filter_subset _ _
  have hB0_sub_B : B0 ⊆ B := hB0_sub_B01.trans hB01_sub_B
  have hB2_eq_sdiff : B2 = B \ B01 := by
    ext x; simp only [B2, B2_of, B01, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxB, h2⟩; exact ⟨hxB, fun ⟨_, hle1⟩ => by omega⟩
    · rintro ⟨hxB, hnot⟩
      have hle2 := hdb x hxB
      have hgt1 : ¬ (T_of F x).card ≤ 1 := fun h => hnot ⟨hxB, h⟩
      exact ⟨hxB, by omega⟩
  have hd6 : D0.card + 6 ≤ U.card := by rw [← hD0_fc]; convert hd6_raw; all_goals rfl
  have hC0_ge55 : 55 ≤ C0.card := by rw [← hC0_fc]; convert hc55_raw
  have h5c' : 5 * C0.card ≤ 3 * U.card + 1 := by rw [← hC0_fc]; convert h5c_raw; all_goals rfl
  have hw3_18 : 18 ≤ (W 3).card := by rw [← hW_fc 3]; convert hw3_18_raw
  have hw4_18 : 18 ≤ (W 4).card := by rw [← hW_fc 4]; convert hw4_18_raw
  have hw5_18 : 18 ≤ (W 5).card := by rw [← hW_fc 5]; convert hw5_18_raw
  have hcgt' : B01.card + 3 * (B.card - U.card) + (W 3).card + (W 4).card + (W 5).card < C0.card := by
    rw [← hB01_fc, ← hC0_fc, ← hW_fc 3, ← hW_fc 4, ← hW_fc 5]; convert hcgt_raw; all_goals rfl
  have hC0_le_D0 : C0.card ≤ D0.card := Finset.card_le_card hC0_sub_D0
  have hD0_le_U : D0.card ≤ U.card := Finset.card_le_card hD0_sub_U
  have hB01_lt : B01.card < D0.card := by omega
  -- Step 1: Reserved matching M covering S_all!
  have hx2_ex : ∃ x ∈ B, 2 ≤ (T_of F x).card := by
    have hB2_pos : 0 < B2.card := by rw [hB2_eq_sdiff]; have := Finset.card_sdiff_add_card_eq_card hB01_sub_B; omega
    obtain ⟨x, hxB2⟩ := Finset.card_pos.mp hB2_pos
    exact ⟨x, (Finset.mem_filter.mp hxB2).1, by have := (Finset.mem_filter.mp hxB2).2; omega⟩
  have hres := exists_reserved_matching L B hB hlin hcov hdb hx2_ex
    (show 7 ≤ (U_of B).card by change 7 ≤ U.card; omega) hub
  have hcase1 : ∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧
      U.filter (fun y =>
        (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
        (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1)) ⊆ Vcov M := by
    rcases hres with h1 | ⟨_, _, _, hD0_B0, _⟩
    · exact h1
    · have hle : B0.card ≤ B01.card := Finset.card_le_card hB0_sub_B01
      change D0.card + 2 ≤ B0.card at hD0_B0; omega
  obtain ⟨M, hMF, hMpd, hMd, hScov⟩ := hcase1
  have hC0_cov : C0 ⊆ Vcov M := fun y hy => by
    obtain ⟨hyU, hy0, hyT⟩ := Finset.mem_filter.mp hy
    change (T_of F y).card = U.card - 1 at hyT
    exact hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, by omega⟩⟩)
  -- Step 2: Dynamic k and m via pair_count_gen!
  have hk_ex : ∃ k, 3 ≤ k ∧ (W k).card ≤ 2 * k - 1 := by
    refine ⟨B.card + 1, by omega, ?_⟩
    have hempty : W (B.card + 1) = ∅ := Finset.filter_eq_empty_iff.mpr fun y hyU hge => by
      have hcol := col_crossG_card hB hsize hlin hcov hyU
      change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol; omega
    rw [hempty, Finset.card_empty]; omega
  let k := Nat.find hk_ex
  have hk_spec : 3 ≤ k ∧ (W k).card ≤ 2 * k - 1 := Nat.find_spec hk_ex
  have hk_min : ∀ j, 3 ≤ j → j < k → 2 * j ≤ (W j).card := fun j hj3 hjk => by
    by_contra hlt
    exact Nat.find_min hk_ex hjk ⟨hj3, by omega⟩
  have hk_ge6 : 6 ≤ k := by
    by_contra hlt
    have : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with h3 | h4 | h5
    · rw [h3] at hk_spec; omega
    · rw [h4] at hk_spec; omega
    · rw [h5] at hk_spec; omega
  have hpc := pair_count_gen L B k hB hlin hdb hk_spec.1
  change 4 * (B.card - B01.card) + 2 * (k - 1) * (W k).card ≤
    4 * (U.card - D0.card) + 2 * (Finset.Ico 3 k).sum (fun j => (W j).card) +
    (W k).card * ((W k).card - 1) at hpc
  have hWk_quad : (W k).card * ((W k).card - 1) ≤ 2 * (k - 1) * (W k).card := by
    by_cases h0 : (W k).card = 0
    · rw [h0]; simp
    · calc (W k).card * ((W k).card - 1) ≤ (W k).card * (2 * (k - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (k - 1) * (W k).card := mul_comm _ _
  have hsum_ge_2XC : 2 * (C0.card - B01.card) ≤ (Finset.Ico 3 k).sum (fun j => (W j).card) := by omega
  let cap (r : ℕ) : ℕ := (B.card - U.card) + (W (r + 3)).card
  have hsum_Ico_eq : (Finset.Ico 3 k).sum (fun j => (W j).card) = (Finset.range (k - 3)).sum (fun r => (W (r + 3)).card) := by
    refine Finset.sum_bij (fun j _ => j - 3) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun j₁ h1 j₂ h2 heq => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
      (fun r hr => ⟨r + 3, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
      (fun j hj => by have := Finset.mem_Ico.mp hj; congr 2; omega)
  have hsum_cap_full : C0.card - B01.card ≤ (Finset.range (k - 3)).sum cap := by
    calc C0.card - B01.card ≤ (Finset.Ico 3 k).sum (fun j => (W j).card) := by omega
      _ = (Finset.range (k - 3)).sum (fun r => (W (r + 3)).card) := hsum_Ico_eq
      _ ≤ (Finset.range (k - 3)).sum cap := Finset.sum_le_sum fun r _ => by
        show (W (r + 3)).card ≤ (B.card - U.card) + (W (r + 3)).card; omega
  have hm_ex : ∃ m, m ≤ k - 3 ∧ C0.card - B01.card ≤ (Finset.range m).sum cap := ⟨k - 3, le_refl _, hsum_cap_full⟩
  let m := Nat.find hm_ex
  have hm_spec : m ≤ k - 3 ∧ C0.card - B01.card ≤ (Finset.range m).sum cap := Nat.find_spec hm_ex
  have hm_ge4 : 4 ≤ m := by
    by_contra hlt
    have hsum3 : (Finset.range 3).sum cap = 3 * (B.card - U.card) + (W 3).card + (W 4).card + (W 5).card := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, cap]
      change ((0 + (B.card - U.card + (W 3).card)) + (B.card - U.card + (W 4).card)) +
        (B.card - U.card + (W 5).card) = _; omega
    have hle : (Finset.range m).sum cap ≤ (Finset.range 3).sum cap :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega
  have hm_prev : (Finset.range (m - 1)).sum cap < C0.card - B01.card := by
    by_contra hge
    exact Nat.find_min hm_ex (by omega : m - 1 < m) ⟨by omega, by omega⟩
  -- Bound (m - 1) * (m + 4) < C0.card, whence 2 * m - 1 ≤ (U0.card + 1) / 2, 2 * m + 4 ≤ D0.card, m + 6 ≤ U.card!
  have hquad_m : (m - 1) * (m + 4) < C0.card := by
    have hsum_lin : ∀ t, (Finset.range t).sum (fun r => 2 * (r + 3)) = t * (t + 5) := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ih]; ring
    have hle : (Finset.range (m - 1)).sum (fun r => 2 * (r + 3)) ≤ (Finset.range (m - 1)).sum cap :=
      Finset.sum_le_sum fun r hr => by
        have hrm := Finset.mem_range.mp hr
        have := hk_min (r + 3) (by omega) (by omega)
        show 2 * (r + 3) ≤ (B.card - U.card) + (W (r + 3)).card; omega
    rw [hsum_lin (m - 1), show m - 1 + 5 = m + 4 by omega] at hle; omega
  obtain ⟨hm_room_raw, hm_D0, hm_U⟩ := l1_m_bounds hu92 hC0_ge55 hC0_le_D0 hD0_le_U h5c' hquad_m
  have hm_room : 2 * m - 1 ≤ ((U \ C0).card + 1) / 2 := by
    have hU0c : (U \ C0).card + C0.card = U.card := Finset.card_sdiff_add_card_eq_card hC0_sub_U
    have : (U \ C0).card = U.card - C0.card := by omega
    rw [this]; exact hm_room_raw
  -- Step 3: Build φ : D0 → B covering B01, M_C, M_D, M_top, Y_C, X_C, M_1, G''!
  obtain ⟨φ, hφ_B, hφ_inj, hB01_sub_img, hφ_le, hφ_gt⟩ :=
    exists_top_matching_phi B B01 D0 C0 hB01_sub_B hC0_sub_D0 hB01_lt (by omega)
  let M_C := C0.image (fun y => (φ y, y))
  let M_D := (D0 \ C0).image (fun y => (φ y, y))
  let M_top := D0.image (fun y => (φ y, y))
  let Y_C := C0.filter (fun y => φ y ∉ B01)
  let X_C := Y_C.image φ
  have hMtop_eq : M_top = M_C ∪ M_D := by
    ext e; simp only [M_top, M_C, M_D, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, hyD, rfl⟩
      by_cases hyC : y ∈ C0
      · exact Or.inl ⟨y, hyC, rfl⟩
      · exact Or.inr ⟨y, ⟨hyD, hyC⟩, rfl⟩
    · rintro (⟨y, hyC, rfl⟩ | ⟨y, ⟨hyD, _⟩, rfl⟩)
      · exact ⟨y, hC0_sub_D0 hyC, rfl⟩
      · exact ⟨y, hyD, rfl⟩
  have hBD0_in_G : ∀ x ∈ B, ∀ y ∈ D0, (x, y) ∈ G := by
    intro x hxB y hyD
    have hyU := (Finset.mem_filter.mp hyD).1; have hy0 := (Finset.mem_filter.mp hyD).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    have hsub : col G y ⊆ B.image (fun z => (z, y)) := fun e he => by
      obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1, Prod.ext rfl he2.symm⟩
    have himg_card : (B.image (fun z => (z, y))).card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have heq : col G y = B.image (fun z => (z, y)) :=
      Finset.eq_of_subset_of_card_le hsub (by change (col G y).card + hitB_of F B y = B.card at hcol; omega)
    exact (Finset.mem_filter.mp (heq ▸ Finset.mem_image.mpr ⟨x, hxB, rfl⟩ : (x, y) ∈ col G y)).1
  have hMtop_sub_G : M_top ⊆ G := fun e he => by
    obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he; exact hBD0_in_G (φ y) (hφ_B y hyD) y hyD
  have hYC_sub_C0 : Y_C ⊆ C0 := Finset.filter_subset _ _
  have hφ_YC_B2 : ∀ y ∈ Y_C, φ y ∈ B2 := fun y hy => by
    obtain ⟨hyC, hnot⟩ := Finset.mem_filter.mp hy
    rw [hB2_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨hφ_B y (hC0_sub_D0 hyC), hnot⟩
  have hφ_YC_inj : Set.InjOn φ Y_C := hφ_inj.mono (hYC_sub_C0.trans hC0_sub_D0)
  have hXC_sub_B : X_C ⊆ B := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ_B y (hC0_sub_D0 (hYC_sub_C0 hy))
  have hXC_sub_D0img : X_C ⊆ D0.image φ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_image.mpr ⟨y, hC0_sub_D0 (hYC_sub_C0 hy), rfl⟩
  have hXC_disj_B01 : Disjoint X_C B01 := Finset.disjoint_left.mpr fun x hxX hxB01 => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxX; exact (Finset.mem_filter.mp hy).2 hxB01
  have hXC_card : X_C.card = C0.card - B01.card := by
    have hgt : B01.card < C0.card := by omega
    have hsub : B01 ⊆ C0.image φ := hφ_gt hgt
    have hXeq : X_C = C0.image φ \ B01 := by
      ext x; simp only [X_C, Y_C, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, ⟨hyC, hnot⟩, rfl⟩; exact ⟨⟨y, hyC, rfl⟩, hnot⟩
      · rintro ⟨⟨y, hyC, rfl⟩, hnot⟩; exact ⟨y, ⟨hyC, hnot⟩, rfl⟩
    have himg : (C0.image φ).card = C0.card := Finset.card_image_of_injOn (hφ_inj.mono hC0_sub_D0)
    have hsd := Finset.card_sdiff_add_card_eq_card hsub; rw [hXeq]; omega
  obtain ⟨σ, hσ_mem, hσ_inj⟩ := exists_derangement D0 (by omega)
  let M1_D0 := D0.image (fun y => (φ (σ y), y))
  have hM1D0_sub_G : M1_D0 ⊆ G := fun e he => by
    obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he; exact hBD0_in_G (φ (σ y)) (hφ_B (σ y) (hσ_mem y hyD).1) y hyD
  have hM1D0_disj_Mtop : Disjoint M1_D0 M_top := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have h1eq := (Prod.mk.inj heq).1; have h2eq := (Prod.mk.inj heq).2; subst h2eq
    exact (hσ_mem y₂ hy₁).2 (hφ_inj (hσ_mem y₂ hy₁).1 hy₁ h1eq.symm)
  let B_rem := B \ D0.image φ
  have hD0img_sub_B : D0.image φ ⊆ B := fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ_B y hy
  have hD0img_card : (D0.image φ).card = D0.card := Finset.card_image_of_injOn hφ_inj
  have hBrem_card : B_rem.card = B.card - D0.card := by
    have h := Finset.card_sdiff_add_card_eq_card hD0img_sub_B; dsimp only [B_rem]; omega
  have hW1_card_le : W1.card ≤ B_rem.card - 1 := by
    have hdisj1 : Disjoint D0 W1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hdisj2 : Disjoint (D0 ∪ W1) (W 3) := Finset.disjoint_left.mpr fun y h1 h3 => by
      have hge3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h1 with h0 | h1'
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1').2; omega
    have hsub : (D0 ∪ W1) ∪ W 3 ⊆ U :=
      Finset.union_subset (Finset.union_subset hD0_sub_U (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hc1 := Finset.card_union_of_disjoint hdisj1; have hc2 := Finset.card_union_of_disjoint hdisj2
    have hle := Finset.card_le_card hsub; omega
  have hdeg_W1 : ∀ y ∈ W1, W1.card ≤ (B_rem.filter (fun x => (x, y) ∈ G)).card := by
    intro y hyW1
    have hyU := (Finset.mem_filter.mp hyW1).1; have hy1 := (Finset.mem_filter.mp hyW1).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    have htot : (B.filter (fun x => (x, y) ∈ G)).card = (col G y).card := by
      refine Finset.card_bij (fun x _ => (x, y))
        (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)
        (fun e he => ?_)
      obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
      exact ⟨e.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1, by rwa [← he2]⟩,
        Prod.ext rfl he2.symm⟩
    have hmiss : (B \ B.filter (fun x => (x, y) ∈ G)).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G) B)
      change (col G y).card + hitB_of F B y = B.card at hcol; omega
    have hmiss_rem : (B_rem \ B_rem.filter (fun x => (x, y) ∈ G)).card ≤ 1 := by
      refine (Finset.card_le_card (fun x hx => ?_)).trans hmiss
      obtain ⟨hxR, hnot⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxR).1, fun h => hnot (Finset.mem_filter.mpr ⟨hxR, (Finset.mem_filter.mp h).2⟩)⟩
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G) B_rem); omega
  obtain ⟨f1, hf1_mem, hf1_inj⟩ := greedy_match_into W1 B_rem (fun y x => (x, y) ∈ G)
    (fun y hy => by convert hdeg_W1 y hy)
  let M1_W1 := W1.image (fun y => (f1 y, y))
  let M_1 := M1_D0 ∪ M1_W1
  have hM1_sub_G : M_1 ⊆ G := Finset.union_subset hM1D0_sub_G
    (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hf1_mem y hy).2)
  have hM1W1_disj_Mtop : Disjoint M1_W1 M_top := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have h2eq := (Prod.mk.inj heq).2; have h0 := (Finset.mem_filter.mp hy₂).2
    have h1' := (Finset.mem_filter.mp hy₁).2; rw [← h2eq] at h1'; omega
  have hM1_disj_Mtop : Disjoint M_1 M_top := Finset.disjoint_union_left.mpr ⟨hM1D0_disj_Mtop, hM1W1_disj_Mtop⟩
  have hMtop_row_le1 : ∀ e ∈ M_top, ∀ f ∈ M_top, e.1 = f.1 → e = f := by
    intro e he f hf h1
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
    have := hφ_inj hy₁ hy₂ h1; subst this; rfl
  have hMtop_col_le1 : ∀ e ∈ M_top, ∀ f ∈ M_top, e.2 = f.2 → e = f := by
    intro e he f hf h2
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf
    dsimp only at h2; subst h2; rfl
  have hM1_row_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.1 = f.1 → e = f := by
    intro e he f hf h1
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he1; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf1
      have := hσ_inj hy₁ hy₂ (hφ_inj (hσ_mem y₁ hy₁).1 (hσ_mem y₂ hy₂).1 h1); subst this; rfl
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he1; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      exact ((Finset.mem_sdiff.mp (hf1_mem y₂ hy₂).1).2 (Finset.mem_image.mpr ⟨σ y₁, (hσ_mem y₁ hy₁).1, h1⟩)).elim
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf1
      exact ((Finset.mem_sdiff.mp (hf1_mem y₁ hy₁).1).2 (Finset.mem_image.mpr ⟨σ y₂, (hσ_mem y₂ hy₂).1, h1.symm⟩)).elim
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      have := hf1_inj hy₁ hy₂ h1; subst this; rfl
  have hM1_col_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.2 = f.2 → e = f := by
    intro e he f hf h2
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he1; obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf1
      dsimp only at h2; subst h2; rfl
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he1; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      dsimp only at h2; subst h2; have := (Finset.mem_filter.mp hy₁).2; have := (Finset.mem_filter.mp hy₂).2; omega
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf1
      dsimp only at h2; subst h2; have := (Finset.mem_filter.mp hy₂).2; have := (Finset.mem_filter.mp hy₁).2; omega
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf2
      dsimp only at h2; subst h2; rfl
  let G'' := (G \ M_top) \ M_1
  have hG''_sub_G : G'' ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hG''_sub : ∀ e ∈ G'', e.1 ∈ B ∧ e.2 ∈ U := fun e he =>
    Finset.mem_product.mp (Finset.mem_filter.mp (hG''_sub_G he)).1
  have hσ_surj : D0.image σ = D0 :=
    Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact (hσ_mem z hz).1)
      (by rw [Finset.card_image_of_injOn hσ_inj])
  have hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * (T_of F x).card ≤ U.card := by
    intro x hxB
    have hrow := row_crossG_card hB hlin hcov hxB
    have hsum : 2 * (T_of F x).card ≤ (T_of F x).sum (fun a => (a ∩ U).card) := by
      calc 2 * (T_of F x).card = (T_of F x).sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow; omega
  have hrow_G_B0 : ∀ x ∈ B0, (G.filter (fun e => e.1 = x)).card = U.card := by
    intro x hxB0
    have hrow := row_crossG_card hB hlin hcov (Finset.mem_filter.mp hxB0).1
    have hTe : T_of F x = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hxB0).2
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow
    rw [hTe, Finset.sum_empty] at hrow; omega
  have hrow_in_Mtop_M1 : ∀ x ∈ D0.image φ,
      (G''.filter (fun e => e.1 = x)).card + 2 = (G.filter (fun e => e.1 = x)).card := by
    intro x hx
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₂, hy₂, hσ2⟩ := Finset.mem_image.mp (hσ_surj.symm ▸ hy₁ : y₁ ∈ D0.image σ)
    let e₁ := (φ y₁, y₁); let e₂ := (φ (σ y₂), y₂)
    have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y₂, hy₂, rfl⟩)
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hM1_disj_Mtop he₂M (h ▸ he₁M)
    have hfilt_eq : G''.filter (fun e => e.1 = φ y₁) = ((G.filter (fun e => e.1 = φ y₁)).erase e₁).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, hn1⟩, hn2⟩, he1⟩; exact ⟨fun h => hn2 (h ▸ he₂M), fun h => hn1 (h ▸ he₁M), heG, he1⟩
      · rintro ⟨hn2, hn1, heG, he1⟩
        exact ⟨⟨⟨heG, fun hM => hn1 (hMtop_row_le1 e hM e₁ he₁M he1)⟩,
          fun hM => hn2 (hM1_row_le1 e hM e₂ he₂M (he1.trans (congrArg φ hσ2.symm)))⟩, he1⟩
    rw [hfilt_eq]
    have he₁_in : e₁ ∈ G.filter (fun e => e.1 = φ y₁) := Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩
    have he₂_in : e₂ ∈ (G.filter (fun e => e.1 = φ y₁)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he₁_ne_e₂.symm, Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, congrArg φ hσ2⟩⟩
    have h1 := Finset.card_erase_add_one he₂_in; have h2 := Finset.card_erase_add_one he₁_in; omega
  have hrow_G''_le : ∀ x ∈ B, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 2 := by
    intro x hxB
    by_cases hxB0 : x ∈ B0
    · have h1 := hrow_in_Mtop_M1 x (hB01_sub_img (hB0_sub_B01 hxB0)); have h2 := hrow_G_B0 x hxB0; omega
    · have hT1 : 1 ≤ (T_of F x).card := by by_contra h0; exact hxB0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hG''_sub_G)
      have h2 := hrow_G_bound x hxB; omega
  have hrow_G''_XC : ∀ x ∈ X_C, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 6 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hT2 : (T_of F (φ y)).card = 2 := (Finset.mem_filter.mp (hφ_YC_B2 y hy)).2
    have h1 := hrow_in_Mtop_M1 (φ y) (hXC_sub_D0img hx); have h2 := hrow_G_bound (φ y) (hXC_sub_B hx); omega
  have hcol_G''_D0 : ∀ y ∈ D0, (G''.filter (fun e => e.2 = y)).card = B.card - 2 := by
    intro y hyD
    have hyU := hD0_sub_U hyD; have hy0 := (Finset.mem_filter.mp hyD).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    let e₁ := (φ y, y); let e₂ := (φ (σ y), y)
    have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y, hyD, rfl⟩
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyD, rfl⟩)
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hM1_disj_Mtop he₂M (h ▸ he₁M)
    have hfilt_eq : G''.filter (fun e => e.2 = y) = ((G.filter (fun e => e.2 = y)).erase e₁).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, hn1⟩, hn2⟩, he2⟩; exact ⟨fun h => hn2 (h ▸ he₂M), fun h => hn1 (h ▸ he₁M), heG, he2⟩
      · rintro ⟨hn2, hn1, heG, he2⟩
        exact ⟨⟨⟨heG, fun hM => hn1 (hMtop_col_le1 e hM e₁ he₁M he2)⟩,
          fun hM => hn2 (hM1_col_le1 e hM e₂ he₂M he2)⟩, he2⟩
    rw [hfilt_eq]
    have he₁_in : e₁ ∈ G.filter (fun e => e.2 = y) := Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩
    have he₂_in : e₂ ∈ (G.filter (fun e => e.2 = y)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he₁_ne_e₂.symm, Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, rfl⟩⟩
    have h1 := Finset.card_erase_add_one he₂_in; have h2 := Finset.card_erase_add_one he₁_in; omega
  have hcol_G''_W1 : ∀ y ∈ W1, (G''.filter (fun e => e.2 = y)).card = B.card - 2 := by
    intro y hyW1
    have hyU := (Finset.mem_filter.mp hyW1).1; have hy1 := (Finset.mem_filter.mp hyW1).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    let e₂ := (f1 y, y)
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyW1, rfl⟩)
    have hfilt_eq : G''.filter (fun e => e.2 = y) = (G.filter (fun e => e.2 = y)).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, _⟩, hn2⟩, he2⟩; exact ⟨fun h => hn2 (h ▸ he₂M), heG, he2⟩
      · rintro ⟨hn2, heG, he2⟩
        refine ⟨⟨⟨heG, fun hM => ?_⟩, fun hM => hn2 (hM1_col_le1 e hM e₂ he₂M he2)⟩, he2⟩
        obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp hM; dsimp only at he2; subst he2
        have := (Finset.mem_filter.mp hzD).2; omega
    rw [hfilt_eq]
    have h1 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, rfl⟩ : e₂ ∈ G.filter (fun e => e.2 = y)); omega
  have hcol_G''_rest : ∀ y ∈ U, y ∉ D0 → y ∉ W1 → (G''.filter (fun e => e.2 = y)).card = B.card - hitB_of F B y := by
    intro y hyU hyD hyW1
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    have hfilt_eq : G''.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨heG, _⟩, _⟩, he2⟩; exact ⟨heG, he2⟩
      · rintro ⟨heG, he2⟩
        refine ⟨⟨⟨heG, fun hM => ?_⟩, fun hM => ?_⟩, he2⟩
        · obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp hM; dsimp only at he2; exact hyD (he2 ▸ hzD)
        · rcases Finset.mem_union.mp hM with h1 | h2
          · obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp h1; dsimp only at he2; exact hyD (he2 ▸ hzD)
          · obtain ⟨z, hzW, rfl⟩ := Finset.mem_image.mp h2; dsimp only at he2; exact hyW1 (he2 ▸ hzW)
    rw [hfilt_eq]; omega
  have hcol_G''_le : ∀ y ∈ U, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 2 := by
    intro y hyU
    by_cases hyD : y ∈ D0
    · rw [hcol_G''_D0 y hyD]
    · by_cases hyW1 : y ∈ W1
      · rw [hcol_G''_W1 y hyW1]
      · rw [hcol_G''_rest y hyU hyD hyW1]
        have hge2 : 2 ≤ hitB_of F B y := by
          by_contra hlt
          have h0 : hitB_of F B y ≠ 0 := fun h => hyD (Finset.mem_filter.mpr ⟨hyU, h⟩)
          have h1 : hitB_of F B y ≠ 1 := fun h => hyW1 (Finset.mem_filter.mpr ⟨hyU, h⟩); omega
        omega
  have hrow_D0_miss2 : ∀ x ∈ B, D0.card - 2 ≤ (D0.filter (fun y => (x, y) ∈ G'')).card := by
    intro x hxB
    have hmiss : (D0 \ D0.filter (fun y => (x, y) ∈ G'')).card ≤ 2 := by
      have hsub : D0 \ D0.filter (fun y => (x, y) ∈ G'') ⊆
          (M_top.filter (fun e => e.1 = x)).image Prod.snd ∪ (M_1.filter (fun e => e.1 = x)).image Prod.snd := by
        intro y hy; obtain ⟨hyD, hy_not⟩ := Finset.mem_sdiff.mp hy
        have hxyG : (x, y) ∈ G := hBD0_in_G x hxB y hyD
        have hxy_not : (x, y) ∉ G'' := fun h => hy_not (Finset.mem_filter.mpr ⟨hyD, h⟩)
        by_cases h1 : (x, y) ∈ M_top
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩)
        · have h2 : (x, y) ∈ M_1 := by
            by_contra hn2; exact hxy_not (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxyG, h1⟩, hn2⟩)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h2, rfl⟩, rfl⟩)
      have hc1 : ((M_top.filter (fun e => e.1 = x)).image Prod.snd).card ≤ 1 :=
        Finset.card_image_le.trans (Finset.card_le_one.mpr fun e he f hf =>
          hMtop_row_le1 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
            ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      have hc2 : ((M_1.filter (fun e => e.1 = x)).image Prod.snd).card ≤ 1 :=
        Finset.card_image_le.trans (Finset.card_le_one.mpr fun e he f hf =>
          hM1_row_le1 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
            ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ G'') D0); omega
  -- Step 4: Partition X_C into X 0..X (m-1), define Y r, and run konig_kinf_avoiding_XC!
  obtain ⟨X, hX_sub, hX_disj, hX_union, hX_eq_cap, _, hX_last⟩ :=
    partition_finset_by_caps X_C cap m (by omega) (by rw [hXC_card]; exact hm_prev) (by rw [hXC_card]; exact hm_spec.2)
  let Y (r : ℕ) : Finset (Fin n) := Y_C.filter (fun y => φ y ∈ X r)
  have hY_img : ∀ r < m, (Y r).image φ = X r := fun r hrm => by
    ext x; simp only [Y, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, h⟩, rfl⟩; exact h
    · intro hxr; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hX_sub r hrm hxr); exact ⟨y, ⟨hy, hxr⟩, rfl⟩
  have hXY_card : ∀ r < m, (Y r).card = (X r).card := fun r hrm => by
    rw [← hY_img r hrm, Finset.card_image_of_injOn (hφ_YC_inj.mono (Finset.filter_subset _ _))]
  have hY_sub_D0 : ∀ r < m, Y r ⊆ D0 := fun r _ => (Finset.filter_subset _ _).trans (hYC_sub_C0.trans hC0_sub_D0)
  have hY_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (Y r₁) (Y r₂) := fun r₁ h1 r₂ h2 hne =>
    Finset.disjoint_left.mpr fun y hy1 hy2 =>
      Finset.disjoint_left.mp (hX_disj r₁ h1 r₂ h2 hne) (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  let Wf (r : ℕ) : Finset (Fin n) := W (r + 3)
  obtain ⟨c'', hc''_prop, hc''_avoid, hc''_Z⟩ :=
    konig_kinf_avoiding_XC B U D0 X_C Wf X Y G'' m hn0 hm_ge4 hm_U hub hG''_sub hD0_sub_U hXC_sub_B
      (fun r _ y hy => by
        obtain ⟨hyU, hge⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨hyU, fun hyD => by have := (Finset.mem_filter.mp hyD).2; omega⟩)
      (fun r _ y hy => by obtain ⟨hyU, hge⟩ := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hyU, by omega⟩)
      (fun r hrm => hk_min (r + 3) (by omega) (by omega))
      hX_sub hX_disj hY_sub_D0 hY_disj hXY_card hX_eq_cap hX_last hm_D0
      hrow_G''_le hcol_G''_le hrow_G''_XC
      (fun r _ y hy => by
        obtain ⟨hyU, hge⟩ := Finset.mem_filter.mp hy
        rw [hcol_G''_rest y hyU (fun h => by have := (Finset.mem_filter.mp h).2; omega)
          (fun h => by have := (Finset.mem_filter.mp h).2; omega)]; omega)
      (fun y hy => by
        obtain ⟨hyU, hy_notW⟩ := Finset.mem_sdiff.mp hy
        by_cases hyD : y ∈ D0
        · rw [hcol_G''_D0 y hyD]
        · by_cases hyW1 : y ∈ W1
          · rw [hcol_G''_W1 y hyW1]
          · rw [hcol_G''_rest y hyU hyD hyW1]
            have hle2 : hitB_of F B y ≤ 2 := by by_contra hgt; exact hy_notW (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
            omega)
      (fun r _ y hy => by
        obtain ⟨hyWr, hy_not⟩ := Finset.mem_sdiff.mp hy
        have hyU := (Finset.mem_filter.mp hyWr).1; have hge := (Finset.mem_filter.mp hyWr).2
        have hle : hitB_of F B y ≤ r + 3 := by by_contra hgt; exact hy_not (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
        rw [hcol_G''_rest y hyU (fun h => by have := (Finset.mem_filter.mp h).2; omega)
          (fun h => by have := (Finset.mem_filter.mp h).2; omega)]; omega)
      hrow_D0_miss2
  -- Step 5: Build P_req from c''⁻¹(b - 3 - r) on Z r and run kinf_shared_color_extension!
  let Z (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion Y
  have hpartner_ex : ∀ r (hr : r < m - 2), ∀ y (hy : y ∈ Z r),
      ∃ y' ∈ Y_C, (φ y', y) ∈ G'' ∧ (c'' (φ y', y)).val = B.card - 3 - r := fun r hr y hy => by
    obtain ⟨e, heG, he1X, he2, hv⟩ := hc''_Z r hr y hy
    obtain ⟨y', hy', hφeq⟩ := Finset.mem_image.mp he1X
    have heq : (φ y', y) = e := Prod.ext hφeq he2.symm
    exact ⟨y', hy', heq ▸ heG, heq ▸ hv⟩
  let partner (r : ℕ) (y : Fin n) : Fin n :=
    if h : r < m - 2 ∧ y ∈ Z r then (hpartner_ex r h.1 y h.2).choose else y
  have hpartner_spec : ∀ r (hr : r < m - 2), ∀ y (hy : y ∈ Z r),
      partner r y ∈ Y_C ∧ (φ (partner r y), y) ∈ G'' ∧ (c'' (φ (partner r y), y)).val = B.card - 3 - r := fun r hr y hy => by
    dsimp only [partner]; rw [dif_pos ⟨hr, hy⟩]; exact (hpartner_ex r hr y hy).choose_spec
  have hpartner_uniq : ∀ r < m - 2, ∀ y ∈ Z r, ∀ e ∈ G'', e.2 = y → (c'' e).val = B.card - 3 - r → e.1 = φ (partner r y) := by
    intro r hr y hy e he he2 hv
    obtain ⟨_, hpe, hpv⟩ := hpartner_spec r hr y hy
    by_contra hne
    have hene : e ≠ (φ (partner r y), y) := fun h => hne (congrArg Prod.fst h)
    exact hc''_prop e he (φ (partner r y), y) hpe hene (Or.inr he2) (Fin.ext (hv.trans hpv.symm))
  let P_req : Finset (Fin n × Fin n) := (Finset.range (m - 2)).biUnion fun r => (Z r).image (fun y => (y, partner r y))
  have hP_sub : ∀ p ∈ P_req, p.1 ∈ Y_C ∧ p.2 ∈ Y_C ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨r, hr, hp_in⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨y, hyZ, rfl⟩ := Finset.mem_image.mp hp_in
    have hrm2 := Finset.mem_range.mp hr
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyZ
    have hyYC : y ∈ Y_C := (Finset.mem_filter.mp hyj).1
    obtain ⟨hpY, hpG, _⟩ := hpartner_spec r hrm2 y hyZ
    refine ⟨hyYC, hpY, fun heq => ?_⟩
    dsimp only at heq
    have hMtop : (φ (partner r y), y) ∈ M_top := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨y, hC0_sub_D0 (hYC_sub_C0 hyYC), rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpG).1).2 hMtop
  have hP_row : ∀ y ∈ Y_C, (P_req.filter (fun p => p.1 = y)).card ≤ m - 2 := by
    intro y _
    have hsub : P_req.filter (fun p => p.1 = y) ⊆ (Finset.range (m - 2)).image (fun r => (y, partner r y)) := by
      intro p hp
      obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨r, hr, hp_in⟩ := Finset.mem_biUnion.mp hpP
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp_in
      dsimp only at hp1; subst hp1
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hP_col : ∀ y' ∈ Y_C, (P_req.filter (fun p => p.2 = y')).card ≤ m - 2 := by
    intro y' hy'
    have hsub : P_req.filter (fun p => p.2 = y') ⊆
        (Finset.range (m - 2)).biUnion fun r => ((Z r).filter (fun y => partner r y = y')).image (fun y => (y, y')) := by
      intro p hp
      obtain ⟨hpP, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨r, hr, hp_in⟩ := Finset.mem_biUnion.mp hpP
      obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hp_in
      dsimp only at hp2
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzZ, hp2⟩, Prod.ext rfl hp2.symm⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ r ∈ Finset.range (m - 2), (((Z r).filter (fun y => partner r y = y')).image (fun y => (y, y'))).card ≤ 1 := by
      intro r hr
      refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_)
      obtain ⟨h1Z, h1p⟩ := Finset.mem_filter.mp hy₁; obtain ⟨h2Z, h2p⟩ := Finset.mem_filter.mp hy₂
      have hrm2 := Finset.mem_range.mp hr
      obtain ⟨_, hG1, hv1⟩ := hpartner_spec r hrm2 y₁ h1Z
      obtain ⟨_, hG2, hv2⟩ := hpartner_spec r hrm2 y₂ h2Z
      rw [h1p] at hG1 hv1; rw [h2p] at hG2 hv2
      by_contra hne
      exact hc''_prop _ hG1 _ hG2 (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) (Fin.ext (hv1.trans hv2.symm))
    exact h1.trans ((Finset.sum_le_sum h2).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]))
  obtain ⟨d, hd_prop, hd_shared2, hd_sharedP⟩ :=
    kinf_shared_color_extension L B hB hlin hcov hdb (by change 92 ≤ U.card; omega) hub
      (by change 5 * C0.card ≤ 3 * U.card + 1; omega) M hMF hMpd hMd hC0_cov Y_C hYC_sub_C0 φ hφ_YC_B2 hφ_YC_inj
      m hm_ge4 (by change 2 * m - 1 ≤ ((U \ C0).card + 1) / 2; exact hm_room) P_req hP_sub hP_row hP_col
  -- Step 6: Unified 2-rank Galvin orientation for arbitrary m via kinf_galvin_step!
  have hMC_disj_MD : Disjoint M_C M_D := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_sdiff.mp hy₂).2 ((Prod.mk.inj heq).2 ▸ hy₁)
  let R (v : Fin n) : Finset (Finset (Fin n)) := (F \ M).filter (fun a => v ∈ a)
  have hRy_le : ∀ y ∈ U,
      (y ∈ C0 → (R y).card ≤ U.card - 2) ∧
      (y ∈ D0 \ C0 → (R y).card ≤ U.card - 3) ∧
      (y ∈ W1 → (R y).card ≤ U.card - 2) ∧
      (R y).card ≤ U.card - 1 := by
    intro y hyU
    have hTy_le : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    have hR_sub_T : R y ⊆ T_of F y := Finset.filter_subset_filter _ Finset.sdiff_subset
    have hR_cov : y ∈ Vcov M → (R y).card + 1 ≤ (T_of F y).card := fun hcovy => by
      obtain ⟨m0, hmM, hym⟩ := mem_Vcov_iff.mp hcovy
      have hmT : m0 ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
      have hsub : R y ⊆ (T_of F y).erase m0 := fun a ha => by
        obtain ⟨haFM, hya⟩ := Finset.mem_filter.mp ha; obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
        exact Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩
      have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one hmT; omega
    refine ⟨?_, ?_, ?_, (Finset.card_le_card hR_sub_T).trans hTy_le⟩
    · intro hyC; have := hR_cov (hC0_cov hyC); omega
    · intro hyDC
      obtain ⟨hyD, hy_notC⟩ := Finset.mem_sdiff.mp hyDC
      have hy0 := (Finset.mem_filter.mp hyD).2
      have hne : (T_of F y).card ≠ U.card - 1 := fun h => hy_notC (Finset.mem_filter.mpr ⟨hyU, hy0, h⟩)
      by_cases hge : U.card - 2 ≤ (T_of F y).card
      · have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, hge⟩⟩)); omega
      · have := Finset.card_le_card hR_sub_T; omega
    · intro hyW1
      have hy1 := (Finset.mem_filter.mp hyW1).2
      by_cases heq : (T_of F y).card = U.card - 1
      · have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inr ⟨hy1, heq⟩⟩)); omega
      · have := Finset.card_le_card hR_sub_T; omega
  have hG_sub_BU : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ U := fun e he => Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hM1_col_DW : ∀ e ∈ M_1, e.2 ∈ D0 ∨ e.2 ∈ W1 := fun e he1 => by
    rcases Finset.mem_union.mp he1 with h1 | h2
    · obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hyD
    · obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr hyW
  have hcol_G_le : ∀ y ∈ U, (G.filter (fun e => e.2 = y)).card ≤ B.card := fun y hyU => by
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol; omega
  have hsharedZ : ∀ r < m - 2, ∀ e ∈ G'', e.2 ∈ (Finset.Ico (r + 2) m).biUnion Y →
      (c'' e).val = B.card - 3 - r →
      e.1 ∉ B01 ∧ ∃ c₁, c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d := by
    intro r hrm2 e heG'' hyZr hval
    have he1_eq : e.1 = φ (partner r e.2) := hpartner_uniq r hrm2 e.2 hyZr e heG'' rfl hval
    have hp_in : (e.2, partner r e.2) ∈ P_req :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrm2, Finset.mem_image.mpr ⟨e.2, hyZr, rfl⟩⟩
    have hsh := hd_sharedP (e.2, partner r e.2) hp_in
    dsimp only at hsh; rw [← he1_eq] at hsh
    exact ⟨Finset.disjoint_left.mp hXC_disj_B01
      (he1_eq ▸ Finset.mem_image.mpr ⟨partner r e.2, (hpartner_spec r hrm2 e.2 hyZr).1, rfl⟩), hsh⟩
  obtain ⟨cG, hcG_forb, hcG_prop⟩ := kinf_galvin_step B U D0 C0 B01 W1 Y_C X_C G M_C M_D M_1 G''
    φ X Y m c'' R d (fun x => (T_of F x).card) (by omega) hUn hub hm_ge4 hm_U
    hG_sub_BU rfl rfl hMC_disj_MD (by rwa [← hMtop_eq]) (by rw [← hMtop_eq]) hM1_col_DW
    (by rw [← hMtop_eq]; exact hMtop_row_le1) (by rw [← hMtop_eq]; exact hMtop_col_le1)
    hM1_row_le1 hM1_col_le1 rfl rfl hXC_disj_B01 hX_disj hX_union (fun _ => rfl)
    hc''_prop hc''_avoid hdb (fun x hx => (Finset.mem_filter.mp hx).2) hrow_G_bound hcol_G_le
    (fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
    hRy_le hd_shared2 hsharedZ
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d hd_prop cG hcG_forb hcG_prop
