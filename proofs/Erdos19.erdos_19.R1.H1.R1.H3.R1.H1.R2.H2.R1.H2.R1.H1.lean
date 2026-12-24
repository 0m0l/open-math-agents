import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos19.erdos_19.R2.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1.lean (LTS 5c8a1a6). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c8a1a628c5df8532f36f0f52aa5ec8740eb25e4/proofs/Erdos19.erdos_19.R2.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R2.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1`
via independent row/column Galvin kernel orientation, `k`-shared-color star extension,
and `X_C`-avoiding König top-color matching extraction. -/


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

set_option maxHeartbeats 1200000 in
/-- `k`-shared-color extension for arbitrary `Y_C ⊆ C₀` and injective `ψ : Y_C → B₂`!
Produces a proper `(n - 1)`-edge-coloring `d` of `F \ M` such that for every `y ∈ Y_C`,
`(R (ψ y)).image d` and `(R y).image d` share at least one color. -/
private theorem k_shared_color_extension {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hu10 : 10 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (h5c : 5 * (C0_of (LU_of L B) B).card ≤ 3 * (U_of B).card + 1)
    (M : Finset (Finset (Fin n)))
    (hMF : M ⊆ LU_of L B) (hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hMd : ∀ a ∈ M, Disjoint a B) (hC0_cov : C0_of (LU_of L B) B ⊆ Vcov M)
    (Y_C : Finset (Fin n)) (hYC_sub : Y_C ⊆ C0_of (LU_of L B) B)
    (ψ : Fin n → Fin n) (hψ_B2 : ∀ y ∈ Y_C, ψ y ∈ B2_of (LU_of L B) B)
    (hψ_inj : Set.InjOn ψ Y_C) :
    let F := LU_of L B
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F \ M, ∀ c ∈ F \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) ∧
      ∀ y ∈ Y_C, ∃ c : Fin (n - 1),
        c ∈ ((F \ M).filter (fun a => ψ y ∈ a)).image d ∧
        c ∈ ((F \ M).filter (fun a => y ∈ a)).image d := by
  classical
  intro F
  set U := U_of B
  set C0 := C0_of F B
  set U0 := U \ C0
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hC0_sub_U : C0 ⊆ U := Finset.filter_subset _ _
  have hU0_card : U0.card + C0.card = U.card := Finset.card_sdiff_add_card_eq_card hC0_sub_U
  have hU0_ge4 : 4 ≤ U0.card := by omega
  have hYC_le_C0 : Y_C.card ≤ C0.card := Finset.card_le_card hYC_sub
  -- Every block containing y ∈ C0 is a 2-block in H2_of L B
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
  -- Step 1: Chang-Lawler coloring of F0 = {a ∈ F : Disjoint a C0} with q0 = 3 * U0.card / 2 colors!
  let F0 := F.filter (fun a => Disjoint a C0)
  let q0 := 3 * U0.card / 2
  have hq0_add_YC : q0 + Y_C.card ≤ n - 1 := by dsimp only [q0]; omega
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
    have hB_disjC0 : Disjoint B C0 := Finset.disjoint_left.mpr fun x hxB hxC =>
      (mem_U_iff.mp (hC0_sub_U hxC)) hxB
    let L0 := (L.filter (fun a => Disjoint a C0)).image proj
    let B' := proj B
    have hB'L0 : B' ∈ L0 := Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hB_disjC0⟩, rfl⟩
    have hU'_eq : Finset.univ \ B' = proj U0 := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hproj_mem, B', U0, U, mem_U_iff]
      have hiV := (eV.symm i).2
      have hiC : (eV.symm i).1 ∉ C0 := (Finset.mem_sdiff.mp hiV).2
      tauto
    have hU'_card : (Finset.univ \ B').card = U0.card := by
      rw [hU'_eq, hproj_card U0 Finset.sdiff_disjoint]
    have hlin0 : ∀ a' ∈ L0, ∀ c' ∈ L0, a' ≠ c' → (a' ∩ c').card ≤ 1 := by
      intro a' ha' c' hc' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
      obtain ⟨hcL, hcC⟩ := Finset.mem_filter.mp hc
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
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp haC h1⟩⟩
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
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩,
           (hproj_mem a i).mp hia'⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hdb _ hxB))
    obtain ⟨c0_col, hc0_col⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := q0) L0 B' hB'L0 hlin0 hdb0
      (by rw [hU'_card]; omega)
      (by rw [hU'_card]; dsimp only [q0]; omega)
      (by rw [hU'_card]; dsimp only [q0]; omega)
    let zq : Fin q0 := ⟨0, by dsimp only [q0]; omega⟩
    refine ⟨fun a => if h : a ∈ F0 then c0_col ⟨proj a, hLU0_eq a h⟩ else zq, ?_⟩
    intro a ha c hc hne hmeet heq
    simp only [dif_pos ha, dif_pos hc] at heq
    have haC := (Finset.mem_filter.mp ha).2
    have hcC := (Finset.mem_filter.mp hc).2
    have hne' : proj a ≠ proj c := fun h => hne (hproj_inj a c haC hcC h)
    have hmeet' : (proj a ∩ proj c).Nonempty := by
      obtain ⟨w, hw⟩ := hmeet
      have hwa := (Finset.mem_inter.mp hw).1
      have hwc := (Finset.mem_inter.mp hw).2
      have hwV : w ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_left.mp haC hwa⟩
      exact ⟨eV ⟨w, hwV⟩, Finset.mem_inter.mpr ⟨(hproj_mem a _).mpr (by simpa using hwa),
        (hproj_mem c _).mpr (by simpa using hwc)⟩⟩
    exact hc0_col ⟨proj a, hLU0_eq a ha⟩ ⟨proj c, hLU0_eq c hc⟩
      (fun h => hne' (congrArg Subtype.val h)) hmeet' heq
  obtain ⟨d0, hd0⟩ := hd0_ex
  -- Step 2: For each y ∈ Y_C, choose a_y ∈ T(ψ y) with |U0 \ a_y| ≥ 2 and w_y ∈ U0 \ a_y with {y, w_y} ∉ M!
  have hchoice : ∀ y ∈ Y_C, ∃ a ∈ T_of F (ψ y), ∃ w ∈ U0,
      w ∉ a ∧ ({y, w} : Finset (Fin n)) ∉ M := by
    intro y hyY
    have hxB2 := hψ_B2 y hyY
    have hxB : ψ y ∈ B := (Finset.mem_filter.mp hxB2).1
    have hxT2 : (T_of F (ψ y)).card = 2 := (Finset.mem_filter.mp hxB2).2
    obtain ⟨a₁, a₂, ha12, hTeq⟩ := Finset.card_eq_two.mp hxT2
    have ha1T : a₁ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_self a₁ {a₂}
    have ha2T : a₂ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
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
      have h2 : 2 ≤ (a₁ ∩ a₂).card := by
        calc 2 = ({ψ y, w} : Finset (Fin n)).card := (Finset.card_pair hwx.symm).symm
          _ ≤ (a₁ ∩ a₂).card := Finset.card_le_card hsub
      have h1 := hlin a₁ ha1L a₂ ha2L ha12; omega
    have hsum_le : (a₁ ∩ U0).card + (a₂ ∩ U0).card ≤ U0.card := by
      rw [← Finset.card_union_of_disjoint ha1_disj_a2_U0]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    -- Pick the smaller of a₁, a₂ so |U0 \ a| ≥ 2
    have hex_small : ∃ a ∈ T_of F (ψ y), 2 ≤ (U0 \ (a ∩ U0)).card := by
      by_cases hle : (a₁ ∩ U0).card ≤ (a₂ ∩ U0).card
      · refine ⟨a₁, ha1T, ?_⟩
        have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := a₁) (s₂ := U0))
        omega
      · refine ⟨a₂, ha2T, ?_⟩
        have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := a₂) (s₂ := U0))
        omega
    obtain ⟨a, haT, hcand_ge2⟩ := hex_small
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (U0 \ (a ∩ U0)).card)
    have hw1U0 : w₁ ∈ U0 := (Finset.mem_sdiff.mp hw₁).1
    have hw2U0 : w₂ ∈ U0 := (Finset.mem_sdiff.mp hw₂).1
    have hw1_not : w₁ ∉ a := fun h => (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_inter.mpr ⟨h, hw1U0⟩)
    have hw2_not : w₂ ∉ a := fun h => (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_inter.mpr ⟨h, hw2U0⟩)
    by_cases hm1 : ({y, w₁} : Finset (Fin n)) ∉ M
    · exact ⟨a, haT, w₁, hw1U0, hw1_not, hm1⟩
    · push Not at hm1
      refine ⟨a, haT, w₂, hw2U0, hw2_not, fun hm2 => ?_⟩
      have hne : ({y, w₁} : Finset (Fin n)) ≠ {y, w₂} := fun heq => by
        have hmem : w₁ ∈ ({y, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | h
        · exact (Finset.mem_sdiff.mp hw1U0).2 (hYC_sub hyY)
        · exact hw12 h
      exact Finset.disjoint_left.mp (hMpd hm1 hm2 hne) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  -- Extract functions a_of, w_of on Y_C and fresh color index c_of : Y_C → Fin (n - 1)
  let eYC : {y : Fin n // y ∈ Y_C} ≃ Fin Y_C.card := Fintype.equivFinOfCardEq (by simp)
  let a_of (y : Fin n) : Finset (Fin n) :=
    if h : y ∈ Y_C then (hchoice y h).choose else ∅
  let w_of (y : Fin n) : Fin n :=
    if h : y ∈ Y_C then (hchoice y h).choose_spec.2.choose else y
  let e_of (y : Fin n) : Finset (Fin n) := {y, w_of y}
  let c_of (y : Fin n) (hy : y ∈ Y_C) : Fin (n - 1) :=
    ⟨q0 + (eYC ⟨y, hy⟩).val, by have := (eYC ⟨y, hy⟩).isLt; omega⟩
  have ha_of_T : ∀ y ∈ Y_C, a_of y ∈ T_of F (ψ y) := fun y hy => by
    dsimp only [a_of]; rw [dif_pos hy]; exact (hchoice y hy).choose_spec.1
  have hw_of_U0 : ∀ y ∈ Y_C, w_of y ∈ U0 := fun y hy => by
    dsimp only [w_of]; rw [dif_pos hy]; exact (hchoice y hy).choose_spec.2.choose_spec.1
  have hw_of_not_a : ∀ y ∈ Y_C, w_of y ∉ a_of y := fun y hy => by
    dsimp only [w_of, a_of]; rw [dif_pos hy, dif_pos hy]
    exact (hchoice y hy).choose_spec.2.choose_spec.2.1
  have he_of_notM : ∀ y ∈ Y_C, e_of y ∉ M := fun y hy => by
    dsimp only [e_of, w_of]; rw [dif_pos hy]
    exact (hchoice y hy).choose_spec.2.choose_spec.2.2
  have ha_of_F0 : ∀ y ∈ Y_C, a_of y ∈ F0 := by
    intro y hy
    have haT := ha_of_T y hy
    have haF := (Finset.mem_filter.mp haT).1
    have hxa := (Finset.mem_filter.mp haT).2
    have hxB := (Finset.mem_filter.mp (hψ_B2 y hy)).1
    refine Finset.mem_filter.mpr ⟨haF, Finset.disjoint_left.mpr fun z hza hzC => ?_⟩
    have h0 := (Finset.mem_filter.mp hzC).2.1
    have hpos : 0 < hitB_of F B z := Finset.card_pos.mpr
      ⟨a_of y, Finset.mem_filter.mpr ⟨haF, hza, ⟨ψ y, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
    omega
  have ha_of_notM : ∀ y ∈ Y_C, a_of y ∉ M := fun y hy hM =>
    Finset.disjoint_left.mp (hMd (a_of y) hM) (Finset.mem_filter.mp (ha_of_T y hy)).2
      (Finset.mem_filter.mp (hψ_B2 y hy)).1
  have he_of_F : ∀ y ∈ Y_C, e_of y ∈ F := by
    intro y hy
    have hwU : w_of y ∈ U := (Finset.mem_sdiff.mp (hw_of_U0 y hy)).1
    have hwy : w_of y ≠ y := fun h => (Finset.mem_sdiff.mp (hw_of_U0 y hy)).2 (h.symm ▸ hYC_sub hy)
    exact (Finset.mem_filter.mp (hC0_pair_in_H2 y (hYC_sub hy) (w_of y) hwU hwy)).1
  have he_of_notF0 : ∀ y ∈ Y_C, e_of y ∉ F0 := fun y hy h0 =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (Finset.mem_insert_self y _) (hYC_sub hy)
  have ha_of_inj : Set.InjOn a_of Y_C := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hψne : ψ y₁ ≠ ψ y₂ := fun h => hne (hψ_inj hy₁ hy₂ h)
    have h1 := ha_of_T y₁ hy₁
    have h2 := ha_of_T y₂ hy₂
    have haF := (Finset.mem_filter.mp h1).1
    have hsub : ({ψ y₁, ψ y₂} : Finset (Fin n)) ⊆ a_of y₁ ∩ B := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1⟩
      · exact Finset.mem_inter.mpr ⟨heq ▸ (Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1⟩
    have h2c : 2 ≤ (a_of y₁ ∩ B).card := by
      calc 2 = ({ψ y₁, ψ y₂} : Finset (Fin n)).card := (Finset.card_pair hψne).symm
        _ ≤ (a_of y₁ ∩ B).card := Finset.card_le_card hsub
    have h1c := LU_inter_B_le_one hB hlin haF; omega
  have he_of_inj : Set.InjOn e_of Y_C := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hmem : y₁ ∈ e_of y₂ := heq ▸ Finset.mem_insert_self y₁ _
    simp only [e_of, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | h
    · rfl
    · exact ((Finset.mem_sdiff.mp (hw_of_U0 y₂ hy₂)).2 (h ▸ hYC_sub hy₁)).elim
  have hc_of_inj : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), c_of y₁ h1 = c_of y₂ h2 → y₁ = y₂ := by
    intro y₁ h1 y₂ h2 heq
    have hv := congrArg Fin.val heq; dsimp only [c_of] at hv
    have hveq : (eYC ⟨y₁, h1⟩).val = (eYC ⟨y₂, h2⟩).val := by omega
    exact congrArg Subtype.val (eYC.injective (Fin.ext hveq))
  -- Step 3: Build proper coloring d1 on F_init = (F0 \ M) ∪ E_shared!
  let E_shared := Y_C.image e_of
  let F_init := (F0 \ M) ∪ E_shared
  have hFinit_sub : F_init ⊆ F \ M := by
    refine Finset.union_subset (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl) ?_
    intro e he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sdiff.mpr ⟨he_of_F y hy, he_of_notM y hy⟩
  let d1 (a : Finset (Fin n)) : Fin (n - 1) :=
    if h1 : ∃ y ∈ Y_C, a = a_of y then c_of h1.choose h1.choose_spec.1
    else if h2 : ∃ y ∈ Y_C, a = e_of y then c_of h2.choose h2.choose_spec.1
    else ⟨(d0 a).val, by have := (d0 a).isLt; omega⟩
  have hd1_a : ∀ y (hy : y ∈ Y_C), d1 (a_of y) = c_of y hy := by
    intro y hy
    have h1 : ∃ z ∈ Y_C, a_of y = a_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_pos h1]
    have heq : h1.choose = y := ha_of_inj h1.choose_spec.1 hy h1.choose_spec.2.symm
    apply Fin.ext; dsimp only [c_of]
    exact congrArg (fun t => q0 + (eYC t).val) (Subtype.ext heq)
  have hd1_e : ∀ y (hy : y ∈ Y_C), d1 (e_of y) = c_of y hy := by
    intro y hy
    have h1 : ¬ ∃ z ∈ Y_C, e_of y = a_of z := by
      rintro ⟨z, hz, heq⟩; exact he_of_notF0 y hy (heq ▸ ha_of_F0 z hz)
    have h2 : ∃ z ∈ Y_C, e_of y = e_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_pos h2]
    have heq : h2.choose = y := he_of_inj h2.choose_spec.1 hy h2.choose_spec.2.symm
    apply Fin.ext; dsimp only [c_of]
    exact congrArg (fun t => q0 + (eYC t).val) (Subtype.ext heq)
  have hd1_other : ∀ a, (¬ ∃ y ∈ Y_C, a = a_of y) → (¬ ∃ y ∈ Y_C, a = e_of y) →
      (d1 a).val = (d0 a).val := by
    intro a h1 h2; dsimp only [d1]; rw [dif_neg h1, dif_neg h2]
  have hd1_prop : ∀ a ∈ F_init, ∀ c ∈ F_init, a ≠ c → (a ∩ c).Nonempty → d1 a ≠ d1 c := by
    intro a ha c hc hne hmeet heq
    have hc_ge : ∀ y (hy : y ∈ Y_C), q0 ≤ (c_of y hy).val := fun y hy => by dsimp only [c_of]; omega
    by_cases ha_a : ∃ y ∈ Y_C, a = a_of y
    · obtain ⟨y₁, hy₁, rfl⟩ := ha_a
      rw [hd1_a y₁ hy₁] at heq
      by_cases hc_a : ∃ y ∈ Y_C, c = a_of y
      · obtain ⟨y₂, hy₂, rfl⟩ := hc_a
        rw [hd1_a y₂ hy₂] at heq
        exact hne (congrArg a_of (hc_of_inj y₁ hy₁ y₂ hy₂ heq))
      · by_cases hc_e : ∃ y ∈ Y_C, c = e_of y
        · obtain ⟨y₂, hy₂, rfl⟩ := hc_e
          rw [hd1_e y₂ hy₂] at heq
          have hy12 : y₁ = y₂ := hc_of_inj y₁ hy₁ y₂ hy₂ heq
          subst hy12
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hza, hze⟩ := Finset.mem_inter.mp hz
          simp only [e_of, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with hzy | hzw
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (ha_of_F0 y₁ hy₁)).2 hza (hzy ▸ hYC_sub hy₁)
          · exact hw_of_not_a y₁ hy₁ (hzw ▸ hza)
        · have hv := congrArg Fin.val heq
          rw [hd1_other c hc_a hc_e] at hv
          have := hc_ge y₁ hy₁; have := (d0 c).isLt; omega
    · by_cases ha_e : ∃ y ∈ Y_C, a = e_of y
      · obtain ⟨y₁, hy₁, rfl⟩ := ha_e
        rw [hd1_e y₁ hy₁] at heq
        by_cases hc_a : ∃ y ∈ Y_C, c = a_of y
        · obtain ⟨y₂, hy₂, rfl⟩ := hc_a
          rw [hd1_a y₂ hy₂] at heq
          have hy12 : y₁ = y₂ := hc_of_inj y₁ hy₁ y₂ hy₂ heq
          subst hy12
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hze, hza⟩ := Finset.mem_inter.mp hz
          simp only [e_of, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with hzy | hzw
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (ha_of_F0 y₁ hy₁)).2 hza (hzy ▸ hYC_sub hy₁)
          · exact hw_of_not_a y₁ hy₁ (hzw ▸ hza)
        · by_cases hc_e : ∃ y ∈ Y_C, c = e_of y
          · obtain ⟨y₂, hy₂, rfl⟩ := hc_e
            rw [hd1_e y₂ hy₂] at heq
            exact hne (congrArg e_of (hc_of_inj y₁ hy₁ y₂ hy₂ heq))
          · have hv := congrArg Fin.val heq
            rw [hd1_other c hc_a hc_e] at hv
            have := hc_ge y₁ hy₁; have := (d0 c).isLt; omega
      · by_cases hc_a : ∃ y ∈ Y_C, c = a_of y
        · obtain ⟨y₂, hy₂, rfl⟩ := hc_a
          rw [hd1_a y₂ hy₂] at heq
          have hv := congrArg Fin.val heq
          rw [hd1_other a ha_a ha_e] at hv
          have := hc_ge y₂ hy₂; have := (d0 a).isLt; omega
        · by_cases hc_e : ∃ y ∈ Y_C, c = e_of y
          · obtain ⟨y₂, hy₂, rfl⟩ := hc_e
            rw [hd1_e y₂ hy₂] at heq
            have hv := congrArg Fin.val heq
            rw [hd1_other a ha_a ha_e] at hv
            have := hc_ge y₂ hy₂; have := (d0 a).isLt; omega
          · have ha0 : a ∈ F0 := by
              rcases Finset.mem_union.mp ha with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).1
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact (ha_e ⟨y, hy, rfl⟩).elim
            have hc0 : c ∈ F0 := by
              rcases Finset.mem_union.mp hc with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).1
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact (hc_e ⟨y, hy, rfl⟩).elim
            have hv := congrArg Fin.val heq
            rw [hd1_other a ha_a ha_e, hd1_other c hc_a hc_e] at hv
            exact hd0 a ha0 c hc0 hne hmeet (Fin.ext hv)
  -- Step 4: Greedily color all remaining blocks in (F \ M) \ F_init!
  let rem := (F \ M) \ F_init
  let es := rem.toList
  have hes_nd : es.Nodup := Finset.nodup_toList rem
  have hes_toFinset : es.toFinset = rem := by ext a; simp [es]
  have hunion_FM : F_init ∪ es.toFinset = F \ M := by
    rw [hes_toFinset]; exact Finset.union_sdiff_of_subset hFinit_sub
  have hdeg_rem : ∀ e ∈ es,
      (((F_init ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1 := by
    intro e he
    rw [hunion_FM]
    have he_rem : e ∈ rem := Finset.mem_toList.mp he
    have heFM : e ∈ F \ M := (Finset.mem_sdiff.mp he_rem).1
    have heF : e ∈ F := (Finset.mem_sdiff.mp heFM).1
    have he_notM : e ∉ M := (Finset.mem_sdiff.mp heFM).2
    have he_notF0 : e ∉ F0 := fun h0 =>
      (Finset.mem_sdiff.mp he_rem).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, he_notM⟩))
    have hmeetC0 : ¬ Disjoint e C0 := fun hd => he_notF0 (Finset.mem_filter.mpr ⟨heF, hd⟩)
    rw [Finset.not_disjoint_iff] at hmeetC0
    obtain ⟨y, hye, hyC⟩ := hmeetC0
    have hyU := (Finset.mem_filter.mp hyC).1
    have hyhit := (Finset.mem_filter.mp hyC).2.1
    have hyT := (Finset.mem_filter.mp hyC).2.2
    -- e is a 2-block {y, w} with y ∈ C0 and w ∈ U!
    have he2U : (e ∩ U).card = 2 :=
      (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT e (Finset.mem_filter.mpr ⟨heF, hye⟩)
    have he_disjB : Disjoint e B := Finset.disjoint_left.mpr fun x hxe hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨heF, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxB⟩⟩⟩⟩
      omega
    have hadd : (e ∩ B).card + (e ∩ U).card = e.card := block_inter_B_add_inter_U B e
    have h0B : (e ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp he_disjB)
    have he2 : e.card = 2 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (e.erase y).card = 1 by rw [Finset.card_erase_of_mem hye, he2])
    have hwm := Finset.mem_erase.mp (hw.symm ▸ Finset.mem_singleton_self w)
    have hwU : w ∈ U := mem_U_iff.mpr (Finset.disjoint_left.mp he_disjB hwm.2)
    have heeq : e = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ e := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hye; exact hwm.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwm.1.symm, he2])).symm
    -- Bound neighbors of e in (F \ M).erase e by deg_{F\M}(y) - 1 + deg_{F\M}(w) - 1 ≤ (u - 3) + (u - 2) = 2u - 5!
    have hsub_u : ((F \ M).erase e).filter (fun a => (a ∩ e).Nonempty) ⊆
        ((F \ M).erase e).filter (fun a => y ∈ a) ∪ ((F \ M).erase e).filter (fun a => w ∈ a) := by
      intro a ha
      obtain ⟨ha1, z, hz⟩ := Finset.mem_filter.mp ha
      obtain ⟨hza, hze⟩ := Finset.mem_inter.mp hz
      rw [heeq] at hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha1, hza⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha1, hza⟩)
    -- At y ∈ C0 ⊆ Vcov M: y has a block m ∈ M and block e ∈ F \ M, so ≤ (u - 1) - 2 = u - 3
    obtain ⟨m, hmM, hym⟩ := mem_Vcov_iff.mp (hC0_cov hyC)
    have hmy_sub : ((F \ M).erase e).filter (fun a => y ∈ a) ⊆ ((T_of F y).erase m).erase e := by
      intro a ha
      obtain ⟨haer, hya⟩ := Finset.mem_filter.mp ha
      obtain ⟨hae, haFM⟩ := Finset.mem_erase.mp haer
      obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
      exact Finset.mem_erase.mpr ⟨hae, Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩⟩
    have hmTy : m ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
    have heTy : e ∈ (T_of F y).erase m :=
      Finset.mem_erase.mpr ⟨fun h => he_notM (h ▸ hmM), Finset.mem_filter.mpr ⟨heF, hye⟩⟩
    have hcy : (((F \ M).erase e).filter (fun a => y ∈ a)).card ≤ U.card - 3 := by
      have h1 := Finset.card_le_card hmy_sub
      have h2 := Finset.card_erase_add_one heTy
      have h3 := Finset.card_erase_add_one hmTy
      change (T_of F y).card = U.card - 1 at hyT
      omega
    -- At w ∈ U: w has block e ∈ T_of F w, so ≤ (u - 1) - 1 = u - 2
    have hmw_sub : ((F \ M).erase e).filter (fun a => w ∈ a) ⊆ (T_of F w).erase e := by
      intro a ha
      obtain ⟨haer, hwa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hae, haFM⟩ := Finset.mem_erase.mp haer
      exact Finset.mem_erase.mpr ⟨hae, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haFM).1, hwa⟩⟩
    have heTw : e ∈ T_of F w := Finset.mem_filter.mpr ⟨heF, hwm.2⟩
    have hTw_le : (T_of F w).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hwU
    have hcw : (((F \ M).erase e).filter (fun a => w ∈ a)).card ≤ U.card - 2 := by
      have h1 := Finset.card_le_card hmw_sub
      have h2 := Finset.card_erase_add_one heTw
      omega
    have hle := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨d, hd_init, hd_prop⟩ := greedy_color_extra_blocks F_init d1 hd1_prop es hes_nd
    (fun e he => (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).2) hdeg_rem
  rw [hunion_FM] at hd_prop
  refine ⟨d, hd_prop, ?_⟩
  intro y hy
  refine ⟨c_of y hy, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨a_of y, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (ha_of_T y hy)).1, ha_of_notM y hy⟩,
       (Finset.mem_filter.mp (ha_of_T y hy)).2⟩, ?_⟩
    rw [hd_init (a_of y) (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha_of_F0 y hy, ha_of_notM y hy⟩)),
        hd1_a y hy]
  · refine Finset.mem_image.mpr ⟨e_of y, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨he_of_F y hy, he_of_notM y hy⟩, Finset.mem_insert_self y _⟩, ?_⟩
    rw [hd_init (e_of y) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)),
        hd1_e y hy]

end E19H2R1H1



/- Full unconditional all-`n` proof of `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.H1`!
Closes BOTH `|C₀| ≤ |B₀ ∪ B₁| + 1` AND `|C₀| ≤ |B₀ ∪ B₁| + (|b| - |U|) + |W₃|` for ALL `n ≥ 20`
(including ALL `|C₀| = 1` and ALL `n ≤ 41` / `u ≤ 20`). -/

open Finset
open scoped Classical

namespace E19H2R1H1

open E19PairwiseBCollision

private lemma hitB_deg_sum {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2) :
    let U := U_of B
    let F := LU_of L B
    let D0 := D0_of F B
    let W3 := U.filter (fun y => 3 ≤ hitB_of F B y)
    let B01 := B.filter (fun x => (T_of F x).card ≤ 1)
    4 * (B.card - B01.card) ≤ 4 * (U.card - D0.card - W3.card) + W3.card * (W3.card - 1) := by
  intro U F D0 W3 B01
  let Fhit := Fhit_of F B
  let B2 := B2_of F B
  let W12 := (U \ D0) \ W3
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
  have hsum_Fhit_U : (Fhit.sum fun a => (a ∩ U).card) = (U \ D0).sum (hitB_of F B) := by
    have h1 : (Fhit.sum fun a => (a ∩ U).card) = U.sum fun y => (Fhit.filter (fun a => y ∈ a)).card := by
      trans (Fhit.sum fun a => (U.filter (fun y => y ∈ a)).card)
      · refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; ext y; simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
      · simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [h1]
    have hfilt : ∀ y : Fin n, (Fhit.filter (fun a => y ∈ a)).card = hitB_of F B y := fun y => by
      congr 1; ext a; simp only [Fhit, Fhit_of, Finset.mem_filter]; tauto
    simp_rw [hfilt]
    have hD0_sub : D0 ⊆ U := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hD0_sub]
    have hzero : D0.sum (hitB_of F B) = 0 := Finset.sum_eq_zero fun y hy => (Finset.mem_filter.mp hy).2
    rw [hzero, add_zero]
  have hLB : 4 * B2.card ≤ Fhit.sum fun a => (a ∩ U).card := by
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
      have h2 : 2 ≤ (a ∩ B).card := by
        calc 2 = ({x₁, x₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ (a ∩ B).card := Finset.card_le_card hsub
      have := haB_le1 a haF; omega
    calc 4 * B2.card = B2.sum (fun _ => 4) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ B2.sum (fun x => (T_of F x).sum (fun a => (a ∩ U).card)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h2 : (T_of F x).card = 2 := (Finset.mem_filter.mp hx).2
        calc 4 = (T_of F x).sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, h2]
          _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) :=
              Finset.sum_le_sum fun a ha => haU_ge2 a (Finset.mem_filter.mp ha).1
      _ = (B2.biUnion (T_of F)).sum (fun a => (a ∩ U).card) := (Finset.sum_biUnion hdisj).symm
      _ ≤ Fhit.sum (fun a => (a ∩ U).card) := Finset.sum_le_sum_of_subset hbi
  have hW3_sub : W3 ⊆ U \ D0 := fun y hy => by
    obtain ⟨hyU, hge3⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨hyU, fun hyD0 => by have := (Finset.mem_filter.mp hyD0).2; omega⟩
  have hW12_card : W12.card = U.card - D0.card - W3.card := by
    have hD0_sub : D0 ⊆ U := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hD0_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hW3_sub
    dsimp only [W12]; omega
  have hsum_split : (U \ D0).sum (hitB_of F B) = W12.sum (hitB_of F B) + W3.sum (hitB_of F B) := by
    rw [← Finset.sum_sdiff hW3_sub]
  have hW12_sum : W12.sum (hitB_of F B) ≤ 2 * W12.card := by
    calc W12.sum (hitB_of F B) ≤ W12.sum (fun _ => 2) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
          have hy_not : y ∉ W3 := (Finset.mem_sdiff.mp hy).2
          by_contra hgt; exact hy_not (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
      _ = 2 * W12.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_eq : ∀ S : Finset (Fin n), S.sum (hitB_of F B) = Fhit.sum (fun a => (a ∩ S).card) := fun S => by
    have hfilt : ∀ y : Fin n, hitB_of F B y = (Fhit.filter (fun a => y ∈ a)).card := fun y => by
      dsimp only [hitB_of]; congr 1; ext a; simp only [Fhit, Fhit_of, Finset.mem_filter]; tauto
    simp_rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hset : S.filter (fun y => y ∈ a) = a ∩ S := by
      ext y; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hset, Finset.card_eq_sum_ones]
  have hW3_eq := hS_eq W3
  have hW12_eq := hS_eq W12
  let F1 := Fhit.filter (fun a => (a ∩ W3).card = 1)
  let F2 := Fhit.filter (fun a => 2 ≤ (a ∩ W3).card)
  have hFhit_W3_split : Fhit.sum (fun a => (a ∩ W3).card) =
      F1.sum (fun a => (a ∩ W3).card) + F2.sum (fun a => (a ∩ W3).card) := by
    have hsub : F1 ∪ F2 ⊆ Fhit := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [← Finset.sum_sdiff hsub]
    have hzero : ((Fhit \ (F1 ∪ F2)).sum fun a => (a ∩ W3).card) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨haF, ha_not⟩ := Finset.mem_sdiff.mp ha
      have h1 : (a ∩ W3).card ≠ 1 := fun h => ha_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haF, h⟩))
      have h2 : ¬ 2 ≤ (a ∩ W3).card := fun h => ha_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haF, h⟩))
      omega
    rw [hzero, zero_add, Finset.sum_union hdisj]
  have hF1_bound : F1.sum (fun a => (a ∩ W3).card) ≤ 2 * W12.card := by
    have h1 : F1.sum (fun a => (a ∩ W3).card) ≤ F1.sum (fun a => (a ∩ W12).card) := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨haF, hcard1⟩ := Finset.mem_filter.mp ha
      have haLU := (Finset.mem_filter.mp haF).1
      have haB := (Finset.mem_filter.mp haF).2
      have h2U := haU_ge2 a haLU
      have hsub : a ∩ U ⊆ (a ∩ W12) ∪ (a ∩ W3) := fun y hy => by
        obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
        by_cases hyW3 : y ∈ W3
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hya, hyW3⟩)
        · have hy_not_D0 : y ∉ D0 := fun hyD0 => by
            have h0 := (Finset.mem_filter.mp hyD0).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haLU, hya, haB⟩⟩
            omega
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hya,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy_not_D0⟩, hyW3⟩⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    calc F1.sum (fun a => (a ∩ W3).card)
        ≤ F1.sum (fun a => (a ∩ W12).card) := h1
      _ ≤ Fhit.sum (fun a => (a ∩ W12).card) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = W12.sum (hitB_of F B) := hW12_eq.symm
      _ ≤ 2 * W12.card := hW12_sum
  have hF2_bound : F2.sum (fun a => (a ∩ W3).card) ≤ W3.card * (W3.card - 1) := by
    have hdisj : (F2 : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ W3).offDiag) := by
      intro a₁ ha₁ a₂ ha₂ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨h11, h12, hne_p⟩ := Finset.mem_offDiag.mp hp1
      obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp2
      have ha1L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1).1
      have ha2L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1).1
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h11).1, (Finset.mem_inter.mp h21).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp h22).1⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := by
        calc 2 = ({p.1, p.2} : Finset (Fin n)).card := (Finset.card_pair hne_p).symm
          _ ≤ (a₁ ∩ a₂).card := Finset.card_le_card hsub
      have h1 := hlin a₁ ha1L a₂ ha2L hne; omega
    have hbi_sub : F2.biUnion (fun a => (a ∩ W3).offDiag) ⊆ W3.offDiag := fun p hp => by
      obtain ⟨a, _, hp_in⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp_in
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp hp1).2, (Finset.mem_inter.mp hp2).2, hne⟩
    calc F2.sum (fun a => (a ∩ W3).card)
        ≤ F2.sum (fun a => (a ∩ W3).offDiag.card) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hge2 : 2 ≤ (a ∩ W3).card := (Finset.mem_filter.mp ha).2
          rw [Finset.offDiag_card]
          have hsq : (a ∩ W3).card + (a ∩ W3).card ≤ (a ∩ W3).card * (a ∩ W3).card := by
            calc (a ∩ W3).card + (a ∩ W3).card = 2 * (a ∩ W3).card := by ring
              _ ≤ (a ∩ W3).card * (a ∩ W3).card := Nat.mul_le_mul_right _ hge2
          omega
      _ = (F2.biUnion (fun a => (a ∩ W3).offDiag)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W3.offDiag.card := Finset.card_le_card hbi_sub
      _ = W3.card * (W3.card - 1) := by
          rw [Finset.offDiag_card]
          cases hW3 : W3.card with
          | zero => simp
          | succ m => simp [Nat.mul_succ]
  omega

set_option maxHeartbeats 1200000 in
/-- König `(b - 2)`-coloring of `G''` where every `x ∈ X_C` misses the top color `b - 3`,
valid whenever `X_C.card ≤ 1` OR `X_C.card ≤ (b - u) + W3.card` (with `7 ≤ W3.card`). -/
private lemma konig_avoiding_XC {n : ℕ} (B U B0 D0 W3 X_C : Finset (Fin n))
    (G'' : Finset (Fin n × Fin n))
    (hn0 : 0 < n) (hb4 : 4 ≤ B.card) (hub : U.card ≤ B.card)
    (hG''_sub : ∀ e ∈ G'', e.1 ∈ B ∧ e.2 ∈ U)
    (hB0_sub : B0 ⊆ B) (hD0_sub : D0 ⊆ U) (hW3_sub : W3 ⊆ U \ D0) (hXC_sub : X_C ⊆ B)
    (hXC_disj_B0 : Disjoint X_C B0)
    (hrow_le : ∀ x ∈ B, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 2)
    (hcol_le : ∀ y ∈ U, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 2)
    (hrow_nonB0 : ∀ x ∈ B \ B0, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 4)
    (hcol_W3 : ∀ y ∈ W3, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 3)
    (hrow_B0_miss2 : ∀ x ∈ B0, U.card - 2 ≤ (G''.filter (fun e => e.1 = x)).card)
    (hcol_C_miss2 : ∀ y ∈ U \ W3, B.card - 2 ≤ (G''.filter (fun e => e.2 = y)).card)
    (hrow_D0_miss2 : ∀ x ∈ B, D0.card - 2 ≤ (D0.filter (fun y => (x, y) ∈ G'')).card)
    (hB0_add_XC_le_D0 : B0.card + X_C.card ≤ D0.card)
    (hcase : X_C.card ≤ 1 ∨ (X_C.card ≤ (B.card - U.card) + W3.card ∧ 7 ≤ W3.card)) :
    ∃ c'' : Fin n × Fin n → Fin (B.card - 2),
      (∀ e ∈ G'', ∀ f ∈ G'', e ≠ f → adjacent e f → c'' e ≠ c'' f) ∧
      ∀ e ∈ G'', e.1 ∈ X_C → (c'' e).val < B.card - 3 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  by_cases hle1 : X_C.card ≤ 1
  · -- Subcase A: |X_C| ≤ 1: ordinary König (b - 2)-coloring + push_low on the single x* ∈ X_C!
    obtain ⟨c0_sub, hc0L, hc0R⟩ := E19AsympBlock.bipartite_edge_coloring G'' (B.card - 2)
      (fun x => by
        by_cases hx : x ∈ B
        · exact hrow_le x hx
        · have : G''.filter (fun e => e.1 = x) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he h => hx (h ▸ (hG''_sub e he).1)
          rw [this, Finset.card_empty]; omega)
      (fun y => by
        by_cases hy : y ∈ U
        · exact hcol_le y hy
        · have : G''.filter (fun e => e.2 = y) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he h => hy (h ▸ (hG''_sub e he).2)
          rw [this, Finset.card_empty]; omega)
    let c0 (e : Fin n × Fin n) : Fin (B.card - 2) :=
      if h : e ∈ G'' then c0_sub ⟨e, h⟩ else ⟨0, by omega⟩
    have hc0 : ∀ e ∈ G'', ∀ f ∈ G'', e ≠ f → adjacent e f → c0 e ≠ c0 f := by
      intro e he f hf hne hadj
      dsimp only [c0]; rw [dif_pos he, dif_pos hf]
      rcases hadj with h1 | h2
      · exact hc0L ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h1
      · exact hc0R ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h2
    by_cases h0 : X_C.card = 0
    · exact ⟨c0, hc0, fun e _ hx => ((Finset.card_eq_zero.mp h0 ▸ hx) |> Finset.notMem_empty _).elim⟩
    · obtain ⟨x_star, hx_eq⟩ := Finset.card_eq_one.mp (by omega : X_C.card = 1)
      have hxB : x_star ∈ B := hXC_sub (hx_eq.symm ▸ Finset.mem_singleton_self x_star)
      have hx_notB0 : x_star ∉ B0 :=
        Finset.disjoint_left.mp hXC_disj_B0 (hx_eq.symm ▸ Finset.mem_singleton_self x_star)
      let S_used := (G''.filter (fun e => e.1 = x_star)).image c0
      have hS_le : S_used.card ≤ B.card - 4 :=
        Finset.card_image_le.trans (hrow_nonB0 x_star (Finset.mem_sdiff.mpr ⟨hxB, hx_notB0⟩))
      obtain ⟨π, hπ_inj, hπ_low⟩ := exists_push_low_inj S_used
      refine ⟨fun e => π (c0 e), ?_, ?_⟩
      · intro e he f hf hne hadj heq; exact hc0 e he f hf hne hadj (hπ_inj heq)
      · intro e he hx
        have he1 : e.1 = x_star := Finset.mem_singleton.mp (hx_eq ▸ hx)
        have hc_in : c0 e ∈ S_used := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, he1⟩, rfl⟩
        have hlt := hπ_low (c0 e) hc_in
        dsimp only; omega
  · -- Subcase B: 2 ≤ |X_C| and |X_C| ≤ (b - u) + |W3| and 7 ≤ |W3|!
    have hcase2 : X_C.card ≤ (B.card - U.card) + W3.card ∧ 7 ≤ W3.card := by
      rcases hcase with h1 | h2
      · omega
      · exact h2
    obtain ⟨hXC_le, hW3_ge7⟩ := hcase2
    let A := B0.filter (fun x => (G''.filter (fun e => e.1 = x)).card = B.card - 2)
    let C := U \ W3
    have hA_sub_B0 : A ⊆ B0 := Finset.filter_subset _ _
    have hA_sub_B : A ⊆ B := hA_sub_B0.trans hB0_sub
    have hD0_sub_C : D0 ⊆ C := fun y hy =>
      Finset.mem_sdiff.mpr ⟨hD0_sub hy, fun hyW3 => (Finset.mem_sdiff.mp (hW3_sub hyW3)).2 hy⟩
    have hC_card : C.card = U.card - W3.card := by
      have hW3_U : W3 ⊆ U := hW3_sub.trans Finset.sdiff_subset
      have h := Finset.card_sdiff_add_card_eq_card hW3_U
      dsimp only [C]; omega
    have hA_card_le_B0 : A.card ≤ B0.card := Finset.card_le_card hA_sub_B0
    -- Step B1: Greedily match A into C in G''!
    have hdeg_A : ∀ x ∈ A, A.card ≤ (C.filter (fun y => (x, y) ∈ G'')).card := by
      intro x hxA
      have hxB0 : x ∈ B0 := hA_sub_B0 hxA
      have htot : (U.filter (fun y => (x, y) ∈ G'')).card = (G''.filter (fun e => e.1 = x)).card := by
        refine Finset.card_bij (fun y _ => (x, y))
          (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
          (fun e he => ?_)
        obtain ⟨heG, he1⟩ := Finset.mem_filter.mp he
        exact ⟨e.2, Finset.mem_filter.mpr ⟨(hG''_sub e heG).2, by rwa [← he1]⟩, Prod.ext he1.symm rfl⟩
      have hmiss : (U \ U.filter (fun y => (x, y) ∈ G'')).card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ G'') U)
        have h2 := hrow_B0_miss2 x hxB0
        omega
      have hC_sub_U : C ⊆ U := Finset.sdiff_subset
      have hmissC : (C \ C.filter (fun y => (x, y) ∈ G'')).card ≤ 2 := by
        refine (Finset.card_le_card (fun y hy => ?_)).trans hmiss
        obtain ⟨hyC, hy_not⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_sdiff.mpr ⟨hC_sub_U hyC, fun h => hy_not (Finset.mem_filter.mpr ⟨hyC, (Finset.mem_filter.mp h).2⟩)⟩
      have hC_split := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ G'') C)
      have hD0_le_C : D0.card ≤ C.card := Finset.card_le_card hD0_sub_C
      omega
    obtain ⟨fA, hfA_mem, hfA_inj⟩ := greedy_match_into A C (fun x y => (x, y) ∈ G'')
      (fun x hx => by convert hdeg_A x hx)
    -- Step B2: Match C' = C \ A.image fA into B' = (B \ X_C) \ A via hall_inj!
    let C' := C \ A.image fA
    let B' := (B \ X_C) \ A
    have hA_img_sub_C : A.image fA ⊆ C := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hfA_mem x hx).1
    have hA_img_card : (A.image fA).card = A.card := Finset.card_image_of_injOn hfA_inj
    have hC'_card : C'.card = C.card - A.card := by
      have h := Finset.card_sdiff_add_card_eq_card hA_img_sub_C
      dsimp only [C']; omega
    have hA_sub_BX : A ⊆ B \ X_C := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hA_sub_B hx, fun hxX => Finset.disjoint_left.mp hXC_disj_B0 hxX (hA_sub_B0 hx)⟩
    have hB'_card : B'.card = B.card - X_C.card - A.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hXC_sub
      have h2 := Finset.card_sdiff_add_card_eq_card hA_sub_BX
      dsimp only [B']; omega
    have hC'_le_B' : C'.card ≤ B'.card := by omega
    have hB'_sub_B : B' ⊆ B := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hC'_sub_C : C' ⊆ C := Finset.sdiff_subset
    -- Every y ∈ C' has ≥ B'.card - 2 neighbors in B' in G''
    have hdeg_C' : ∀ y ∈ C', B'.card - 2 ≤ (B'.filter (fun x => (x, y) ∈ G'')).card := by
      intro y hyC'
      have hyC : y ∈ C := hC'_sub_C hyC'
      have htot : (B.filter (fun x => (x, y) ∈ G'')).card = (G''.filter (fun e => e.2 = y)).card := by
        refine Finset.card_bij (fun x _ => (x, y))
          (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (fun e he => ?_)
        obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
        exact ⟨e.1, Finset.mem_filter.mpr ⟨(hG''_sub e heG).1, by rwa [← he2]⟩, Prod.ext rfl he2.symm⟩
      have hmiss : (B \ B.filter (fun x => (x, y) ∈ G'')).card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G'') B)
        have h2 := hcol_C_miss2 y hyC
        omega
      have hmissB' : (B' \ B'.filter (fun x => (x, y) ∈ G'')).card ≤ 2 := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans hmiss
        obtain ⟨hxB', hx_not⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hB'_sub_B hxB', fun h => hx_not (Finset.mem_filter.mpr ⟨hxB', (Finset.mem_filter.mp h).2⟩)⟩
      have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G'') B')
      omega
    -- Verify Hall's condition for C' into B' in G''!
    let adjC' : Fin n → Fin n → Prop := fun y x => (x, y) ∈ G''
    have hhall : ∀ S ⊆ C', S.card ≤ (S.biUnion fun y => B'.filter (fun x => adjC' y x)).card := by
      intro S hSC'
      by_cases hS0 : S = ∅
      · simp [hS0]
      by_cases hS_small : S.card ≤ B'.card - 2
      · obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        have hsub : B'.filter (fun x => adjC' y x) ⊆ S.biUnion fun z => B'.filter (fun x => adjC' z x) :=
          Finset.subset_biUnion_of_mem (fun z => B'.filter (fun x => adjC' z x)) hyS
        have hdeg := hdeg_C' y (hSC' hyS)
        exact (by omega : S.card ≤ B'.card - 2).trans (hdeg.trans (Finset.card_le_card hsub))
      · -- B'.card - 1 ≤ S.card! Then |S ∩ D0| ≥ 3, so EVERY x ∈ B' has a neighbor in S!
        have hS_le_C' : S.card ≤ C'.card := Finset.card_le_card hSC'
        have hXC_ge6 : 6 ≤ X_C.card := by omega
        have hC'_sdiff_S : (C' \ S).card ≤ 1 := by
          have h := Finset.card_sdiff_add_card_eq_card hSC'; omega
        have hSD0_ge3 : 3 ≤ (S ∩ D0).card := by
          have hsub : D0 ⊆ (S ∩ D0) ∪ (A.image fA) ∪ (C' \ S) := fun y hyD0 => by
            by_cases hyA : y ∈ A.image fA
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyA)
            · have hyC' : y ∈ C' := Finset.mem_sdiff.mpr ⟨hD0_sub_C hyD0, hyA⟩
              by_cases hyS : y ∈ S
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyS, hyD0⟩))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyC', hyS⟩)
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := Finset.card_union_le (S ∩ D0) (A.image fA)
          omega
        have hall_B' : B' ⊆ S.biUnion fun y => B'.filter (fun x => adjC' y x) := by
          intro x hxB'
          have hmissD0 : (D0 \ D0.filter (fun y => (x, y) ∈ G'')).card ≤ 2 := by
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ G'') D0)
            have h2 := hrow_D0_miss2 x (hB'_sub_B hxB')
            omega
          have hpos : 0 < ((S ∩ D0) \ (D0 \ D0.filter (fun y => (x, y) ∈ G''))).card := by
            have h := Finset.card_sdiff_add_card_inter (S ∩ D0) (D0 \ D0.filter (fun y => (x, y) ∈ G''))
            have hi : ((S ∩ D0) ∩ (D0 \ D0.filter (fun y => (x, y) ∈ G''))).card ≤
                (D0 \ D0.filter (fun y => (x, y) ∈ G'')).card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          obtain ⟨hySD, hy_not⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨hyS, hyD0⟩ := Finset.mem_inter.mp hySD
          have hxy : (x, y) ∈ G'' := by
            by_contra hnot
            exact hy_not (Finset.mem_sdiff.mpr ⟨hyD0, fun h => hnot (Finset.mem_filter.mp h).2⟩)
          exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hxB', hxy⟩⟩
        exact (hS_le_C'.trans hC'_le_B').trans (Finset.card_le_card hall_B')
    obtain ⟨fC_sub, hfC_sub_mem, hfC_sub_inj⟩ := hall_inj C' (fun y => B'.filter (fun x => adjC' y x)) hhall
    let fC (y : Fin n) : Fin n := if hy : y ∈ C' then fC_sub ⟨y, hy⟩ else y
    have hfC_mem : ∀ y ∈ C', fC y ∈ B' := fun y hy => by
      dsimp only [fC]; rw [dif_pos hy]; exact (Finset.mem_filter.mp (hfC_sub_mem ⟨y, hy⟩)).1
    have hfC_adj : ∀ y ∈ C', (fC y, y) ∈ G'' := fun y hy => by
      dsimp only [fC]; rw [dif_pos hy]; exact (Finset.mem_filter.mp (hfC_sub_mem ⟨y, hy⟩)).2
    have hfC_inj : Set.InjOn fC C' := fun y₁ hy₁ y₂ hy₂ heq => by
      have h1 : y₁ ∈ C' := Finset.mem_coe.mp hy₁
      have h2 : y₂ ∈ C' := Finset.mem_coe.mp hy₂
      dsimp only [fC] at heq; rw [dif_pos h1, dif_pos h2] at heq
      exact congrArg Subtype.val (hfC_sub_inj heq)
    -- Step B3: Combine into matching N = M_A ∪ M_C' ⊆ G'' covering A and C, avoiding X_C!
    let MA := A.image (fun x => (x, fA x))
    let MC := C'.image (fun y => (fC y, y))
    let N := MA ∪ MC
    have hN_sub : N ⊆ G'' := Finset.union_subset
      (fun e he => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he; exact (hfA_mem x hx).2)
      (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact hfC_adj y hy)
    have hN_match : ∀ e ∈ N, ∀ f ∈ N, e ≠ f → ¬ adjacent e f := by
      intro e he f hf hne hadj
      rcases Finset.mem_union.mp he with heA | heC <;> rcases Finset.mem_union.mp hf with hfA | hfC
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp heA
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hfA
        rcases hadj with h1 | h2
        · exact hne (by subst h1; rfl)
        · exact hne (by have := hfA_inj hx₁ hx₂ h2; subst this; rfl)
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp heA
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hfC
        rcases hadj with h1 | h2
        · dsimp only at h1; exact (Finset.mem_sdiff.mp (hfC_mem y₂ hy₂)).2 (h1 ▸ hx₁)
        · dsimp only at h2; exact (Finset.mem_sdiff.mp hy₂).2 (Finset.mem_image.mpr ⟨x₁, hx₁, h2⟩)
      · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp heC
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hfA
        rcases hadj with h1 | h2
        · dsimp only at h1; exact (Finset.mem_sdiff.mp (hfC_mem y₁ hy₁)).2 (h1.symm ▸ hx₂)
        · dsimp only at h2; exact (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_image.mpr ⟨x₂, hx₂, h2.symm⟩)
      · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp heC
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hfC
        rcases hadj with h1 | h2
        · exact hne (by have := hfC_inj hy₁ hy₂ h1; subst this; rfl)
        · exact hne (by subst h2; rfl)
    have hN_avoid_XC : ∀ e ∈ N, e.1 ∉ X_C := by
      intro e he hxX
      rcases Finset.mem_union.mp he with heA | heC
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp heA
        exact Finset.disjoint_left.mp hXC_disj_B0 hxX (hA_sub_B0 hx)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp heC
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hfC_mem y hy)).1).2 hxX
    -- Step B4: Δ(G'' \ N) ≤ B.card - 3!
    have hrow_sdiff : ∀ x : Fin n, ((G'' \ N).filter (fun e => e.1 = x)).card ≤ B.card - 3 := by
      intro x
      by_cases hxB : x ∈ B
      · by_cases hxA : x ∈ A
        · have heN : (x, fA x) ∈ N := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)
          have heG : (x, fA x) ∈ G''.filter (fun e => e.1 = x) := Finset.mem_filter.mpr ⟨hN_sub heN, rfl⟩
          have hsub : (G'' \ N).filter (fun e => e.1 = x) ⊆ (G''.filter (fun e => e.1 = x)).erase (x, fA x) := by
            intro e he
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
            obtain ⟨heG', he_notN⟩ := Finset.mem_sdiff.mp he1
            exact Finset.mem_erase.mpr ⟨fun h => he_notN (h ▸ heN), Finset.mem_filter.mpr ⟨heG', he2⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one heG
          have h3 := hrow_le x hxB
          omega
        · have hsub : (G'' \ N).filter (fun e => e.1 = x) ⊆ G''.filter (fun e => e.1 = x) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          have h1 := Finset.card_le_card hsub
          by_cases hxB0 : x ∈ B0
          · have hne : (G''.filter (fun e => e.1 = x)).card ≠ B.card - 2 := fun h =>
              hxA (Finset.mem_filter.mpr ⟨hxB0, h⟩)
            have h3 := hrow_le x hxB; omega
          · have h3 := hrow_nonB0 x (Finset.mem_sdiff.mpr ⟨hxB, hxB0⟩); omega
      · have : (G'' \ N).filter (fun e => e.1 = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hxB (h ▸ (hG''_sub e (Finset.mem_sdiff.mp he).1).1)
        rw [this, Finset.card_empty]; omega
    have hcol_sdiff : ∀ y : Fin n, ((G'' \ N).filter (fun e => e.2 = y)).card ≤ B.card - 3 := by
      intro y
      by_cases hyU : y ∈ U
      · by_cases hyC : y ∈ C
        · have hexN : ∃ e ∈ N, e.2 = y := by
            by_cases hyA : y ∈ A.image fA
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyA
              exact ⟨(x, fA x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩
            · have hyC' : y ∈ C' := Finset.mem_sdiff.mpr ⟨hyC, hyA⟩
              exact ⟨(fC y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyC', rfl⟩), rfl⟩
          obtain ⟨e₀, he₀N, he₀2⟩ := hexN
          have he₀G : e₀ ∈ G''.filter (fun e => e.2 = y) := Finset.mem_filter.mpr ⟨hN_sub he₀N, he₀2⟩
          have hsub : (G'' \ N).filter (fun e => e.2 = y) ⊆ (G''.filter (fun e => e.2 = y)).erase e₀ := by
            intro e he
            obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
            obtain ⟨heG', he_notN⟩ := Finset.mem_sdiff.mp he1
            exact Finset.mem_erase.mpr ⟨fun h => he_notN (h ▸ he₀N), Finset.mem_filter.mpr ⟨heG', he2⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one he₀G
          have h3 := hcol_le y hyU
          omega
        · have hyW3 : y ∈ W3 := by
            by_contra hnot; exact hyC (Finset.mem_sdiff.mpr ⟨hyU, hnot⟩)
          have hsub : (G'' \ N).filter (fun e => e.2 = y) ⊆ G''.filter (fun e => e.2 = y) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          exact (Finset.card_le_card hsub).trans (hcol_W3 y hyW3)
      · have : (G'' \ N).filter (fun e => e.2 = y) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hyU (h ▸ (hG''_sub e (Finset.mem_sdiff.mp he).1).2)
        rw [this, Finset.card_empty]; omega
    obtain ⟨c3_sub, hc3L, hc3R⟩ := E19AsympBlock.bipartite_edge_coloring (G'' \ N) (B.card - 3) hrow_sdiff hcol_sdiff
    let c3 (e : Fin n × Fin n) : Fin (B.card - 3) :=
      if h : e ∈ G'' \ N then c3_sub ⟨e, h⟩ else ⟨0, by omega⟩
    have hc3 : ∀ e ∈ G'' \ N, ∀ f ∈ G'' \ N, e ≠ f → adjacent e f → c3 e ≠ c3 f := by
      intro e he f hf hne hadj
      dsimp only [c3]; rw [dif_pos he, dif_pos hf]
      rcases hadj with h1 | h2
      · exact hc3L ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h1
      · exact hc3R ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h2
    let c'' (e : Fin n × Fin n) : Fin (B.card - 2) :=
      if e ∈ N then ⟨B.card - 3, by omega⟩ else ⟨(c3 e).val, by have := (c3 e).isLt; omega⟩
    refine ⟨c'', ?_, ?_⟩
    · intro e he f hf hne hadj heq
      have hv := congrArg Fin.val heq
      dsimp only [c''] at hv
      by_cases heN : e ∈ N <;> by_cases hfN : f ∈ N
      · exact hN_match e heN f hfN hne hadj
      · rw [if_pos heN, if_neg hfN] at hv; dsimp only at hv; have := (c3 f).isLt; omega
      · rw [if_neg heN, if_pos hfN] at hv; dsimp only at hv; have := (c3 e).isLt; omega
      · rw [if_neg heN, if_neg hfN] at hv
        exact hc3 e (Finset.mem_sdiff.mpr ⟨he, heN⟩) f (Finset.mem_sdiff.mpr ⟨hf, hfN⟩) hne hadj (Fin.ext hv)
    · intro e _ hxX
      have he_notN : e ∉ N := fun h => hN_avoid_XC e h hxX
      dsimp only [c'']; rw [if_neg he_notN]; exact (c3 e).isLt


end E19H2R1H1

open Finset E19PairwiseBCollision E19H2R1H1 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n L hn20 hsize hlin hcov _hcore _hnoNear hall_ge2
  rintro ⟨B, hB, h2B, hu10, hdb, _hbu, _hspan, _hLUcard, hd2, hd6, hc1, h5c, hB01_lt, hcase⟩
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  set D0 := D0_of F B
  set C0 := C0_of F B
  set B0 := B0_of F B
  set B1 := B1_of F B
  set B2 := B2_of F B
  set B01 := B.filter (fun x => (T_of F x).card ≤ 1)
  set W1 := U.filter (fun y => hitB_of F B y = 1)
  set W3 := U.filter (fun y => 3 ≤ hitB_of F B y)
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hub : U.card ≤ B.card := by omega
  have hb4 : 4 ≤ B.card := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  change 10 ≤ U.card at hu10
  change ∀ x ∈ B, (T_of F x).card ≤ 2 at hdb
  have hC0_sub_D0 : C0 ⊆ D0 := fun y hy => by
    obtain ⟨hyU, hy0, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyU, hy0⟩
  have hD0_sub_U : D0 ⊆ U := Finset.filter_subset _ _
  have hC0_sub_U : C0 ⊆ U := hC0_sub_D0.trans hD0_sub_U
  have hB0_sub_B01 : B0 ⊆ B01 := fun x hx => by
    obtain ⟨hxB, h0⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxB, by omega⟩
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
  -- Unify C0.card / D0.card / W3.card / B01.card with H1's let-bound expressions
  have hC0_eq_H1 : C0 = D0.filter (fun y => (T_of F y).card = U.card - 1) := by
    ext y; simp only [C0, C0_of, D0, D0_of, Finset.mem_filter]; tauto
  change 2 ≤ D0.card at hd2
  change D0.card + 6 ≤ U.card at hd6
  have hC0_ge1 : 1 ≤ C0.card := by rw [hC0_eq_H1]; exact hc1
  have h5c' : 5 * C0.card ≤ 3 * U.card + 1 := by rw [hC0_eq_H1]; exact h5c
  change B01.card < D0.card at hB01_lt
  have hcase' : C0.card ≤ B01.card + 1 ∨ C0.card ≤ B01.card + (B.card - U.card) + W3.card := by
    rw [hC0_eq_H1]; exact hcase
  -- Step 1: Reserved matching M covering S_all (Case 2 impossible since |B0| ≤ |B01| < |D0|!)
  have hx2_ex : ∃ x ∈ B, 2 ≤ (T_of F x).card := hall_ge2 B hB h2B
  have hres := exists_reserved_matching L B hB hlin hcov hdb hx2_ex (show 7 ≤ (U_of B).card by change 7 ≤ U.card; omega) hub
  have hcase1 : ∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧
      U.filter (fun y =>
        (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
        (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1)) ⊆ Vcov M := by
    rcases hres with h1 | ⟨_, _, _, hD0_B0, _⟩
    · exact h1
    · have hle : B0.card ≤ B01.card := Finset.card_le_card hB0_sub_B01
      change D0.card + 2 ≤ B0.card at hD0_B0
      omega
  obtain ⟨M, hMF, hMpd, hMd, hScov⟩ := hcase1
  have hC0_cov : C0 ⊆ Vcov M := fun y hy => by
    obtain ⟨hyU, hy0, hyT⟩ := Finset.mem_filter.mp hy
    change (T_of F y).card = U.card - 1 at hyT
    exact hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, by omega⟩⟩)
  -- Step 2: Degree sum bound gives 1 ≤ W3.card (and 7 ≤ W3.card whenever 2 ≤ C0.card - B01.card!)
  have hdegsum := hitB_deg_sum L B hB hlin hdb
  change 4 * (B.card - B01.card) ≤ 4 * (U.card - D0.card - W3.card) + W3.card * (W3.card - 1) at hdegsum
  have hW3_sub : W3 ⊆ U \ D0 := fun y hy => by
    obtain ⟨hyU, hge3⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨hyU, fun hyD0 => by have := (Finset.mem_filter.mp hyD0).2; omega⟩
  have hW3_pos : 1 ≤ W3.card := by
    by_contra h0
    have hW0 : W3.card = 0 := by omega
    rw [hW0] at hdegsum; omega
  have hW3_ge7_of_k2 : B01.card + 2 ≤ C0.card → 7 ≤ W3.card := by
    intro hk2
    have hC0_le_D0 : C0.card ≤ D0.card := Finset.card_le_card hC0_sub_D0
    by_contra hlt
    have hle6 : W3.card ≤ 6 := by omega
    have hmul : W3.card * (W3.card - 1) ≤ 5 * W3.card := by
      have : W3.card - 1 ≤ 5 := by omega
      calc W3.card * (W3.card - 1) ≤ W3.card * 5 := Nat.mul_le_mul_left _ this
        _ = 5 * W3.card := mul_comm _ _
    omega
  -- Step 3: Build φ : D0 → B covering B01, M_C, M_D, M_top, Y_C, X_C!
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
  have hMC_disj_MD : Disjoint M_C M_D := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have h2' := (Prod.mk.inj heq).2
    exact (Finset.mem_sdiff.mp hy₂).2 (h2' ▸ hy₁)
  -- Helper: every (x, y) ∈ B × D0 is in G
  have hBD0_in_G : ∀ x ∈ B, ∀ y ∈ D0, (x, y) ∈ G := by
    intro x hxB y hyD
    have hyU := (Finset.mem_filter.mp hyD).1
    have hy0 := (Finset.mem_filter.mp hyD).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    have hsub : col G y ⊆ B.image (fun z => (z, y)) := by
      intro e he
      obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
      have hx1 := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1
      exact Finset.mem_image.mpr ⟨e.1, hx1, Prod.ext rfl he2.symm⟩
    have himg_card : (B.image (fun z => (z, y))).card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have heq : col G y = B.image (fun z => (z, y)) :=
      Finset.eq_of_subset_of_card_le hsub (by change (col G y).card + hitB_of F B y = B.card at hcol; omega)
    have hmem : (x, y) ∈ col G y := heq ▸ Finset.mem_image.mpr ⟨x, hxB, rfl⟩
    exact (Finset.mem_filter.mp hmem).1
  have hMtop_sub_G : M_top ⊆ G := fun e he => by
    obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he
    exact hBD0_in_G (φ y) (hφ_B y hyD) y hyD
  have hYC_sub_C0 : Y_C ⊆ C0 := Finset.filter_subset _ _
  have hφ_YC_B2 : ∀ y ∈ Y_C, φ y ∈ B2 := fun y hy => by
    obtain ⟨hyC, hnot⟩ := Finset.mem_filter.mp hy
    rw [hB2_eq_sdiff]
    exact Finset.mem_sdiff.mpr ⟨hφ_B y (hC0_sub_D0 hyC), hnot⟩
  have hφ_YC_inj : Set.InjOn φ Y_C := hφ_inj.mono (hYC_sub_C0.trans hC0_sub_D0)
  have hXC_sub_B : X_C ⊆ B := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ_B y (hC0_sub_D0 (hYC_sub_C0 hy))
  have hXC_disj_B01 : Disjoint X_C B01 := Finset.disjoint_left.mpr fun x hxX hxB01 => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxX
    exact (Finset.mem_filter.mp hy).2 hxB01
  have hXC_disj_B0 : Disjoint X_C B0 := Finset.disjoint_of_subset_right hB0_sub_B01 hXC_disj_B01
  have hXC_card : X_C.card = C0.card - B01.card := by
    have h1 : X_C.card = Y_C.card := Finset.card_image_of_injOn hφ_YC_inj
    by_cases hle : C0.card ≤ B01.card
    · have hsub : C0.image φ ⊆ B01 := hφ_le hle
      have hY0 : Y_C = ∅ := Finset.filter_eq_empty_iff.mpr fun y hy hnot =>
        hnot (hsub (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      rw [h1, hY0, Finset.card_empty]; omega
    · have hgt : B01.card < C0.card := by omega
      have hsub : B01 ⊆ C0.image φ := hφ_gt hgt
      have hXeq : X_C = C0.image φ \ B01 := by
        ext x; simp only [X_C, Y_C, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨y, ⟨hyC, hnot⟩, rfl⟩; exact ⟨⟨y, hyC, rfl⟩, hnot⟩
        · rintro ⟨⟨y, hyC, rfl⟩, hnot⟩; exact ⟨y, ⟨hyC, hnot⟩, rfl⟩
      have himg : (C0.image φ).card = C0.card := Finset.card_image_of_injOn (hφ_inj.mono hC0_sub_D0)
      have hsd := Finset.card_sdiff_add_card_eq_card hsub
      rw [hXeq]; omega
  -- Step 4: Build M_1 = M1_D0 ∪ M1_W1 in G \ M_top covering D0 ∪ W1 and D0.image φ!
  obtain ⟨σ, hσ_mem, hσ_inj⟩ := exists_derangement D0 hd2
  let M1_D0 := D0.image (fun y => (φ (σ y), y))
  have hM1D0_sub_G : M1_D0 ⊆ G := fun e he => by
    obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he
    exact hBD0_in_G (φ (σ y)) (hφ_B (σ y) (hσ_mem y hyD).1) y hyD
  have hM1D0_disj_Mtop : Disjoint M1_D0 M_top := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have h1eq := (Prod.mk.inj heq).1
    have h2eq := (Prod.mk.inj heq).2
    subst h2eq
    exact (hσ_mem y₂ hy₁).2 (hφ_inj (hσ_mem y₂ hy₁).1 hy₁ h1eq.symm)
  -- Match W1 into B \ D0.image φ via greedy_match_into!
  let B_rem := B \ D0.image φ
  have hD0img_sub_B : D0.image φ ⊆ B := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ_B y hy
  have hD0img_card : (D0.image φ).card = D0.card := Finset.card_image_of_injOn hφ_inj
  have hBrem_card : B_rem.card = B.card - D0.card := by
    have h := Finset.card_sdiff_add_card_eq_card hD0img_sub_B
    dsimp only [B_rem]; omega
  have hW1_card_le : W1.card ≤ B_rem.card - 1 := by
    have hdisj1 : Disjoint D0 W1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hdisj2 : Disjoint (D0 ∪ W1) W3 := Finset.disjoint_left.mpr fun y h1 h3 => by
      have hge3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h1 with h0 | h1'
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1').2; omega
    have hsub : (D0 ∪ W1) ∪ W3 ⊆ U :=
      Finset.union_subset (Finset.union_subset hD0_sub_U (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hc1 := Finset.card_union_of_disjoint hdisj1
    have hc2 := Finset.card_union_of_disjoint hdisj2
    have hle := Finset.card_le_card hsub
    omega
  have hdeg_W1 : ∀ y ∈ W1, W1.card ≤ (B_rem.filter (fun x => (x, y) ∈ G)).card := by
    intro y hyW1
    have hyU := (Finset.mem_filter.mp hyW1).1
    have hy1 := (Finset.mem_filter.mp hyW1).2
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
      change (col G y).card + hitB_of F B y = B.card at hcol
      omega
    have hmiss_rem : (B_rem \ B_rem.filter (fun x => (x, y) ∈ G)).card ≤ 1 := by
      refine (Finset.card_le_card (fun x hx => ?_)).trans hmiss
      obtain ⟨hxR, hnot⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxR).1,
        fun h => hnot (Finset.mem_filter.mpr ⟨hxR, (Finset.mem_filter.mp h).2⟩)⟩
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G) B_rem)
    omega
  obtain ⟨f1, hf1_mem, hf1_inj⟩ := greedy_match_into W1 B_rem (fun y x => (x, y) ∈ G)
    (fun y hy => by convert hdeg_W1 y hy)
  let M1_W1 := W1.image (fun y => (f1 y, y))
  let M_1 := M1_D0 ∪ M1_W1
  have hM1_sub_G : M_1 ⊆ G := Finset.union_subset hM1D0_sub_G
    (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hf1_mem y hy).2)
  have hM1W1_disj_Mtop : Disjoint M1_W1 M_top := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have h2eq := (Prod.mk.inj heq).2
    have h0 := (Finset.mem_filter.mp hy₂).2
    have h1' := (Finset.mem_filter.mp hy₁).2
    rw [← h2eq] at h1'; omega
  have hM1_disj_Mtop : Disjoint M_1 M_top := Finset.disjoint_union_left.mpr ⟨hM1D0_disj_Mtop, hM1W1_disj_Mtop⟩
  -- Check M_C, M_D, M_1 are matchings (no two distinct edges share a row or column)!
  have hMtop_row_le1 : ∀ e ∈ M_top, ∀ f ∈ M_top, e.1 = f.1 → e = f := by
    intro e he f hf h1
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
    have := hφ_inj hy₁ hy₂ h1; subst this; rfl
  have hMtop_col_le1 : ∀ e ∈ M_top, ∀ f ∈ M_top, e.2 = f.2 → e = f := by
    intro e he f hf h2
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf
    dsimp only at h2; subst h2; rfl
  have hM1_row_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.1 = f.1 → e = f := by
    intro e he f hf h1
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf1
      have hσeq := hφ_inj (hσ_mem y₁ hy₁).1 (hσ_mem y₂ hy₂).1 h1
      have := hσ_inj hy₁ hy₂ hσeq; subst this; rfl
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      exact ((Finset.mem_sdiff.mp (hf1_mem y₂ hy₂).1).2
        (Finset.mem_image.mpr ⟨σ y₁, (hσ_mem y₁ hy₁).1, h1⟩)).elim
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf1
      exact ((Finset.mem_sdiff.mp (hf1_mem y₁ hy₁).1).2
        (Finset.mem_image.mpr ⟨σ y₂, (hσ_mem y₂ hy₂).1, h1.symm⟩)).elim
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      have := hf1_inj hy₁ hy₂ h1; subst this; rfl
  have hM1_col_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.2 = f.2 → e = f := by
    intro e he f hf h2
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf1
      dsimp only at h2; subst h2; rfl
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      dsimp only at h2; subst h2
      have h0 := (Finset.mem_filter.mp hy₁).2; have h1' := (Finset.mem_filter.mp hy₂).2; omega
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf1
      dsimp only at h2; subst h2
      have h0 := (Finset.mem_filter.mp hy₂).2; have h1' := (Finset.mem_filter.mp hy₁).2; omega
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf2
      dsimp only at h2; subst h2; rfl
  -- Step 5: k-shared-color extension d : F \ M → Fin (n - 1)!
  obtain ⟨d, hd_prop, hd_shared⟩ :=
    k_shared_color_extension L B hB hlin hcov hdb hu10 hub h5c' M hMF hMpd hMd hC0_cov Y_C hYC_sub_C0 φ hφ_YC_B2 hφ_YC_inj
  -- Step 6: Build G'' = (G \ M_top) \ M_1 and verify all degree bounds for konig_avoiding_XC!
  let G'' := (G \ M_top) \ M_1
  have hG''_sub_G : G'' ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hG''_sub : ∀ e ∈ G'', e.1 ∈ B ∧ e.2 ∈ U := fun e he =>
    Finset.mem_product.mp (Finset.mem_filter.mp (hG''_sub_G he)).1
  -- σ is surjective onto D0 (since InjOn σ D0 and maps D0 into D0)
  have hσ_surj : D0.image σ = D0 :=
    Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact (hσ_mem z hz).1)
      (by rw [Finset.card_image_of_injOn hσ_inj])
  have hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * (T_of F x).card ≤ U.card := by
    intro x hxB
    have hrow := row_crossG_card hB hlin hcov hxB
    have hsum : 2 * (T_of F x).card ≤ (T_of F x).sum (fun a => (a ∩ U).card) := by
      calc 2 * (T_of F x).card = (T_of F x).sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow
    omega
  have hrow_G_B0 : ∀ x ∈ B0, (G.filter (fun e => e.1 = x)).card = U.card := by
    intro x hxB0
    have hxB := (Finset.mem_filter.mp hxB0).1
    have h0 := (Finset.mem_filter.mp hxB0).2
    have hrow := row_crossG_card hB hlin hcov hxB
    have hTe : T_of F x = ∅ := Finset.card_eq_zero.mp h0
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow
    rw [hTe, Finset.sum_empty] at hrow; omega
  have hrow_in_Mtop_M1 : ∀ x ∈ D0.image φ,
      (G''.filter (fun e => e.1 = x)).card + 2 = (G.filter (fun e => e.1 = x)).card := by
    intro x hx
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
    have hy₁_in : y₁ ∈ D0.image σ := hσ_surj.symm ▸ hy₁
    obtain ⟨y₂, hy₂, hσ2⟩ := Finset.mem_image.mp hy₁_in
    let e₁ := (φ y₁, y₁)
    let e₂ := (φ (σ y₂), y₂)
    have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y₂, hy₂, rfl⟩)
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hM1_disj_Mtop he₂M (h ▸ he₁M)
    have hfilt_eq : G''.filter (fun e => e.1 = φ y₁) =
        ((G.filter (fun e => e.1 = φ y₁)).erase e₁).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, hn1⟩, hn2⟩, he1⟩
        exact ⟨fun h => hn2 (h ▸ he₂M), fun h => hn1 (h ▸ he₁M), heG, he1⟩
      · rintro ⟨hn2, hn1, heG, he1⟩
        refine ⟨⟨⟨heG, fun hM => hn1 (hMtop_row_le1 e hM e₁ he₁M he1)⟩,
          fun hM => hn2 (hM1_row_le1 e hM e₂ he₂M (he1.trans (congrArg φ hσ2.symm)))⟩, he1⟩
    rw [hfilt_eq]
    have he₁_in : e₁ ∈ G.filter (fun e => e.1 = φ y₁) := Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩
    have he₂_in : e₂ ∈ (G.filter (fun e => e.1 = φ y₁)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he₁_ne_e₂.symm, Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, congrArg φ hσ2⟩⟩
    have h1 := Finset.card_erase_add_one he₂_in
    have h2 := Finset.card_erase_add_one he₁_in
    omega
  have hrow_G''_le : ∀ x ∈ B, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 2 := by
    intro x hxB
    by_cases hxB0 : x ∈ B0
    · have hximg : x ∈ D0.image φ := hB01_sub_img (hB0_sub_B01 hxB0)
      have h1 := hrow_in_Mtop_M1 x hximg
      have h2 := hrow_G_B0 x hxB0
      omega
    · have hT1 : 1 ≤ (T_of F x).card := by
        by_contra h0; exact hxB0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
      have h1 : (G''.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hG''_sub_G)
      have h2 := hrow_G_bound x hxB
      omega
  have hrow_G''_nonB0 : ∀ x ∈ B \ B0, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 4 := by
    intro x hx
    obtain ⟨hxB, hx_notB0⟩ := Finset.mem_sdiff.mp hx
    by_cases hxB01 : x ∈ B01
    · have h1 := hrow_in_Mtop_M1 x (hB01_sub_img hxB01)
      have hT1 : 1 ≤ (T_of F x).card := by
        by_contra h0; exact hx_notB0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
      have h2 := hrow_G_bound x hxB
      omega
    · have hxB2 : x ∈ B2 := hB2_eq_sdiff ▸ Finset.mem_sdiff.mpr ⟨hxB, hxB01⟩
      have hT2 : (T_of F x).card = 2 := (Finset.mem_filter.mp hxB2).2
      have h1 : (G''.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hG''_sub_G)
      have h2 := hrow_G_bound x hxB
      omega
  have hrow_B0_miss2 : ∀ x ∈ B0, U.card - 2 ≤ (G''.filter (fun e => e.1 = x)).card := by
    intro x hxB0
    have h1 := hrow_in_Mtop_M1 x (hB01_sub_img (hB0_sub_B01 hxB0))
    have h2 := hrow_G_B0 x hxB0
    omega
  have hcol_G''_D0 : ∀ y ∈ D0, (G''.filter (fun e => e.2 = y)).card = B.card - 2 := by
    intro y hyD
    have hyU := hD0_sub_U hyD
    have hy0 := (Finset.mem_filter.mp hyD).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    let e₁ := (φ y, y)
    let e₂ := (φ (σ y), y)
    have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y, hyD, rfl⟩
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyD, rfl⟩)
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hM1_disj_Mtop he₂M (h ▸ he₁M)
    have hfilt_eq : G''.filter (fun e => e.2 = y) = ((G.filter (fun e => e.2 = y)).erase e₁).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, hn1⟩, hn2⟩, he2⟩
        exact ⟨fun h => hn2 (h ▸ he₂M), fun h => hn1 (h ▸ he₁M), heG, he2⟩
      · rintro ⟨hn2, hn1, heG, he2⟩
        refine ⟨⟨⟨heG, fun hM => hn1 (hMtop_col_le1 e hM e₁ he₁M he2)⟩,
          fun hM => hn2 (hM1_col_le1 e hM e₂ he₂M he2)⟩, he2⟩
    rw [hfilt_eq]
    have he₁_in : e₁ ∈ G.filter (fun e => e.2 = y) := Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩
    have he₂_in : e₂ ∈ (G.filter (fun e => e.2 = y)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he₁_ne_e₂.symm, Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, rfl⟩⟩
    have h1 := Finset.card_erase_add_one he₂_in
    have h2 := Finset.card_erase_add_one he₁_in
    omega
  have hcol_G''_W1 : ∀ y ∈ W1, (G''.filter (fun e => e.2 = y)).card = B.card - 2 := by
    intro y hyW1
    have hyU := (Finset.mem_filter.mp hyW1).1
    have hy1 := (Finset.mem_filter.mp hyW1).2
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
        obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp hM
        dsimp only at he2; subst he2
        have h0 := (Finset.mem_filter.mp hzD).2; omega
    rw [hfilt_eq]
    have he₂_in : e₂ ∈ G.filter (fun e => e.2 = y) := Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, rfl⟩
    have h1 := Finset.card_erase_add_one he₂_in
    omega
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
          have h1 : hitB_of F B y ≠ 1 := fun h => hyW1 (Finset.mem_filter.mpr ⟨hyU, h⟩)
          omega
        omega
  have hcol_W3 : ∀ y ∈ W3, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 3 := by
    intro y hyW3
    have hyU := (Finset.mem_filter.mp hyW3).1
    have hge3 := (Finset.mem_filter.mp hyW3).2
    have hyD : y ∉ D0 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hyW1 : y ∉ W1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    rw [hcol_G''_rest y hyU hyD hyW1]; omega
  have hcol_C_miss2 : ∀ y ∈ U \ W3, B.card - 2 ≤ (G''.filter (fun e => e.2 = y)).card := by
    intro y hyC
    obtain ⟨hyU, hy_notW3⟩ := Finset.mem_sdiff.mp hyC
    by_cases hyD : y ∈ D0
    · rw [hcol_G''_D0 y hyD]
    · by_cases hyW1 : y ∈ W1
      · rw [hcol_G''_W1 y hyW1]
      · rw [hcol_G''_rest y hyU hyD hyW1]
        have hle2 : hitB_of F B y ≤ 2 := by
          by_contra hgt; exact hy_notW3 (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
        omega
  have hrow_D0_miss2 : ∀ x ∈ B, D0.card - 2 ≤ (D0.filter (fun y => (x, y) ∈ G'')).card := by
    intro x hxB
    have hmiss : (D0 \ D0.filter (fun y => (x, y) ∈ G'')).card ≤ 2 := by
      have hsub : D0 \ D0.filter (fun y => (x, y) ∈ G'') ⊆
          (M_top.filter (fun e => e.1 = x)).image Prod.snd ∪ (M_1.filter (fun e => e.1 = x)).image Prod.snd := by
        intro y hy
        obtain ⟨hyD, hy_not⟩ := Finset.mem_sdiff.mp hy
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
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ G'') D0)
    omega
  have hB0_add_XC : B0.card + X_C.card ≤ D0.card := by
    have h1 : B0.card ≤ B01.card := Finset.card_le_card hB0_sub_B01
    have h2 : C0.card ≤ D0.card := Finset.card_le_card hC0_sub_D0
    omega
  have hcase_konig : X_C.card ≤ 1 ∨ (X_C.card ≤ (B.card - U.card) + W3.card ∧ 7 ≤ W3.card) := by
    rcases hcase' with h1 | h2
    · exact Or.inl (by omega)
    · by_cases hle1 : X_C.card ≤ 1
      · exact Or.inl hle1
      · exact Or.inr ⟨by omega, hW3_ge7_of_k2 (by omega)⟩
  -- Step 7: König (b - 2)-coloring c'' of G'' avoiding color b - 3 on all of X_C!
  obtain ⟨c'', hc''_prop, hc''_XC⟩ := konig_avoiding_XC B U B0 D0 W3 X_C G'' hn0 hb4 hub
    hG''_sub hB0_sub_B hD0_sub_U hW3_sub hXC_sub_B hXC_disj_B0
    hrow_G''_le hcol_G''_le hrow_G''_nonB0 hcol_W3 hrow_B0_miss2 hcol_C_miss2 hrow_D0_miss2
    hB0_add_XC hcase_konig
  -- Step 8: Independent row/column ranks r₁, r₂ + color_from_two_ranks + extend_from_coloring!
  let r₁ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_C then 0
    else if e ∈ G'' then (B.card - 2) - (c'' e).val
    else if e ∈ M_D then B.card - 1
    else B.card
  let r₂ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_D then 0
    else if e ∈ M_1 then 1
    else if e ∈ G'' then 2 + (c'' e).val
    else B.card
  -- Disjointness of the 4 parts M_C, M_D, M_1, G'' partitioning G
  have hG_part : ∀ e ∈ G, e ∈ M_C ∨ e ∈ M_D ∨ e ∈ M_1 ∨ e ∈ G'' := by
    intro e he
    by_cases h1 : e ∈ M_top
    · rw [hMtop_eq] at h1
      rcases Finset.mem_union.mp h1 with hC | hD
      · exact Or.inl hC
      · exact Or.inr (Or.inl hD)
    · by_cases h2 : e ∈ M_1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he, h1⟩, h2⟩)))
  have hMC_not_MD : ∀ e ∈ M_C, e ∉ M_D := fun e h => Finset.disjoint_left.mp hMC_disj_MD h
  have hMC_not_M1 : ∀ e ∈ M_C, e ∉ M_1 := fun e h =>
    Finset.disjoint_right.mp hM1_disj_Mtop (hMtop_eq.symm ▸ Finset.mem_union_left _ h)
  have hMD_not_M1 : ∀ e ∈ M_D, e ∉ M_1 := fun e h =>
    Finset.disjoint_right.mp hM1_disj_Mtop (hMtop_eq.symm ▸ Finset.mem_union_right _ h)
  have hMC_not_G'' : ∀ e ∈ M_C, e ∉ G'' := fun e h hG'' =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hG'').1).2 (hMtop_eq.symm ▸ Finset.mem_union_left _ h)
  have hMD_not_G'' : ∀ e ∈ M_D, e ∉ G'' := fun e h hG'' =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hG'').1).2 (hMtop_eq.symm ▸ Finset.mem_union_right _ h)
  have hM1_not_G'' : ∀ e ∈ M_1, e ∉ G'' := fun e h hG'' => (Finset.mem_sdiff.mp hG'').2 h
  have hr₁_MC : ∀ e ∈ M_C, r₁ e = 0 := fun e h => by dsimp only [r₁]; rw [if_pos h]
  have hr₁_G'' : ∀ e ∈ G'', r₁ e = (B.card - 2) - (c'' e).val := fun e h => by
    dsimp only [r₁]; rw [if_neg (fun hC => hMC_not_G'' e hC h), if_pos h]
  have hr₁_MD : ∀ e ∈ M_D, r₁ e = B.card - 1 := fun e h => by
    dsimp only [r₁]; rw [if_neg (fun hC => hMC_not_MD e hC h), if_neg (hMD_not_G'' e h), if_pos h]
  have hr₁_M1 : ∀ e ∈ M_1, r₁ e = B.card := fun e h => by
    dsimp only [r₁]
    rw [if_neg (fun hC => hMC_not_M1 e hC h), if_neg (hM1_not_G'' e h), if_neg (fun hD => hMD_not_M1 e hD h)]
  have hr₂_MD : ∀ e ∈ M_D, r₂ e = 0 := fun e h => by dsimp only [r₂]; rw [if_pos h]
  have hr₂_M1 : ∀ e ∈ M_1, r₂ e = 1 := fun e h => by
    dsimp only [r₂]; rw [if_neg (fun hD => hMD_not_M1 e hD h), if_pos h]
  have hr₂_G'' : ∀ e ∈ G'', r₂ e = 2 + (c'' e).val := fun e h => by
    dsimp only [r₂]; rw [if_neg (fun hD => hMD_not_G'' e hD h), if_neg (fun h1 => hM1_not_G'' e h1 h), if_pos h]
  have hr₂_MC : ∀ e ∈ M_C, r₂ e = B.card := fun e h => by
    dsimp only [r₂]
    rw [if_neg (hMC_not_MD e h), if_neg (hMC_not_M1 e h), if_neg (hMC_not_G'' e h)]
  -- Verify hr₁ and hr₂!
  have hr₁_inj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f := by
    intro e he f hf hne h1
    rcases hG_part e he with heC | heD | he1 | heG <;>
    rcases hG_part f hf with hfC | hfD | hf1 | hfG
    · exact (hne (hMtop_row_le1 e (hMtop_eq.symm ▸ Finset.mem_union_left _ heC) f
        (hMtop_eq.symm ▸ Finset.mem_union_left _ hfC) h1)).elim
    · rw [hr₁_MC e heC, hr₁_MD f hfD]; omega
    · rw [hr₁_MC e heC, hr₁_M1 f hf1]; omega
    · rw [hr₁_MC e heC, hr₁_G'' f hfG]; have := (c'' f).isLt; omega
    · rw [hr₁_MD e heD, hr₁_MC f hfC]; omega
    · exact (hne (hMtop_row_le1 e (hMtop_eq.symm ▸ Finset.mem_union_right _ heD) f
        (hMtop_eq.symm ▸ Finset.mem_union_right _ hfD) h1)).elim
    · rw [hr₁_MD e heD, hr₁_M1 f hf1]; omega
    · rw [hr₁_MD e heD, hr₁_G'' f hfG]; have := (c'' f).isLt; omega
    · rw [hr₁_M1 e he1, hr₁_MC f hfC]; omega
    · rw [hr₁_M1 e he1, hr₁_MD f hfD]; omega
    · exact (hne (hM1_row_le1 e he1 f hf1 h1)).elim
    · rw [hr₁_M1 e he1, hr₁_G'' f hfG]; have := (c'' f).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_MC f hfC]; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_MD f hfD]; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_M1 f hf1]; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_G'' f hfG]
      intro heq
      have hce := (c'' e).isLt; have hcf := (c'' f).isLt
      exact hc''_prop e heG f hfG hne (Or.inl h1) (Fin.ext (by omega))
  have hr₂_inj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f := by
    intro e he f hf hne h2
    rcases hG_part e he with heC | heD | he1 | heG <;>
    rcases hG_part f hf with hfC | hfD | hf1 | hfG
    · exact (hne (hMtop_col_le1 e (hMtop_eq.symm ▸ Finset.mem_union_left _ heC) f
        (hMtop_eq.symm ▸ Finset.mem_union_left _ hfC) h2)).elim
    · rw [hr₂_MC e heC, hr₂_MD f hfD]; omega
    · rw [hr₂_MC e heC, hr₂_M1 f hf1]; omega
    · rw [hr₂_MC e heC, hr₂_G'' f hfG]; have := (c'' f).isLt; omega
    · rw [hr₂_MD e heD, hr₂_MC f hfC]; omega
    · exact (hne (hMtop_col_le1 e (hMtop_eq.symm ▸ Finset.mem_union_right _ heD) f
        (hMtop_eq.symm ▸ Finset.mem_union_right _ hfD) h2)).elim
    · rw [hr₂_MD e heD, hr₂_M1 f hf1]; omega
    · rw [hr₂_MD e heD, hr₂_G'' f hfG]; have := (c'' f).isLt; omega
    · rw [hr₂_M1 e he1, hr₂_MC f hfC]; omega
    · rw [hr₂_M1 e he1, hr₂_MD f hfD]; omega
    · exact (hne (hM1_col_le1 e he1 f hf1 h2)).elim
    · rw [hr₂_M1 e he1, hr₂_G'' f hfG]; have := (c'' f).isLt; omega
    · rw [hr₂_G'' e heG, hr₂_MC f hfC]; have := (c'' e).isLt; omega
    · rw [hr₂_G'' e heG, hr₂_MD f hfD]; have := (c'' e).isLt; omega
    · rw [hr₂_G'' e heG, hr₂_M1 f hf1]; have := (c'' e).isLt; omega
    · rw [hr₂_G'' e heG, hr₂_G'' f hfG]
      intro heq
      exact hc''_prop e heG f hfG hne (Or.inr h2) (Fin.ext (by omega))
  -- Define lists and compute list size lower bounds!
  let R (v : Fin n) : Finset (Finset (Fin n)) := (F \ M).filter (fun a => v ∈ a)
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) :=
    Finset.univ \ ((R e.1).image d ∪ (R e.2).image d)
  have hRx_le : ∀ x ∈ B, (R x).card ≤ (T_of F x).card := fun x _ =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hRy_le : ∀ y ∈ U,
      (y ∈ C0 → (R y).card ≤ U.card - 2) ∧
      (y ∈ D0 \ C0 → (R y).card ≤ U.card - 3) ∧
      (y ∈ W1 → (R y).card ≤ U.card - 2) ∧
      (R y).card ≤ U.card - 1 := by
    intro y hyU
    have hTy_le : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    have hR_sub_T : R y ⊆ T_of F y := Finset.filter_subset_filter _ Finset.sdiff_subset
    have hR_cov : y ∈ Vcov M → (R y).card + 1 ≤ (T_of F y).card := fun hcovy => by
      obtain ⟨m, hmM, hym⟩ := mem_Vcov_iff.mp hcovy
      have hmT : m ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
      have hsub : R y ⊆ (T_of F y).erase m := fun a ha => by
        obtain ⟨haFM, hya⟩ := Finset.mem_filter.mp ha
        obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
        exact Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one hmT
      omega
    refine ⟨?_, ?_, ?_, (Finset.card_le_card hR_sub_T).trans hTy_le⟩
    · intro hyC; have := hR_cov (hC0_cov hyC); omega
    · intro hyDC
      obtain ⟨hyD, hy_notC⟩ := Finset.mem_sdiff.mp hyDC
      have hy0 := (Finset.mem_filter.mp hyD).2
      have hne : (T_of F y).card ≠ U.card - 1 := fun h =>
        hy_notC (Finset.mem_filter.mpr ⟨hyU, hy0, h⟩)
      by_cases hge : U.card - 2 ≤ (T_of F y).card
      · have hcovy := hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, hge⟩⟩)
        have := hR_cov hcovy; omega
      · have := Finset.card_le_card hR_sub_T; omega
    · intro hyW1
      have hy1 := (Finset.mem_filter.mp hyW1).2
      by_cases heq : (T_of F y).card = U.card - 1
      · have hcovy := hScov (Finset.mem_filter.mpr ⟨hyU, Or.inr ⟨hy1, heq⟩⟩)
        have := hR_cov hcovy; omega
      · have := Finset.card_le_card hR_sub_T; omega
  have hlists_ge : ∀ e ∈ G,
      (n - 1) - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le ((R e.1).image d) ((R e.2).image d)
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hlists_shared : ∀ e ∈ G,
      (∃ c, c ∈ (R e.1).image d ∧ c ∈ (R e.2).image d) →
      (n - 1) + 1 - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _ ⟨c, hc1, hc2⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_add_card_inter ((R e.1).image d) ((R e.2).image d)
    have hi : 1 ≤ (((R e.1).image d) ∩ ((R e.2).image d)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hc1, hc2⟩⟩
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  -- Helper: split outdeg(e) into row-part + col-part!
  have hout_split : ∀ e ∈ G,
      (G.filter (directs₂ r₁ r₂ e)).card ≤
      (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card +
      (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card := by
    intro e _
    have hsub : G.filter (directs₂ r₁ r₂ e) ⊆
        G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ∪
        G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) := by
      intro f hf
      obtain ⟨hfG, hd⟩ := Finset.mem_filter.mp hf
      rcases hd with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Verify outdeg(e) < (lists e).card for EVERY e ∈ G!
  have hout_lt : ∀ e ∈ G, (G.filter (directs₂ r₁ r₂ e)).card < (lists e).card := by
    intro e heG
    have hxB : e.1 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).2
    have hRx := hRx_le e.1 hxB
    have hdbx := hdb e.1 hxB
    have ⟨hRyC, hRyDC, hRyW1, hRyAll⟩ := hRy_le e.2 hyU
    have hsplit := hout_split e heG
    rcases hG_part e heG with heC | heD | he1 | heG''
    · -- Case 1: e ∈ M_C (r₁ e = 0, r₂ e = b)
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card = 0 := by
        rw [hr₁_MC e heC]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - 1 := by
        have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆ (G.filter (fun f => f.2 = e.2)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.2 = e.2))
        have hcol := col_crossG_card hB hsize hlin hcov hyU
        change (G.filter (fun f => f.2 = e.2)).card + hitB_of F B e.2 = B.card at hcol
        omega
      obtain ⟨y, hyC, heq⟩ := Finset.mem_image.mp heC
      have he1 : e.1 = φ y := congrArg Prod.fst heq.symm
      have he2 : e.2 = y := congrArg Prod.snd heq.symm
      have hRy := hRyC (he2 ▸ hyC)
      by_cases hxB01 : e.1 ∈ B01
      · have hTx1 : (T_of F e.1).card ≤ 1 := (Finset.mem_filter.mp hxB01).2
        have hL := hlists_ge e heG
        omega
      · have hyYC : y ∈ Y_C := Finset.mem_filter.mpr ⟨hyC, he1 ▸ hxB01⟩
        have hsh := hd_shared y hyYC
        rw [← he1, ← he2] at hsh
        have hL := hlists_shared e heG hsh
        omega
    · -- Case 2: e ∈ M_D (r₂ e = 0, r₁ e = b - 1)
      have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
        rw [hr₂_MD e heD]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ B.card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.1 = e.1))
        have hrow := hrow_G_bound e.1 hxB
        omega
      obtain ⟨y, hyDC, heq⟩ := Finset.mem_image.mp heD
      have he2 : e.2 = y := congrArg Prod.snd heq.symm
      have hRy := hRyDC (he2 ▸ hyDC)
      have hL := hlists_ge e heG
      omega
    · -- Case 3: e ∈ M_1 (r₂ e = 1, r₁ e = b)
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card + 2 * (T_of F e.1).card ≤ U.card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.1 = e.1))
        have hrow := hrow_G_bound e.1 hxB
        omega
      have hL := hlists_ge e heG
      by_cases hyDC : e.2 ∈ D0 \ C0
      · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ 1 := by
          rw [hr₂_M1 e he1]
          have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < 1) ⊆ M_D.filter (fun f => f.2 = e.2) := by
            intro f hf
            obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
            rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
            · rw [hr₂_MC f hfC] at hlt; omega
            · exact Finset.mem_filter.mpr ⟨hfD, h2⟩
            · rw [hr₂_M1 f hf1] at hlt; omega
            · rw [hr₂_G'' f hfG'] at hlt; omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_col_le1 f₁ (hMtop_eq.symm ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hf₁).1)
              f₂ (hMtop_eq.symm ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
        have hRy := hRyDC hyDC
        omega
      · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
          rw [hr₂_M1 e he1]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfG ⟨h2, hlt⟩ => ?_)
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · rw [hr₂_MC f hfC] at hlt; omega
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hfD
            exact hyDC (h2 ▸ hy)
          · rw [hr₂_M1 f hf1] at hlt; omega
          · rw [hr₂_G'' f hfG'] at hlt; omega
        have hyCW : e.2 ∈ C0 ∨ e.2 ∈ W1 := by
          rcases Finset.mem_union.mp he1 with h1 | h2
          · obtain ⟨y, hyD, heq⟩ := Finset.mem_image.mp h1
            have he2 : e.2 = y := congrArg Prod.snd heq.symm
            by_cases hyC : e.2 ∈ C0
            · exact Or.inl hyC
            · exact (hyDC (Finset.mem_sdiff.mpr ⟨he2 ▸ hyD, hyC⟩)).elim
          · obtain ⟨y, hyW, heq⟩ := Finset.mem_image.mp h2
            exact Or.inr ((congrArg Prod.snd heq.symm) ▸ hyW)
        have hRy : (R e.2).card ≤ U.card - 2 := by
          rcases hyCW with hC | hW
          · exact hRyC hC
          · exact hRyW1 hW
        omega
    · -- Case 4: e ∈ G'' (r₁ e = (b - 2) - c''(e), r₂ e = 2 + c''(e))!
      set t := (c'' e).val
      have ht_lt : t < B.card - 2 := (c'' e).isLt
      -- Bound row out-degree at e:
      -- edges f ∈ G with f.1 = e.1 and r₁ f < (b - 2) - t are:
      --   (i) at most 1 edge in M_C (only if e.1 ∈ C0.image φ), AND
      --   (ii) edges in G'' with t < (c'' f).val!
      have hout1_G'' : (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).card ≤
          if e.1 ∈ X_C then (B.card - 4) - t else (B.card - 3) - t := by
        let S := (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).image (fun f => (c'' f).val)
        have hcard_eq : S.card = (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).card := by
          refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
          by_contra hne
          exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inl (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq)
        by_cases hxX : e.1 ∈ X_C
        · rw [if_pos hxX, ← hcard_eq]
          have hsub : S ⊆ Finset.Ico (t + 1) (B.card - 3) := fun k hk => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨hfG, hf1, hflt⟩ := Finset.mem_filter.mp hf
            have hfX : f.1 ∈ X_C := hf1 ▸ hxX
            exact Finset.mem_Ico.mpr ⟨by omega, hc''_XC f hfG hfX⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        · rw [if_neg hxX, ← hcard_eq]
          have hsub : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨_, _, hflt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_Ico.mpr ⟨by omega, (c'' f).isLt⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤
          if e.1 ∈ B01 then (B.card - 2) - t else (B.card - 3) - t := by
        rw [hr₁_G'' e heG'']
        change (G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t)).card ≤ _
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t) ⊆
            M_C.filter (fun f => f.1 = e.1) ∪ G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val) := by
          intro f hf
          obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
          rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfC, hf1⟩)
          · rw [hr₁_MD f hfD] at hlt; omega
          · rw [hr₁_M1 f hf1'] at hlt; omega
          · rw [hr₁_G'' f hfG'] at hlt
            have := (c'' f).isLt
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf1, by omega⟩)
        have hMC_le : (M_C.filter (fun f => f.1 = e.1)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_row_le1 f₁ (hMtop_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hf₁).1)
              f₂ (hMtop_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases hxB01 : e.1 ∈ B01
        · rw [if_pos hxB01]
          have hx_notX : e.1 ∉ X_C := Finset.disjoint_right.mp hXC_disj_B01 hxB01
          rw [if_neg hx_notX] at hout1_G''
          omega
        · rw [if_neg hxB01]
          by_cases hxX : e.1 ∈ X_C
          · rw [if_pos hxX] at hout1_G''
            have ht_lt3 : t < B.card - 3 := hc''_XC e heG'' hxX
            omega
          · have hMC0 : (M_C.filter (fun f => f.1 = e.1)).card = 0 := by
              refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfC hf1 => ?_)
              obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp hfC
              dsimp only at hf1
              have hyYC : y ∈ Y_C := Finset.mem_filter.mpr ⟨hyC, hf1.symm ▸ hxB01⟩
              exact hxX (Finset.mem_image.mpr ⟨y, hyYC, hf1⟩)
            rw [if_neg hxX] at hout1_G''
            omega
      -- Bound col out-degree at e:
      -- edges f ∈ G with f.2 = e.2 and r₂ f < 2 + t are:
      --   (i) G'' edges with (c'' f).val < t (at most t),
      --   (ii) M_D edge (only if e.2 ∈ D0 \ C0, at most 1),
      --   (iii) M_1 edge (only if e.2 ∈ D0 ∪ W1, at most 1)!
      have hout2_G'' : (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).card ≤ t := by
        let S := (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).image (fun f => (c'' f).val)
        have hcard_eq : S.card = (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).card := by
          refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
          by_contra hne
          exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inr (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq)
        rw [← hcard_eq]
        have hsub : S ⊆ Finset.range t := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      have hout2_sub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆
          (M_D.filter (fun f => f.2 = e.2) ∪ M_1.filter (fun f => f.2 = e.2)) ∪
          G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t) := by
        intro f hf
        obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
        rw [hr₂_G'' e heG''] at hlt
        rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
        · rw [hr₂_MC f hfC] at hlt; omega
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfD, hf2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩))
        · rw [hr₂_G'' f hfG'] at hlt
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
      have hMD_col_le : (M_D.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0 \ C0 then 1 else 0 := by
        by_cases h : e.2 ∈ D0 \ C0
        · rw [if_pos h]
          exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_col_le1 f₁ (hMtop_eq.symm ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hf₁).1)
              f₂ (hMtop_eq.symm ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        · rw [if_neg h]
          refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfD hf2 => ?_))
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hfD
          exact h (hf2 ▸ hy)
      have hM1_col_le : (M_1.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0 ∨ e.2 ∈ W1 then 1 else 0 := by
        by_cases h : e.2 ∈ D0 ∨ e.2 ∈ W1
        · rw [if_pos h]
          exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        · rw [if_neg h]
          refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf1 hf2 => ?_))
          rcases Finset.mem_union.mp hf1 with h1 | h2
          · obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp h1; exact h (Or.inl (hf2 ▸ hyD))
          · obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp h2; exact h (Or.inr (hf2 ▸ hyW))
      have hout2_le := ((Finset.card_le_card hout2_sub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add (Finset.card_union_le _ _) hout2_G'')
      have hL := hlists_ge e heG
      by_cases hxB01 : e.1 ∈ B01
      · have hTx1 : (T_of F e.1).card ≤ 1 := (Finset.mem_filter.mp hxB01).2
        rw [if_pos hxB01] at hout1
        by_cases hyDC : e.2 ∈ D0 \ C0
        · have hyD : e.2 ∈ D0 := (Finset.mem_sdiff.mp hyDC).1
          rw [if_pos hyDC] at hMD_col_le
          rw [if_pos (Or.inl hyD)] at hM1_col_le
          have hRy := hRyDC hyDC
          omega
        · rw [if_neg hyDC] at hMD_col_le
          by_cases hyDW : e.2 ∈ D0 ∨ e.2 ∈ W1
          · rw [if_pos hyDW] at hM1_col_le
            have hRy : (R e.2).card ≤ U.card - 2 := by
              rcases hyDW with hyD | hyW
              · by_cases hyC : e.2 ∈ C0
                · exact hRyC hyC
                · exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
              · exact hRyW1 hyW
            omega
          · rw [if_neg hyDW] at hM1_col_le
            omega
      · rw [if_neg hxB01] at hout1
        by_cases hyDC : e.2 ∈ D0 \ C0
        · have hyD : e.2 ∈ D0 := (Finset.mem_sdiff.mp hyDC).1
          rw [if_pos hyDC] at hMD_col_le
          rw [if_pos (Or.inl hyD)] at hM1_col_le
          have hRy := hRyDC hyDC
          omega
        · rw [if_neg hyDC] at hMD_col_le
          by_cases hyDW : e.2 ∈ D0 ∨ e.2 ∈ W1
          · rw [if_pos hyDW] at hM1_col_le
            have hRy : (R e.2).card ≤ U.card - 2 := by
              rcases hyDW with hyD | hyW
              · by_cases hyC : e.2 ∈ C0
                · exact hRyC hyC
                · exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
              · exact hRyW1 hyW
            omega
          · rw [if_neg hyDW] at hM1_col_le
            omega
  -- Apply color_from_two_ranks + extend_from_coloring!
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨cG, hcG_mem, hcG_prop⟩ := color_from_two_ranks G r₁ r₂ z0 hr₁_inj hr₂_inj lists hout_lt
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d hd_prop cG
    (fun e heG => (Finset.mem_sdiff.mp (hcG_mem e heG)).2) hcG_prop

