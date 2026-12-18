import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1

/-!
# Four terminal sums and two translates

Freeze the prefix A through 325. Only the holes among 326,...,329 matter.
Pick a translate x+A hitting the first hole. If x = 326 then it hits
326, 327 and at least one of 328 and 329. Otherwise x and x+1 together
with the sums preceding the first hole leave at most one hole.
Thus only one more translate can be necessary.

Each translate costs two ordered representations. A double hit therefore
forces the old fiber to have size at most three. These tests involve only
A: even the sum of two new elements is above the entire support of A+A.
The three finite searches below use zero, one or two indispensable shifts.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1

open Finset AdditiveCombinatorics

private lemma residual {A S : Finset ℕ} (hAS : A ⊆ S)
    (hcap : ∀ n ≤ 657, sumRep (S : Set ℕ) n ≤ 7)
    {n : ℕ} (hn : n ≤ 657) (T : Finset ℕ)
    (ht : ∀ x ∈ T, x ∈ S ∧ x ∉ A ∧ ∃ a ∈ A, x + a = n) :
    sumRep (A : Set ℕ) n + 2 * T.card ≤ 7 := by
  classical
  let F (U : Finset ℕ) := (HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ => p.1 ∈ U ∧ p.2 ∈ U)
  have hF (U : Finset ℕ) : sumRep (U : Set ℕ) n = (F U).card := by
    simp only [sumRep_def, mem_coe, F]
  let L := T.image fun x => (x, n - x)
  let R := T.image fun x => (n - x, x)
  have hL : L.card = T.card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hR : R.card = T.card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hd : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,he⟩ := mem_image.mp hq
    obtain ⟨a,ha,hya⟩ := (ht y hy).2.2
    have he' : n - y = x := congrArg Prod.fst he
    exact (ht x hx).2.1 ((show a = x by omega) ▸ ha)
  have hd' : Disjoint (F A) (L ∪ R) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have hp' := (mem_filter.mp hp).2
    rcases mem_union.mp hq with hl | hr
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      exact (ht x hx).2.1 hp'.1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      exact (ht x hx).2.1 hp'.2
  have sub : F A ∪ (L ∪ R) ⊆ F S := by
    intro p hp
    apply mem_filter.mpr
    rcases mem_union.mp hp with ha | hb
    · obtain ⟨h,hu,hv⟩ := mem_filter.mp ha
      exact ⟨h,hAS hu,hAS hv⟩
    rcases mem_union.mp hb with hl | hr
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      obtain ⟨a,ha,e⟩ := (ht x hx).2.2
      rw [show n - x = a by omega]
      exact ⟨HasAntidiagonal.mem_antidiagonal.mpr e, (ht x hx).1,hAS ha⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      obtain ⟨a,ha,e⟩ := (ht x hx).2.2
      rw [show n - x = a by omega]
      exact ⟨HasAntidiagonal.mem_antidiagonal.mpr ((Nat.add_comm a x).trans e),hAS ha,(ht x hx).1⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint hd', card_union_of_disjoint hd, hL, hR, ← hF, ← hF] at h
  rw [two_mul]
  exact h.trans (hcap n hn)

private lemma unique_gap {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (h23 : 2 ∈ A ∨ 3 ∈ A) {x u v : ℕ} (hx : 326 ≤ x)
    (hu : x ≤ u) (hu' : u ≤ 329) (hv : x ≤ v) (hv' : v ≤ 329)
    (fu : ¬ ∃ a ∈ A, x + a = u) (fv : ¬ ∃ a ∈ A, x + a = v) : u = v := by
  have miss (a : ℕ) (ha : a ∈ A) : x + a ≠ u ∧ x + a ≠ v :=
    ⟨fun e => fu ⟨a,ha,e⟩, fun e => fv ⟨a,ha,e⟩⟩
  have hz := miss 0 h0
  have ho := miss 1 h1
  rcases h23 with h | h
  · have ht := miss 2 h
    omega
  · have ht := miss 3 h
    omega

/-- No terminal hole. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 329, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    ∃ n ≤ 650, 7 < sumRep (A : Set ℕ) n

/-- Every single shift covering the holes meets an old fiber of size at least six. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 650, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Iic 329).filter fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n
    D ⊆ Icc 326 329 → D.Nonempty →
    ∀ x ∈ Icc 326 329, (∀ n ∈ D, ∃ a ∈ A, x + a = n) →
      ∃ a ∈ A, 5 < sumRep (A : Set ℕ) (x + a)

/-- Two individually feasible shifts with private holes must overload a common fiber. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 650, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Iic 329).filter fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n
    D ⊆ Icc 326 329 →
    ∀ x ∈ Icc 326 329, ∀ y ∈ Icc 326 329, x ≠ y →
      (∀ n ∈ D, (∃ a ∈ A, x + a = n) ∨ (∃ b ∈ A, y + b = n)) →
      (∃ n ∈ D, ¬ ∃ a ∈ A, x + a = n) →
      (∃ n ∈ D, ¬ ∃ b ∈ A, y + b = n) →
      (∀ a ∈ A, sumRep (A : Set ℕ) (x + a) ≤ 5) →
      (∀ b ∈ A, sumRep (A : Set ℕ) (y + b) ≤ 5) →
      ∃ a ∈ A, ∃ b ∈ A, x + a = y + b ∧ 3 < sumRep (A : Set ℕ) (x + a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1.H3 := by
  classical
  intro hnone hone htwo S _ cover h0 h1 h23 h164 _ _ _ hsize
  by_contra! hcap
  let A := S.filter (· ≤ 325)
  have hAS : A ⊆ S := filter_subset _ _
  have small {a : ℕ} (ha : a ∈ A) : a ≤ 325 := (mem_filter.mp ha).2
  have hA : A ⊆ Iic 325 := fun _ ha => mem_Iic.mpr (small ha)
  have size : A.card ∈ Icc 41 53 := by
    have lo : S.filter (· ≤ 328) ⊆ A ∪ Icc 326 328 := by
      intro a ha
      obtain ⟨ha,hle⟩ := mem_filter.mp ha
      by_cases h : a ≤ 325
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,hle⟩)
    have hi : A ⊆ S.filter (· ≤ 328) := by
      intro a ha
      exact mem_filter.mpr ⟨hAS ha, (small ha).trans (by decide)⟩
    have h := (card_le_card lo).trans (card_union_le _ _)
    rw [Nat.card_Icc] at h
    have := card_le_card hi
    rw [mem_Icc] at hsize ⊢
    omega
  have quarter : 18 ≤ (A.filter (· ≤ 164)).card := by
    apply h164.trans
    apply card_le_card
    intro a ha
    obtain ⟨ha,hle⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,by omega⟩, hle⟩
  have old (n : ℕ) (hn : n ≤ 650) : sumRep (A : Set ℕ) n ≤ 7 := by
    simpa using residual hAS hcap (n := n) (by omega) ∅ (by simp)
  let D := (Iic 329).filter fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n
  have liftHole (n : ℕ) (hn : n ∈ D) :
      ∃ x ∈ Icc 326 329, x ∈ S ∧ ∃ a ∈ A, x + a = n := by
    obtain ⟨hn,miss⟩ := mem_filter.mp hn
    have hle := mem_Iic.mp hn
    obtain ⟨a,ha,b,hb,e⟩ := cover n (by omega)
    by_cases h : 326 ≤ a
    · exact ⟨a,mem_Icc.mpr ⟨h,by omega⟩,ha,b,mem_filter.mpr ⟨hb,by omega⟩,e⟩
    have ha' : a ∈ A := mem_filter.mpr ⟨ha,by omega⟩
    have hb' : 326 ≤ b := by
      by_contra! hlt
      exact miss ⟨a,ha',b,mem_filter.mpr ⟨hb,by omega⟩,e⟩
    exact ⟨b,mem_Icc.mpr ⟨hb',by omega⟩,hb,a,ha',(Nat.add_comm b a).trans e⟩
  have box : D ⊆ Icc 326 329 := by
    intro n hn
    obtain ⟨x,hx,_,a,_,e⟩ := liftHole n hn
    have := (mem_Icc.mp hx).1
    exact mem_Icc.mpr ⟨by omega,mem_Iic.mp (mem_filter.mp hn).1⟩
  have feasible (x : ℕ) (hx : x ∈ Icc 326 329) (hs : x ∈ S)
      (a : ℕ) (ha : a ∈ A) : sumRep (A : Set ℕ) (x + a) ≤ 5 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    have := small ha
    have h := residual hAS hcap (n := x + a) (by omega) {x} (by
      intro t ht
      obtain rfl := mem_singleton.mp ht
      exact ⟨hs,fun he => by have := small he; omega,a,ha,rfl⟩)
    rw [card_singleton] at h
    omega
  by_cases hd : D.Nonempty
  · have gap (x : ℕ) (hx : x ∈ Icc 326 329) (hs : x ∈ S) :
        ∃ n ∈ D, ¬ ∃ a ∈ A, x + a = n := by
      by_contra! h
      obtain ⟨a,ha,e⟩ := hone A hA size quarter old box hd x hx h
      exact e.not_ge (feasible x hx hs a ha)
    obtain ⟨x,hx,hs,a,_,he⟩ := liftHole _ (min'_mem D hd)
    obtain ⟨u,hu,fu⟩ := gap x hx hs
    obtain ⟨y,hy,ht,b,hb,ey⟩ := liftHole u hu
    have hxy : x ≠ y := fun e => fu ⟨b,hb,by rw [e,ey]⟩
    have hlow (n : ℕ) (hn : n ∈ D) : x ≤ n :=
      (Nat.le_add_right x a).trans (he.le.trans (min'_le D n hn))
    have both (v : ℕ) (hv : v ∈ D) :
        (∃ c ∈ A, x + c = v) ∨ (∃ c ∈ A, y + c = v) := by
      apply or_iff_not_imp_left.mpr
      intro fv
      have h23' : 2 ∈ A ∨ 3 ∈ A := h23.imp
        (fun h => mem_filter.mpr ⟨h,by decide⟩) (fun h => mem_filter.mpr ⟨h,by decide⟩)
      have eq := unique_gap (A := A) (mem_filter.mpr ⟨h0,by decide⟩)
        (mem_filter.mpr ⟨h1,by decide⟩) h23' (mem_Icc.mp hx).1
        (hlow u hu) (mem_Icc.mp (box hu)).2 (hlow v hv) (mem_Icc.mp (box hv)).2 fu fv
      exact ⟨b,hb,ey.trans eq⟩
    obtain ⟨c,hc,d,hd',e,hOver⟩ := htwo A hA size quarter old box x hx y hy hxy both
      ⟨u,hu,fu⟩ (gap y hy ht) (feasible x hx hs) (feasible y hy ht)
    obtain ⟨hxl,hxu⟩ := mem_Icc.mp hx
    have hyl := (mem_Icc.mp hy).1
    have hc' := small hc
    have h := residual hAS hcap (n := x + c) (by omega) {x,y} (by
      intro t ht'
      rcases mem_insert.mp ht' with rfl | ht'
      · exact ⟨hs,fun h => by have := small h; omega,c,hc,rfl⟩
      · obtain rfl := mem_singleton.mp ht'
        exact ⟨ht,fun h => by have := small h; omega,d,hd',e.symm⟩)
    rw [card_pair hxy] at h
    omega
  · obtain ⟨n,hn,hOver⟩ := hnone A hA size quarter (by
      intro n hn
      by_contra h
      exact hd ⟨n,mem_filter.mpr ⟨mem_Iic.mpr hn,h⟩⟩)
    exact hOver.not_ge (old n hn)

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1
