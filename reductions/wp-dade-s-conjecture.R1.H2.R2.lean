import OMAReductions.R_wp_dade_s_conjecture_R1
import Mathlib

/-! Cancel all non-normal chains before splitting by defect. The matching
works for arbitrary integer weights depending on the chain normalizer.
Toggle the relative normalizer at the first failure of normality. -/
open OMA.S_wp_dade_s_conjecture Subgroup
namespace OMA.R_wp_dade_s_conjecture_R1_H2_R2

variable {G : Type} [Group G] [Finite G] {p : ℕ} {C : List (Subgroup G)}

theorem comparable {A B : Subgroup G} (hc : IsPChain p C)
    (a : A ∈ C) (b : B ∈ C) : A ≤ B ∨ B ≤ A := by
  induction C with
  | nil => simp at a
  | cons H L ih =>
    obtain ⟨hh,hl⟩ := List.pairwise_cons.mp hc.1
    rcases List.mem_cons.mp a with rfl|ha <;> rcases List.mem_cons.mp b with rfl|hb
    · exact Or.inl le_rfl
    · exact Or.inl (hh _ hb).le
    · exact Or.inr (hh _ ha).le
    · exact ih ⟨hl,fun x hx => hc.2 x (List.mem_cons_of_mem _ hx)⟩ ha hb

theorem middle (hp : p.Prime) {A B : Subgroup G} (hab : A < B)
    (hb : IsPGroup p B) (bad : ¬ B ≤ normalizer A) :
    A < B ⊓ normalizer A ∧ B ⊓ normalizer A < B := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent B := hb.isNilpotent
  have hne : A.subgroupOf B ≠ ⊤ := by
    intro he
    exact hab.ne (by apply le_antisymm hab.le; intro x hx
                     exact (show (⟨x,hx⟩ : B) ∈ A.subgroupOf B by rw [he]; trivial))
  have h := Group.normalizerCondition_of_isNilpotent (A.subgroupOf B) (lt_top_iff_ne_top.mpr hne)
  rw [← subgroupOf_normalizer_eq hab.le] at h
  refine ⟨lt_of_le_not_ge (le_inf hab.le A.le_normalizer) ?_,
    lt_of_le_not_ge inf_le_left (fun h => bad (h.trans inf_le_right))⟩
  intro hh
  exact h.not_ge (fun x hx => hh ⟨x.property,hx⟩)

theorem stab (C : List (Subgroup G)) (g : G) :
    g ∈ chainNormalizer C ↔ ∀ A ∈ C, g ∈ normalizer A := by
  induction C with
  | nil => simp [chainNormalizer]
  | cons A L ih =>
    change g ∈ normalizer A ⊓ chainNormalizer L ↔ _
    rw [mem_inf,ih]
    simp

open scoped Classical
theorem normMiddle {A B : Subgroup G} {g : G}
    (ha : g ∈ normalizer A) (hb : g ∈ normalizer B) :
    g ∈ normalizer (B ⊓ normalizer A : Subgroup G) := by
  have hh : g ∈ normalizer (normalizer A : Subgroup G) := (normalizer (A : Set G)).le_normalizer ha
  rw [mem_normalizer_iff_map_conj_eq] at hb hh ⊢
  rw [map_inf _ _ _ (MulAut.conj g).injective,hb,hh]

theorem insertChain {X : Subgroup G} (hc : IsPChain p C)
    (hx : X ≠ ⊥ ∧ IsPGroup p X) (h : ∀ Y ∈ C, Y ≤ X ∨ X ≤ Y) (hn : X ∉ C) :
    ∃ D, IsPChain p D ∧ (∀ Y, Y ∈ D ↔ Y = X ∨ Y ∈ C) ∧ D.length = C.length + 1 := by
  classical
  let r : Subgroup G → Subgroup G → Prop := (· < ·)
  have hs : (C.orderedInsert r X).Pairwise (· < ·) := by
    induction C with
    | nil => simp [List.orderedInsert]
    | cons A L ih =>
      obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hc.1
      have na : X ≠ A := by simp at hn; exact hn.1
      rw [List.orderedInsert]
      split
      next lt =>
        exact List.pairwise_cons.mpr ⟨by
          intro Y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact lt
          · exact lt_trans lt (ha Y hy), hc.1⟩
      next notlt =>
        have ax : A < X := lt_of_le_of_ne
          ((h A (by simp)).resolve_right fun le => notlt (lt_of_le_of_ne le na)) na.symm
        refine List.pairwise_cons.mpr ⟨?_,ih ⟨hl,fun Y hy => hc.2 Y (by simp [hy])⟩
          (fun Y hy => h Y (by simp [hy])) (by simp at hn; exact hn.2)⟩
        intro Y hy
        rcases (List.mem_orderedInsert r).mp hy with rfl|hy
        · exact ax
        · exact ha Y hy
  refine ⟨C.orderedInsert r X,⟨hs,?_⟩,fun _ => List.mem_orderedInsert r,List.orderedInsert_length _ _ _⟩
  intro Y hy
  rcases (List.mem_orderedInsert r).mp hy with rfl|hy
  · exact hx
  · exact hc.2 Y hy

theorem toggle {A B : Subgroup G} (hc : IsPChain p C)
    (ha : A ∈ C) (hb : B ∈ C) (h₁ : A < B ⊓ normalizer A)
    (h₂ : B ⊓ normalizer A < B)
    (ht : ∀ Y ∈ C, Y < B → Y ≤ normalizer A) :
    ∃ D, IsPChain p D ∧ chainNormalizer D = chainNormalizer C ∧
      (D.length = C.length + 1 ∨ C.length = D.length + 1) ∧
      ∀ Y, Y ∈ D ↔ if Y = B ⊓ normalizer A then Y ∉ C else Y ∈ C := by
  classical
  let X := B ⊓ normalizer A
  have mid : X ≠ ⊥ ∧ IsPGroup p X :=
    ⟨(bot_le.trans_lt h₁).ne', (hc.2 B hb).2.to_le h₂.le⟩
  have cmp (Y) (hy : Y ∈ C) : Y ≤ X ∨ X ≤ Y := by
    by_cases lt : Y < B
    · exact Or.inl (le_inf lt.le (ht Y hy lt))
    have by' : B ≤ Y := by
      rcases comparable hc hy hb with le|le
      · exact (le.eq_or_lt.resolve_right lt).ge
      exact le
    exact Or.inr (h₂.le.trans by')
  have make : ∃ D, IsPChain p D ∧
      (D.length = C.length + 1 ∨ C.length = D.length + 1) ∧
      ∀ Y, Y ∈ D ↔ if Y = X then Y ∉ C else Y ∈ C := by
    by_cases hm : X ∈ C
    · have nodup : C.Nodup := hc.1.imp (fun h => ne_of_lt h)
      refine ⟨C.erase X,⟨hc.1.erase _,fun Y hy => hc.2 Y (List.mem_of_mem_erase hy)⟩,
        Or.inr ?_,?_⟩
      · rw [List.length_erase_of_mem hm]
        have := List.length_pos_of_mem hm
        omega
      intro Y
      rw [List.Nodup.mem_erase_iff (show C.Nodup from nodup)]
      by_cases eq : Y = X <;> simp [eq,hm]
    · obtain ⟨D,hd,mem,len⟩ := insertChain hc mid cmp hm
      refine ⟨D,hd,Or.inl len,fun Y => ?_⟩
      rw [mem]
      by_cases eq : Y = X <;> simp [eq,hm]
  obtain ⟨D,hd,len,mem⟩ := make
  refine ⟨D,hd,?_,len,mem⟩
  ext g
  rw [stab,stab]
  have same (Y) (hy : Y ≠ X) : Y ∈ D ↔ Y ∈ C := by simp [mem,hy]
  constructor
  · intro h Y hy
    by_cases eq : Y = X
    · subst Y
      exact normMiddle (h A ((same A h₁.ne).mpr ha)) (h B ((same B h₂.ne').mpr hb))
    exact h Y ((same Y eq).mpr hy)
  · intro h Y hy
    by_cases eq : Y = X
    · subst Y; exact normMiddle (h A ha) (h B hb)
    exact h Y ((same Y eq).mp hy)

theorem badPair (hc : IsPChain p C)
    (bad : ¬ ∀ A ∈ C, ∀ B ∈ C, B ≤ normalizer (A : Set G)) :
    ∃ A ∈ C, ∃ B ∈ C, ¬ B ≤ normalizer (A : Set G) ∧
      (∀ Y ∈ C, Y < A → ∀ Z ∈ C, Z ≤ normalizer (Y : Set G)) ∧
      (∀ Y ∈ C, Y < B → Y ≤ normalizer (A : Set G)) := by
  push Not at bad
  let S := {A : Subgroup G | A ∈ C ∧ ∃ B ∈ C, ¬ B ≤ normalizer (A : Set G)}
  obtain ⟨a,ha,b,hb,hn⟩ := bad
  obtain ⟨A,⟨hA,hex⟩,hmin⟩ := (Set.toFinite S).exists_minimal ⟨a,ha,b,hb,hn⟩
  let T := {B : Subgroup G | B ∈ C ∧ ¬ B ≤ normalizer (A : Set G)}
  obtain ⟨B,⟨hB,hbad⟩,hmin'⟩ := (Set.toFinite T).exists_minimal (by
    obtain ⟨b,hb,hn⟩ := hex
    exact ⟨b,hb,hn⟩)
  refine ⟨A,hA,B,hB,hbad,?_,?_⟩
  · intro Y hy lt Z hz
    by_contra h
    exact lt.not_ge (hmin ⟨hy,Z,hz,h⟩ lt.le)
  · intro Y hy lt
    by_contra h
    exact lt.not_ge (hmin' ⟨hy,h⟩ lt.le)

theorem finiteChains (G : Type) [Group G] [Finite G] (p : ℕ) :
    Set.Finite {C : List (Subgroup G) | IsPChain p C} := by
  apply Set.Finite.of_injOn (f := fun C : List (Subgroup G) => C.toFinset) (t := Set.univ) (fun _ _ => Set.mem_univ _)
  · intro C hC D hD he
    dsimp only at he
    exact List.Pairwise.eq_of_mem_iff (show IsPChain p C from hC).1
      (show IsPChain p D from hD).1 (by intro a; simpa using (show a ∈ C.toFinset ↔ a ∈ D.toFinset by rw [he]))
  · exact Set.toFinite _

theorem cancelBad (hp : p.Prime) (s : Finset (List (Subgroup G)))
    (hs : ∀ C, C ∈ s ↔ IsPChain p C ∧
      ¬ ∀ A ∈ C, ∀ B ∈ C, B ≤ normalizer (A : Set G))
    (w : Subgroup G → ℤ) :
    (∑ C ∈ s, (-1 : ℤ)^C.length * w (chainNormalizer C)) = 0 := by
  classical
  have pick (C) (h : C ∈ s) :
      ∃ A B : Subgroup G, A ∈ C ∧ B ∈ C ∧ ¬ B ≤ normalizer (A : Set G) ∧
        (∀ Y ∈ C, Y < A → ∀ Z ∈ C, Z ≤ normalizer (Y : Set G)) ∧
        (∀ Y ∈ C, Y < B → Y ≤ normalizer (A : Set G)) := by
    obtain ⟨hc,hb⟩ := (hs C).mp h
    obtain ⟨A,ha,B,hb,h'⟩ := badPair hc hb
    exact ⟨A,B,ha,hb,h'⟩
  choose a b ab using pick
  have make (C) (h : C ∈ s) :
      ∃ D, ∃ hd : D ∈ s, chainNormalizer D = chainNormalizer C ∧
        (D.length = C.length + 1 ∨ C.length = D.length + 1) ∧
        a D hd = a C h ∧ b D hd = b C h ∧
        ∀ Y, Y ∈ D ↔ if Y = b C h ⊓ normalizer (a C h : Set G) then Y ∉ C else Y ∈ C := by
    have hc := ((hs C).mp h).1
    let A := a C h
    let B := b C h
    obtain ⟨ha,hb,hn,hmin,hmin'⟩ := ab C h
    have lt : A < B := lt_of_le_not_ge
      ((comparable hc ha hb).resolve_right fun l => hn (l.trans A.le_normalizer))
      (fun l => hn (l.trans A.le_normalizer))
    let X := B ⊓ normalizer (A : Set G)
    obtain ⟨l,r⟩ := middle hp lt (hc.2 _ hb).2 hn
    obtain ⟨D,hD,eq,len,mem⟩ := toggle hc ha hb l r hmin'
    have same (Y) (hy : Y ≠ X) : Y ∈ D ↔ Y ∈ C := by rw [mem,if_neg hy]
    have ad := (same A l.ne).mpr ha
    have bd := (same B r.ne').mpr hb
    have hd : D ∈ s := (hs D).mpr ⟨hD,fun hh => hn (hh A ad B bd)⟩
    obtain ⟨ha',hb',hn',hm,hm'⟩ := ab D hd
    have ae : a D hd = A := by
      rcases (comparable hD ha' ad) with le|le
      · rcases le.eq_or_lt with e|e
        · exact e
        have ac := (same _ (e.trans l).ne).mp ha'
        apply False.elim
        apply hn'
        by_cases ex : b D hd = X
        · exact ex.le.trans (r.le.trans (hmin _ ac e _ hb))
        exact hmin _ ac e _ ((same _ ex).mp hb')
      · exact (le.eq_or_lt.resolve_right fun e => hn (hm A ad e B bd)).symm
    have be : b D hd = B := by
      change ¬ b D hd ≤ normalizer (a D hd : Set G) at hn'
      rw [ae] at hn'
      rcases comparable hD hb' bd with le|le
      · rcases le.eq_or_lt with e|e
        · exact e
        have ne : b D hd ≠ X := fun he => hn' (he.le.trans inf_le_right)
        exact (hn' (hmin' _ ((same _ ne).mp hb') e)).elim
      · have hprev := hm' B bd
        rw [ae] at hprev
        exact (le.eq_or_lt.resolve_right fun e => hn (hprev e)).symm
    exact ⟨D,hd,eq,len,ae,be,mem⟩
  choose g hg spec using make
  refine Finset.sum_involution g ?_ ?_ hg ?_
  · intro C h
    obtain ⟨eq,len,_⟩ := spec C h
    rw [eq]
    rcases len with e|e <;> rw [e,pow_succ] <;> ring
  · intro C h _
    have len := (spec C h).2.1
    intro e
    rw [e] at len
    omega
  · intro C h
    obtain ⟨_,_,ea,eb,mem⟩ := spec C h
    obtain ⟨_,_,_,_,mem'⟩ := spec (g C h) (hg C h)
    apply List.Pairwise.eq_of_mem_iff ((hs _).mp (hg _ (hg C h))).1.1 ((hs C).mp h).1.1
    intro Y
    rw [mem',ea,eb,mem]
    split <;> simp

theorem restrictNormal (hp : p.Prime) (d : ℕ) (P : Ideal AlgebraicIntegers)
    (χ : IrreducibleCharacter G) : alternatingCount p d P χ =
    ∑ᶠ C : List (Subgroup G), if IsPChain p C ∧
        (∀ A ∈ C, ∀ B ∈ C, B ≤ normalizer (A : Set G)) then
      let H := chainNormalizer C
      (-1 : ℤ)^C.length * (Nat.card H : ℤ) * (localCount p d P χ H : ℤ)
    else 0 := by
  classical
  let S := (finiteChains G p).toFinset
  let good := fun C : List (Subgroup G) =>
    ∀ A ∈ C, ∀ B ∈ C, B ≤ normalizer (A : Set G)
  let w := fun H : Subgroup G => (Nat.card H : ℤ) * (localCount p d P χ H : ℤ)
  let v := fun C : List (Subgroup G) => (-1 : ℤ)^C.length * w (chainNormalizer C)
  have mem (C) : C ∈ S ↔ IsPChain p C := Set.Finite.mem_toFinset _
  have hbad : ∑ C ∈ S with ¬ good C, v C = 0 := by
    apply cancelBad hp _ _ w
    intro C
    rw [Finset.mem_filter,mem]
  unfold alternatingCount
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_,
    finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · calc
      _ = ∑ C ∈ S, v C := by
        apply Finset.sum_congr rfl
        intro C hC
        rw [if_pos ((mem C).mp hC)]
        simp only [v,w,mul_assoc]
      _ = ∑ C ∈ S with good C, v C := by
        rw [← Finset.sum_filter_add_sum_filter_not S good v,hbad,add_zero]
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro C hC
        simp only [v,w,good,(mem C).mp hC,true_and,mul_assoc]
  all_goals
    intro C hC
    apply (mem C).mpr
    by_contra hn
    apply hC
    simp [hn]

/-- Defect-zero exclusion, separately at the normal-chain stabilizers. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → p ∣ Nat.card G → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ C : List (Subgroup G), IsPChain p C →
        (∀ A ∈ C, ∀ B ∈ C, B ≤ normalizer (A : Set G)) →
        localCount p 0 P χ (chainNormalizer C) = 0

/-- Positive defects, summing only over normal chains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → p ∣ Nat.card G → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, 0 < d →
        (∑ᶠ C : List (Subgroup G), if IsPChain p C ∧
            (∀ A ∈ C, ∀ B ∈ C, B ≤ normalizer (A : Set G)) then
          let H := chainNormalizer C
          (-1 : ℤ)^C.length * (Nat.card H : ℤ) * (localCount p d P χ H : ℤ)
        else 0) = 0

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1.H2 := by
  intro h1 h2 G _ _ hns p hp hdvd ht P hP hm χ hpos d
  rw [restrictNormal hp]
  rcases d.eq_zero_or_pos with rfl|hd
  · apply finsum_eq_zero_of_forall_eq_zero
    intro C
    split
    next hc =>
      simp [h1 G hns p hp hdvd ht P hP hm χ hpos C hc.1 hc.2]
    · rfl
  exact h2 G hns p hp hdvd ht P hP hm χ hpos d hd

end OMA.R_wp_dade_s_conjecture_R1_H2_R2
