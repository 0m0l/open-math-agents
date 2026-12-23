import OMAReductions.R_arxiv_2407_05827_R1

-- Step arxiv-2407.05827.R1.H2: hypothesis H2 of reduction arxiv-2407.05827.R1
-- Credit: @pankajarm

namespace Arxiv2407_05827_H2

open Classical

private def Acyclic {n : ℕ} (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∃ r : Fin n → ℤ, ∀ i ∈ S, ∀ j ∈ S, D i j → r i < r j

private def Colorable {n : ℕ} (D : Fin n → Fin n → Prop) (b : ℕ) (U : Finset (Fin n)) : Prop :=
  ∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
    ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j

private def IsTour {n : ℕ} (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  (∀ x ∈ S, ¬ D x x) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (D x y ∧ ¬ D y x) ∨ (D y x ∧ ¬ D x y))

/-! ### Basic Acyclicity and Colorability Combinators -/

private lemma isTour_subset {n : ℕ} {D : Fin n → Fin n → Prop} {S T : Finset (Fin n)}
    (hT : IsTour D T) (hST : S ⊆ T) : IsTour D S :=
  ⟨fun x hx => hT.1 x (hST hx), fun x hx y hy hxy => hT.2 x (hST hx) y (hST hy) hxy⟩

private lemma isTour_rev {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hS : IsTour D S) : IsTour (fun x y => D y x) S :=
  ⟨hS.1, fun x hx y hy hxy => (hS.2 x hx y hy hxy).symm⟩

private lemma acyclic_rev {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (h : Acyclic D S) : Acyclic (fun x y => D y x) S := by
  rcases h with ⟨r, hr⟩
  exact ⟨fun x => -r x, fun i hi j hj hij => neg_lt_neg (hr j hj i hi hij)⟩

private lemma acyclic_subset {n : ℕ} {D : Fin n → Fin n → Prop} {S T : Finset (Fin n)}
    (h : Acyclic D T) (hST : S ⊆ T) : Acyclic D S := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, fun i hi j hj => hr i (hST hi) j (hST hj)⟩

private lemma acyclic_empty {n : ℕ} (D : Fin n → Fin n → Prop) : Acyclic D ∅ :=
  ⟨fun _ => 0, fun _ hi => by simp at hi⟩

private lemma acyclic_singleton {n : ℕ} {D : Fin n → Fin n → Prop} {x : Fin n} (hx : ¬ D x x) :
    Acyclic D {x} :=
  ⟨fun _ => 0, fun i hi j hj hij => by
    simp only [Finset.mem_singleton] at hi hj
    subst hi; subst hj; exact absurd hij hx⟩

private lemma acyclic_insert_source {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {v : Fin n} (hv : ¬ D v v) (hS : Acyclic D S) (hsrc : ∀ x ∈ S, ¬ D x v) :
    Acyclic D (insert v S) := by
  rcases hS with ⟨r, hr⟩
  by_cases hne : S.Nonempty
  · rcases S.exists_min_image r hne with ⟨m, _, hm⟩
    refine ⟨Function.update r v (r m - 1), ?_⟩
    intro i hi j hj hij
    simp only [Finset.mem_insert] at hi hj
    by_cases hiv : i = v
    · subst hiv
      have hjv : j ≠ i := fun h => hv (h ▸ hij)
      have hjS : j ∈ S := hj.resolve_left hjv
      simp only [Function.update_self, Function.update_of_ne hjv]
      have := hm j hjS
      omega
    · have hiS : i ∈ S := hi.resolve_left hiv
      by_cases hjv : j = v
      · subst hjv; exact absurd hij (hsrc i hiS)
      · have hjS : j ∈ S := hj.resolve_left hjv
        simp only [Function.update_of_ne hiv, Function.update_of_ne hjv]
        exact hr i hiS j hjS hij
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact acyclic_singleton hv

private lemma acyclic_insert_sink {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {v : Fin n} (hv : ¬ D v v) (hS : Acyclic D S) (hsnk : ∀ x ∈ S, ¬ D v x) :
    Acyclic D (insert v S) :=
  acyclic_rev (acyclic_insert_source hv (acyclic_rev hS) hsnk)

private lemma acyclic_pair {n : ℕ} {D : Fin n → Fin n → Prop} {x y : Fin n}
    (hx : ¬ D x x) (hy : ¬ D y y) (hnd : ¬ (D x y ∧ D y x)) :
    Acyclic D {x, y} := by
  by_cases hxy : D x y
  · have hyx : ¬ D y x := fun h => hnd ⟨hxy, h⟩
    exact acyclic_insert_source hx (acyclic_singleton hy) (fun z hz => by
      simp only [Finset.mem_singleton] at hz; subst hz; exact hyx)
  · exact acyclic_insert_sink hx (acyclic_singleton hy) (fun z hz => by
      simp only [Finset.mem_singleton] at hz; subst hz; exact hxy)

private lemma acyclic_triple {n : ℕ} {D : Fin n → Fin n → Prop} {a b c : Fin n}
    (ha : ¬ D a a) (hb : ¬ D b b) (hc : ¬ D c c)
    (hba : ¬ D b a) (hca : ¬ D c a) (hcb : ¬ D c b) :
    Acyclic D {a, b, c} := by
  have hbc : Acyclic D {b, c} :=
    acyclic_insert_source hb (acyclic_singleton hc) (fun z hz => by
      simp only [Finset.mem_singleton] at hz; subst hz; exact hcb)
  exact acyclic_insert_source ha hbc (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption)

private lemma acyclic_quad {n : ℕ} {D : Fin n → Fin n → Prop} {a b c d : Fin n}
    (ha : ¬ D a a) (hb : ¬ D b b) (hc : ¬ D c c) (hd : ¬ D d d)
    (hba : ¬ D b a) (hca : ¬ D c a) (hda : ¬ D d a)
    (hcb : ¬ D c b) (hdb : ¬ D d b) (hdc : ¬ D d c) :
    Acyclic D {a, b, c, d} := by
  have hbcd := acyclic_triple hb hc hd hcb hdb hdc
  exact acyclic_insert_source ha hbcd (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption)

private lemma acyclic_five {n : ℕ} {D : Fin n → Fin n → Prop} {a b c d e : Fin n}
    (ha : ¬ D a a) (hb : ¬ D b b) (hc : ¬ D c c) (hd : ¬ D d d) (he : ¬ D e e)
    (hba : ¬ D b a) (hca : ¬ D c a) (hda : ¬ D d a) (hea : ¬ D e a)
    (hcb : ¬ D c b) (hdb : ¬ D d b) (heb : ¬ D e b)
    (hdc : ¬ D d c) (hec : ¬ D e c) (hed : ¬ D e d) :
    Acyclic D {a, b, c, d, e} := by
  have hbcde := acyclic_quad hb hc hd he hcb hdb heb hdc hec hed
  exact acyclic_insert_source ha hbcde (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)

private lemma colorable_of_acyclic {n : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    (h : Acyclic D U) : Colorable D 1 U := by
  rcases h with ⟨r, hr⟩
  exact ⟨fun _ => ⟨0, by omega⟩, r, fun i hi j hj hij _ => hr i hi j hj hij⟩

private lemma colorable_empty {n : ℕ} (D : Fin n → Fin n → Prop) (b : ℕ) (hb : 0 < b) :
    Colorable D b ∅ :=
  ⟨fun _ => ⟨0, hb⟩, fun _ => 0, fun _ hi => by simp at hi⟩

private lemma colorable_mono {n : ℕ} {D : Fin n → Fin n → Prop} {b₁ b₂ : ℕ}
    {U : Finset (Fin n)} (hle : b₁ ≤ b₂) (h : Colorable D b₁ U) : Colorable D b₂ U := by
  rcases h with ⟨c, r, hr⟩
  refine ⟨fun x => ⟨(c x).val, lt_of_lt_of_le (c x).isLt hle⟩, r, ?_⟩
  intro i hi j hj hij hceq
  have hv : (c i).val = (c j).val := congrArg (fun x : Fin b₂ => x.val) hceq
  exact hr i hi j hj hij (Fin.ext hv)

private lemma colorable_subset {n : ℕ} {D : Fin n → Fin n → Prop} {b : ℕ}
    {V U : Finset (Fin n)} (hVU : V ⊆ U) (h : Colorable D b U) : Colorable D b V := by
  rcases h with ⟨c, r, hr⟩
  exact ⟨c, r, fun i hi j hj => hr i (hVU hi) j (hVU hj)⟩

private lemma colorable_peel {n : ℕ} {D : Fin n → Fin n → Prop} {b : ℕ}
    {U S : Finset (Fin n)} (hS : Acyclic D S) (hrest : Colorable D b (U \ S)) :
    Colorable D (b + 1) U := by
  rcases hS with ⟨rS, hrS⟩
  rcases hrest with ⟨c, r, hr⟩
  refine ⟨fun x => if x ∈ S then ⟨b, Nat.lt_succ_self b⟩ else ⟨(c x).val, Nat.lt_succ_of_lt (c x).isLt⟩,
          fun x => if x ∈ S then rS x else r x, ?_⟩
  intro i hi j hj hij hceq
  by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
  · simp only [if_pos hiS, if_pos hjS]
    exact hrS i hiS j hjS hij
  · simp only [if_pos hiS, if_neg hjS] at hceq
    have hv : b = (c j).val := congrArg (fun x : Fin (b + 1) => x.val) hceq
    have hlt := (c j).isLt
    omega
  · simp only [if_neg hiS, if_pos hjS] at hceq
    have hv : (c i).val = b := congrArg (fun x : Fin (b + 1) => x.val) hceq
    have hlt := (c i).isLt
    omega
  · simp only [if_neg hiS, if_neg hjS] at hceq ⊢
    have hv : (c i).val = (c j).val := congrArg (fun x : Fin (b + 1) => x.val) hceq
    exact hr i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩) j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩) hij (Fin.ext hv)

private lemma colorable_union {n : ℕ} {D : Fin n → Fin n → Prop} {b₁ b₂ : ℕ}
    {A B : Finset (Fin n)} (hA : Colorable D b₁ A) (hB : Colorable D b₂ B) :
    Colorable D (b₁ + b₂) (A ∪ B) := by
  rcases hA with ⟨c₁, r₁, hr₁⟩
  rcases hB with ⟨c₂, r₂, hr₂⟩
  refine ⟨fun x => if x ∈ A then ⟨(c₁ x).val, Nat.lt_of_lt_of_le (c₁ x).isLt (Nat.le_add_right _ _)⟩
                   else ⟨b₁ + (c₂ x).val, Nat.add_lt_add_left (c₂ x).isLt b₁⟩,
          fun x => if x ∈ A then r₁ x else r₂ x, ?_⟩
  intro i hi j hj hij hceq
  by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
  · simp only [if_pos hiA, if_pos hjA] at hceq ⊢
    have hv : (c₁ i).val = (c₁ j).val := congrArg (fun x : Fin (b₁ + b₂) => x.val) hceq
    exact hr₁ i hiA j hjA hij (Fin.ext hv)
  · simp only [if_pos hiA, if_neg hjA] at hceq
    have hv : (c₁ i).val = b₁ + (c₂ j).val := congrArg (fun x : Fin (b₁ + b₂) => x.val) hceq
    have hlt := (c₁ i).isLt
    omega
  · simp only [if_neg hiA, if_pos hjA] at hceq
    have hv : b₁ + (c₂ i).val = (c₁ j).val := congrArg (fun x : Fin (b₁ + b₂) => x.val) hceq
    have hlt := (c₁ j).isLt
    omega
  · simp only [if_neg hiA, if_neg hjA] at hceq ⊢
    have hiB : i ∈ B := (Finset.mem_union.mp hi).resolve_left hiA
    have hjB : j ∈ B := (Finset.mem_union.mp hj).resolve_left hjA
    have hv : b₁ + (c₂ i).val = b₁ + (c₂ j).val := congrArg (fun x : Fin (b₁ + b₂) => x.val) hceq
    exact hr₂ i hiB j hjB hij (Fin.ext (by omega))

/-! ### Tournament Transitive Subsets and Degree Counting -/

private lemma tour_split_deg {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) {v : Fin n} (hv : v ∈ T) :
    (T.filter (D v)).card + (T.filter fun w => D w v).card = T.card - 1 := by
  have hdisj : Disjoint (T.filter (D v)) (T.filter fun w => D w v) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    by_cases hxv : x = v
    · subst hxv; exact hT.1 x hv hx1.2
    · rcases hT.2 v hv x hx1.1 (Ne.symm hxv) with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2 hx2.2
      · exact h2 hx1.2
  have hunion : T.filter (D v) ∪ T.filter (fun w => D w v) = T.erase v := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hxT, hvx⟩ | ⟨hxT, hxv⟩)
      · exact ⟨fun h => hT.1 v hv (h ▸ hvx), hxT⟩
      · exact ⟨fun h => hT.1 v hv (h ▸ hxv), hxT⟩
    · rintro ⟨hxv, hxT⟩
      rcases hT.2 v hv x hxT (Ne.symm hxv) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨hxT, h1⟩
      · exact Or.inr ⟨hxT, h1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]

private lemma tour_sum_outdeg {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) :
    2 * ∑ v ∈ T, (T.filter (D v)).card = T.card * (T.card - 1) := by
  have hcomm : ∑ v ∈ T, (T.filter (D v)).card = ∑ v ∈ T, (T.filter fun w => D w v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hadd : ∑ v ∈ T, (T.filter (D v)).card + ∑ v ∈ T, (T.filter fun w => D w v).card =
      T.card * (T.card - 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ T, ((T.filter (D v)).card + (T.filter fun w => D w v).card)
        = ∑ _v ∈ T, (T.card - 1) := Finset.sum_congr rfl (fun v hv => tour_split_deg hT hv)
      _ = T.card * (T.card - 1) := by simp
  omega

private lemma tour_exists_outdeg_ge {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) {d : ℕ} (hne : T.Nonempty) (hd : 2 * T.card * (d - 1) < T.card * (T.card - 1)) :
    ∃ v ∈ T, d ≤ (T.filter (D v)).card := by
  by_contra h
  push Not at h
  have hle : ∑ v ∈ T, (T.filter (D v)).card ≤ ∑ _v ∈ T, (d - 1) :=
    Finset.sum_le_sum (fun v hv => by have := h v hv; omega)
  simp only [Finset.sum_const, smul_eq_mul] at hle
  have hsum := tour_sum_outdeg hT
  nlinarith

private lemma exists_acyclic_pow {n : ℕ} {D : Fin n → Fin n → Prop} :
    ∀ k (T : Finset (Fin n)), IsTour D T → 2 ^ k ≤ T.card →
      ∃ S ⊆ T, S.card = k + 1 ∧ Acyclic D S := by
  intro k
  induction k with
  | zero =>
    intro T hT hcard
    rcases Finset.card_pos.mp (by simpa using hcard) with ⟨v, hv⟩
    exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v,
      acyclic_singleton (hT.1 v hv)⟩
  | succ k ih =>
    intro T hT hcard
    have hpos : 0 < T.card := by
      have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    have hsplit := tour_split_deg hT hv
    by_cases h1 : 2 ^ k ≤ (T.filter (D v)).card
    · rcases ih (T.filter (D v)) (isTour_subset hT (Finset.filter_subset _ _)) h1 with
        ⟨S, hSsub, hScard, hSacyc⟩
      have hvnot : v ∉ S := fun h => hT.1 v hv (Finset.mem_filter.mp (hSsub h)).2
      refine ⟨insert v S, Finset.insert_subset_iff.mpr ⟨hv, hSsub.trans (Finset.filter_subset _ _)⟩,
              by rw [Finset.card_insert_of_notMem hvnot, hScard], ?_⟩
      refine acyclic_insert_source (hT.1 v hv) hSacyc ?_
      intro x hxS
      have hx := Finset.mem_filter.mp (hSsub hxS)
      have hxv : x ≠ v := fun h => hvnot (h ▸ hxS)
      rcases hT.2 v hv x hx.1 (Ne.symm hxv) with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd hx.2 h2
    · have h2 : 2 ^ k ≤ (T.filter fun w => D w v).card := by
        rw [pow_succ] at hcard; omega
      rcases ih (T.filter fun w => D w v) (isTour_subset hT (Finset.filter_subset _ _)) h2 with
        ⟨S, hSsub, hScard, hSacyc⟩
      have hvnot : v ∉ S := fun h => hT.1 v hv (Finset.mem_filter.mp (hSsub h)).2
      refine ⟨insert v S, Finset.insert_subset_iff.mpr ⟨hv, hSsub.trans (Finset.filter_subset _ _)⟩,
              by rw [Finset.card_insert_of_notMem hvnot, hScard], ?_⟩
      refine acyclic_insert_sink (hT.1 v hv) hSacyc ?_
      intro x hxS
      have hx := Finset.mem_filter.mp (hSsub hxS)
      have hxv : x ≠ v := fun h => hvnot (h ▸ hxS)
      rcases hT.2 v hv x hx.1 (Ne.symm hxv) with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact absurd hx.2 h3
      · exact h3

private lemma tour_not_acyclic_triple {n : ℕ} {D : Fin n → Fin n → Prop} {a b c : Fin n}
    (hT : IsTour D {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno : ¬ Acyclic D {a, b, c}) :
    (D a b ∧ D b c ∧ D c a) ∨ (D a c ∧ D c b ∧ D b a) := by
  have ha : ¬ D a a := hT.1 a (by simp)
  have hb : ¬ D b b := hT.1 b (by simp)
  have hc : ¬ D c c := hT.1 c (by simp)
  rcases hT.2 a (by simp) b (by simp) hab with ⟨hab1, hba0⟩ | ⟨hba1, hab0⟩ <;>
  rcases hT.2 b (by simp) c (by simp) hbc with ⟨hbc1, hcb0⟩ | ⟨hcb1, hbc0⟩ <;>
  rcases hT.2 c (by simp) a (by simp) hac.symm with ⟨hca1, hac0⟩ | ⟨hac1, hca0⟩
  · exact Or.inl ⟨hab1, hbc1, hca1⟩
  · exact absurd (acyclic_triple ha hb hc hba0 hca0 hcb0) hno
  · have : ({c, a, b} : Finset (Fin n)) = {a, b, c} := by ext x; simp; tauto
    exact absurd (this ▸ acyclic_triple hc ha hb hac0 hbc0 hba0) hno
  · have : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by ext x; simp; tauto
    exact absurd (this ▸ acyclic_triple ha hc hb hca0 hba0 hbc0) hno
  · have : ({b, c, a} : Finset (Fin n)) = {a, b, c} := by ext x; simp; tauto
    exact absurd (this ▸ acyclic_triple hb hc ha hcb0 hab0 hac0) hno
  · have : ({b, a, c} : Finset (Fin n)) = {a, b, c} := by ext x; simp; tauto
    exact absurd (this ▸ acyclic_triple hb ha hc hab0 hcb0 hca0) hno
  · have : ({c, b, a} : Finset (Fin n)) = {a, b, c} := by ext x; simp; tauto
    exact absurd (this ▸ acyclic_triple hc hb ha hbc0 hac0 hab0) hno
  · exact Or.inr ⟨hac1, hcb1, hba1⟩

private lemma tour_acyclic_le_2 {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) (hcard : T.card ≤ 2) : Acyclic D T := by
  interval_cases hc : T.card
  · rw [Finset.card_eq_zero.mp hc]; exact acyclic_empty D
  · rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
    exact acyclic_singleton (hT.1 x (by simp))
  · rcases Finset.card_eq_two.mp hc with ⟨x, y, hxy, rfl⟩
    refine acyclic_pair (hT.1 x (by simp)) (hT.1 y (by simp)) ?_
    intro ⟨h1, h2⟩
    rcases hT.2 x (by simp) y (by simp) hxy with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn h2
    · exact hn h1

private lemma tour_colorable_le_6 {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) (hcard : T.card ≤ 6) : Colorable D 2 T := by
  by_cases h2 : T.card ≤ 2
  · exact colorable_mono (by omega) (colorable_of_acyclic (tour_acyclic_le_2 hT h2))
  by_cases h3 : T.card = 3
  · rcases exists_acyclic_pow 1 T hT (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (colorable_of_acyclic (tour_acyclic_le_2 (isTour_subset hT Finset.sdiff_subset) hrest))
  by_cases h5 : T.card ≤ 5
  · rcases exists_acyclic_pow 2 T hT (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (colorable_of_acyclic (tour_acyclic_le_2 (isTour_subset hT Finset.sdiff_subset) hrest))
  have h6 : T.card = 6 := by omega
  by_cases ht4 : ∃ S ⊆ T, S.card = 4 ∧ Acyclic D S
  · rcases ht4 with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (colorable_of_acyclic (tour_acyclic_le_2 (isTour_subset hT Finset.sdiff_subset) hrest))
  have hdeg_le3 : ∀ q ∈ T, (T.filter (D q)).card ≤ 3 := by
    intro q hq
    by_contra hgt
    have hge4 : 2 ^ 2 ≤ (T.filter (D q)).card := by omega
    rcases exists_acyclic_pow 2 (T.filter (D q)) (isTour_subset hT (Finset.filter_subset _ _)) hge4 with
      ⟨S, hSsub, hScard, hSacyc⟩
    have hqnot : q ∉ S := fun h => hT.1 q hq (Finset.mem_filter.mp (hSsub h)).2
    apply ht4
    refine ⟨insert q S, Finset.insert_subset_iff.mpr ⟨hq, hSsub.trans (Finset.filter_subset _ _)⟩,
            by rw [Finset.card_insert_of_notMem hqnot, hScard], ?_⟩
    refine acyclic_insert_source (hT.1 q hq) hSacyc ?_
    intro x hxS
    have hx := Finset.mem_filter.mp (hSsub hxS)
    have hxq : x ≠ q := fun h => hqnot (h ▸ hxS)
    rcases hT.2 q hq x hx.1 (Ne.symm hxq) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd hx.2 hn
  rcases tour_exists_outdeg_ge hT (Finset.card_pos.mp (by omega)) (d := 3) (by rw [h6]; omega) with ⟨v, hv, hv3⟩
  have hv_eq : (T.filter (D v)).card = 3 := le_antisymm (hdeg_le3 v hv) hv3
  have hvin_eq : (T.filter fun t => D t v).card = 2 := by
    have := tour_split_deg hT hv; omega
  rcases Finset.card_eq_three.mp hv_eq with ⟨x, y, z, hxy, hxz, hyz, hNplus⟩
  rcases Finset.card_eq_two.mp hvin_eq with ⟨u, w, huw, hNminus⟩
  have hxT : x ∈ T ∧ D v x := Finset.mem_filter.mp (by rw [hNplus]; simp)
  have hyT : y ∈ T ∧ D v y := Finset.mem_filter.mp (by rw [hNplus]; simp)
  have hzT : z ∈ T ∧ D v z := Finset.mem_filter.mp (by rw [hNplus]; simp)
  have hu_mem : u ∈ T.filter (fun t => D t v) := by rw [hNminus]; simp
  have hw_mem : w ∈ T.filter (fun t => D t v) := by rw [hNminus]; simp
  have huT : u ∈ T ∧ D u v := Finset.mem_filter.mp hu_mem
  have hwT : w ∈ T ∧ D w v := Finset.mem_filter.mp hw_mem
  have hT_eq : T = {v, x, y, z, u, w} := by
    ext q
    constructor
    · intro hqT
      by_cases hqv : q = v
      · simp [hqv]
      · rcases hT.2 v hv q hqT (Ne.symm hqv) with ⟨h1, _⟩ | ⟨h1, _⟩
        · have : q ∈ ({x, y, z} : Finset (Fin n)) := by rw [← hNplus]; exact Finset.mem_filter.mpr ⟨hqT, h1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · have : q ∈ ({u, w} : Finset (Fin n)) := by rw [← hNminus]; exact Finset.mem_filter.mpr ⟨hqT, h1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · intro hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv
      · exact hxT.1
      · exact hyT.1
      · exact hzT.1
      · exact huT.1
      · exact hwT.1
  have hno_xyz : ¬ Acyclic D {x, y, z} := by
    intro hacyc
    have hvnot : v ∉ ({x, y, z} : Finset (Fin n)) := by
      intro h; have := (Finset.mem_filter.mp (hNplus ▸ h)).2; exact hT.1 v hv this
    apply ht4
    refine ⟨insert v {x, y, z}, ?_, ?_, ?_⟩
    · rw [← hNplus]; exact Finset.insert_subset_iff.mpr ⟨hv, Finset.filter_subset _ _⟩
    · rw [Finset.card_insert_of_notMem hvnot, ← hNplus, hv_eq]
    · refine acyclic_insert_source (hT.1 v hv) hacyc ?_
      intro q hq
      have hqf := Finset.mem_filter.mp (hNplus ▸ hq)
      have hqv : q ≠ v := fun h => hvnot (h ▸ hq)
      rcases hT.2 v hv q hqf.1 (Ne.symm hqv) with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn
      · exact absurd hqf.2 hn
  have hxyz_sub : ({x, y, z} : Finset (Fin n)) ⊆ T := by rw [← hNplus]; exact Finset.filter_subset _ _
  have htour_dir : ∀ {a b c : Fin n}, a ∈ T → b ∈ T → c ∈ T →
      D v a → D v b → D a b → ({v, a, b} : Finset (Fin n)) ∪ {c, u, w} = T →
      Acyclic D {c, u, w} → Colorable D 2 T := by
    intro a b c haT hbT _ hva hvb hab hun hcuw
    have hxv : ¬ D a v := by
      have hav : a ≠ v := fun h => hT.1 v hv (h ▸ hva)
      rcases hT.2 v hv a haT (Ne.symm hav) with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn
      · exact absurd hva hn
    have hyv : ¬ D b v := by
      have hbv : b ≠ v := fun h => hT.1 v hv (h ▸ hvb)
      rcases hT.2 v hv b hbT (Ne.symm hbv) with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn
      · exact absurd hvb hn
    have hba : ¬ D b a := by
      have hne : a ≠ b := fun h => hT.1 a haT (h ▸ hab)
      rcases hT.2 a haT b hbT hne with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn
      · exact absurd hab hn
    have hvab : Acyclic D {v, a, b} := acyclic_triple (hT.1 v hv) (hT.1 a haT) (hT.1 b hbT) hxv hyv hba
    rw [← hun]
    exact colorable_union (colorable_of_acyclic hvab) (colorable_of_acyclic hcuw)
  have hkill_uw : ∀ {p q : Fin n}, p ∈ T → q ∈ T → p ≠ q → D p v → D q v → D p q →
      (¬ Acyclic D {x, p, q} ∧ ¬ Acyclic D {y, p, q} ∧ ¬ Acyclic D {z, p, q}) → False := by
    intro p q hpT hqT hpq hpv hqv hdpq ⟨hno1, hno2, hno3⟩
    have hq_beats : ∀ a ∈ ({x, y, z} : Finset (Fin n)), ¬ Acyclic D {a, p, q} → D q a := by
      intro a ha hnoa
      have haT : a ∈ T := hxyz_sub ha
      have hva : D v a := (Finset.mem_filter.mp (hNplus ▸ ha)).2
      have hap : a ≠ p := fun h => by
        subst h; rcases hT.2 v hv a haT (fun h2 => hT.1 v hv (h2 ▸ hva)) with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn hpv
        · exact hn hva
      have haq : a ≠ q := fun h => by
        subst h; rcases hT.2 v hv a haT (fun h2 => hT.1 v hv (h2 ▸ hva)) with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn hqv
        · exact hn hva
      have hsub : ({a, p, q} : Finset (Fin n)) ⊆ T := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption
      rcases tour_not_acyclic_triple (isTour_subset hT hsub) hap haq hpq hnoa with ⟨_, _, hqa⟩ | ⟨_, hqp, _⟩
      · exact hqa
      · rcases hT.2 p hpT q hqT hpq with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact absurd hqp hn
        · exact absurd hdpq hn
    have hqx : D q x := hq_beats x (by simp) hno1
    have hqy : D q y := hq_beats y (by simp) hno2
    have hqz : D q z := hq_beats z (by simp) hno3
    have hvnot : v ∉ ({x, y, z} : Finset (Fin n)) := fun h =>
      hT.1 v hv (Finset.mem_filter.mp (hNplus ▸ h)).2
    have hsub4 : insert v {x, y, z} ⊆ T.filter (D q) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨hv, hqv⟩
      · exact ⟨hxT.1, hqx⟩
      · exact ⟨hyT.1, hqy⟩
      · exact ⟨hzT.1, hqz⟩
    have hcard4 : (insert v ({x, y, z} : Finset (Fin n))).card = 4 := by
      rw [Finset.card_insert_of_notMem hvnot, ← hNplus, hv_eq]
    have hle := Finset.card_le_card hsub4
    have hqle3 := hdeg_le3 q hqT
    omega
  have hsplit_T : ∀ {a b c : Fin n}, ({a, b, c} : Finset (Fin n)) = {x, y, z} →
      ({v, a, b} : Finset (Fin n)) ∪ {c, u, w} = T := by
    intro a b c habc
    rw [hT_eq]
    have h1 : ({v, a, b} : Finset (Fin n)) ∪ {c, u, w} = insert v ({a, b, c} ∪ {u, w}) := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp,
             by rintro (rfl | (rfl | rfl | rfl) | (rfl | rfl)) <;> simp⟩
    have h2 : insert v (({x, y, z} : Finset (Fin n)) ∪ {u, w}) = {v, x, y, z, u, w} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | (rfl | rfl | rfl) | (rfl | rfl)) <;> simp,
             by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp⟩
    rw [h1, habc, h2]
  by_cases ha1 : Acyclic D {z, u, w}
  · rcases tour_not_acyclic_triple (isTour_subset hT hxyz_sub) hxy hxz hyz hno_xyz with ⟨h1, _, _⟩ | ⟨_, _, h1⟩
    · exact htour_dir hxT.1 hyT.1 hzT.1 hxT.2 hyT.2 h1 (hsplit_T rfl) ha1
    · exact htour_dir hyT.1 hxT.1 hzT.1 hyT.2 hxT.2 h1 (hsplit_T (by ext q; simp; tauto)) ha1
  by_cases ha2 : Acyclic D {x, u, w}
  · rcases tour_not_acyclic_triple (isTour_subset hT hxyz_sub) hxy hxz hyz hno_xyz with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact htour_dir hyT.1 hzT.1 hxT.1 hyT.2 hzT.2 h1 (hsplit_T (by ext q; simp; tauto)) ha2
    · exact htour_dir hzT.1 hyT.1 hxT.1 hzT.2 hyT.2 h1 (hsplit_T (by ext q; simp; tauto)) ha2
  by_cases ha3 : Acyclic D {y, u, w}
  · rcases tour_not_acyclic_triple (isTour_subset hT hxyz_sub) hxy hxz hyz hno_xyz with ⟨_, _, h1⟩ | ⟨h1, _, _⟩
    · exact htour_dir hzT.1 hxT.1 hyT.1 hzT.2 hxT.2 h1 (hsplit_T (by ext q; simp; tauto)) ha3
    · exact htour_dir hxT.1 hzT.1 hyT.1 hxT.2 hzT.2 h1 (hsplit_T (by ext q; simp; tauto)) ha3
  exfalso
  rcases hT.2 u huT.1 w hwT.1 huw with ⟨huw1, _⟩ | ⟨hwu1, _⟩
  · exact hkill_uw huT.1 hwT.1 huw huT.2 hwT.2 huw1 ⟨ha2, ha3, ha1⟩
  · have hswap : ∀ a : Fin n, ({a, w, u} : Finset (Fin n)) = {a, u, w} := fun a => by
      ext q; simp; tauto
    exact hkill_uw hwT.1 huT.1 huw.symm hwT.2 huT.2 hwu1
      ⟨by rw [hswap]; exact ha2, by rw [hswap]; exact ha3, by rw [hswap]; exact ha1⟩

/-! ### Reid-Parker Theorem: Every 15-Vertex Tournament Contains a Transitive 5-Set -/

private lemma tour_no_trans4_7_deg {n : ℕ} {D : Fin n → Fin n → Prop} {H : Finset (Fin n)}
    (hH : IsTour D H) (hcard : H.card = 7)
    (hno4 : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic D S) {w : Fin n} (hw : w ∈ H) :
    (H.filter (D w)).card = 3 ∧ (H.filter fun x => D x w).card = 3 := by
  have hout : (H.filter (D w)).card ≤ 3 := by
    by_contra hgt
    rcases exists_acyclic_pow 2 (H.filter (D w)) (isTour_subset hH (Finset.filter_subset _ _)) (by omega) with
      ⟨S, hSsub, hScard, hSacyc⟩
    have hwnot : w ∉ S := fun h => hH.1 w hw (Finset.mem_filter.mp (hSsub h)).2
    apply hno4
    refine ⟨insert w S, Finset.insert_subset_iff.mpr ⟨hw, hSsub.trans (Finset.filter_subset _ _)⟩,
            by rw [Finset.card_insert_of_notMem hwnot, hScard], ?_⟩
    refine acyclic_insert_source (hH.1 w hw) hSacyc ?_
    intro x hxS
    have hx := Finset.mem_filter.mp (hSsub hxS)
    have hxw : x ≠ w := fun h => hwnot (h ▸ hxS)
    rcases hH.2 w hw x hx.1 (Ne.symm hxw) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd hx.2 hn
  have hin : (H.filter fun x => D x w).card ≤ 3 := by
    by_contra hgt
    rcases exists_acyclic_pow 2 (H.filter fun x => D x w) (isTour_subset hH (Finset.filter_subset _ _)) (by omega) with
      ⟨S, hSsub, hScard, hSacyc⟩
    have hwnot : w ∉ S := fun h => hH.1 w hw (Finset.mem_filter.mp (hSsub h)).2
    apply hno4
    refine ⟨insert w S, Finset.insert_subset_iff.mpr ⟨hw, hSsub.trans (Finset.filter_subset _ _)⟩,
            by rw [Finset.card_insert_of_notMem hwnot, hScard], ?_⟩
    refine acyclic_insert_sink (hH.1 w hw) hSacyc ?_
    intro x hxS
    have hx := Finset.mem_filter.mp (hSsub hxS)
    have hxw : x ≠ w := fun h => hwnot (h ▸ hxS)
    rcases hH.2 w hw x hx.1 (Ne.symm hxw) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact absurd hx.2 hn
    · exact hn
  have hsp := tour_split_deg hH hw
  omega

private lemma tour_no_trans4_7_out_not_acyc {n : ℕ} {D : Fin n → Fin n → Prop} {H : Finset (Fin n)}
    (hH : IsTour D H) (hcard : H.card = 7)
    (hno4 : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic D S) {w : Fin n} (hw : w ∈ H) :
    ¬ Acyclic D (H.filter (D w)) := by
  intro hacyc
  have hwnot : w ∉ H.filter (D w) := fun h => hH.1 w hw (Finset.mem_filter.mp h).2
  apply hno4
  refine ⟨insert w (H.filter (D w)), Finset.insert_subset_iff.mpr ⟨hw, Finset.filter_subset _ _⟩,
          by rw [Finset.card_insert_of_notMem hwnot, (tour_no_trans4_7_deg hH hcard hno4 hw).1], ?_⟩
  refine acyclic_insert_source (hH.1 w hw) hacyc ?_
  intro x hx
  have hxf := Finset.mem_filter.mp hx
  have hxw : x ≠ w := fun h => hwnot (h ▸ hx)
  rcases hH.2 w hw x hxf.1 (Ne.symm hxw) with ⟨_, hn⟩ | ⟨_, hn⟩
  · exact hn
  · exact absurd hxf.2 hn

private lemma tour_no_trans4_7_in_not_acyc {n : ℕ} {D : Fin n → Fin n → Prop} {H : Finset (Fin n)}
    (hH : IsTour D H) (hcard : H.card = 7)
    (hno4 : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic D S) {w : Fin n} (hw : w ∈ H) :
    ¬ Acyclic D (H.filter fun x => D x w) := by
  have hno4_rev : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic (fun x y => D y x) S := fun ⟨S, h1, h2, h3⟩ =>
    hno4 ⟨S, h1, h2, acyclic_rev h3⟩
  intro hacyc
  exact tour_no_trans4_7_out_not_acyc (isTour_rev hH) hcard hno4_rev hw (acyclic_rev hacyc)

private lemma tour_no_trans4_7_match {n : ℕ} {D : Fin n → Fin n → Prop} {H : Finset (Fin n)}
    (hH : IsTour D H) (hcard : H.card = 7)
    (hno4 : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic D S) {w : Fin n} (hw : w ∈ H) :
    (∀ y ∈ H.filter (fun z => D z w), ((H.filter (D w)).filter (D y)).card = 1) ∧
    (∀ x ∈ H.filter (D w), ((H.filter (fun z => D z w)).filter (fun y => D y x)).card = 1) := by
  have hdeg := tour_no_trans4_7_deg hH hcard hno4 hw
  have hpart_y : ∀ y ∈ H.filter (fun z => D z w), ((H.filter (D w)).filter (D y)).card ≤ 1 := by
    intro y hy
    by_contra hgt
    have hge2 : 2 ≤ ((H.filter (D w)).filter (D y)).card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < ((H.filter (D w)).filter (D y)).card) with
      ⟨x1, hx1, x2, hx2, hx12⟩
    have hx1f := Finset.mem_filter.mp hx1
    have hx2f := Finset.mem_filter.mp hx2
    have hx1w := Finset.mem_filter.mp hx1f.1
    have hx2w := Finset.mem_filter.mp hx2f.1
    have hyf := Finset.mem_filter.mp hy
    have hmk : ∀ {a b : Fin n}, a ∈ H → b ∈ H → D w a → D w b → D y a → D y b → D a b → False := by
      intro a b haH hbH hwa hwb hya hyb hab
      have hne_yw : y ≠ w := fun h => hH.1 w hw (h ▸ hyf.2)
      have hne_ya : y ≠ a := fun h => hH.1 a haH (h ▸ hya)
      have hne_yb : y ≠ b := fun h => hH.1 b hbH (h ▸ hyb)
      have hne_wa : w ≠ a := fun h => hH.1 a haH (h ▸ hwa)
      have hne_wb : w ≠ b := fun h => hH.1 b hbH (h ▸ hwb)
      have hne_ab : a ≠ b := fun h => hH.1 a haH (h ▸ hab)
      have hnot : ∀ {p q : Fin n}, p ∈ H → q ∈ H → p ≠ q → D p q → ¬ D q p := by
        intro p q hp hq hpq h1
        rcases hH.2 p hp q hq hpq with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn
        · exact absurd h1 hn
      have hcard4 : ({y, w, a, b} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_yw, hne_ya, hne_yb]),
            Finset.card_insert_of_notMem (by simp [hne_wa, hne_wb]),
            Finset.card_pair hne_ab]
      apply hno4
      refine ⟨{y, w, a, b}, ?_, hcard4, acyclic_quad (hH.1 y hyf.1) (hH.1 w hw) (hH.1 a haH) (hH.1 b hbH)
        (hnot hyf.1 hw hne_yw hyf.2) (hnot hyf.1 haH hne_ya hya) (hnot hyf.1 hbH hne_yb hyb)
        (hnot hw haH hne_wa hwa) (hnot hw hbH hne_wb hwb) (hnot haH hbH hne_ab hab)⟩
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hyf.1
      · exact hw
      · exact haH
      · exact hbH
    rcases hH.2 x1 hx1w.1 x2 hx2w.1 hx12 with ⟨h12, _⟩ | ⟨h21, _⟩
    · exact hmk hx1w.1 hx2w.1 hx1w.2 hx2w.2 hx1f.2 hx2f.2 h12
    · exact hmk hx2w.1 hx1w.1 hx2w.2 hx1w.2 hx2f.2 hx1f.2 h21
  have hsum_y : ∑ y ∈ H.filter (fun z => D z w), ((H.filter (D w)).filter (D y)).card = 3 := by
    have h1 : ∀ y ∈ H.filter (fun z => D z w),
        ((H.filter (D w)).filter (D y)).card + ((H.filter (fun z => D z w)).filter (D y)).card = 2 := by
      intro y hy
      have hyf := Finset.mem_filter.mp hy
      have hdy := (tour_no_trans4_7_deg hH hcard hno4 hyf.1).1
      have hpart : H.filter (D y) =
          insert w (((H.filter (D w)).filter (D y)) ∪ ((H.filter (fun z => D z w)).filter (D y))) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hqH, hyq⟩
          by_cases hqw : q = w
          · exact Or.inl hqw
          · rcases hH.2 w hw q hqH (Ne.symm hqw) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨⟨hqH, h1⟩, hyq⟩)
            · exact Or.inr (Or.inr ⟨⟨hqH, h1⟩, hyq⟩)
        · rintro (rfl | ⟨⟨hqH, _⟩, hyq⟩ | ⟨⟨hqH, _⟩, hyq⟩)
          · exact ⟨hw, hyf.2⟩
          · exact ⟨hqH, hyq⟩
          · exact ⟨hqH, hyq⟩
      have hwnot : w ∉ ((H.filter (D w)).filter (D y)) ∪ ((H.filter (fun z => D z w)).filter (D y)) := by
        simp [hH.1 w hw]
      have hdisj : Disjoint ((H.filter (D w)).filter (D y)) ((H.filter (fun z => D z w)).filter (D y)) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hq1' := Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1
        have hq2' := Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1
        have hqw : q ≠ w := fun h => hH.1 w hw (h ▸ hq1'.2)
        rcases hH.2 w hw q hq1'.1 (Ne.symm hqw) with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn hq2'.2
        · exact hn hq1'.2
      rw [hpart, Finset.card_insert_of_notMem hwnot, Finset.card_union_of_disjoint hdisj] at hdy
      omega
    have hsum_in := tour_sum_outdeg (isTour_subset hH (Finset.filter_subset (fun z => D z w) H))
    rw [hdeg.2] at hsum_in
    have h2 : ∑ y ∈ H.filter (fun z => D z w),
        (((H.filter (D w)).filter (D y)).card + ((H.filter (fun z => D z w)).filter (D y)).card) = 6 := by
      calc ∑ y ∈ H.filter (fun z => D z w),
              (((H.filter (D w)).filter (D y)).card + ((H.filter (fun z => D z w)).filter (D y)).card)
          = ∑ _y ∈ H.filter (fun z => D z w), 2 :=
            Finset.sum_congr rfl (fun y hy => h1 y hy)
        _ = 6 := by rw [Finset.sum_const, hdeg.2]; rfl
    rw [Finset.sum_add_distrib] at h2
    omega
  have hy_eq : ∀ y ∈ H.filter (fun z => D z w), ((H.filter (D w)).filter (D y)).card = 1 := by
    intro y hy
    by_contra hne
    have h0 : ((H.filter (D w)).filter (D y)).card = 0 := by have := hpart_y y hy; omega
    have hsum_le : ∑ z ∈ H.filter (fun z => D z w), ((H.filter (D w)).filter (D z)).card ≤ 2 := by
      rw [← Finset.add_sum_erase _ _ hy, h0, zero_add]
      calc ∑ z ∈ (H.filter (fun z => D z w)).erase y, ((H.filter (D w)).filter (D z)).card
          ≤ ∑ _z ∈ (H.filter (fun z => D z w)).erase y, 1 :=
            Finset.sum_le_sum (fun z hz => hpart_y z (Finset.mem_of_mem_erase hz))
        _ = 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem hy, hdeg.2]; rfl
    omega
  refine ⟨hy_eq, ?_⟩
  have hno4_rev : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic (fun x y => D y x) S := fun ⟨S, h1, h2, h3⟩ =>
    hno4 ⟨S, h1, h2, acyclic_rev h3⟩
  have hpart_x : ∀ x ∈ H.filter (D w), ((H.filter (fun z => D z w)).filter (fun y => D y x)).card ≤ 1 := by
    intro x hx
    have hrev := isTour_rev hH
    -- apply same ≤ 1 bound in reverse digraph!
    by_contra hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < ((H.filter (fun z => D z w)).filter (fun y => D y x)).card) with
      ⟨y1, hy1, y2, hy2, hy12⟩
    have hy1f := Finset.mem_filter.mp hy1
    have hy2f := Finset.mem_filter.mp hy2
    have hy1w := Finset.mem_filter.mp hy1f.1
    have hy2w := Finset.mem_filter.mp hy2f.1
    have hxf := Finset.mem_filter.mp hx
    have hmk : ∀ {a b : Fin n}, a ∈ H → b ∈ H → D a w → D b w → D a x → D b x → D a b → False := by
      intro a b haH hbH haw hbw hax hbx hab
      have hnot : ∀ {p q : Fin n}, p ∈ H → q ∈ H → p ≠ q → D p q → ¬ D q p := by
        intro p q hp hq hpq h1
        rcases hH.2 p hp q hq hpq with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn
        · exact absurd h1 hn
      have hne_ab : a ≠ b := fun h => hH.1 a haH (h ▸ hab)
      have hne_aw : a ≠ w := fun h => hH.1 w hw (h ▸ haw)
      have hne_ax : a ≠ x := fun h => hH.1 x hxf.1 (h ▸ hax)
      have hne_bw : b ≠ w := fun h => hH.1 w hw (h ▸ hbw)
      have hne_bx : b ≠ x := fun h => hH.1 x hxf.1 (h ▸ hbx)
      have hne_wx : w ≠ x := fun h => hH.1 x hxf.1 (h ▸ hxf.2)
      have hcard4 : ({a, b, w, x} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_aw, hne_ax]),
            Finset.card_insert_of_notMem (by simp [hne_bw, hne_bx]),
            Finset.card_pair hne_wx]
      apply hno4
      refine ⟨{a, b, w, x}, ?_, hcard4, acyclic_quad (hH.1 a haH) (hH.1 b hbH) (hH.1 w hw) (hH.1 x hxf.1)
        (hnot haH hbH hne_ab hab) (hnot haH hw hne_aw haw) (hnot haH hxf.1 hne_ax hax)
        (hnot hbH hw hne_bw hbw) (hnot hbH hxf.1 hne_bx hbx) (hnot hw hxf.1 hne_wx hxf.2)⟩
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact haH
      · exact hbH
      · exact hw
      · exact hxf.1
    rcases hH.2 y1 hy1w.1 y2 hy2w.1 hy12 with ⟨h12, _⟩ | ⟨h21, _⟩
    · exact hmk hy1w.1 hy2w.1 hy1w.2 hy2w.2 hy1f.2 hy2f.2 h12
    · exact hmk hy2w.1 hy1w.1 hy2w.2 hy1w.2 hy2f.2 hy1f.2 h21
  have hsum_x : ∑ x ∈ H.filter (D w), ((H.filter (fun z => D z w)).filter (fun y => D y x)).card = 3 := by
    calc ∑ x ∈ H.filter (D w), ((H.filter (fun z => D z w)).filter (fun y => D y x)).card
        = ∑ y ∈ H.filter (fun z => D z w), ((H.filter (D w)).filter (D y)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
      _ = 3 := hsum_y
  intro x hx
  by_contra hne
  have h0 : ((H.filter (fun z => D z w)).filter (fun y => D y x)).card = 0 := by have := hpart_x x hx; omega
  have hsum_le : ∑ z ∈ H.filter (D w), ((H.filter (fun z => D z w)).filter (fun y => D y z)).card ≤ 2 := by
    rw [← Finset.add_sum_erase _ _ hx, h0, zero_add]
    calc ∑ z ∈ (H.filter (D w)).erase x, ((H.filter (fun z => D z w)).filter (fun y => D y z)).card
        ≤ ∑ _z ∈ (H.filter (D w)).erase x, 1 :=
          Finset.sum_le_sum (fun z hz => hpart_x z (Finset.mem_of_mem_erase hz))
      _ = 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx, hdeg.1]; rfl
  omega

private lemma tour_no_trans4_7_flip {n : ℕ} {D : Fin n → Fin n → Prop} {H : Finset (Fin n)}
    (hH : IsTour D H) (hcard : H.card = 7)
    (hno4 : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic D S) {w : Fin n} (hw : w ∈ H)
    {y0 y1 y2 x0 x1 x2 : Fin n}
    (hy0 : y0 ∈ H.filter (fun z => D z w)) (hy1 : y1 ∈ H.filter (fun z => D z w))
    (hy2 : y2 ∈ H.filter (fun z => D z w))
    (hx0 : x0 ∈ H.filter (D w)) (hx1 : x1 ∈ H.filter (D w)) (hx2 : x2 ∈ H.filter (D w))
    (hy01 : D y0 y1) (hy12 : D y1 y2) (hy20 : D y2 y0)
    (hm0 : D y0 x0) (hm1 : D y1 x1) (hm2 : D y2 x2) :
    D x1 x0 := by
  have hm := tour_no_trans4_7_match hH hcard hno4 hw
  have hnot_eq_y : y0 ≠ y1 ∧ y1 ≠ y2 ∧ y2 ≠ y0 :=
    ⟨fun h => hH.1 y0 (Finset.mem_filter.mp hy0).1 (h ▸ hy01),
     fun h => hH.1 y1 (Finset.mem_filter.mp hy1).1 (h ▸ hy12),
     fun h => hH.1 y2 (Finset.mem_filter.mp hy2).1 (h ▸ hy20)⟩
  have huniq_y : ∀ {y a b : Fin n}, y ∈ H.filter (fun z => D z w) →
      a ∈ H.filter (D w) → b ∈ H.filter (D w) → D y a → D y b → a = b := by
    intro y a b hy ha hb hya hyb
    have h1 := hm.1 y hy
    rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
    have ha' : a ∈ ({c} : Finset (Fin n)) := hc ▸ Finset.mem_filter.mpr ⟨ha, hya⟩
    have hb' : b ∈ ({c} : Finset (Fin n)) := hc ▸ Finset.mem_filter.mpr ⟨hb, hyb⟩
    simp only [Finset.mem_singleton] at ha' hb'
    exact ha'.trans hb'.symm
  have huniq_x : ∀ {x a b : Fin n}, x ∈ H.filter (D w) →
      a ∈ H.filter (fun z => D z w) → b ∈ H.filter (fun z => D z w) → D a x → D b x → a = b := by
    intro x a b hx ha hb hax hbx
    have h1 := hm.2 x hx
    rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
    have ha' : a ∈ ({c} : Finset (Fin n)) := hc ▸ Finset.mem_filter.mpr ⟨ha, hax⟩
    have hb' : b ∈ ({c} : Finset (Fin n)) := hc ▸ Finset.mem_filter.mpr ⟨hb, hbx⟩
    simp only [Finset.mem_singleton] at ha' hb'
    exact ha'.trans hb'.symm
  have hx01 : x0 ≠ x1 := fun h => hnot_eq_y.1 (huniq_x hx0 hy0 hy1 hm0 (h ▸ hm1))
  have hx12 : x1 ≠ x2 := fun h => hnot_eq_y.2.1 (huniq_x hx1 hy1 hy2 hm1 (h ▸ hm2))
  have hx20 : x2 ≠ x0 := fun h => hnot_eq_y.2.2 (huniq_x hx2 hy2 hy0 hm2 (h ▸ hm0))
  have hx_ne_y : ∀ a ∈ H.filter (D w), ∀ b ∈ H.filter (fun z => D z w), a ≠ b := by
    intro a ha b hb hab
    subst hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have haw : a ≠ w := fun h => hH.1 w hw (h ▸ ha'.2)
    rcases hH.2 w hw a ha'.1 (Ne.symm haw) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn hb'.2
    · exact hn ha'.2
  have hnot_dir : ∀ {p q : Fin n}, p ∈ H → q ∈ H → p ≠ q → D p q → ¬ D q p := by
    intro p q hp hq hpq h1
    rcases hH.2 p hp q hq hpq with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd h1 hn
  have hxy_other : ∀ {a b : Fin n}, a ∈ H.filter (D w) → b ∈ H.filter (fun z => D z w) →
      ¬ D b a → D a b := by
    intro a b ha hb hba
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    rcases hH.2 a ha' b hb' (hx_ne_y a ha b hb) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 hba
  have hx2_y0 : D x2 y0 := hxy_other hx2 hy0 (fun h => hx20 (huniq_y hy0 hx2 hx0 h hm0))
  have hx2_y1 : D x2 y1 := hxy_other hx2 hy1 (fun h => hx12.symm (huniq_y hy1 hx2 hx1 h hm1))
  have hx0_y1 : D x0 y1 := hxy_other hx0 hy1 (fun h => hx01 (huniq_y hy1 hx0 hx1 h hm1))
  have hxset : H.filter (D w) = {x0, x1, x2} := by
    have hsub : ({x0, x1, x2} : Finset (Fin n)) ⊆ H.filter (D w) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hc3 : ({x0, x1, x2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx01, hx20.symm]), Finset.card_pair hx12]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [(tour_no_trans4_7_deg hH hcard hno4 hw).1, hc3])).symm
  have hno_x := tour_no_trans4_7_out_not_acyc hH hcard hno4 hw
  rw [hxset] at hno_x
  rcases tour_not_acyclic_triple (isTour_subset hH (hxset ▸ Finset.filter_subset _ _)) hx01 hx20.symm hx12 hno_x with
    ⟨h01, h12, h20⟩ | ⟨_, _, h10⟩
  · exfalso
    have hx2H := (Finset.mem_filter.mp hx2).1
    have hy0H := (Finset.mem_filter.mp hy0).1
    have hx0H := (Finset.mem_filter.mp hx0).1
    have hy1H := (Finset.mem_filter.mp hy1).1
    have hcard4 : ({x2, y0, x0, y1} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx_ne_y x2 hx2 y0 hy0, hx20, hx_ne_y x2 hx2 y1 hy1]),
          Finset.card_insert_of_notMem (by simp [(hx_ne_y x0 hx0 y0 hy0).symm, hnot_eq_y.1]),
          Finset.card_pair (hx_ne_y x0 hx0 y1 hy1)]
    apply hno4
    refine ⟨{x2, y0, x0, y1}, ?_, hcard4,
      acyclic_quad (hH.1 x2 hx2H) (hH.1 y0 hy0H) (hH.1 x0 hx0H) (hH.1 y1 hy1H)
        (hnot_dir hx2H hy0H (hx_ne_y x2 hx2 y0 hy0) hx2_y0)
        (hnot_dir hx2H hx0H hx20 h20)
        (hnot_dir hx2H hy1H (hx_ne_y x2 hx2 y1 hy1) hx2_y1)
        (hnot_dir hy0H hx0H (hx_ne_y x0 hx0 y0 hy0).symm hm0)
        (hnot_dir hy0H hy1H hnot_eq_y.1 hy01)
        (hnot_dir hx0H hy1H (hx_ne_y x0 hx0 y1 hy1) hx0_y1)⟩
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  · exact h10

private lemma tour_no_trans4_7_quad_source_or_sink {n : ℕ} {D : Fin n → Fin n → Prop}
    {H B1 B2 : Finset (Fin n)} (hH : IsTour D H) (hcard : H.card = 7)
    (hno4 : ¬ ∃ S ⊆ H, S.card = 4 ∧ Acyclic D S)
    (hdisj : Disjoint B1 B2) (hun : B1 ∪ B2 = H)
    (hB1 : B1.card = 4) (hB2 : B2.card = 3) (hnoB2 : ¬ Acyclic D B2) :
    (∃ s ∈ B1, ∀ x ∈ B1, x ≠ s → D s x) ∨ (∃ s ∈ B1, ∀ x ∈ B1, x ≠ s → D x s) := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnosrc, hnosnk⟩
  have hB1sub : B1 ⊆ H := hun ▸ Finset.subset_union_left
  have hB2sub : B2 ⊆ H := hun ▸ Finset.subset_union_right
  have hB1tour : IsTour D B1 := isTour_subset hH hB1sub
  have hdeg_in_B1 : ∀ x ∈ B1, (B1.filter (D x)).card = 1 ∨ (B1.filter (D x)).card = 2 := by
    intro x hx
    have hsp := tour_split_deg hB1tour hx
    have hlt3 : (B1.filter (D x)).card < 3 := by
      by_contra hge
      have heq3 : (B1.filter (D x)).card = 3 := by omega
      have hsub : B1.filter (D x) ⊆ B1.erase x := fun q hq =>
        Finset.mem_erase.mpr ⟨fun h => hB1tour.1 x hx (h ▸ (Finset.mem_filter.mp hq).2),
          (Finset.mem_filter.mp hq).1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hB1, heq3])
      rcases hnosrc x hx with ⟨y, hyB1, hyx, hny⟩
      have : y ∈ B1.filter (D x) := heq.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyB1⟩
      exact hny (Finset.mem_filter.mp this).2
    have hpos : 0 < (B1.filter (D x)).card := by
      by_contra h0
      have hin3 : (B1.filter fun w => D w x).card = 3 := by omega
      have hsub : B1.filter (fun w => D w x) ⊆ B1.erase x := fun q hq =>
        Finset.mem_erase.mpr ⟨fun h => hB1tour.1 x hx (h ▸ (Finset.mem_filter.mp hq).2),
          (Finset.mem_filter.mp hq).1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hB1, hin3])
      rcases hnosnk x hx with ⟨y, hyB1, hyx, hny⟩
      have : y ∈ B1.filter (fun w => D w x) := heq.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyB1⟩
      exact hny (Finset.mem_filter.mp this).2
    omega
  have hsumB1 := tour_sum_outdeg hB1tour
  rw [hB1] at hsumB1
  set S2 := B1.filter (fun x => (B1.filter (D x)).card = 2)
  set S1 := B1.filter (fun x => (B1.filter (D x)).card = 1)
  have hSdisj : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [S2, S1, Finset.mem_filter] at h1 h2; omega
  have hSunion : S2 ∪ S1 = B1 := by
    ext x; simp only [S2, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; rcases hdeg_in_B1 x hx with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  have hScard_sum : S2.card + S1.card = 4 := by
    rw [← Finset.card_union_of_disjoint hSdisj, hSunion, hB1]
  have hSdeg_sum : 2 * S2.card + S1.card = 6 := by
    have h1 : ∑ x ∈ B1, (B1.filter (D x)).card =
        ∑ x ∈ S2, (B1.filter (D x)).card + ∑ x ∈ S1, (B1.filter (D x)).card := by
      rw [← hSunion, Finset.sum_union hSdisj]
    have h2 : ∑ x ∈ S2, (B1.filter (D x)).card = 2 * S2.card := by
      calc ∑ x ∈ S2, (B1.filter (D x)).card = ∑ _x ∈ S2, 2 :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = 2 * S2.card := by simp [mul_comm]
    have h3 : ∑ x ∈ S1, (B1.filter (D x)).card = S1.card := by
      calc ∑ x ∈ S1, (B1.filter (D x)).card = ∑ _x ∈ S1, 1 :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = S1.card := by simp
    omega
  have hS2_eq : S2.card = 2 := by omega
  have hS1_eq : S1.card = 2 := by omega
  rcases Finset.card_eq_two.mp hS2_eq with ⟨a0, b0, hab0, hS2_def⟩
  rcases Finset.card_eq_two.mp hS1_eq with ⟨c0, d0, hcd0, hS1_def⟩
  have hmem_S2 : ∀ {x}, x ∈ ({a0, b0} : Finset (Fin n)) → x ∈ B1 ∧ (B1.filter (D x)).card = 2 := fun hx =>
    Finset.mem_filter.mp (hS2_def ▸ hx)
  have hmem_S1 : ∀ {x}, x ∈ ({c0, d0} : Finset (Fin n)) → x ∈ B1 ∧ (B1.filter (D x)).card = 1 := fun hx =>
    Finset.mem_filter.mp (hS1_def ▸ hx)
  -- orient a -> b and c -> d
  have hab_ord : ∃ a b c d : Fin n,
      B1 = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (B1.filter (D a)).card = 2 ∧ (B1.filter (D b)).card = 2 ∧
      (B1.filter (D c)).card = 1 ∧ (B1.filter (D d)).card = 1 ∧
      D a b ∧ D c d := by
    have ha0 := hmem_S2 (by simp : a0 ∈ ({a0, b0} : Finset (Fin n)))
    have hb0 := hmem_S2 (by simp : b0 ∈ ({a0, b0} : Finset (Fin n)))
    have hc0 := hmem_S1 (by simp : c0 ∈ ({c0, d0} : Finset (Fin n)))
    have hd0 := hmem_S1 (by simp : d0 ∈ ({c0, d0} : Finset (Fin n)))
    have hdisj_elem : ∀ x ∈ ({a0, b0} : Finset (Fin n)), ∀ y ∈ ({c0, d0} : Finset (Fin n)), x ≠ y := by
      intro x hx y hy hxy; subst hxy
      exact Finset.disjoint_left.mp hSdisj (hS2_def ▸ hx) (hS1_def ▸ hy)
    have hB1_eq : B1 = {a0, b0, c0, d0} := by
      rw [← hSunion, hS2_def, hS1_def]; ext q; simp; tauto
    rcases hB1tour.2 a0 ha0.1 b0 hb0.1 hab0 with ⟨hab1, _⟩ | ⟨hba1, _⟩ <;>
    rcases hB1tour.2 c0 hc0.1 d0 hd0.1 hcd0 with ⟨hcd1, _⟩ | ⟨hdc1, _⟩
    · exact ⟨a0, b0, c0, d0, hB1_eq, hab0, hdisj_elem a0 (by simp) c0 (by simp),
        hdisj_elem a0 (by simp) d0 (by simp), hdisj_elem b0 (by simp) c0 (by simp),
        hdisj_elem b0 (by simp) d0 (by simp), hcd0, ha0.2, hb0.2, hc0.2, hd0.2, hab1, hcd1⟩
    · exact ⟨a0, b0, d0, c0, by rw [hB1_eq]; ext q; simp; tauto, hab0,
        hdisj_elem a0 (by simp) d0 (by simp), hdisj_elem a0 (by simp) c0 (by simp),
        hdisj_elem b0 (by simp) d0 (by simp), hdisj_elem b0 (by simp) c0 (by simp),
        hcd0.symm, ha0.2, hb0.2, hd0.2, hc0.2, hab1, hdc1⟩
    · exact ⟨b0, a0, c0, d0, by rw [hB1_eq]; ext q; simp; tauto, hab0.symm,
        hdisj_elem b0 (by simp) c0 (by simp), hdisj_elem b0 (by simp) d0 (by simp),
        hdisj_elem a0 (by simp) c0 (by simp), hdisj_elem a0 (by simp) d0 (by simp),
        hcd0, hb0.2, ha0.2, hc0.2, hd0.2, hba1, hcd1⟩
    · exact ⟨b0, a0, d0, c0, by rw [hB1_eq]; ext q; simp; tauto, hab0.symm,
        hdisj_elem b0 (by simp) d0 (by simp), hdisj_elem b0 (by simp) c0 (by simp),
        hdisj_elem a0 (by simp) d0 (by simp), hdisj_elem a0 (by simp) c0 (by simp),
        hcd0.symm, hb0.2, ha0.2, hd0.2, hc0.2, hba1, hdc1⟩
  rcases hab_ord with ⟨a, b, c, d, hB1eq, hab, hac, had, hbc, hbd, hcd, hda, hdb, hdc, hdd, D_ab, D_cd⟩
  have haB1 : a ∈ B1 := by rw [hB1eq]; simp
  have hbB1 : b ∈ B1 := by rw [hB1eq]; simp
  have hcB1 : c ∈ B1 := by rw [hB1eq]; simp
  have hdB1 : d ∈ B1 := by rw [hB1eq]; simp
  have haH : a ∈ H := hB1sub haB1
  have hbH : b ∈ H := hB1sub hbB1
  have hcH : c ∈ H := hB1sub hcB1
  have hdH : d ∈ H := hB1sub hdB1
  have hnot : ∀ {p q : Fin n}, p ∈ H → q ∈ H → p ≠ q → D p q → ¬ D q p := by
    intro p q hp hq hpq h1
    rcases hH.2 p hp q hq hpq with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd h1 hn
  -- b loses to a, so b must beat both c and d
  have hNb : B1.filter (D b) = {c, d} := by
    have hsub : B1.filter (D b) ⊆ {c, d} := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq
      rw [hB1eq] at hqf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqf ⊢
      rcases hqf.1 with rfl | rfl | rfl | rfl
      · exact absurd hqf.2 (hnot haH hbH hab D_ab)
      · exact absurd hqf.2 (hH.1 q hbH)
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hdb, Finset.card_pair hcd])
  have D_bc : D b c := (Finset.mem_filter.mp (by rw [hNb]; simp)).2
  have D_bd : D b d := (Finset.mem_filter.mp (by rw [hNb]; simp)).2
  -- c has out-deg 1 in B1 and already beats d, so c loses to a
  have hNc : B1.filter (D c) = {d} := by
    have hsub : ({d} : Finset (Fin n)) ⊆ B1.filter (D c) := by
      rw [Finset.singleton_subset_iff]; exact Finset.mem_filter.mpr ⟨hdB1, D_cd⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hdc, Finset.card_singleton])).symm
  have D_ac : D a c := by
    rcases hH.2 a haH c hcH hac with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · have : a ∈ ({d} : Finset (Fin n)) := hNc ▸ Finset.mem_filter.mpr ⟨haB1, h1⟩
      simp at this; exact absurd this had
  -- a has out-deg 2 in B1 and already beats b and c, so d beats a
  have hNa : B1.filter (D a) = {b, c} := by
    have hsub : ({b, c} : Finset (Fin n)) ⊆ B1.filter (D a) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hbB1, D_ab⟩
      · exact Finset.mem_filter.mpr ⟨hcB1, D_ac⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hda, Finset.card_pair hbc])).symm
  have D_da : D d a := by
    rcases hH.2 a haH d hdH had with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : d ∈ ({b, c} : Finset (Fin n)) := hNa ▸ Finset.mem_filter.mpr ⟨hdB1, h1⟩
      simp [hbd.symm, hcd.symm] at this
    · exact h1
  -- b has out-deg 3 in H and 2 in B1, so b beats exactly 1 vertex r in B2
  have hb_B2 : (B2.filter (D b)).card = 1 := by
    have hHb := (tour_no_trans4_7_deg hH hcard hno4 hbH).1
    have hsplit : H.filter (D b) = B1.filter (D b) ∪ B2.filter (D b) := by
      rw [← hun, Finset.filter_union]
    have hd_filt : Disjoint (B1.filter (D b)) (B2.filter (D b)) :=
      Finset.disjoint_filter_filter hdisj
    rw [hsplit, Finset.card_union_of_disjoint hd_filt, hdb] at hHb
    omega
  rcases Finset.card_eq_one.mp hb_B2 with ⟨r, hr_def⟩
  have hrB2 : r ∈ B2 := (Finset.mem_filter.mp (by rw [hr_def]; simp)).1
  have D_br : D b r := (Finset.mem_filter.mp (by rw [hr_def]; simp)).2
  have hrH : r ∈ H := hB2sub hrB2
  have hr_ne_B1 : ∀ x ∈ B1, r ≠ x := fun x hx h =>
    Finset.disjoint_left.mp hdisj hx (h ▸ hrB2)
  -- N+_H(b) = {c, d, r} is a 3-cycle, and c -> d, so d -> r -> c
  have hHb_out : H.filter (D b) = {c, d, r} := by
    rw [← hun, Finset.filter_union, hNb, hr_def]; ext q; simp [or_assoc]
  have hno_cdr := tour_no_trans4_7_out_not_acyc hH hcard hno4 hbH
  rw [hHb_out] at hno_cdr
  have hcdr := tour_not_acyclic_triple (isTour_subset hH (hHb_out ▸ Finset.filter_subset _ _))
    hcd (hr_ne_B1 c hcB1).symm (hr_ne_B1 d hdB1).symm hno_cdr
  have D_dr : D d r := by
    rcases hcdr with ⟨_, h1, _⟩ | ⟨_, _, h1⟩
    · exact h1
    · exact absurd h1 (hnot hcH hdH hcd D_cd)
  have D_rc : D r c := by
    rcases hcdr with ⟨_, _, h1⟩ | ⟨_, _, h1⟩
    · exact h1
    · exact absurd h1 (hnot hcH hdH hcd D_cd)
  -- N-_H(c) = {a, b, r} (since all 3 beat c and card = 3), is a 3-cycle, and a -> b -> r, so r -> a
  have hHc_in : H.filter (fun z => D z c) = {a, b, r} := by
    have hsub : ({a, b, r} : Finset (Fin n)) ⊆ H.filter (fun z => D z c) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haH, D_ac⟩
      · exact Finset.mem_filter.mpr ⟨hbH, D_bc⟩
      · exact Finset.mem_filter.mpr ⟨hrH, D_rc⟩
    have hc3 : ({a, b, r} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, (hr_ne_B1 a haB1).symm]),
          Finset.card_pair (hr_ne_B1 b hbB1).symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [(tour_no_trans4_7_deg hH hcard hno4 hcH).2, hc3])).symm
  have hno_abr := tour_no_trans4_7_in_not_acyc hH hcard hno4 hcH
  rw [hHc_in] at hno_abr
  have D_ra : D r a := by
    rcases tour_not_acyclic_triple (isTour_subset hH (hHc_in ▸ Finset.filter_subset _ _))
      hab (hr_ne_B1 a haB1).symm (hr_ne_B1 b hbB1).symm hno_abr with ⟨_, _, h1⟩ | ⟨_, _, h1⟩
    · exact h1
    · exact absurd h1 (hnot haH hbH hab D_ab)
  -- B2 \ {r} has card 2: write {r1, r2} with r1 -> r2; since B2 is a 3-cycle, r2 -> r -> r1
  have hB2er : (B2.erase r).card = 2 := by rw [Finset.card_erase_of_mem hrB2, hB2]
  rcases Finset.card_eq_two.mp hB2er with ⟨q1, q2, hq12, hB2er_eq⟩
  have hq1B2 : q1 ∈ B2 := Finset.mem_of_mem_erase (by rw [hB2er_eq]; simp)
  have hq2B2 : q2 ∈ B2 := Finset.mem_of_mem_erase (by rw [hB2er_eq]; simp)
  have hq1r : q1 ≠ r := (Finset.mem_erase.mp (by rw [hB2er_eq]; simp)).1
  have hq2r : q2 ≠ r := (Finset.mem_erase.mp (by rw [hB2er_eq]; simp)).1
  have hB2_ord : ∃ r1 r2 : Fin n, B2 = {r, r1, r2} ∧ r ≠ r1 ∧ r ≠ r2 ∧ r1 ≠ r2 ∧ D r1 r2 := by
    have hB2_eq : B2 = {r, q1, q2} := by
      rw [← Finset.insert_erase hrB2, hB2er_eq]
    rcases hH.2 q1 (hB2sub hq1B2) q2 (hB2sub hq2B2) hq12 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨q1, q2, hB2_eq, hq1r.symm, hq2r.symm, hq12, h1⟩
    · exact ⟨q2, q1, by rw [hB2_eq]; ext s; simp; tauto, hq2r.symm, hq1r.symm, hq12.symm, h1⟩
  rcases hB2_ord with ⟨r1, r2, hB2eq, hrr1, hrr2, hr12, D_r1r2⟩
  have hr1B2 : r1 ∈ B2 := by rw [hB2eq]; simp
  have hr2B2 : r2 ∈ B2 := by rw [hB2eq]; simp
  have hr1H : r1 ∈ H := hB2sub hr1B2
  have hr2H : r2 ∈ H := hB2sub hr2B2
  have hr1_ne_B1 : ∀ x ∈ B1, r1 ≠ x := fun x hx h => Finset.disjoint_left.mp hdisj hx (h ▸ hr1B2)
  have hr2_ne_B1 : ∀ x ∈ B1, r2 ≠ x := fun x hx h => Finset.disjoint_left.mp hdisj hx (h ▸ hr2B2)
  rw [hB2eq] at hnoB2
  have D_rr1 : D r r1 := by
    rcases tour_not_acyclic_triple (isTour_subset hH (hB2eq ▸ hB2sub)) hrr1 hrr2 hr12 hnoB2 with
      ⟨h1, _, _⟩ | ⟨_, h1, _⟩
    · exact h1
    · exact absurd h1 (hnot hr1H hr2H hr12 D_r1r2)
  -- r1, r2 are not in B2.filter (D b) = {r}, so r1 -> b and r2 -> b
  have D_r1b : D r1 b := by
    rcases hH.2 b hbH r1 hr1H (hr1_ne_B1 b hbB1).symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : r1 ∈ ({r} : Finset (Fin n)) := hr_def ▸ Finset.mem_filter.mpr ⟨hr1B2, h1⟩
      simp at this; exact absurd this hrr1.symm
    · exact h1
  have D_r2b : D r2 b := by
    rcases hH.2 b hbH r2 hr2H (hr2_ne_B1 b hbB1).symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : r2 ∈ ({r} : Finset (Fin n)) := hr_def ▸ Finset.mem_filter.mpr ⟨hr2B2, h1⟩
      simp at this; exact absurd this hrr2.symm
    · exact h1
  -- N-_H(b) = {a, r1, r2} is a 3-cycle, and r1 -> r2, so a -> r1
  have hHb_in : H.filter (fun z => D z b) = {a, r1, r2} := by
    have hsub : ({a, r1, r2} : Finset (Fin n)) ⊆ H.filter (fun z => D z b) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haH, D_ab⟩
      · exact Finset.mem_filter.mpr ⟨hr1H, D_r1b⟩
      · exact Finset.mem_filter.mpr ⟨hr2H, D_r2b⟩
    have hc3 : ({a, r1, r2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [(hr1_ne_B1 a haB1).symm, (hr2_ne_B1 a haB1).symm]),
          Finset.card_pair hr12]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [(tour_no_trans4_7_deg hH hcard hno4 hbH).2, hc3])).symm
  have hno_ar12 := tour_no_trans4_7_in_not_acyc hH hcard hno4 hbH
  rw [hHb_in] at hno_ar12
  have D_ar1 : D a r1 := by
    rcases tour_not_acyclic_triple (isTour_subset hH (hHb_in ▸ Finset.filter_subset _ _))
      (hr1_ne_B1 a haB1).symm (hr2_ne_B1 a haB1).symm hr12 hno_ar12 with ⟨h1, _, _⟩ | ⟨_, h1, _⟩
    · exact h1
    · exact absurd h1 (hnot hr1H hr2H hr12 D_r1r2)
  -- r1 is not in N-_H(c) = {a, b, r}, so c -> r1
  have D_cr1 : D c r1 := by
    rcases hH.2 c hcH r1 hr1H (hr1_ne_B1 c hcB1).symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · have : r1 ∈ ({a, b, r} : Finset (Fin n)) := hHc_in ▸ Finset.mem_filter.mpr ⟨hr1H, h1⟩
      simp [hr1_ne_B1 a haB1, hr1_ne_B1 b hbB1, hrr1.symm] at this
  -- Now {r, a, c, r1} is a transitive 4-set (r -> a -> c -> r1) in H!
  have hcard4 : ({r, a, c, r1} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hr_ne_B1 a haB1, hr_ne_B1 c hcB1, hrr1]),
        Finset.card_insert_of_notMem (by simp [hac, (hr1_ne_B1 a haB1).symm]),
        Finset.card_pair (hr1_ne_B1 c hcB1).symm]
  apply hno4
  refine ⟨{r, a, c, r1}, ?_, hcard4,
    acyclic_quad (hH.1 r hrH) (hH.1 a haH) (hH.1 c hcH) (hH.1 r1 hr1H)
      (hnot hrH haH (hr_ne_B1 a haB1) D_ra)
      (hnot hrH hcH (hr_ne_B1 c hcB1) D_rc)
      (hnot hrH hr1H hrr1 D_rr1)
      (hnot haH hcH hac D_ac)
      (hnot haH hr1H (hr1_ne_B1 a haB1).symm D_ar1)
      (hnot hcH hr1H (hr1_ne_B1 c hcB1).symm D_cr1)⟩
  intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> assumption

private lemma tour_no_trans5_15_case1 {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) (hcard : T.card = 15)
    (hno5 : ¬ ∃ S ⊆ T, S.card = 5 ∧ Acyclic D S)
    (hdeg7 : ∀ x ∈ T, (T.filter (D x)).card = 7 ∧ (T.filter fun y => D y x).card = 7)
    (hno4_out : ∀ x ∈ T, ¬ ∃ S ⊆ T.filter (D x), S.card = 4 ∧ Acyclic D S)
    (hno4_in : ∀ x ∈ T, ¬ ∃ S ⊆ T.filter (fun y => D y x), S.card = 4 ∧ Acyclic D S)
    {v u s : Fin n} (hv : v ∈ T) (hu : u ∈ T) (hvu : D v u)
    (hs : s ∈ (T.filter fun y => D y v).filter (D u))
    (hs_src : ∀ x ∈ (T.filter fun y => D y v).filter (D u), x ≠ s → D s x) :
    False := by
  have hsf := Finset.mem_filter.mp hs
  have hsT : s ∈ T := (Finset.mem_filter.mp hsf.1).1
  have D_sv : D s v := (Finset.mem_filter.mp hsf.1).2
  have D_us : D u s := hsf.2
  have hnot : ∀ {p q : Fin n}, p ∈ T → q ∈ T → p ≠ q → D p q → ¬ D q p := by
    intro p q hp hq hpq h1
    rcases hT.2 p hp q hq hpq with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd h1 hn
  set Npv := T.filter (D v)
  set Nmv := T.filter (fun y => D y v)
  set Npu := T.filter (D u)
  set Nmu := T.filter (fun y => D y u)
  set Nms := T.filter (fun y => D y s)
  have hNpv7 : Npv.card = 7 := (hdeg7 v hv).1
  have hNmv7 : Nmv.card = 7 := (hdeg7 v hv).2
  have hNpu7 : Npu.card = 7 := (hdeg7 u hu).1
  have hNmu7 : Nmu.card = 7 := (hdeg7 u hu).2
  have hNms7 : Nms.card = 7 := (hdeg7 s hsT).2
  have hu_Npv : u ∈ Npv := Finset.mem_filter.mpr ⟨hu, hvu⟩
  have hv_Nmu : v ∈ Nmu := Finset.mem_filter.mpr ⟨hv, hvu⟩
  have hs_Nmv : s ∈ Nmv := hsf.1
  have hs_Npu : s ∈ Npu := Finset.mem_filter.mpr ⟨hsT, D_us⟩
  have hu_Nms : u ∈ Nms := Finset.mem_filter.mpr ⟨hu, D_us⟩
  set A1 := Npv.filter (D u)
  set A2 := Npv.filter (fun y => D y u)
  set B2 := Nmu.filter (fun y => D y v)
  set B1 := Nmv.filter (D u)
  have hA1_card : A1.card = 3 := (tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNpv7 (hno4_out v hv) hu_Npv).1
  have hA2_card : A2.card = 3 := (tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNpv7 (hno4_out v hv) hu_Npv).2
  have hB2_card : B2.card = 3 := (tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNmu7 (hno4_in u hu) hv_Nmu).2
  have hB2_eq : B2 = Nmv.filter (fun y => D y u) := by
    ext q; simp only [B2, Nmu, Nmv, Finset.mem_filter]; tauto
  have hA1_eq : A1 = Npu.filter (D v) := by
    ext q; simp only [A1, Npv, Npu, Finset.mem_filter]; tauto
  have hB1_eq : B1 = Npu.filter (fun y => D y v) := by
    ext q; simp only [B1, Nmv, Npu, Finset.mem_filter]; tauto
  have hB1_card : B1.card = 4 := by
    have hdisj : Disjoint A1 B1 := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have h1f := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have h2f := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      exact hnot hv h1f.1 (fun h => hT.1 v hv (h ▸ h1f.2)) h1f.2 h2f.2
    have hun : A1 ∪ B1 = Npu := by
      ext q; simp only [A1, B1, Npv, Nmv, Npu, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨⟨hqT, _⟩, huq⟩ | ⟨⟨hqT, _⟩, huq⟩) <;> exact ⟨hqT, huq⟩
      · rintro ⟨hqT, huq⟩
        have hqv : q ≠ v := fun h => by
          rw [h] at huq
          exact hnot hv hu (fun h2 => hT.1 v hv (h2 ▸ hvu)) hvu huq
        rcases hT.2 v hv q hqT (Ne.symm hqv) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨⟨hqT, h1⟩, huq⟩
        · exact Or.inr ⟨⟨hqT, h1⟩, huq⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, hNpu7, hA1_card] at hc
    omega
  -- s beats B1.erase s (card 3), so inside Npu (deg 3) s beats NO element of A1 (i.e. A1 ⊆ Nms),
  -- and inside Nmv (deg 3) s beats NO element of B2 (i.e. B2 ⊆ Nms).
  have hA1_Nms : A1 ⊆ Nms := by
    have hNpu_s := (tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNpu7 (hno4_out u hu) hs_Npu).1
    have hsub : B1.erase s ⊆ Npu.filter (D s) := fun q hq => by
      have hqe := Finset.mem_erase.mp hq
      have hqf := Finset.mem_filter.mp hqe.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqf.1).1, hqf.2⟩,
        hs_src q hqe.2 hqe.1⟩
    have heq : B1.erase s = Npu.filter (D s) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hs, hB1_card, hNpu_s])
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hxu : D u x := (Finset.mem_filter.mp hx).2
    have hxs : x ≠ s := fun h => by
      subst h
      have hvx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      exact hnot hv hsT (fun h2 => hT.1 v hv (h2 ▸ hvx)) hvx D_sv
    rcases hT.2 x hxT s hsT hxs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_filter.mpr ⟨hxT, h1⟩
    · have hxmem : x ∈ B1.erase s := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxu⟩, h1⟩
      have hxv := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxmem)).1).2
      have hvx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      exact absurd hxv (hnot hv hxT (fun h => hT.1 v hv (h ▸ hvx)) hvx)
  have hB2_Nms : B2 ⊆ Nms := by
    have hNmv_s := (tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNmv7 (hno4_in v hv) hs_Nmv).1
    have hsub : B1.erase s ⊆ Nmv.filter (D s) := fun q hq => by
      have hqe := Finset.mem_erase.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqe.2).1, hs_src q hqe.2 hqe.1⟩
    have heq : B1.erase s = Nmv.filter (D s) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hs, hB1_card, hNmv_s])
    intro y hy
    rw [hB2_eq] at hy
    have hyNmv := (Finset.mem_filter.mp hy).1
    have hyT := (Finset.mem_filter.mp hyNmv).1
    have hyu := (Finset.mem_filter.mp hy).2
    have hys : y ≠ s := fun h => by
      subst h; exact hnot hu hsT (fun h2 => hT.1 u hu (h2 ▸ D_us)) D_us hyu
    rcases hT.2 y hyT s hsT hys with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_filter.mpr ⟨hyT, h1⟩
    · have hymem : y ∈ B1.erase s := heq ▸ Finset.mem_filter.mpr ⟨hyNmv, h1⟩
      have huy := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hymem)).2
      exact absurd huy (hnot hyT hu (fun h => hT.1 u hu (h ▸ hyu)) hyu)
  -- Identify Nms.filter (D u) = A1 and Nms.filter (fun z => D z u) = B2!
  have hNms_out_u : Nms.filter (D u) = A1 := by
    have hsub : A1 ⊆ Nms.filter (D u) := fun x hx =>
      Finset.mem_filter.mpr ⟨hA1_Nms hx, (Finset.mem_filter.mp hx).2⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [(tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNms7 (hno4_in s hsT) hu_Nms).1, hA1_card])).symm
  have hNms_in_u : Nms.filter (fun z => D z u) = B2 := by
    have hsub : B2 ⊆ Nms.filter (fun z => D z u) := fun y hy =>
      Finset.mem_filter.mpr ⟨hB2_Nms hy, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [(tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNms7 (hno4_in s hsT) hu_Nms).2, hB2_card])).symm
  -- Identify Nmu.filter (D v) = A2 and Nmu.filter (fun z => D z v) = B2!
  have hNmu_out_v : Nmu.filter (D v) = A2 := by
    ext q; simp only [Nmu, A2, Npv, Finset.mem_filter]; tauto
  -- B2 is a 3-cycle! Write B2 = {y0, y1, y2} with y0 -> y1 -> y2 -> y0
  have hno_B2 : ¬ Acyclic D B2 :=
    tour_no_trans4_7_in_not_acyc (isTour_subset hT (Finset.filter_subset _ _)) hNmu7 (hno4_in u hu) hv_Nmu
  rcases Finset.card_eq_three.mp hB2_card with ⟨q0, q1, q2, hq01, hq02, hq12, hB2_q⟩
  have hB2_cyc : ∃ y0 y1 y2 : Fin n, B2 = {y0, y1, y2} ∧ D y0 y1 ∧ D y1 y2 ∧ D y2 y0 := by
    rw [hB2_q] at hno_B2
    rcases tour_not_acyclic_triple (isTour_subset hT (hB2_q ▸ (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      hq01 hq02 hq12 hno_B2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨q0, q1, q2, hB2_q, h1, h2, h3⟩
    · exact ⟨q0, q2, q1, by rw [hB2_q]; ext s; simp; tauto, h1, h2, h3⟩
  rcases hB2_cyc with ⟨y0, y1, y2, hB2_y, D_y01, D_y12, D_y20⟩
  have hy0_B2 : y0 ∈ B2 := by rw [hB2_y]; simp
  have hy1_B2 : y1 ∈ B2 := by rw [hB2_y]; simp
  have hy2_B2 : y2 ∈ B2 := by rw [hB2_y]; simp
  -- Match each y_i ∈ B2 to unique a_i ∈ A1 (via Nms, w=u) and unique c_i ∈ A2 (via Nmu, w=v)
  have hm_s := tour_no_trans4_7_match (isTour_subset hT (Finset.filter_subset _ _)) hNms7 (hno4_in s hsT) hu_Nms
  have hm_u := tour_no_trans4_7_match (isTour_subset hT (Finset.filter_subset _ _)) hNmu7 (hno4_in u hu) hv_Nmu
  rw [hNms_out_u, hNms_in_u] at hm_s
  rw [hNmu_out_v] at hm_u
  rcases Finset.card_eq_one.mp (hm_s.1 y0 hy0_B2) with ⟨a0, ha0_def⟩
  rcases Finset.card_eq_one.mp (hm_s.1 y1 hy1_B2) with ⟨a1, ha1_def⟩
  rcases Finset.card_eq_one.mp (hm_s.1 y2 hy2_B2) with ⟨a2, ha2_def⟩
  rcases Finset.card_eq_one.mp (hm_u.1 y0 hy0_B2) with ⟨c0, hc0_def⟩
  rcases Finset.card_eq_one.mp (hm_u.1 y1 hy1_B2) with ⟨c1, hc1_def⟩
  rcases Finset.card_eq_one.mp (hm_u.1 y2 hy2_B2) with ⟨c2, hc2_def⟩
  have ha0 : a0 ∈ A1 ∧ D y0 a0 := Finset.mem_filter.mp (by rw [ha0_def]; simp)
  have ha1 : a1 ∈ A1 ∧ D y1 a1 := Finset.mem_filter.mp (by rw [ha1_def]; simp)
  have ha2 : a2 ∈ A1 ∧ D y2 a2 := Finset.mem_filter.mp (by rw [ha2_def]; simp)
  have hc0 : c0 ∈ A2 ∧ D y0 c0 := Finset.mem_filter.mp (by rw [hc0_def]; simp)
  have hc1 : c1 ∈ A2 ∧ D y1 c1 := Finset.mem_filter.mp (by rw [hc1_def]; simp)
  have hc2 : c2 ∈ A2 ∧ D y2 c2 := Finset.mem_filter.mp (by rw [hc2_def]; simp)
  -- By orientation-flip in Nms (w = u): a1 -> a0 (and a0 -> a2 -> a1 -> a0)
  have D_a1a0 : D a1 a0 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNms7 (hno4_in s hsT) hu_Nms
    (hNms_in_u.symm ▸ hy0_B2) (hNms_in_u.symm ▸ hy1_B2) (hNms_in_u.symm ▸ hy2_B2)
    (hNms_out_u.symm ▸ ha0.1) (hNms_out_u.symm ▸ ha1.1) (hNms_out_u.symm ▸ ha2.1)
    D_y01 D_y12 D_y20 ha0.2 ha1.2 ha2.2
  have D_a2a1 : D a2 a1 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNms7 (hno4_in s hsT) hu_Nms
    (hNms_in_u.symm ▸ hy1_B2) (hNms_in_u.symm ▸ hy2_B2) (hNms_in_u.symm ▸ hy0_B2)
    (hNms_out_u.symm ▸ ha1.1) (hNms_out_u.symm ▸ ha2.1) (hNms_out_u.symm ▸ ha0.1)
    D_y12 D_y20 D_y01 ha1.2 ha2.2 ha0.2
  have D_a0a2 : D a0 a2 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNms7 (hno4_in s hsT) hu_Nms
    (hNms_in_u.symm ▸ hy2_B2) (hNms_in_u.symm ▸ hy0_B2) (hNms_in_u.symm ▸ hy1_B2)
    (hNms_out_u.symm ▸ ha2.1) (hNms_out_u.symm ▸ ha0.1) (hNms_out_u.symm ▸ ha1.1)
    D_y20 D_y01 D_y12 ha2.2 ha0.2 ha1.2
  -- By orientation-flip in Nmu (w = v): c1 -> c0 -> c2 -> c1
  have D_c1c0 : D c1 c0 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNmu7 (hno4_in u hu) hv_Nmu
    hy0_B2 hy1_B2 hy2_B2
    (hNmu_out_v.symm ▸ hc0.1) (hNmu_out_v.symm ▸ hc1.1) (hNmu_out_v.symm ▸ hc2.1)
    D_y01 D_y12 D_y20 hc0.2 hc1.2 hc2.2
  have D_c2c1 : D c2 c1 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNmu7 (hno4_in u hu) hv_Nmu
    hy1_B2 hy2_B2 hy0_B2
    (hNmu_out_v.symm ▸ hc1.1) (hNmu_out_v.symm ▸ hc2.1) (hNmu_out_v.symm ▸ hc0.1)
    D_y12 D_y20 D_y01 hc1.2 hc2.2 hc0.2
  have D_c0c2 : D c0 c2 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNmu7 (hno4_in u hu) hv_Nmu
    hy2_B2 hy0_B2 hy1_B2
    (hNmu_out_v.symm ▸ hc2.1) (hNmu_out_v.symm ▸ hc0.1) (hNmu_out_v.symm ▸ hc1.1)
    D_y20 D_y01 D_y12 hc2.2 hc0.2 hc1.2
  -- For each i, inside N+(y_i), N+(v) = {u, a_i, c_i} is a 3-cycle, and u -> a_i, c_i -> u, so a_i -> c_i!
  have h_ac : ∀ {y a c : Fin n}, y ∈ B2 → a ∈ A1 → c ∈ A2 → D y a → D y c → D a c := by
    intro y a c hyB2 haA1 hcA2 hya hyc
    have hyT : y ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hyB2).1).1
    have hyv : D y v := (Finset.mem_filter.mp hyB2).2
    have hyu : D y u := (Finset.mem_filter.mp (Finset.mem_filter.mp hyB2).1).2
    have haT : a ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp haA1).1).1
    have hva : D v a := (Finset.mem_filter.mp (Finset.mem_filter.mp haA1).1).2
    have hua : D u a := (Finset.mem_filter.mp haA1).2
    have hcT : c ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hcA2).1).1
    have hvc : D v c := (Finset.mem_filter.mp (Finset.mem_filter.mp hcA2).1).2
    have hcu : D c u := (Finset.mem_filter.mp hcA2).2
    set Npy := T.filter (D y)
    have hNpy7 : Npy.card = 7 := (hdeg7 y hyT).1
    have hv_Npy : v ∈ Npy := Finset.mem_filter.mpr ⟨hv, hyv⟩
    have hua_ne : u ≠ a := fun h => hT.1 u hu (h ▸ hua)
    have huc_ne : u ≠ c := fun h => hT.1 u hu (h ▸ hcu)
    have hac_ne : a ≠ c := fun h => by subst h; exact hnot hu haT hua_ne hua hcu
    have hsub3 : ({u, a, c} : Finset (Fin n)) ⊆ Npy.filter (D v) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu, hyu⟩, hvu⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haT, hya⟩, hva⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcT, hyc⟩, hvc⟩
    have hc3 : ({u, a, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hua_ne, huc_ne]), Finset.card_pair hac_ne]
    have heq3 : Npy.filter (D v) = {u, a, c} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by
        rw [(tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNpy7 (hno4_out y hyT) hv_Npy).1, hc3])).symm
    have hno3 := tour_no_trans4_7_out_not_acyc (isTour_subset hT (Finset.filter_subset _ _)) hNpy7 (hno4_out y hyT) hv_Npy
    rw [heq3] at hno3
    rcases tour_not_acyclic_triple (isTour_subset hT (heq3 ▸ (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      hua_ne huc_ne hac_ne hno3 with ⟨_, h1, _⟩ | ⟨_, _, h1⟩
    · exact h1
    · exact absurd h1 (hnot hu haT hua_ne hua)
  have D_a0c0 : D a0 c0 := h_ac hy0_B2 ha0.1 hc0.1 ha0.2 hc0.2
  have D_a1c1 : D a1 c1 := h_ac hy1_B2 ha1.1 hc1.1 ha1.2 hc1.2
  have D_a2c2 : D a2 c2 := h_ac hy2_B2 ha2.1 hc2.1 ha2.2 hc2.2
  -- Now look at matching from A2 to A1 inside Npv (w = u)!
  have hm_v := tour_no_trans4_7_match (isTour_subset hT (Finset.filter_subset _ _)) hNpv7 (hno4_out v hv) hu_Npv
  -- A1 = {a0, a1, a2} and A2 = {c0, c1, c2}
  have ha01_ne : a0 ≠ a1 := fun h => hT.1 a0 (Finset.mem_filter.mp (Finset.mem_filter.mp ha0.1).1).1 (h ▸ D_a1a0)
  have ha12_ne : a1 ≠ a2 := fun h => hT.1 a1 (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1 (h ▸ D_a2a1)
  have ha20_ne : a2 ≠ a0 := fun h => hT.1 a2 (Finset.mem_filter.mp (Finset.mem_filter.mp ha2.1).1).1 (h ▸ D_a0a2)
  have hA1_eq3 : A1 = {a0, a1, a2} := by
    have hsub : ({a0, a1, a2} : Finset (Fin n)) ⊆ A1 := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ha0.1
      · exact ha1.1
      · exact ha2.1
    have hc3 : ({a0, a1, a2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha01_ne, ha20_ne.symm]), Finset.card_pair ha12_ne]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hA1_card, hc3])).symm
  -- Find unique match of c0, c1, c2 in A1
  rcases Finset.card_eq_one.mp (hm_v.1 c0 hc0.1) with ⟨m0, hm0_def⟩
  rcases Finset.card_eq_one.mp (hm_v.1 c1 hc1.1) with ⟨m1, hm1_def⟩
  rcases Finset.card_eq_one.mp (hm_v.1 c2 hc2.1) with ⟨m2, hm2_def⟩
  have hm0 : m0 ∈ A1 ∧ D c0 m0 := Finset.mem_filter.mp (by rw [hm0_def]; simp)
  have hm1 : m1 ∈ A1 ∧ D c1 m1 := Finset.mem_filter.mp (by rw [hm1_def]; simp)
  have hm2 : m2 ∈ A1 ∧ D c2 m2 := Finset.mem_filter.mp (by rw [hm2_def]; simp)
  have huniq_m : ∀ {x y : Fin n}, x ∈ A2 → y ∈ A2 → ∀ {z : Fin n}, z ∈ A1 → D x z → D y z → x = y := by
    intro x y hx hy z hz hxz hyz
    rcases Finset.card_eq_one.mp (hm_v.2 z hz) with ⟨w0, hw0⟩
    have hx' : x ∈ ({w0} : Finset (Fin n)) := hw0 ▸ Finset.mem_filter.mpr ⟨hx, hxz⟩
    have hy' : y ∈ ({w0} : Finset (Fin n)) := hw0 ▸ Finset.mem_filter.mpr ⟨hy, hyz⟩
    simp only [Finset.mem_singleton] at hx' hy'
    exact hx'.trans hy'.symm
  have hc01_ne : c0 ≠ c1 := fun h => hT.1 c0 (Finset.mem_filter.mp (Finset.mem_filter.mp hc0.1).1).1 (h ▸ D_c1c0)
  have hc12_ne : c1 ≠ c2 := fun h => hT.1 c1 (Finset.mem_filter.mp (Finset.mem_filter.mp hc1.1).1).1 (h ▸ D_c2c1)
  have hc20_ne : c2 ≠ c0 := fun h => hT.1 c2 (Finset.mem_filter.mp (Finset.mem_filter.mp hc2.1).1).1 (h ▸ D_c0c2)
  have hm0_ne_a0 : m0 ≠ a0 := fun h => by
    have ha0T := (Finset.mem_filter.mp (Finset.mem_filter.mp ha0.1).1).1
    have hc0T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc0.1).1).1
    exact hnot ha0T hc0T (fun h2 => hT.1 a0 ha0T (h2 ▸ D_a0c0)) D_a0c0 (h ▸ hm0.2)
  have hm1_ne_a1 : m1 ≠ a1 := fun h => by
    have ha1T := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1
    have hc1T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc1.1).1).1
    exact hnot ha1T hc1T (fun h2 => hT.1 a1 ha1T (h2 ▸ D_a1c1)) D_a1c1 (h ▸ hm1.2)
  have hm2_ne_a2 : m2 ≠ a2 := fun h => by
    have ha2T := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2.1).1).1
    have hc2T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc2.1).1).1
    exact hnot ha2T hc2T (fun h2 => hT.1 a2 ha2T (h2 ▸ D_a2c2)) D_a2c2 (h ▸ hm2.2)
  have hm01_ne : m0 ≠ m1 := fun h => hc01_ne (huniq_m hc0.1 hc1.1 hm0.1 hm0.2 (h ▸ hm1.2))
  have hm12_ne : m1 ≠ m2 := fun h => hc12_ne (huniq_m hc1.1 hc2.1 hm1.1 hm1.2 (h ▸ hm2.2))
  have hm20_ne : m2 ≠ m0 := fun h => hc20_ne (huniq_m hc2.1 hc0.1 hm2.1 hm2.2 (h ▸ hm0.2))
  -- Orientation-flip in Npv (w = u) applied to c2 -> c1 -> c0 -> c2 gives D m1 m2!
  have D_m1m2 : D m1 m2 := tour_no_trans4_7_flip (isTour_subset hT (Finset.filter_subset _ _))
    hNpv7 (hno4_out v hv) hu_Npv
    hc2.1 hc1.1 hc0.1 hm2.1 hm1.1 hm0.1
    D_c2c1 D_c1c0 D_c0c2 hm2.2 hm1.2 hm0.2
  -- Check the only two derangements (m0,m1,m2) = (a1,a2,a0) or (a2,a0,a1): BOTH have D m2 m1!
  have hm0_in : m0 = a1 ∨ m0 = a2 := by
    have h := hm0.1; rw [hA1_eq3] at h; simp [hm0_ne_a0] at h; exact h
  have hm1_in : m1 = a0 ∨ m1 = a2 := by
    have h := hm1.1; rw [hA1_eq3] at h; simp [hm1_ne_a1] at h; exact h
  have hm2_in : m2 = a0 ∨ m2 = a1 := by
    have h := hm2.1; rw [hA1_eq3] at h; simp [hm2_ne_a2] at h; exact h
  rcases hm0_in with rfl | rfl <;> rcases hm1_in with rfl | rfl <;> rcases hm2_in with rfl | rfl
  · exact hm12_ne rfl
  · exact hm20_ne rfl
  · exact hnot (Finset.mem_filter.mp (Finset.mem_filter.mp ha0.1).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha2.1).1).1 ha20_ne.symm D_a0a2 D_m1m2
  · exact hm20_ne rfl
  · exact hm12_ne rfl
  · exact hnot (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha0.1).1).1 ha01_ne.symm D_a1a0 D_m1m2
  · exact hm01_ne rfl
  · exact hm01_ne rfl

private lemma tour_exists_trans5_15 {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) (hcard : T.card = 15) :
    ∃ S ⊆ T, S.card = 5 ∧ Acyclic D S := by
  by_contra hno5
  have hno4_out : ∀ x ∈ T, ¬ ∃ S ⊆ T.filter (D x), S.card = 4 ∧ Acyclic D S := by
    intro x hx ⟨S, hSsub, hScard, hSacyc⟩
    have hxnot : x ∉ S := fun h => hT.1 x hx (Finset.mem_filter.mp (hSsub h)).2
    apply hno5
    refine ⟨insert x S, Finset.insert_subset_iff.mpr ⟨hx, hSsub.trans (Finset.filter_subset _ _)⟩,
            by rw [Finset.card_insert_of_notMem hxnot, hScard], ?_⟩
    refine acyclic_insert_source (hT.1 x hx) hSacyc ?_
    intro y hyS
    have hy := Finset.mem_filter.mp (hSsub hyS)
    have hyx : y ≠ x := fun h => hxnot (h ▸ hyS)
    rcases hT.2 x hx y hy.1 (Ne.symm hyx) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd hy.2 hn
  have hno4_in : ∀ x ∈ T, ¬ ∃ S ⊆ T.filter (fun y => D y x), S.card = 4 ∧ Acyclic D S := by
    intro x hx ⟨S, hSsub, hScard, hSacyc⟩
    have hxnot : x ∉ S := fun h => hT.1 x hx (Finset.mem_filter.mp (hSsub h)).2
    apply hno5
    refine ⟨insert x S, Finset.insert_subset_iff.mpr ⟨hx, hSsub.trans (Finset.filter_subset _ _)⟩,
            by rw [Finset.card_insert_of_notMem hxnot, hScard], ?_⟩
    refine acyclic_insert_sink (hT.1 x hx) hSacyc ?_
    intro y hyS
    have hy := Finset.mem_filter.mp (hSsub hyS)
    have hyx : y ≠ x := fun h => hxnot (h ▸ hyS)
    rcases hT.2 x hx y hy.1 (Ne.symm hyx) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact absurd hy.2 hn
    · exact hn
  have hdeg7 : ∀ x ∈ T, (T.filter (D x)).card = 7 ∧ (T.filter fun y => D y x).card = 7 := by
    intro x hx
    have hout : (T.filter (D x)).card ≤ 7 := by
      by_contra hgt
      exact hno4_out x hx (exists_acyclic_pow 3 (T.filter (D x)) (isTour_subset hT (Finset.filter_subset _ _)) (by omega))
    have hin : (T.filter fun y => D y x).card ≤ 7 := by
      by_contra hgt
      exact hno4_in x hx (exists_acyclic_pow 3 (T.filter fun y => D y x) (isTour_subset hT (Finset.filter_subset _ _)) (by omega))
    have hsp := tour_split_deg hT hx
    omega
  -- Pick any arc v -> u in T
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨v, hv⟩
  rcases Finset.card_pos.mp (by rw [(hdeg7 v hv).1]; omega : 0 < (T.filter (D v)).card) with ⟨u, hu_f⟩
  have hu : u ∈ T := (Finset.mem_filter.mp hu_f).1
  have hvu : D v u := (Finset.mem_filter.mp hu_f).2
  set Nmv := T.filter (fun y => D y v)
  set B1 := Nmv.filter (D u)
  set B2 := Nmv.filter (fun y => D y u)
  have hNmv7 : Nmv.card = 7 := (hdeg7 v hv).2
  have hNmu7 : (T.filter fun y => D y u).card = 7 := (hdeg7 u hu).2
  have hv_Nmu : v ∈ T.filter (fun y => D y u) := Finset.mem_filter.mpr ⟨hv, hvu⟩
  have hB2_eq : B2 = (T.filter fun y => D y u).filter (fun y => D y v) := by
    ext q; simp only [B2, Nmv, Finset.mem_filter]; tauto
  have hB2_card : B2.card = 3 := by
    rw [hB2_eq]
    exact (tour_no_trans4_7_deg (isTour_subset hT (Finset.filter_subset _ _)) hNmu7 (hno4_in u hu) hv_Nmu).2
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have hqT := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hqu : q ≠ u := fun h => hT.1 u hu (h ▸ h1')
    rcases hT.2 u hu q hqT (Ne.symm hqu) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn h2'
    · exact hn h1'
  have hun : B1 ∪ B2 = Nmv := by
    ext q; simp only [B1, B2, Nmv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hqT, hqv⟩
      have hqu : q ≠ u := fun h => by
        subst h
        rcases hT.2 v hv q hqT (fun h2 => hT.1 v hv (h2 ▸ hvu)) with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn hqv
        · exact hn hvu
      rcases hT.2 u hu q hqT (Ne.symm hqu) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨⟨hqT, hqv⟩, h1⟩
      · exact Or.inr ⟨⟨hqT, hqv⟩, h1⟩
  have hB1_card : B1.card = 4 := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, hNmv7, hB2_card] at hc; omega
  have hnoB2 : ¬ Acyclic D B2 := by
    rw [hB2_eq]
    exact tour_no_trans4_7_in_not_acyc (isTour_subset hT (Finset.filter_subset _ _)) hNmu7 (hno4_in u hu) hv_Nmu
  rcases tour_no_trans4_7_quad_source_or_sink (isTour_subset hT (Finset.filter_subset _ _))
      hNmv7 (hno4_in v hv) hdisj hun hB1_card hB2_card hnoB2 with ⟨s, hs, hsrc⟩ | ⟨s, hs, hsnk⟩
  · exact tour_no_trans5_15_case1 hT hcard hno5 hdeg7 hno4_out hno4_in hv hu hvu hs hsrc
  · -- Reverse D and swap v <-> u! B1 stays identical, and sink s becomes source s!
    let D' : Fin n → Fin n → Prop := fun x y => D y x
    have hno5' : ¬ ∃ S ⊆ T, S.card = 5 ∧ Acyclic D' S := fun ⟨S, h1, h2, h3⟩ =>
      hno5 ⟨S, h1, h2, acyclic_rev h3⟩
    have hdeg7' : ∀ x ∈ T, (T.filter (D' x)).card = 7 ∧ (T.filter fun y => D' y x).card = 7 :=
      fun x hx => ⟨(hdeg7 x hx).2, (hdeg7 x hx).1⟩
    have hno4_out' : ∀ x ∈ T, ¬ ∃ S ⊆ T.filter (D' x), S.card = 4 ∧ Acyclic D' S :=
      fun x hx ⟨S, h1, h2, h3⟩ => hno4_in x hx ⟨S, h1, h2, acyclic_rev h3⟩
    have hno4_in' : ∀ x ∈ T, ¬ ∃ S ⊆ T.filter (fun y => D' y x), S.card = 4 ∧ Acyclic D' S :=
      fun x hx ⟨S, h1, h2, h3⟩ => hno4_out x hx ⟨S, h1, h2, acyclic_rev h3⟩
    have hB1_rev : (T.filter fun y => D' y u).filter (D' v) = B1 := by
      ext q; simp only [B1, Nmv, D', Finset.mem_filter]; tauto
    exact tour_no_trans5_15_case1 (isTour_rev hT) hcard hno5' hdeg7' hno4_out' hno4_in'
      hu hv hvu (hB1_rev.symm ▸ hs) (fun x hx => hsnk x (hB1_rev ▸ hx))

/-! ### Tournament Dicoloring Bounds -/

private lemma tour_colorable_le_10 {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) (hcard : T.card ≤ 10) : Colorable D 3 T := by
  by_cases h6 : T.card ≤ 6
  · exact colorable_mono (by omega) (tour_colorable_le_6 hT h6)
  by_cases h7 : T.card = 7
  · rcases exists_acyclic_pow 2 T hT (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 6 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (tour_colorable_le_6 (isTour_subset hT Finset.sdiff_subset) hrest)
  · rcases exists_acyclic_pow 3 T hT (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 6 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (tour_colorable_le_6 (isTour_subset hT Finset.sdiff_subset) hrest)

private lemma tour_colorable_le_15 {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (hT : IsTour D T) (hcard : T.card ≤ 15) : Colorable D 4 T := by
  by_cases h10 : T.card ≤ 10
  · exact colorable_mono (by omega) (tour_colorable_le_10 hT h10)
  by_cases h14 : T.card ≤ 14
  · rcases exists_acyclic_pow 3 T hT (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 10 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (tour_colorable_le_10 (isTour_subset hT Finset.sdiff_subset) hrest)
  · have h15 : T.card = 15 := by omega
    rcases tour_exists_trans5_15 hT h15 with ⟨S, hSsub, hScard, hSacyc⟩
    have hrest : (T \ S).card ≤ 10 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
    exact colorable_peel hSacyc (tour_colorable_le_10 (isTour_subset hT Finset.sdiff_subset) hrest)

private lemma tour_colorable_general {n : ℕ} {D : Fin n → Fin n → Prop} :
    ∀ b, 5 ≤ b → ∀ (T : Finset (Fin n)), IsTour D T → T.card ≤ 5 * b - 10 → Colorable D b T := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hb T hT hcard
    by_cases h15 : T.card ≤ 15
    · exact colorable_mono (by omega) (tour_colorable_le_15 hT h15)
    · have hb5 : 5 ≤ b := by omega
      rcases exists_acyclic_pow 4 T hT (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
      have hrest : (T \ S).card ≤ 5 * b - 10 := by rw [Finset.card_sdiff_of_subset hSsub]; omega
      exact colorable_peel hSacyc (ih hb5 (T \ S) (isTour_subset hT Finset.sdiff_subset) hrest)

/-! ### Cross-Set Peeling Lemma for Semicomplete Digraphs with Bipartite Digons -/

private lemma cross_peel_acyclic {n : ℕ} {D : Fin n → Fin n → Prop}
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hloop : ∀ v, ¬ D v v)
    (hsemi : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → D x y ∨ D y x)
    (hBtour : IsTour D B)
    {a : Fin n} (ha : a ∈ A) {k Δ : ℕ} (hk : 1 ≤ k)
    (hdig : (B.filter fun y => D a y ∧ D y a).card ≤ Δ)
    (hsize : 2 ^ k - 1 + Δ ≤ B.card) :
    ∃ S ⊆ B, S.card = k ∧ Acyclic D (insert a S) := by
  set B' := B.filter (fun y => ¬ (D a y ∧ D y a))
  have hB'_card : 2 ^ k - 1 ≤ B'.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := B) (p := fun y => D a y ∧ D y a)
    change (B.filter fun y => D a y ∧ D y a).card + B'.card = B.card at hadd
    omega
  set Bout := B'.filter (D a)
  set Bin := B'.filter (fun y => D y a)
  have hsplit : Bout.card + Bin.card = B'.card := by
    have hd : Disjoint Bout Bin := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have h1f := Finset.mem_filter.mp h1
      have h2f := Finset.mem_filter.mp h2
      exact (Finset.mem_filter.mp h1f.1).2 ⟨h1f.2, h2f.2⟩
    have hu : Bout ∪ Bin = B' := by
      ext y; simp only [Bout, Bin, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hy
        have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
        have hay : a ≠ y := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hyB)
        rcases hsemi a (Finset.mem_union_left _ ha) y (Finset.mem_union_right _ hyB) hay with h1 | h1
        · exact Or.inl ⟨hy, h1⟩
        · exact Or.inr ⟨hy, h1⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ, mul_comm]
  by_cases h1 : 2 ^ (k - 1) ≤ Bout.card
  · rcases exists_acyclic_pow (k - 1) Bout (isTour_subset hBtour ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) h1 with
      ⟨S, hSsub, hScard, hSacyc⟩
    refine ⟨S, hSsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), by omega, ?_⟩
    refine acyclic_insert_source (hloop a) hSacyc ?_
    intro y hyS hy
    have hyf := Finset.mem_filter.mp (hSsub hyS)
    exact (Finset.mem_filter.mp hyf.1).2 ⟨hyf.2, hy⟩
  · have h2 : 2 ^ (k - 1) ≤ Bin.card := by omega
    rcases exists_acyclic_pow (k - 1) Bin (isTour_subset hBtour ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) h2 with
      ⟨S, hSsub, hScard, hSacyc⟩
    refine ⟨S, hSsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), by omega, ?_⟩
    refine acyclic_insert_sink (hloop a) hSacyc ?_
    intro y hyS hy
    have hyf := Finset.mem_filter.mp (hSsub hyS)
    exact (Finset.mem_filter.mp hyf.1).2 ⟨hy, hyf.2⟩

private lemma colorable_ab_small {n : ℕ} {D : Fin n → Fin n → Prop}
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hloop : ∀ v, ¬ D v v)
    (hsemi : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → D x y ∨ D y x)
    (hAtour : IsTour D A) (hBtour : IsTour D B)
    {b Δ : ℕ} (hb : 3 ≤ b) (hb7 : b ≤ 9)
    (hA15 : A.card ≤ 15) (hB15 : B.card ≤ 15)
    (hdigA : ∀ a ∈ A, (B.filter fun y => D a y ∧ D y a).card ≤ Δ)
    (hdigB : ∀ y ∈ B, (A.filter fun a => D y a ∧ D a y).card ≤ Δ)
    (hbound : b * (A.card + B.card - 1 + Δ) ≤ b ^ 2 + (2 * b - 3) ^ 2)
    (hAB : A.card ≤ B.card) (hApos : 1 ≤ A.card) (hΔ : 1 ≤ Δ) :
    Colorable D b (A ∪ B) := by
  have col_t : ∀ (X : Finset (Fin n)), IsTour D X →
      (X.card ≤ 2 → Colorable D 1 X) ∧
      (X.card ≤ 6 → Colorable D 2 X) ∧
      (X.card ≤ 10 → Colorable D 3 X) ∧
      (X.card ≤ 15 → Colorable D 4 X) := fun X hX =>
    ⟨fun h => colorable_of_acyclic (tour_acyclic_le_2 hX h),
     fun h => tour_colorable_le_6 hX h,
     fun h => tour_colorable_le_10 hX h,
     fun h => tour_colorable_le_15 hX h⟩
  -- Helper: try coloring A with cA and B with cB when cA + cB ≤ b
  have sep : ∀ cA cB, cA + cB ≤ b → Colorable D cA A → Colorable D cB B → Colorable D b (A ∪ B) :=
    fun cA cB hle h1 h2 => colorable_mono hle (colorable_union h1 h2)
  -- Helper: peel (1, k) from (A, B) then color remaining separately with (cA, cB)
  have peel1 : ∀ k cA cB, 1 ≤ k → 2 ^ k - 1 + Δ ≤ B.card → cA + cB + 1 ≤ b →
      (∀ A' ⊆ A, A'.card = A.card - 1 → Colorable D cA A') →
      (∀ B' ⊆ B, B'.card = B.card - k → Colorable D cB B') →
      Colorable D b (A ∪ B) := by
    intro k cA cB hk hsize hle hcA hcB
    rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a, ha⟩
    rcases cross_peel_acyclic hdisj hloop hsemi hBtour ha hk (hdigA a ha) hsize with
      ⟨S, hSsub, hScard, hSacyc⟩
    have hrest_eq : (A ∪ B) \ insert a S = (A.erase a) ∪ (B \ S) := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
      constructor
      · rintro ⟨hqA | hqB, hne, hnotS⟩
        · exact Or.inl ⟨hne, hqA⟩
        · exact Or.inr ⟨hqB, hnotS⟩
      · rintro (⟨hne, hqA⟩ | ⟨hqB, hnotS⟩)
        · exact ⟨Or.inl hqA, hne, fun h => Finset.disjoint_left.mp hdisj hqA (hSsub h)⟩
        · exact ⟨Or.inr hqB, fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hqB), hnotS⟩
    have hcol_rest : Colorable D (cA + cB) ((A ∪ B) \ insert a S) := by
      rw [hrest_eq]
      exact colorable_union
        (hcA (A.erase a) (Finset.erase_subset _ _) (Finset.card_erase_of_mem ha))
        (hcB (B \ S) Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset hSsub, hScard]))
    exact colorable_mono hle (colorable_peel hSacyc hcol_rest)
  -- Helper: peel (k, 1) from (A, B)
  have peel2 : ∀ k cA cB, 1 ≤ k → 2 ^ k - 1 + Δ ≤ A.card → cA + cB + 1 ≤ b →
      (∀ A' ⊆ A, A'.card = A.card - k → Colorable D cA A') →
      (∀ B' ⊆ B, B'.card = B.card - 1 → Colorable D cB B') →
      Colorable D b (A ∪ B) := by
    intro k cA cB hk hsize hle hcA hcB
    rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨y, hy⟩
    have hsemi' : ∀ x ∈ B ∪ A, ∀ z ∈ B ∪ A, x ≠ z → D x z ∨ D z x := fun x hx z hz =>
      hsemi x (by rwa [Finset.union_comm]) z (by rwa [Finset.union_comm])
    rcases cross_peel_acyclic hdisj.symm hloop hsemi' hAtour hy hk (hdigB y hy) hsize with
      ⟨S, hSsub, hScard, hSacyc⟩
    have hrest_eq : (A ∪ B) \ insert y S = (A \ S) ∪ (B.erase y) := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
      constructor
      · rintro ⟨hqA | hqB, hne, hnotS⟩
        · exact Or.inl ⟨hqA, hnotS⟩
        · exact Or.inr ⟨hne, hqB⟩
      · rintro (⟨hqA, hnotS⟩ | ⟨hne, hqB⟩)
        · exact ⟨Or.inl hqA, fun h => Finset.disjoint_left.mp hdisj hqA (h ▸ hy), hnotS⟩
        · exact ⟨Or.inr hqB, hne, fun h => Finset.disjoint_left.mp hdisj (hSsub h) hqB⟩
    have hcol_rest : Colorable D (cA + cB) ((A ∪ B) \ insert y S) := by
      rw [hrest_eq]
      exact colorable_union
        (hcA (A \ S) Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset hSsub, hScard]))
        (hcB (B.erase y) (Finset.erase_subset _ _) (Finset.card_erase_of_mem hy))
    exact colorable_mono hle (colorable_peel hSacyc hcol_rest)
  -- Dispatch cleanly by b ∈ {3..9}!
  by_cases hb8 : 8 ≤ b
  · exact sep 4 4 (by omega) ((col_t A hAtour).2.2.2 hA15) ((col_t B hBtour).2.2.2 hB15)
  interval_cases b
  · -- b = 3: A.card + B.card - 1 + Δ ≤ 6
    have hsum : A.card + B.card + Δ ≤ 7 := by omega
    by_cases hA2 : A.card ≤ 2
    · exact sep 1 2 (by omega) ((col_t A hAtour).1 hA2) ((col_t B hBtour).2.1 (by omega))
    · -- A.card = 3, B.card = 3, Δ ≤ 1
      exact peel1 1 1 1 (by omega) (by omega) (by omega)
        (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).1 (by omega))
        (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).1 (by omega))
  · -- b = 4: A.card + B.card - 1 + Δ ≤ 10
    have hsum : A.card + B.card + Δ ≤ 11 := by omega
    by_cases hA2 : A.card ≤ 2
    · exact sep 1 3 (by omega) ((col_t A hAtour).1 hA2) ((col_t B hBtour).2.2.1 (by omega))
    by_cases hB6 : B.card ≤ 6
    · exact sep 2 2 (by omega) ((col_t A hAtour).2.1 (by omega)) ((col_t B hBtour).2.1 hB6)
    · -- A.card = 3, B.card = 7, Δ ≤ 1
      exact peel1 1 1 2 (by omega) (by omega) (by omega)
        (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).1 (by omega))
        (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.1 (by omega))
  · -- b = 5: A.card + B.card - 1 + Δ ≤ 14
    have hsum : A.card + B.card + Δ ≤ 15 := by omega
    by_cases hA2 : A.card ≤ 2
    · exact sep 1 4 (by omega) ((col_t A hAtour).1 hA2) ((col_t B hBtour).2.2.2 (by omega))
    by_cases hB10 : B.card ≤ 10
    · by_cases hA6 : A.card ≤ 6
      · exact sep 2 3 (by omega) ((col_t A hAtour).2.1 hA6) ((col_t B hBtour).2.2.1 hB10)
      · -- A.card = 7, B.card = 7, Δ ≤ 1
        exact peel1 1 2 2 (by omega) (by omega) (by omega)
          (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.1 (by omega))
          (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.1 (by omega))
    · -- A.card = 3, B.card = 11, Δ ≤ 1
      exact peel1 1 1 3 (by omega) (by omega) (by omega)
        (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).1 (by omega))
        (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
  · -- b = 6: A.card + B.card - 1 + Δ ≤ 19
    have hsum : A.card + B.card + Δ ≤ 20 := by omega
    by_cases hA6 : A.card ≤ 6
    · exact sep 2 4 (by omega) ((col_t A hAtour).2.1 hA6) ((col_t B hBtour).2.2.2 hB15)
    by_cases hB10 : B.card ≤ 10
    · exact sep 3 3 (by omega) ((col_t A hAtour).2.2.1 (by omega)) ((col_t B hBtour).2.2.1 hB10)
    -- Now A.card ≥ 7, B.card ≥ 11, A.card + B.card + Δ ≤ 20: (7,11,≤2), (7,12,≤1), (8,11,≤1)
    by_cases hA7 : A.card = 7
    · by_cases hB11 : B.card = 11
      · exact peel1 1 2 3 (by omega) (by omega) (by omega)
          (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.1 (by omega))
          (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
      · -- (7, 12, Δ ≤ 1): peel (1, 2) -> (6, 10)
        exact peel1 2 2 3 (by omega) (by omega) (by omega)
          (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.1 (by omega))
          (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
    · -- (8, 11, Δ ≤ 1): peel (2, 1) -> (6, 10)
      exact peel2 2 2 3 (by omega) (by omega) (by omega)
        (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.1 (by omega))
        (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
  · -- b = 7: A.card + B.card - 1 + Δ ≤ 24
    have hsum : A.card + B.card + Δ ≤ 25 := by omega
    by_cases hA10 : A.card ≤ 10
    · exact sep 3 4 (by omega) ((col_t A hAtour).2.2.1 hA10) ((col_t B hBtour).2.2.2 hB15)
    -- Now 11 ≤ A.card ≤ B.card and A.card + B.card + Δ ≤ 25: (11,11), (11,12), (11,13), (12,12)
    by_cases hA11 : A.card = 11
    · by_cases hB11 : B.card = 11
      · exact peel1 1 3 3 (by omega) (by omega) (by omega)
          (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.2.1 (by omega))
          (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
      by_cases hB12 : B.card = 12
      · exact peel1 2 3 3 (by omega) (by omega) (by omega)
          (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.2.1 (by omega))
          (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
      · -- (11, 13, Δ ≤ 1): peel (1, 3) -> (10, 10)
        exact peel1 3 3 3 (by omega) (by omega) (by omega)
          (fun A' h1 h2 => (col_t A' (isTour_subset hAtour h1)).2.2.1 (by omega))
          (fun B' h1 h2 => (col_t B' (isTour_subset hBtour h1)).2.2.1 (by omega))
    · -- (12, 12, Δ ≤ 1): peel (1, 3) -> (11, 9), then peel (1, 3) -> (10, 6) -> 3 + 2 = 5!
      have hA12 : A.card = 12 := by omega
      have hB12 : B.card = 12 := by omega
      have hD1 : Δ ≤ 1 := by omega
      rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a1, ha1⟩
      rcases cross_peel_acyclic hdisj hloop hsemi hBtour ha1 (k := 3) (by omega) (hdigA a1 ha1) (by omega) with
        ⟨S1, hS1sub, hS1card, hS1acyc⟩
      set A1 := A.erase a1
      set B1 := B \ S1
      have hA1card : A1.card = 11 := by rw [Finset.card_erase_of_mem ha1, hA12]
      have hB1card : B1.card = 9 := by rw [Finset.card_sdiff_of_subset hS1sub, hB12, hS1card]
      have hdisj1 : Disjoint A1 B1 := hdisj.mono (Finset.erase_subset _ _) Finset.sdiff_subset
      have hsemi1 : ∀ x ∈ A1 ∪ B1, ∀ y ∈ A1 ∪ B1, x ≠ y → D x y ∨ D y x := fun x hx y hy =>
        hsemi x (Finset.union_subset_union (Finset.erase_subset _ _) Finset.sdiff_subset hx)
              y (Finset.union_subset_union (Finset.erase_subset _ _) Finset.sdiff_subset hy)
      rcases Finset.card_pos.mp (by omega : 0 < A1.card) with ⟨a2, ha2⟩
      have hdigA2 : (B1.filter fun y => D a2 y ∧ D y a2).card ≤ Δ :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
          (hdigA a2 (Finset.mem_of_mem_erase ha2))
      rcases cross_peel_acyclic hdisj1 hloop hsemi1 (isTour_subset hBtour Finset.sdiff_subset)
          ha2 (k := 3) (by omega) hdigA2 (by omega) with ⟨S2, hS2sub, hS2card, hS2acyc⟩
      have hrest1 : (A ∪ B) \ insert a1 S1 = A1 ∪ B1 := by
        ext q; simp only [A1, B1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
        constructor
        · rintro ⟨hqA | hqB, hne, hnotS⟩
          · exact Or.inl ⟨hne, hqA⟩
          · exact Or.inr ⟨hqB, hnotS⟩
        · rintro (⟨hne, hqA⟩ | ⟨hqB, hnotS⟩)
          · exact ⟨Or.inl hqA, hne, fun h => Finset.disjoint_left.mp hdisj hqA (hS1sub h)⟩
          · exact ⟨Or.inr hqB, fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hqB), hnotS⟩
      have hrest2 : (A1 ∪ B1) \ insert a2 S2 = (A1.erase a2) ∪ (B1 \ S2) := by
        ext q; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
        constructor
        · rintro ⟨hqA | hqB, hne, hnotS⟩
          · exact Or.inl ⟨hne, hqA⟩
          · exact Or.inr ⟨hqB, hnotS⟩
        · rintro (⟨hne, hqA⟩ | ⟨hqB, hnotS⟩)
          · exact ⟨Or.inl hqA, hne, fun h => Finset.disjoint_left.mp hdisj1 hqA (hS2sub h)⟩
          · exact ⟨Or.inr hqB, fun h => Finset.disjoint_left.mp hdisj1 ha2 (h ▸ hqB), hnotS⟩
      have hcol5 : Colorable D 5 ((A1 ∪ B1) \ insert a2 S2) := by
        rw [hrest2]
        exact colorable_union
          (tour_colorable_le_10 (isTour_subset hAtour ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
            (by rw [Finset.card_erase_of_mem ha2, hA1card]))
          (tour_colorable_le_6 (isTour_subset hBtour (Finset.sdiff_subset.trans Finset.sdiff_subset))
            (by rw [Finset.card_sdiff_of_subset hS2sub, hB1card, hS2card]))
      have hcol6 : Colorable D 6 ((A ∪ B) \ insert a1 S1) := by
        rw [hrest1]
        exact colorable_peel hS2acyc hcol5
      exact colorable_peel hS1acyc hcol6

/-! ### Main Induction on b ≥ 3 -/

private lemma semi_deg_eq {n : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    (hloop : ∀ v, ¬ D v v) (hsemi : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → D x y ∨ D y x)
    {v : Fin n} (hv : v ∈ U) :
    (U.filter (D v)).card + (U.filter fun w => D w v).card =
      (U.card - 1) + (U.filter fun w => D v w ∧ D w v).card := by
  have hun : U.filter (D v) ∪ U.filter (fun w => D w v) = U.erase v := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hw, h1⟩ | ⟨hw, h1⟩)
      · exact ⟨fun h => hloop v (h ▸ h1), hw⟩
      · exact ⟨fun h => hloop v (h ▸ h1), hw⟩
    · rintro ⟨hwv, hw⟩
      rcases hsemi v hv w hw (Ne.symm hwv) with h1 | h1
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨hw, h1⟩
  have hint : U.filter (D v) ∩ U.filter (fun w => D w v) = U.filter (fun w => D v w ∧ D w v) := by
    ext w; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  have hiu := Finset.card_union_add_card_inter (U.filter (D v)) (U.filter fun w => D w v)
  rw [hun, hint, Finset.card_erase_of_mem hv] at hiu
  omega

private lemma main_ind {n : ℕ} {D : Fin n → Fin n → Prop} :
    ∀ b, 3 ≤ b → ∀ (U : Finset (Fin n)),
      (∀ v, ¬ D v v) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → D x y ∨ D y x) →
      (∃ part : Fin n → Bool, ∀ x ∈ U, ∀ y ∈ U, D x y → D y x → part x ≠ part y) →
      (∃ x ∈ U, ∃ y ∈ U, D x y ∧ D y x) →
      (∀ v ∈ U, b * ((U.filter (D v)).card + (U.filter fun w => D w v).card) ≤ b ^ 2 + (2 * b - 3) ^ 2) →
      Colorable D b U := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hb U hloop hsemi hbip hdig hdeg
    rcases hbip with ⟨part, hpart⟩
    set A := U.filter (fun x => part x = false)
    set B := U.filter (fun x => part x = true)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; cases h2'
    have hun : A ∪ B = U := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      cases part x <;> simp
    have hAtour : IsTour D A := by
      refine ⟨fun x _ => hloop x, fun x hx y hy hxy => ?_⟩
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hnd : ¬ (D x y ∧ D y x) := fun ⟨h1, h2⟩ => hpart x hx'.1 y hy'.1 h1 h2 (hx'.2.trans hy'.2.symm)
      rcases hsemi x hx'.1 y hy'.1 hxy with h1 | h1
      · exact Or.inl ⟨h1, fun h2 => hnd ⟨h1, h2⟩⟩
      · exact Or.inr ⟨h1, fun h2 => hnd ⟨h2, h1⟩⟩
    have hBtour : IsTour D B := by
      refine ⟨fun x _ => hloop x, fun x hx y hy hxy => ?_⟩
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hnd : ¬ (D x y ∧ D y x) := fun ⟨h1, h2⟩ => hpart x hx'.1 y hy'.1 h1 h2 (hx'.2.trans hy'.2.symm)
      rcases hsemi x hx'.1 y hy'.1 hxy with h1 | h1
      · exact Or.inl ⟨h1, fun h2 => hnd ⟨h1, h2⟩⟩
      · exact Or.inr ⟨h1, fun h2 => hnd ⟨h2, h1⟩⟩
    have hUcard : A.card + B.card = U.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    rcases hdig with ⟨x0, hx0U, y0, hy0U, hx0y0, hy0x0⟩
    have hUcard_bound : (b + 1) * U.card ≤ (b + 1) ^ 2 + (2 * (b + 1) - 3) ^ 2 := by
      have hd0 := hdeg x0 hx0U
      rw [semi_deg_eq hloop hsemi hx0U] at hd0
      have hpos_dig : 1 ≤ (U.filter fun w => D x0 w ∧ D w x0).card :=
        Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0U, hx0y0, hy0x0⟩⟩
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x0, hx0U⟩
      have hle : U.card ≤ U.card - 1 + (U.filter fun w => D x0 w ∧ D w x0).card := by omega
      exact le_trans (Nat.mul_le_mul_left _ hle) hd0
    -- Helper: peel a transitive 5-set S ⊆ U when 5 ≤ b!
    have peel_t5 : ∀ S ⊆ U, S.card = 5 → Acyclic D S → 5 ≤ b → Colorable D (b + 1) U := by
      intro S hSsub hScard hSacyc hb5
      set U' := U \ S
      have hdeg' : ∀ v ∈ U', b * ((U'.filter (D v)).card + (U'.filter fun w => D w v).card) ≤
          b ^ 2 + (2 * b - 3) ^ 2 := by
        intro v hv'
        have hvU : v ∈ U := (Finset.mem_sdiff.mp hv').1
        have hvnotS : v ∉ S := (Finset.mem_sdiff.mp hv').2
        have hdrop : (U'.filter (D v)).card + (U'.filter fun w => D w v).card + 5 ≤
            (U.filter (D v)).card + (U.filter fun w => D w v).card := by
          have hout_eq : (U.filter (D v)).card = (U'.filter (D v)).card + (S.filter (D v)).card := by
            have hu' : U' ∪ S = U := Finset.sdiff_union_of_subset hSsub
            have hd' : Disjoint U' S := Finset.sdiff_disjoint
            rw [← hu', Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd')]
          have hin_eq : (U.filter fun w => D w v).card =
              (U'.filter fun w => D w v).card + (S.filter fun w => D w v).card := by
            have hu' : U' ∪ S = U := Finset.sdiff_union_of_subset hSsub
            have hd' : Disjoint U' S := Finset.sdiff_disjoint
            rw [← hu', Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd')]
          have hS5 : 5 ≤ (S.filter (D v)).card + (S.filter fun w => D w v).card := by
            have hunS : S.filter (D v) ∪ S.filter (fun w => D w v) = S := by
              ext w; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
              · intro hw
                have hvw : v ≠ w := fun h => hvnotS (h ▸ hw)
                rcases hsemi v hvU w (hSsub hw) hvw with h1 | h1
                · exact Or.inl ⟨hw, h1⟩
                · exact Or.inr ⟨hw, h1⟩
            calc 5 = S.card := hScard.symm
              _ = (S.filter (D v) ∪ S.filter fun w => D w v).card := by rw [hunS]
              _ ≤ (S.filter (D v)).card + (S.filter fun w => D w v).card := Finset.card_union_le _ _
          omega
        have hdv := hdeg v hvU
        set d' := (U'.filter (D v)).card + (U'.filter fun w => D w v).card
        have h1 : (b + 1) * (d' + 5) ≤ (b + 1) ^ 2 + (2 * (b + 1) - 3) ^ 2 :=
          le_trans (Nat.mul_le_mul_left _ hdrop) hdv
        zify [show 3 ≤ 2 * b by omega, show 3 ≤ 2 * (b + 1) by omega] at h1 ⊢
        nlinarith
      apply colorable_peel hSacyc
      by_cases hdig' : ∃ x ∈ U', ∃ y ∈ U', D x y ∧ D y x
      · exact ih (by omega) U' hloop
          (fun x hx y hy => hsemi x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy))
          ⟨part, fun x hx y hy => hpart x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)⟩
          hdig' hdeg'
      · have hU'tour : IsTour D U' := by
          refine ⟨fun x _ => hloop x, fun x hx y hy hxy => ?_⟩
          have hnd : ¬ (D x y ∧ D y x) := fun ⟨h1, h2⟩ => hdig' ⟨x, hx, y, hy, h1, h2⟩
          rcases hsemi x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hxy with h1 | h1
          · exact Or.inl ⟨h1, fun h2 => hnd ⟨h1, h2⟩⟩
          · exact Or.inr ⟨h1, fun h2 => hnd ⟨h2, h1⟩⟩
        have hU'card : U'.card ≤ 5 * b - 10 := by
          rw [Finset.card_sdiff_of_subset hSsub, hScard]
          zify [show 3 ≤ 2 * (b + 1) by omega] at hUcard_bound
          have hU_le : U.card ≤ 5 * b - 5 := by
            have : (b + 1 : ℤ) * (U.card : ℤ) ≤ (b + 1 : ℤ) * (5 * (b : ℤ) - 5) + 9 := by nlinarith
            have h6 : (6 : ℤ) ≤ (b + 1 : ℤ) := by omega
            by_contra hgt
            have hge : (5 * (b : ℤ) - 4) ≤ (U.card : ℤ) := by omega
            have : (b + 1 : ℤ) * (5 * (b : ℤ) - 4) ≤ (b + 1 : ℤ) * (U.card : ℤ) :=
              mul_le_mul_of_nonneg_left hge (by omega)
            nlinarith
          omega
        exact tour_colorable_general b hb5 U' hU'tour hU'card
    by_cases hA16 : 16 ≤ A.card
    · have hb5 : 5 ≤ b := by
        zify [show 3 ≤ 2 * (b + 1) by omega] at hUcard_bound
        by_contra hlt
        have : (b : ℤ) ≤ 4 := by omega
        have : (16 : ℤ) ≤ (U.card : ℤ) := by omega
        nlinarith
      rcases exists_acyclic_pow 4 A hAtour (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
      exact peel_t5 S (hSsub.trans (Finset.filter_subset _ _)) hScard hSacyc hb5
    by_cases hB16 : 16 ≤ B.card
    · have hb5 : 5 ≤ b := by
        zify [show 3 ≤ 2 * (b + 1) by omega] at hUcard_bound
        by_contra hlt
        have : (b : ℤ) ≤ 4 := by omega
        have : (16 : ℤ) ≤ (U.card : ℤ) := by omega
        nlinarith
      rcases exists_acyclic_pow 4 B hBtour (by omega) with ⟨S, hSsub, hScard, hSacyc⟩
      exact peel_t5 S (hSsub.trans (Finset.filter_subset _ _)) hScard hSacyc hb5
    -- Now A.card ≤ 15 and B.card ≤ 15!
    have hA15 : A.card ≤ 15 := by omega
    have hB15 : B.card ≤ 15 := by omega
    have hApos : 1 ≤ A.card := by
      cases hpx : part x0
      · exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0U, hpx⟩⟩
      · have hpy : part y0 = false := by
          have hne := hpart x0 hx0U y0 hy0U hx0y0 hy0x0
          cases hpy' : part y0
          · rfl
          · exact absurd (hpx.trans hpy'.symm) hne
        exact Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0U, hpy⟩⟩
    have hBpos : 1 ≤ B.card := by
      cases hpx : part x0
      · have hpy : part y0 = true := by
          have hne := hpart x0 hx0U y0 hy0U hx0y0 hy0x0
          cases hpy' : part y0
          · exact absurd (hpx.trans hpy'.symm) hne
          · rfl
        exact Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0U, hpy⟩⟩
      · exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0U, hpx⟩⟩
    by_cases hb9 : b + 1 ≥ 10
    · rw [← hun]
      exact colorable_mono (by omega) (colorable_union (tour_colorable_le_15 hAtour hA15) (tour_colorable_le_15 hBtour hB15))
    -- Let Δ = max digon degree in U!
    have hUne : U.Nonempty := ⟨x0, hx0U⟩
    rcases U.exists_max_image (fun v => (U.filter fun w => D v w ∧ D w v).card) hUne with ⟨vmax, hvmaxU, hvmax⟩
    set Δ := (U.filter fun w => D vmax w ∧ D w vmax).card
    have hΔ : 1 ≤ Δ := le_trans (Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0U, hx0y0, hy0x0⟩⟩) (hvmax x0 hx0U)
    have hbound : (b + 1) * (A.card + B.card - 1 + Δ) ≤ (b + 1) ^ 2 + (2 * (b + 1) - 3) ^ 2 := by
      have hd := hdeg vmax hvmaxU
      rw [semi_deg_eq hloop hsemi hvmaxU, ← hUcard] at hd
      exact hd
    have hdigA : ∀ a ∈ A, (B.filter fun y => D a y ∧ D y a).card ≤ Δ := fun a ha =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        (hvmax a (Finset.mem_filter.mp ha).1)
    have hdigB : ∀ y ∈ B, (A.filter fun a => D y a ∧ D a y).card ≤ Δ := fun y hy =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        (hvmax y (Finset.mem_filter.mp hy).1)
    rw [← hun]
    by_cases hAB : A.card ≤ B.card
    · exact colorable_ab_small hdisj hloop (hun.symm ▸ hsemi) hAtour hBtour
        hb (by omega) hA15 hB15 hdigA hdigB hbound hAB hApos hΔ
    · rw [Finset.union_comm]
      have hsemi' : ∀ x ∈ B ∪ A, ∀ y ∈ B ∪ A, x ≠ y → D x y ∨ D y x := fun x hx y hy =>
        hsemi x (by rw [← hun, Finset.union_comm]; exact hx) y (by rw [← hun, Finset.union_comm]; exact hy)
      exact colorable_ab_small hdisj.symm hloop hsemi' hBtour hAtour
        hb (by omega) hB15 hA15 hdigB hdigA (by rw [add_comm B.card A.card]; exact hbound) (by omega) hBpos hΔ

end Arxiv2407_05827_H2

theorem OMA.solution : OMA.R_arxiv_2407_05827_R1.H2 := by
  classical
  intro n b D U hb hloop hsemi hbip hdig hdeg
  apply Arxiv2407_05827_H2.main_ind b hb U hloop hsemi hbip hdig
  intro v hv
  have h := hdeg v hv
  have hcast : (((b * ((U.filter (D v)).card + (U.filter fun w => D w v).card) : ℕ) : ℝ)) ≤
      (((b ^ 2 + (2 * b - 3) ^ 2 : ℕ) : ℝ)) := by
    have hsub : ((2 * b - 3 : ℕ) : ℝ) = 2 * (b : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [hsub]
    exact h
  exact_mod_cast hcast
