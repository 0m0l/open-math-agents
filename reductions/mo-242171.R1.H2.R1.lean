import OMAReductions.R_mo_242171_R1

/-!
# A six-row reduction for the bipartite complement problem
Credit: @GooDgRaF
Source: https://mathoverflow.net/questions/242171
The checkerboard argument adapts @yuka30240's note 1134041 and PR 190717
(https://github.com/lefttosolve2/open-math-agents/pull/190717).
It uses @JinhyeokYun's crossing_sign in the parent reduction.

The first two obligations concern only finite Boolean families on six labels.
H1 replaces uniform tournament arrows by separation in a linear order.
H2 asks for bounded integer witnesses for the line scores of an ordered family.
H3 concerns larger configurations with a local certificate on every six rows
and every six columns. The maps selecting the six points can repeat points.
The first two obligations are supported by exhaustive integer computations
outside Lean. No computation is assumed as a theorem in this reduction.
-/

namespace OMA.R_mo_242171_R1_H2_R1
open OMA.S_mo_242171

/-- Every pair of incomparable masks has all its exclusive arrows aligned.
Can one reorder the labels to make these comparisons transitive? -/
def H1 : Prop :=
  ∀ (F : Set (Fin 6 → Bool)) (D : Fin 6 → Fin 6 → Prop),
    (∀ i j, i ≠ j → (D i j ↔ ¬ D j i)) →
    (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (D i j ↔ D k l)) →
    ∃ e : Fin 6 ≃ Fin 6, ∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (e i < e j ↔ e k < e l)

/-- The order of the six rows separates the differences of every pair of masks.
The same six lines must realize every mask in the family. -/
def H2 : Prop :=
  ∀ (F : Set (Fin 6 → Bool)) (e : Fin 6 ≃ Fin 6),
    (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (e i < e j ↔ e k < e l)) →
    ∃ u a : Fin 6 → ℤ, (∀ i, |u i| ≤ 40 ∧ |a i| ≤ 62000) ∧
      ∀ r ∈ F, ∃ v b : ℤ, |v| ≤ 20000 ∧ |b| ≤ 400000 ∧
        ∀ i, (r i = true → 0 < a i + b + u i*v) ∧
             (r i = false → a i + b + u i*v < 0)

/-- The remaining geometric question has at least seven points on both sides
and every six-point restriction admits bounded integral scores. -/
def H3 : Prop :=
  ∀ A B : Finset Plane, (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane)) →
    7 ≤ A.card → A.card ≤ B.card → B.card ≤ 1 + A.card + A.card.choose 2 →
    (∀ j ∈ B, ∀ t ∈ B, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) →
    (∀ j ∈ A, ∀ t ∈ A, (∀ i ∈ B, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) →
    (¬ (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
      (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
      (1 < dist i j → a i + b j + u i*v j < 0))) →
    (¬ (∀ j ∈ B, ∃ t ∈ B, ∀ i ∈ A, dist i j ≤ 1 ↔ 1 < dist i t)) →
    (∀ C D : Finset Plane, ((C = A ∧ D = B) ∨ (C = B ∧ D = A)) →
      ∀ x : Fin 6 → Plane, (∀ i, x i ∈ C) →
        ∃ u a : Fin 6 → ℤ, (∀ i, |u i| ≤ 40 ∧ |a i| ≤ 62000) ∧
          ∀ j ∈ D, ∃ v b : ℤ, |v| ≤ 20000 ∧ |b| ≤ 400000 ∧
            ∀ i, (dist (x i) j ≤ 1 → 0 < a i + b + u i*v) ∧
                 (1 < dist (x i) j → a i + b + u i*v < 0)) →
    ∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
      DiamLeOne (f '' (B : Set Plane)) ∧
      ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))

section
variable (T : Plane → Plane → Plane → ℝ)
  (hT : ∀ a b c : Plane, T a b c = (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0))

include hT in
theorem turns {a b p q : Plane} (ab : dist a b ≤ 1) (pq : dist p q ≤ 1)
    (ap : dist a p ≤ 1) (bq : dist b q ≤ 1) (aq : 1 < dist a q) (bp : 1 < dist b p) :
    (0 < T a b p ↔ 0 < T a b q) ∧ (0 < T a b p ↔ T p q a < 0) ∧ T a b p ≠ 0 := by
  have h := OMA.R_mo_242171_R1.crossing_sign aq bp ab ap
    (by rwa [dist_comm]) (by rwa [dist_comm])
  have k := OMA.R_mo_242171_R1.crossing_sign bp aq
    (by rwa [dist_comm]) bq (by rwa [dist_comm]) pq
  have x : T a q b * T a q p < 0 := by rw [hT,hT]; exact h
  have y : T b p a * T b p q < 0 := by rw [hT,hT]; exact k
  have r1 : T a q b = -T a b q := by rw [hT,hT]; ring
  have r2 : T a q p = -T p q a := by rw [hT,hT]; ring
  have r3 : T b p a = T a b p := by rw [hT,hT]; ring
  have r4 : T b p q = T p q b := by rw [hT,hT]; ring
  rw [r1,r2,neg_mul_neg] at x
  rw [r3,r4] at y
  have e : T a b p + T p q a = T a b q + T p q b := by simp only [hT]; ring
  rcases mul_neg_iff.mp x with ⟨hy,hz⟩|⟨hy,hz⟩ <;>
    rcases mul_neg_iff.mp y with ⟨hx,hw⟩|⟨hx,hw⟩
  · exact ⟨iff_of_true hx hy,iff_of_true hx hz,hx.ne'⟩
  · exfalso; linarith only [hx,hy,hz,hw,e]
  · exfalso; linarith only [hx,hy,hz,hw,e]
  · exact ⟨iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hy.le),
      iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hz.le),hx.ne⟩

include hT in
theorem side {C : Finset Plane} {a b p q : Plane} (hC : DiamLeOne (C : Set Plane))
    (hp : p ∈ C) (hq : q ∈ C) (ab : dist a b ≤ 1)
    (ap : dist a p ≤ 1) (bq : dist b q ≤ 1) (aq : 1 < dist a q) (bp : 1 < dist b p) :
    (∃ w ∈ C, ¬ (dist a w ≤ 1 ↔ dist b w ≤ 1) ∧ 0 < T a b w) ↔ 0 < T a b p := by
  constructor
  · rintro ⟨w,hw,excl,h⟩
    by_cases aw : dist a w ≤ 1
    · have bw : 1 < dist b w := lt_of_not_ge fun bw => excl (iff_of_true aw bw)
      exact (turns T hT ab (hC _ hp _ hq) ap bq aq bp).1.mpr
        ((turns T hT ab (hC _ hw _ hq) aw bq aq bw).1.mp h)
    · have bw : dist b w ≤ 1 := by by_contra z; exact excl (iff_of_false aw z)
      exact (turns T hT ab (hC _ hp _ hw) ap bw (lt_of_not_ge aw) bp).1.mpr h
  · intro h
    exact ⟨p,hp,fun e => (not_le_of_gt bp) (e.mp ap),h⟩

include hT in
theorem orient {A B : Finset Plane} (hA : DiamLeOne (A:Set Plane)) (hB : DiamLeOne (B:Set Plane))
    {a b p q : Plane} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ B) (hq : q ∈ B)
    (ap : dist a p ≤ 1) (bq : dist b q ≤ 1) (aq : 1 < dist a q) (bp : 1 < dist b p) :
    let S := fun (C : Finset Plane) (x y : Plane) =>
      ∃ w ∈ C, ¬ (dist x w ≤ 1 ↔ dist y w ≤ 1) ∧ 0 < T x y w
    (S B a b ↔ ¬ S A p q) ∧ (S B b a ↔ S A p q) := by
  have z := turns T hT (hA _ ha _ hb) (hB _ hp _ hq) ap bq aq bp
  have pa : dist p a ≤ 1 := by rwa [dist_comm]
  have qb : dist q b ≤ 1 := by rwa [dist_comm]
  have pb : 1 < dist p b := by rwa [dist_comm]
  have qa : 1 < dist q a := by rwa [dist_comm]
  have w := turns T hT (hB _ hp _ hq) (hA _ ha _ hb) pa qb pb qa
  have rev : T b a q = -T a b q := by rw [hT,hT]; ring
  dsimp only
  rw [side T hT hB hp hq (hA _ ha _ hb) ap bq aq bp,
      side T hT hA ha hb (hB _ hp _ hq) pa qb pb qa,
      side T hT hB hq hp (hA _ hb _ ha) bq ap bp aq,rev]
  constructor
  · rw [z.2.1]
    exact ⟨fun ht => not_lt_of_ge ht.le, fun ht => lt_of_le_of_ne (le_of_not_gt ht) w.2.2⟩
  · rw [neg_pos, ← not_le]
    have nz := (turns T hT (hA _ hb _ ha) (hB _ hq _ hp) bq ap bp aq).2.2
    rw [rev,neg_ne_zero] at nz
    have ha' : 0 ≤ T a b q ↔ 0 < T a b q := ⟨fun he => lt_of_le_of_ne he nz.symm, le_of_lt⟩
    rw [ha', ← z.1, z.2.1, not_lt]
    exact ⟨fun he => lt_of_le_of_ne he w.2.2.symm, le_of_lt⟩

end

theorem six (ord : H1) (atlas : H2) {A B : Finset Plane}
    (hA : DiamLeOne (A:Set Plane)) (hB : DiamLeOne (B:Set Plane))
    (x : Fin 6 → Plane) (hm : ∀ i, x i ∈ A) :
    ∃ u a : Fin 6 → ℤ, (∀ i, |u i| ≤ 40 ∧ |a i| ≤ 62000) ∧
      ∀ j ∈ B, ∃ v b : ℤ, |v| ≤ 20000 ∧ |b| ≤ 400000 ∧
        ∀ i, (dist (x i) j ≤ 1 → 0 < a i + b + u i*v) ∧
             (1 < dist (x i) j → a i + b + u i*v < 0) := by
  classical
  let T := fun a b c : Plane => (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
  let S := fun (C : Finset Plane) (a b : Plane) =>
    ∃ w ∈ C, ¬ (dist a w ≤ 1 ↔ dist b w ≤ 1) ∧ 0 < T a b w
  let D := fun i j : Fin 6 => if i < j then S B (x i) (x j) else ¬ S B (x j) (x i)
  let mask := fun (p : Plane) (i : Fin 6) => decide (dist (x i) p ≤ 1)
  let F := mask '' (B : Set Plane)
  have ht : ∀ i j, i ≠ j → (D i j ↔ ¬ D j i) := by
    intro i j hn
    rcases lt_or_gt_of_ne hn with h|h
    · simp [D,h,not_lt_of_ge h.le]
    · simp [D,h,not_lt_of_ge h.le]
  have arrow (p q : Plane) (hp : p ∈ B) (hq : q ∈ B) (i j : Fin 6)
      (ip : mask p i = true) (iq : mask q i = false)
      (jp : mask p j = false) (jq : mask q j = true) :
      D i j ↔ ¬ S A p q := by
    simp only [mask,decide_eq_true_eq,decide_eq_false_iff_not,not_le] at ip iq jp jq
    have ho := orient T (fun _ _ _ => rfl) hA hB (hm i) (hm j) hp hq ip jq iq jp
    dsimp only [D]
    split
    · exact ho.1
    · exact not_congr ho.2
  obtain ⟨e,he⟩ := ord F D ht (by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ i j k l ip iq jp jq kp kq lp lq
    exact (arrow p q hp hq i j ip iq jp jq).trans (arrow p q hp hq k l kp kq lp lq).symm)
  obtain ⟨u,a,bd,covers⟩ := atlas F e he
  refine ⟨u,a,bd,?_⟩
  intro p hp
  obtain ⟨v,b,hv,hb,score⟩ := covers (mask p) ⟨p,hp,rfl⟩
  refine ⟨v,b,hv,hb,fun i => ⟨?_,?_⟩⟩
  · exact fun h => (score i).1 (decide_eq_true h)
  · exact fun h => (score i).2 (decide_eq_false (not_le_of_gt h))

theorem main : H1 → H2 → H3 → OMA.R_mo_242171_R1.H2 := by
  classical
  intro ord atlas big A B valid lo size bound freeB freeA noScore noFlip
  obtain ⟨sep,hA,hB⟩ := valid
  by_cases large : 7 ≤ A.card
  · apply big A B ⟨sep,hA,hB⟩ large size bound freeB freeA noScore noFlip
    rintro C D (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact six ord atlas hA hB
    · exact six ord atlas hB hA
  exfalso
  apply noScore
  have small : A.card ≤ 6 := by omega
  let e := Fintype.equivFinOfCardEq (show Fintype.card A = A.card by simp)
  let emb : Fin A.card ↪ Fin 6 := Fin.castLEEmb small
  have : Nonempty (Fin A.card) := ⟨⟨0,by omega⟩⟩
  let x : Fin 6 → Plane := fun i => (e.symm (Function.invFun emb i)).val
  let ix (p : Plane) : Fin 6 := if hp : p ∈ A then emb (e ⟨p,hp⟩) else 0
  have left (p : Plane) (hp : p ∈ A) : x (ix p) = p := by
    simp [x,ix,hp,Function.leftInverse_invFun emb.injective _]
  obtain ⟨u,a,_,cols⟩ := six ord atlas hA hB x (fun i => (e.symm _).property)
  choose v b hv hb h using fun j : B => cols j.val j.property
  let ext (f : B → ℤ) (p : Plane) : ℝ := if hp : p ∈ B then (f ⟨p,hp⟩ : ℝ) else 0
  refine ⟨fun p => (u (ix p) : ℝ),fun p => (a (ix p) : ℝ),ext v,ext b,?_⟩
  intro p hp q hq
  have he := h ⟨q,hq⟩ (ix p)
  rw [left p hp] at he
  simp only [ext,dif_pos hq]
  constructor
  · intro near
    exact_mod_cast he.1 near
  · intro far
    exact_mod_cast he.2 far

end OMA.R_mo_242171_R1_H2_R1
