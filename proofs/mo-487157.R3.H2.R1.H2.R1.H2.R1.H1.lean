import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-!
# Low-population two-row case: adjacent versus separated smaller-row cells
In the existing normalized census the adjacent pair occurs in 20 candidates
(5 reflection representatives and 733 rejection-tree nodes); other cases
give 90 candidates. Isolating this geometric feature avoids the heavy
monolithic checking resource limit.
-/
namespace OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_mo_487157

def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 ∧ (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧
      (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2) ∧
      (∃ y : ℤ, ((tiles i).filter (fun z => r z = y)).card = 2 ∧
        ∃ c ∈ tiles i, ∃ e ∈ tiles i, r c = y ∧ r e = y ∧ |q c-q e| = 1)) → False

def H2 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 ∧ (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧
      (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2) ∧
      ¬ (∃ y : ℤ, ((tiles i).filter (fun z => r z = y)).card = 2 ∧
        ∃ c ∈ tiles i, ∃ e ∈ tiles i, r c = y ∧ r e = y ∧ |q c-q e| = 1)) → False

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p tiles hp hshape hcong hdisj hboard hw
  obtain ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow⟩ := hw
  let q : Cell → ℤ := fun z => if vert then z.2 else z.1
  let r : Cell → ℤ := fun z => if vert then z.1 else z.2
  by_cases adj : ∃ y : ℤ, ((tiles i).filter (fun z => r z = y)).card = 2 ∧
    ∃ c ∈ tiles i, ∃ e ∈ tiles i, r c = y ∧ r e = y ∧ |q c-q e| = 1
  · exact h1 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow,adj⟩
  · exact h2 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow,adj⟩
end OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1

namespace ChildOne
-- Merged child: mo-487157.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1

-- Credit: @vavo
open OMA.S_mo_487157

private def pt (v : Bool) (x y : ℤ) : Cell := if v then (y,x) else (x,y)
private def row (v : Bool) (z : Cell) : ℤ := if v then z.1 else z.2

private def bar (s : Finset Cell) (v : Bool) (l y : ℤ) : Prop :=
  (∀ x, l ≤ x → x ≤ l + 10 → pt v x y ∈ s) ∧
  (∀ a ∈ s, ∀ b ∈ s, |row v a - row v b| ≤ 1) ∧
  (∀ a ∈ s, row v a = y → l ≤ row (!v) a ∧ row (!v) a ≤ l + 10)

private lemma pack (s : Fin 13 → Finset Cell)
    (card : ∀ i, (s i).card = 13)
    (dis : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (board : ∀ z : Cell, (∃ i, z ∈ s i) ↔
      0 ≤ z.1 ∧ z.1 < 13 ∧ 0 ≤ z.2 ∧ z.2 < 13)
    (bars : ∀ i, ∃ v l y, bar (s i) v l y) : False := by
  choose v l y h using bars
  have bounds (i) : 0 ≤ l i ∧ l i ≤ 2 ∧ 0 ≤ y i ∧ y i ≤ 12 := by
    have u := (board _).mp ⟨i, (h i).1 _ le_rfl (by omega)⟩
    have w := (board _).mp ⟨i, (h i).1 _ (by omega : l i ≤ l i + 10) le_rfl⟩
    cases hv : v i <;> simp [pt,hv] at u w <;> omega
  have near (i) (z) (hz : z ∈ s i) : y i - 1 ≤ row (v i) z ∧ row (v i) z ≤ y i + 1 := by
    have a := abs_le.mp ((h i).2.1 z hz _ ((h i).1 _ le_rfl (by omega)))
    rw [show row (v i) (pt (v i) (l i) (y i)) = y i by cases v i <;> rfl] at a
    omega
  have same (i j) (e : v i = v j) (f : y i = y j) : i = j := by
    by_contra ne
    have bi := bounds i
    have bj := bounds j
    have hi := (h i).1 6 (by omega) (by omega)
    rw [e,f] at hi
    exact Finset.disjoint_left.mp (dis i j ne) hi ((h j).1 6 (by omega) (by omega))
  obtain ⟨i, hi, hi'⟩ : ∃ i, 2 ≤ y i ∧ y i ≤ 10 := by
    by_contra! hn
    let f : Fin 13 → Bool × Fin 4 := fun j =>
      (v j, ⟨(if y j < 2 then y j else y j - 9).toNat,
      by have := bounds j; have := hn j; split <;> omega⟩)
    have inj : Function.Injective f := by
      intro a b e
      have ev := congrArg Prod.fst e
      have ey := congrArg (fun z => z.2.val) e
      apply same a b ev
      simp only [f] at ey
      have ba := bounds a
      have bb := bounds b
      have aa := hn a
      have ab := hn b
      split at ey <;> split at ey <;> omega
    simpa using Fintype.card_le_of_injective f inj
  -- A perpendicular tile reaching these columns would cross the interior bar.
  have inner (x u : ℤ) (hx : 4 ≤ x) (hx' : x ≤ 8) (j)
      (hz : pt (v i) x u ∈ s j) : v j = v i := by
    by_contra ne
    have hv : v j = !v i := by revert ne; cases v i <;> cases v j <;> simp
    have n := near j _ hz
    rw [hv, show row (!v i) (pt (v i) x u) = x by cases v i <;> rfl] at n
    have bi := bounds i
    have bj := bounds j
    have a := (h i).1 (y j) (by omega) (by omega)
    have b := (h j).1 (y i) (by omega) (by omega)
    apply Finset.disjoint_left.mp (dis i j (by rintro rfl; contradiction)) a
    rw [hv] at b
    cases hv' : v i <;> simp [pt,hv'] at b ⊢ <;> exact b
  have small (j) : ((s j).filter (fun z => ¬ row (v j) z = y j)).card ≤ 2 := by
    have sub : (Finset.Icc (l j) (l j + 10)).image (fun x => pt (v j) x (y j)) ⊆
        (s j).filter (fun z => row (v j) z = y j) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨(h j).1 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2,
        by cases v j <;> rfl⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (by intro a b eq; cases e : v j <;> simp [pt,e] at eq <;> exact eq), Int.card_Icc] at le
    have sum := Finset.card_filter_add_card_filter_not (s := s j) (fun z => row (v j) z = y j)
    rw [card] at sum
    omega
  -- Five central cells cannot fit in the two overhangs from each neighboring row.
  have every (u : ℤ) (hu : 0 ≤ u) (hu' : u ≤ 12) : ∃ j, v j = v i ∧ y j = u := by
    by_contra hn
    let J := Finset.univ.filter fun j => v j = v i ∧ (y j = u-1 ∨ y j = u+1)
    have bound : J.card ≤ 2 := by
      have inj : Set.InjOn y J := by
        intro a ha b hb eq
        exact same a b ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) eq
      have sub : J.image y ⊆ {u-1,u+1} := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
        simpa using (Finset.mem_filter.mp hj).2.2
      rw [← Finset.card_image_of_injOn inj]
      exact (Finset.card_le_card sub).trans (by simp [show u-1 ≠ u+1 by omega])
    let off (j) := (s j).filter (fun z => ¬ row (v j) z = y j)
    have sub : (Finset.Icc (4:ℤ) 8).image (fun x => pt (v i) x u) ⊆ J.biUnion off := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨xl,xr⟩ := Finset.mem_Icc.mp hx
      obtain ⟨j,hj⟩ := (board (pt (v i) x u)).mpr (by cases v i <;> simp [pt] <;> omega)
      have e := inner x u xl xr j hj
      have rr : row (v j) (pt (v i) x u) = u := by rw [e]; cases v i <;> rfl
      have ny : y j ≠ u := fun eq => hn ⟨j,e,eq⟩
      have a := near j _ hj
      rw [rr] at a
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, by omega⟩,
        Finset.mem_filter.mpr ⟨hj,by omega⟩⟩
    have le := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have b : (∑ j ∈ J, (off j).card) ≤ ∑ _j ∈ J, 2 :=
      Finset.sum_le_sum fun j _ => small j
    rw [Finset.card_image_of_injective _ (by intro a b eq; cases hv : v i <;> simp [pt,hv] at eq <;> exact eq), Int.card_Icc] at le
    simp at b le
    omega
  choose t hv hy using fun a : Fin 13 => every a.val (by omega) (by omega)
  have tinj : Function.Injective t := fun a b e => Fin.ext (by
    have := (hy a).symm.trans ((congrArg y e).trans (hy b))
    omega)
  have orient (j) : v j = v i := by
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective tinj j
    exact hv a
  -- Each even row needs an outside cell from a distinct odd row.
  have extra (a : Fin 7) : ∃ j, y j ≠ 2*a.val ∧ ∃ z ∈ s j, row (v i) z = 2*a.val := by
    let u : ℤ := 2*a.val
    have b : 0 ≤ u ∧ u ≤ 12 := by unfold u; omega
    obtain ⟨j,hj,ej⟩ := every u b.1 b.2
    let x : ℤ := if l j = 0 then 12 else 0
    have bj := bounds j
    have bx : 0 ≤ x ∧ x ≤ 12 ∧ ¬ (l j ≤ x ∧ x ≤ l j + 10) := by unfold x; split <;> omega
    obtain ⟨k,hk⟩ := (board (pt (v i) x u)).mpr (by cases v i <;> simp [pt] <;> omega)
    refine ⟨k,?_,_,hk,by cases v i <;> rfl⟩
    intro ek
    have eq := same k j ((orient k).trans hj.symm) (ek.trans ej.symm)
    subst k
    apply bx.2.2
    have r := (h j).2.2 _ hk (by rw [hj,ej]; cases v i <;> rfl)
    rw [hj] at r
    cases e : v i <;> simp [row,pt,e] at r <;> exact r
  choose k kn z hz rz using extra
  have odd (a : Fin 7) : y (k a) = 2*a.val-1 ∨ y (k a) = 2*a.val+1 := by
    have b := near (k a) _ (hz a)
    rw [orient,rz] at b
    have := kn a
    omega
  let g : Fin 7 → Fin 6 := fun a => ⟨(y (k a)).toNat / 2, by
    have := odd a; have := bounds (k a); omega⟩
  have inj : Function.Injective g := by
    intro a b e
    have ee := congrArg Fin.val e
    simp only [g] at ee
    have oa := odd a
    have ob := odd b
    have ba := bounds (k a)
    have bb := bounds (k b)
    have eq := same (k a) (k b) ((orient _).trans (orient _).symm) (by omega)
    have hza := hz a
    rw [eq] at hza
    have close := abs_le.mp ((h _).2.1 _ hza _ (hz b))
    rw [orient,rz,rz] at close
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective g inj

private lemma transport {s t : Finset Cell} {v : Bool} {l y : ℤ}
    (h : bar s v l y) (c : Congruent s t) : ∃ w a b, bar t w a b := by
  obtain ⟨d, ex, ey, sw, hx, hy, hc⟩ := c
  let T : Cell → Cell := fun z =>
    let p := if sw then (z.2,z.1) else z
    (d.1 + ex * p.1, d.2 + ey * p.2)
  have mem (z) (hz : z ∈ s) : T z ∈ t := (hc _).mpr ⟨z,hz,rfl⟩
  let w := xor v sw
  let a := if w then d.2 else d.1
  let b := if w then d.1 else d.2
  let e := if w then ey else ex
  let f := if w then ex else ey
  have he : e = 1 ∨ e = -1 := by unfold e; split <;> assumption
  have hf : f = 1 ∨ f = -1 := by unfold f; split <;> assumption
  have tp (x u : ℤ) : T (pt v x u) = pt w (a + e*x) (b + f*u) := by
    cases v <;> cases sw <;> rfl
  have tr (z : Cell) : (if w then (T z).1 else (T z).2) =
      b + f * (if v then z.1 else z.2) := by cases v <;> cases sw <;> rfl
  have tq (z : Cell) : row (!w) (T z) = a + e * row (!v) z := by cases v <;> cases sw <;> rfl
  change ∀ z, row w (T z) = b + f * row v z at tr
  obtain ⟨seg,thin,span⟩ := h
  refine ⟨w, if e = 1 then a+l else a-l-10, b+f*y, ?_, ?_⟩
  · intro x xl xu
    have useX (i) (il : l ≤ i) (iu : i ≤ l+10) (eq : a+e*i = x) :=
      show pt w x (b+f*y) ∈ t from by
        have m := mem _ (seg i il iu)
        rwa [tp,eq] at m
    rcases he with he|he
    · simp [he] at xl xu
      apply useX (x-a) <;> (try simp [he]) <;> omega
    · simp [he] at xl xu
      apply useX (a-x) <;> (try simp [he]) <;> omega
  · constructor
    · intro z hz u hu
      obtain ⟨z,hzs,rfl⟩ := (hc z).mp hz
      obtain ⟨u,hus,rfl⟩ := (hc u).mp hu
      change |row w (T z) - row w (T u)| ≤ 1
      rw [tr,tr,abs_le]
      have old := abs_le.mp (thin z hzs u hus)
      rcases hf with hf|hf <;> simp only [hf,neg_mul,one_mul] <;> omega
    · intro z hz
      obtain ⟨z,hzs,rfl⟩ := (hc z).mp hz
      change row w (T z) = _ → _ ≤ row (!w) (T z) ∧ row (!w) (T z) ≤ _
      rw [tr,tq]
      intro hz'
      have old := span z hzs (by rcases hf with hf|hf <;> simp only [hf,neg_mul,one_mul] at hz' <;> omega)
      rcases he with he|he <;> simp [he] <;> omega

theorem composed_h1 : OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p tiles hp shape cong dis board witness
  subst p
  obtain ⟨i,v,a,ha,b,hb,hw,span,thin,big,_⟩ := witness
  let q : Cell → ℤ := fun z => if v then z.2 else z.1
  let r : Cell → ℤ := fun z => if v then z.1 else z.2
  change q b - q a = 10 at hw
  change ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b at span
  change ∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1 at thin
  obtain ⟨w,hpos,hs⟩ := big
  let light := (tiles i).filter (fun z => r z = w)
  change 0 < light.card at hpos
  change light.card ≤ 2 at hs
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨hui,huw⟩ := Finset.mem_filter.mp hu
  let heavy := (tiles i).filter (fun z => ¬ r z = w)
  have sum : light.card + heavy.card = 13 :=
    (Finset.card_filter_add_card_filter_not (s := tiles i) (fun z => r z = w)).trans (shape i).1
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < heavy.card by omega)
  obtain ⟨hti,htw⟩ := Finset.mem_filter.mp ht
  let y := r t
  have hy : ∀ z ∈ heavy, r z = y := by
    intro z hz
    obtain ⟨hzi,hzw⟩ := Finset.mem_filter.mp hz
    have uz := abs_le.mp (thin u hui z hzi)
    have ut := abs_le.mp (thin u hui t hti)
    have tz := abs_le.mp (thin t hti z hzi)
    unfold y
    omega
  have many : 10 < heavy.card := by omega
  have inj : Set.InjOn q (heavy : Set Cell) := by
    intro u hu z hz eq
    have ru : r u = y := hy u hu
    have rz : r z = y := hy z hz
    cases hv : v <;> simp [r,q,hv] at eq ru rz <;> exact Prod.ext (by omega) (by omega)
  have cover : heavy.image q = Finset.Icc (q a) (q b) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (span z (Finset.mem_filter.mp hz).1)
    · rw [Finset.card_image_of_injOn inj, Int.card_Icc]
      omega
  have line : bar (tiles i) v (q a) y := by
    refine ⟨?_,thin,?_⟩
    · intro x h1 h2
      have hx : x ∈ heavy.image q := by rw [cover]; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      have rz := hy z hz
      have eq : pt v (q z) y = z := by rw [← rz]; cases hv : v <;> simp [pt,q,r,hv]
      rw [eq]
      exact (Finset.mem_filter.mp hz).1
    · intro z hz _
      have e : row (!v) z = q z := by cases hv : v <;> simp [row,q,hv]
      rw [e, show q a + 10 = q b by omega]
      exact span z hz
  exact pack tiles (fun j => (shape j).1) dis (by simpa using board)
    (fun j => transport line (cong i j))



end ChildOne

namespace ChildTwo
-- Merged child: mo-487157.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2

-- Credit: @vavo
open OMA.S_mo_487157

private def pt (v : Bool) (x y : ℤ) : Cell := if v then (y,x) else (x,y)
private def row (v : Bool) (z : Cell) : ℤ := if v then z.1 else z.2

private def bar (s : Finset Cell) (v : Bool) (l y : ℤ) : Prop :=
  (∀ x, l ≤ x → x ≤ l + 10 → pt v x y ∈ s) ∧
  (∀ a ∈ s, ∀ b ∈ s, |row v a - row v b| ≤ 1) ∧
  (∀ a ∈ s, row v a = y → l ≤ row (!v) a ∧ row (!v) a ≤ l + 10)

private lemma pack (s : Fin 13 → Finset Cell)
    (card : ∀ i, (s i).card = 13)
    (dis : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (board : ∀ z : Cell, (∃ i, z ∈ s i) ↔
      0 ≤ z.1 ∧ z.1 < 13 ∧ 0 ≤ z.2 ∧ z.2 < 13)
    (bars : ∀ i, ∃ v l y, bar (s i) v l y) : False := by
  choose v l y h using bars
  have bounds (i) : 0 ≤ l i ∧ l i ≤ 2 ∧ 0 ≤ y i ∧ y i ≤ 12 := by
    have u := (board _).mp ⟨i, (h i).1 _ le_rfl (by omega)⟩
    have w := (board _).mp ⟨i, (h i).1 _ (by omega : l i ≤ l i + 10) le_rfl⟩
    cases hv : v i <;> simp [pt,hv] at u w <;> omega
  have near (i) (z) (hz : z ∈ s i) : y i - 1 ≤ row (v i) z ∧ row (v i) z ≤ y i + 1 := by
    have a := abs_le.mp ((h i).2.1 z hz _ ((h i).1 _ le_rfl (by omega)))
    rw [show row (v i) (pt (v i) (l i) (y i)) = y i by cases v i <;> rfl] at a
    omega
  have same (i j) (e : v i = v j) (f : y i = y j) : i = j := by
    by_contra ne
    have bi := bounds i
    have bj := bounds j
    have hi := (h i).1 6 (by omega) (by omega)
    rw [e,f] at hi
    exact Finset.disjoint_left.mp (dis i j ne) hi ((h j).1 6 (by omega) (by omega))
  obtain ⟨i, hi, hi'⟩ : ∃ i, 2 ≤ y i ∧ y i ≤ 10 := by
    by_contra! hn
    let f : Fin 13 → Bool × Fin 4 := fun j =>
      (v j, ⟨(if y j < 2 then y j else y j - 9).toNat,
      by have := bounds j; have := hn j; split <;> omega⟩)
    have inj : Function.Injective f := by
      intro a b e
      have ev := congrArg Prod.fst e
      have ey := congrArg (fun z => z.2.val) e
      apply same a b ev
      simp only [f] at ey
      have ba := bounds a
      have bb := bounds b
      have aa := hn a
      have ab := hn b
      split at ey <;> split at ey <;> omega
    simpa using Fintype.card_le_of_injective f inj
  -- A perpendicular tile reaching these columns would cross the interior bar.
  have inner (x u : ℤ) (hx : 4 ≤ x) (hx' : x ≤ 8) (j)
      (hz : pt (v i) x u ∈ s j) : v j = v i := by
    by_contra ne
    have hv : v j = !v i := by revert ne; cases v i <;> cases v j <;> simp
    have n := near j _ hz
    rw [hv, show row (!v i) (pt (v i) x u) = x by cases v i <;> rfl] at n
    have bi := bounds i
    have bj := bounds j
    have a := (h i).1 (y j) (by omega) (by omega)
    have b := (h j).1 (y i) (by omega) (by omega)
    apply Finset.disjoint_left.mp (dis i j (by rintro rfl; contradiction)) a
    rw [hv] at b
    cases hv' : v i <;> simp [pt,hv'] at b ⊢ <;> exact b
  have small (j) : ((s j).filter (fun z => ¬ row (v j) z = y j)).card ≤ 2 := by
    have sub : (Finset.Icc (l j) (l j + 10)).image (fun x => pt (v j) x (y j)) ⊆
        (s j).filter (fun z => row (v j) z = y j) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨(h j).1 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2,
        by cases v j <;> rfl⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (by intro a b eq; cases e : v j <;> simp [pt,e] at eq <;> exact eq), Int.card_Icc] at le
    have sum := Finset.card_filter_add_card_filter_not (s := s j) (fun z => row (v j) z = y j)
    rw [card] at sum
    omega
  -- Five central cells cannot fit in the two overhangs from each neighboring row.
  have every (u : ℤ) (hu : 0 ≤ u) (hu' : u ≤ 12) : ∃ j, v j = v i ∧ y j = u := by
    by_contra hn
    let J := Finset.univ.filter fun j => v j = v i ∧ (y j = u-1 ∨ y j = u+1)
    have bound : J.card ≤ 2 := by
      have inj : Set.InjOn y J := by
        intro a ha b hb eq
        exact same a b ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) eq
      have sub : J.image y ⊆ {u-1,u+1} := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
        simpa using (Finset.mem_filter.mp hj).2.2
      rw [← Finset.card_image_of_injOn inj]
      exact (Finset.card_le_card sub).trans (by simp [show u-1 ≠ u+1 by omega])
    let off (j) := (s j).filter (fun z => ¬ row (v j) z = y j)
    have sub : (Finset.Icc (4:ℤ) 8).image (fun x => pt (v i) x u) ⊆ J.biUnion off := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨xl,xr⟩ := Finset.mem_Icc.mp hx
      obtain ⟨j,hj⟩ := (board (pt (v i) x u)).mpr (by cases v i <;> simp [pt] <;> omega)
      have e := inner x u xl xr j hj
      have rr : row (v j) (pt (v i) x u) = u := by rw [e]; cases v i <;> rfl
      have ny : y j ≠ u := fun eq => hn ⟨j,e,eq⟩
      have a := near j _ hj
      rw [rr] at a
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, by omega⟩,
        Finset.mem_filter.mpr ⟨hj,by omega⟩⟩
    have le := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have b : (∑ j ∈ J, (off j).card) ≤ ∑ _j ∈ J, 2 :=
      Finset.sum_le_sum fun j _ => small j
    rw [Finset.card_image_of_injective _ (by intro a b eq; cases hv : v i <;> simp [pt,hv] at eq <;> exact eq), Int.card_Icc] at le
    simp at b le
    omega
  choose t hv hy using fun a : Fin 13 => every a.val (by omega) (by omega)
  have tinj : Function.Injective t := fun a b e => Fin.ext (by
    have := (hy a).symm.trans ((congrArg y e).trans (hy b))
    omega)
  have orient (j) : v j = v i := by
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective tinj j
    exact hv a
  -- Each even row needs an outside cell from a distinct odd row.
  have extra (a : Fin 7) : ∃ j, y j ≠ 2*a.val ∧ ∃ z ∈ s j, row (v i) z = 2*a.val := by
    let u : ℤ := 2*a.val
    have b : 0 ≤ u ∧ u ≤ 12 := by unfold u; omega
    obtain ⟨j,hj,ej⟩ := every u b.1 b.2
    let x : ℤ := if l j = 0 then 12 else 0
    have bj := bounds j
    have bx : 0 ≤ x ∧ x ≤ 12 ∧ ¬ (l j ≤ x ∧ x ≤ l j + 10) := by unfold x; split <;> omega
    obtain ⟨k,hk⟩ := (board (pt (v i) x u)).mpr (by cases v i <;> simp [pt] <;> omega)
    refine ⟨k,?_,_,hk,by cases v i <;> rfl⟩
    intro ek
    have eq := same k j ((orient k).trans hj.symm) (ek.trans ej.symm)
    subst k
    apply bx.2.2
    have r := (h j).2.2 _ hk (by rw [hj,ej]; cases v i <;> rfl)
    rw [hj] at r
    cases e : v i <;> simp [row,pt,e] at r <;> exact r
  choose k kn z hz rz using extra
  have odd (a : Fin 7) : y (k a) = 2*a.val-1 ∨ y (k a) = 2*a.val+1 := by
    have b := near (k a) _ (hz a)
    rw [orient,rz] at b
    have := kn a
    omega
  let g : Fin 7 → Fin 6 := fun a => ⟨(y (k a)).toNat / 2, by
    have := odd a; have := bounds (k a); omega⟩
  have inj : Function.Injective g := by
    intro a b e
    have ee := congrArg Fin.val e
    simp only [g] at ee
    have oa := odd a
    have ob := odd b
    have ba := bounds (k a)
    have bb := bounds (k b)
    have eq := same (k a) (k b) ((orient _).trans (orient _).symm) (by omega)
    have hza := hz a
    rw [eq] at hza
    have close := abs_le.mp ((h _).2.1 _ hza _ (hz b))
    rw [orient,rz,rz] at close
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective g inj

private lemma transport {s t : Finset Cell} {v : Bool} {l y : ℤ}
    (h : bar s v l y) (c : Congruent s t) : ∃ w a b, bar t w a b := by
  obtain ⟨d, ex, ey, sw, hx, hy, hc⟩ := c
  let T : Cell → Cell := fun z =>
    let p := if sw then (z.2,z.1) else z
    (d.1 + ex * p.1, d.2 + ey * p.2)
  have mem (z) (hz : z ∈ s) : T z ∈ t := (hc _).mpr ⟨z,hz,rfl⟩
  let w := xor v sw
  let a := if w then d.2 else d.1
  let b := if w then d.1 else d.2
  let e := if w then ey else ex
  let f := if w then ex else ey
  have he : e = 1 ∨ e = -1 := by unfold e; split <;> assumption
  have hf : f = 1 ∨ f = -1 := by unfold f; split <;> assumption
  have tp (x u : ℤ) : T (pt v x u) = pt w (a + e*x) (b + f*u) := by
    cases v <;> cases sw <;> rfl
  have tr (z : Cell) : (if w then (T z).1 else (T z).2) =
      b + f * (if v then z.1 else z.2) := by cases v <;> cases sw <;> rfl
  have tq (z : Cell) : row (!w) (T z) = a + e * row (!v) z := by cases v <;> cases sw <;> rfl
  change ∀ z, row w (T z) = b + f * row v z at tr
  obtain ⟨seg,thin,span⟩ := h
  refine ⟨w, if e = 1 then a+l else a-l-10, b+f*y, ?_, ?_⟩
  · intro x xl xu
    have useX (i) (il : l ≤ i) (iu : i ≤ l+10) (eq : a+e*i = x) :=
      show pt w x (b+f*y) ∈ t from by
        have m := mem _ (seg i il iu)
        rwa [tp,eq] at m
    rcases he with he|he
    · simp [he] at xl xu
      apply useX (x-a) <;> (try simp [he]) <;> omega
    · simp [he] at xl xu
      apply useX (a-x) <;> (try simp [he]) <;> omega
  · constructor
    · intro z hz u hu
      obtain ⟨z,hzs,rfl⟩ := (hc z).mp hz
      obtain ⟨u,hus,rfl⟩ := (hc u).mp hu
      change |row w (T z) - row w (T u)| ≤ 1
      rw [tr,tr,abs_le]
      have old := abs_le.mp (thin z hzs u hus)
      rcases hf with hf|hf <;> simp only [hf,neg_mul,one_mul] <;> omega
    · intro z hz
      obtain ⟨z,hzs,rfl⟩ := (hc z).mp hz
      change row w (T z) = _ → _ ≤ row (!w) (T z) ∧ row (!w) (T z) ≤ _
      rw [tr,tq]
      intro hz'
      have old := span z hzs (by rcases hf with hf|hf <;> simp only [hf,neg_mul,one_mul] at hz' <;> omega)
      rcases he with he|he <;> simp [he] <;> omega

theorem composed_h2 : OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p tiles hp shape cong dis board witness
  subst p
  obtain ⟨i,v,a,ha,b,hb,hw,span,thin,big,_⟩ := witness
  let q : Cell → ℤ := fun z => if v then z.2 else z.1
  let r : Cell → ℤ := fun z => if v then z.1 else z.2
  change q b - q a = 10 at hw
  change ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b at span
  change ∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1 at thin
  obtain ⟨w,hpos,hs⟩ := big
  let light := (tiles i).filter (fun z => r z = w)
  change 0 < light.card at hpos
  change light.card ≤ 2 at hs
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨hui,huw⟩ := Finset.mem_filter.mp hu
  let heavy := (tiles i).filter (fun z => ¬ r z = w)
  have sum : light.card + heavy.card = 13 :=
    (Finset.card_filter_add_card_filter_not (s := tiles i) (fun z => r z = w)).trans (shape i).1
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < heavy.card by omega)
  obtain ⟨hti,htw⟩ := Finset.mem_filter.mp ht
  let y := r t
  have hy : ∀ z ∈ heavy, r z = y := by
    intro z hz
    obtain ⟨hzi,hzw⟩ := Finset.mem_filter.mp hz
    have uz := abs_le.mp (thin u hui z hzi)
    have ut := abs_le.mp (thin u hui t hti)
    have tz := abs_le.mp (thin t hti z hzi)
    unfold y
    omega
  have many : 10 < heavy.card := by omega
  have inj : Set.InjOn q (heavy : Set Cell) := by
    intro u hu z hz eq
    have ru : r u = y := hy u hu
    have rz : r z = y := hy z hz
    cases hv : v <;> simp [r,q,hv] at eq ru rz <;> exact Prod.ext (by omega) (by omega)
  have cover : heavy.image q = Finset.Icc (q a) (q b) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (span z (Finset.mem_filter.mp hz).1)
    · rw [Finset.card_image_of_injOn inj, Int.card_Icc]
      omega
  have line : bar (tiles i) v (q a) y := by
    refine ⟨?_,thin,?_⟩
    · intro x h1 h2
      have hx : x ∈ heavy.image q := by rw [cover]; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      have rz := hy z hz
      have eq : pt v (q z) y = z := by rw [← rz]; cases hv : v <;> simp [pt,q,r,hv]
      rw [eq]
      exact (Finset.mem_filter.mp hz).1
    · intro z hz _
      have e : row (!v) z = q z := by cases hv : v <;> simp [row,q,hv]
      rw [e, show q a + 10 = q b by omega]
      exact span z hz
  exact pack tiles (fun j => (shape j).1) dis (by simpa using board)
    (fun j => transport line (cong i j))


end ChildTwo

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1.main ChildOne.composed_h1 ChildTwo.composed_h2
