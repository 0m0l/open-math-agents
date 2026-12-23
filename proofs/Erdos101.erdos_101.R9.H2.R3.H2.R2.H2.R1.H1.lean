import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R1
import Mathlib

/-! Common separating cuts for triples of exterior points. -/

-- Credit: @longvvy

open Finset
open scoped Classical

private abbrev Pt := ℝ × ℝ

-- Group consecutive ranks of distinct horizontal coordinates. The last
-- occupied coordinate of a block separates it from all subsequent blocks.
private lemma partitionB (B : Finset Pt) (K k : ℕ) (hk : 0 < k)
    (hsize : B.card < K * k)
    (hv : ∀ x : ℝ, (B.filter (fun p => p.1 = x)).card ≤ 3) :
    ∃ (d : Pt → ℕ) (c : ℕ → ℝ),
      (∀ p ∈ B, d p < K) ∧
      (∀ p ∈ B, ∀ q ∈ B, d p < d q → p.1 ≤ c (d p) ∧ c (d p) < q.1) ∧
      (∀ i, (B.filter (fun p => d p = i)).card ≤ k * 3) := by
  let C := B.image Prod.fst
  let r := fun x => (C.filter (fun z => z < x)).card
  have strict (x y : ℝ) (hx : x ∈ C) (h : x < y) : r x < r y := by
    apply card_lt_card
    refine ⟨fun z hz => ?_, fun sub => ?_⟩
    · obtain ⟨hz,hzx⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,hzx.trans h⟩
    · exact lt_irrefl x (mem_filter.mp (sub (mem_filter.mpr ⟨hx,h⟩))).2
  let D := fun i => C.filter (fun x => r x / k = i)
  let d := fun p : Pt => r p.1 / k
  let c := fun i => if h : (D i).Nonempty then (D i).max' h else 0
  have mem (p) (hp : p ∈ B) : p.1 ∈ D (d p) :=
    mem_filter.mpr ⟨mem_image_of_mem _ hp,rfl⟩
  refine ⟨d,c,?_,?_,?_⟩
  · intro p hp
    exact (Nat.div_lt_iff_lt_mul hk).mpr
      (lt_of_le_of_lt ((card_filter_le _ _).trans card_image_le) hsize)
  · intro p hp q hq h
    have ne : (D (d p)).Nonempty := ⟨_,mem p hp⟩
    dsimp only [c]
    rw [dif_pos ne]
    refine ⟨le_max' _ _ (mem p hp),?_⟩
    obtain ⟨hm,he⟩ := mem_filter.mp (max'_mem _ ne)
    by_contra! le
    have hr : r q.1 ≤ r ((D (d p)).max' ne) := by
      rcases le.eq_or_lt with e|lt
      · rw [e]
      exact (strict _ _ (mem_image_of_mem _ hq) lt).le
    exact h.not_ge ((Nat.div_le_div_right hr).trans_eq he)
  · intro i
    have small : (D i).card ≤ k := by
      rw [← card_range k]
      apply card_le_card_of_injOn (fun x => r x % k)
      · exact fun x _ => mem_range.mpr (Nat.mod_lt _ hk)
      · intro x hx y hy eq
        obtain ⟨hx,ex⟩ := mem_filter.mp hx
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        have e : r x = r y := by
          calc
            _ = r x % k + k * (r x / k) := (Nat.mod_add_div _ _).symm
            _ = r y % k + k * (r y / k) := by
              change r x % k = r y % k at eq
              rw [eq,ex,ey]
            _ = _ := Nat.mod_add_div _ _
        exact le_antisymm (le_of_not_gt fun h => (strict y x hy h).ne e.symm)
          (le_of_not_gt fun h => (strict x y hx h).ne e)
    let S := B.filter (fun p => d p = i)
    have map : (S : Set Pt).MapsTo Prod.fst (D i) := by
      intro p hp
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      exact hi ▸ mem p hp
    change S.card ≤ _
    rw [card_eq_sum_card_fiberwise map]
    calc
      _ ≤ ∑ _x ∈ D i, 3 := by
        apply sum_le_sum
        intro x _
        exact (card_le_card (filter_subset_filter _ (filter_subset _ B))).trans (hv x)
      _ = (D i).card * 3 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ small


private noncomputable def slopeAt (q p : Pt) := (p.2 - q.2) / (p.1 - q.1)
private noncomputable def ray (B : Finset Pt) (q : Pt) (m : ℝ) :=
  B.filter (fun p => slopeAt q p = m)
private noncomputable def rich (B : Finset Pt) (q : Pt) :=
  (B.image (slopeAt q)).filter (fun m => 3 ≤ (ray B q m).card)
private noncomputable def lost (B : Finset Pt) (d : Pt → ℕ) (q : Pt) :=
  (rich B q).filter (fun m =>
    ∃ p ∈ ray B q m, ∃ r ∈ ray B q m, p ≠ r ∧ d p = d r)

-- A pair fixes the nonvertical line. Three exterior points on it
-- leave room for at most one interior viewpoint.
private lemma uniqueView {A B : Finset Pt}
    (sep : ∀ q ∈ A, ∀ p ∈ B, p.1 ≠ q.1)
    (cap : ∀ m t : ℝ, ((A ∪ B).filter (fun p => p.2 = m * p.1 + t)).card ≤ 4)
    {q s p r : Pt} {m l : ℝ} (hq : q ∈ A) (hs : s ∈ A)
    (hm : m ∈ rich B q) (hne : p ≠ r)
    (hp : p ∈ ray B q m) (hr : r ∈ ray B q m)
    (hp' : p ∈ ray B s l) (hr' : r ∈ ray B s l) : q = s ∧ m = l := by
  have onLine {x y : Pt} {t : ℝ} (hx : x ∈ A) (hy : y ∈ ray B x t) :
      y.2 = t * y.1 + (x.2 - t * x.1) := by
    obtain ⟨hy,eq⟩ := mem_filter.mp hy
    have := (div_eq_iff (sub_ne_zero.mpr (sep x hx y hy))).mp eq
    linarith
  have e₁ := onLine hq hp
  have e₂ := onLine hq hr
  have e₃ := onLine hs hp'
  have e₄ := onLine hs hr'
  have dx : p.1 - r.1 ≠ 0 := sub_ne_zero.mpr fun h =>
    hne (Prod.ext h (by rw [e₁,e₂,h]))
  have ml : m = l := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (m - l) * (p.1 - r.1) = 0 by linarith)).resolve_right dx)
  subst l
  refine ⟨?_,rfl⟩
  by_contra ne
  have out (x) (hx : x ∈ A) : x ∉ ray B q m :=
    fun h => sep x hx x (mem_filter.mp h).1 rfl
  have sub : insert q (insert s (ray B q m)) ⊆
      (A ∪ B).filter (fun z => z.2 = m * z.1 + (q.2 - m * q.1)) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨mem_union_left _ hq,by ring⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨mem_union_left _ hs,by linarith⟩
    exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp hz).1,onLine hq hz⟩
  have bound := (card_le_card sub).trans (cap _ _)
  rw [card_insert_of_notMem (by simp [ne,out q hq]),card_insert_of_notMem (out s hs)] at bound
  have many : 3 ≤ (ray B q m).card := (mem_filter.mp hm).2
  omega

private lemma lossCount (A B : Finset Pt) (d : Pt → ℕ) (k : ℕ)
    (small : ∀ i, (B.filter (fun p => d p = i)).card ≤ k * 3)
    (sep : ∀ q ∈ A, ∀ p ∈ B, p.1 ≠ q.1)
    (cap : ∀ m t : ℝ, ((A ∪ B).filter (fun p => p.2 = m * p.1 + t)).card ≤ 4) :
    ∑ q ∈ A, (lost B d q).card ≤ B.card * (k * 3) := by
  let S := A.sigma (fun q => lost B d q)
  let P := B.sigma (fun p => B.filter (fun r => d r = d p))
  have charge (z : S) : ∃ w : P, w.val.1 ≠ w.val.2 ∧
      w.val.1 ∈ ray B z.val.1 z.val.2 ∧ w.val.2 ∈ ray B z.val.1 z.val.2 := by
    obtain ⟨p,hp,r,hr,ne,e⟩ := (mem_filter.mp (mem_sigma.mp z.property).2).2
    exact ⟨⟨⟨p,r⟩,mem_sigma.mpr ⟨(mem_filter.mp hp).1,
      mem_filter.mpr ⟨(mem_filter.mp hr).1,e.symm⟩⟩⟩,ne,hp,hr⟩
  choose f hf using charge
  have inj : Function.Injective f := by
    intro z w eq
    have hw := hf w
    rw [← eq] at hw
    obtain ⟨hz,hm⟩ := mem_sigma.mp z.property
    obtain ⟨e₁,e₂⟩ := uniqueView sep cap hz (mem_sigma.mp w.property).1
      (mem_filter.mp hm).1 (hf z).1 (hf z).2.1 (hf z).2.2 hw.2.1 hw.2.2
    exact Subtype.ext (Sigma.ext e₁ (heq_of_eq e₂))
  have h : S.card ≤ P.card := card_le_card_of_injective inj
  unfold S P at h
  rw [card_sigma,card_sigma] at h
  exact h.trans ((sum_le_sum (s := B) (fun p _ => small (d p))).trans_eq (by simp))

private lemma commonChoice {α β : Type} [Nonempty β] (S : Finset α) (T : Finset β)
    (P : α → β → Prop) (r : ℝ)
    (cover : ∀ x ∈ S, ∃ y ∈ T, P x y) (big : (T.card : ℝ) * r < S.card) :
    ∃ y ∈ T, ∃ U : Finset α, U ⊆ S ∧ r < (U.card : ℝ) ∧ ∀ x ∈ U, P x y := by
  choose! f hf hp using cover
  have h : T.card • r < ∑ _x ∈ S, (1 : ℝ) := by simpa using big
  obtain ⟨y,hy,hy'⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (w := fun _ => (1 : ℝ)) hf h
  rw [sum_const,nsmul_eq_mul,mul_one] at hy'
  refine ⟨y,hy,_,filter_subset ..,hy',?_⟩
  intro x hx
  obtain ⟨hx,eq⟩ := mem_filter.mp hx
  exact eq ▸ hp x hx

private noncomputable def crossDirs (B : Finset Pt) (q : Pt) (u v : ℝ) :=
  ((B.filter (fun p => p.1 ≤ u)).image (slopeAt q) ∩
    (B.filter (fun p => u < p.1 ∧ p.1 ≤ v)).image (slopeAt q)) ∩
    (B.filter (fun p => v < p.1)).image (slopeAt q)

private lemma separate (B : Finset Pt) (q : Pt) (d : Pt → ℕ) (c : ℕ → ℝ) (K : ℕ)
    (hd : ∀ p ∈ B, d p < K)
    (cut : ∀ p ∈ B, ∀ r ∈ B, d p < d r → p.1 ≤ c (d p) ∧ c (d p) < r.1)
    (m : ℝ) (hm : m ∈ rich B q \ lost B d q) :
    ∃ w ∈ range K ×ˢ range K, m ∈ crossDirs B q (c w.1) (c w.2) := by
  obtain ⟨hm,hl⟩ := mem_sdiff.mp hm
  have diff {p r} (hp : p ∈ ray B q m) (hr : r ∈ ray B q m) (ne : p ≠ r) : d p ≠ d r :=
    fun e => hl (mem_filter.mpr ⟨hm,p,hp,r,hr,ne,e⟩)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ :=
    two_lt_card.mp (show 2 < (ray B q m).card from (mem_filter.mp hm).2)
  have ordered {p r s} (hp : p ∈ ray B q m) (hr : r ∈ ray B q m) (hs : s ∈ ray B q m)
      (hpr : d p < d r) (hrs : d r < d s) :
      ∃ w ∈ range K ×ˢ range K, m ∈ crossDirs B q (c w.1) (c w.2) := by
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hr,er⟩ := mem_filter.mp hr
    obtain ⟨hs,es⟩ := mem_filter.mp hs
    obtain ⟨lp,lr⟩ := cut p hp r hr hpr
    obtain ⟨rr,rs⟩ := cut r hr s hs hrs
    exact ⟨(d p,d r),mem_product.mpr ⟨mem_range.mpr (hd p hp),mem_range.mpr (hd r hr)⟩,
      mem_inter.mpr ⟨mem_inter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,lp⟩,ep⟩,
        mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,lr,rr⟩,er⟩⟩,
        mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,rs⟩,es⟩⟩⟩
  rcases lt_or_gt_of_ne (diff hx hy xy) with a|a
  · rcases lt_or_gt_of_ne (diff hy hz yz) with b|b
    · exact ordered hx hy hz a b
    rcases lt_or_gt_of_ne (diff hx hz xz) with e|e
    · exact ordered hx hz hy e b
    exact ordered hz hx hy e a
  rcases lt_or_gt_of_ne (diff hx hz xz) with b|b
  · exact ordered hy hx hz a b
  rcases lt_or_gt_of_ne (diff hy hz yz) with e|e
  · exact ordered hy hz hx e b
  exact ordered hz hy hx e a

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R1.H1 := by
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (24 / ε^2)
  have kp : 0 < K := by exact_mod_cast (show (0 : ℝ) < K from lt_trans (by positivity) hK)
  let N := K * K
  let η := ε / (2 * (N : ℝ)^3)
  have np : 0 < N := Nat.mul_pos kp kp
  refine ⟨η,by unfold η; positivity,K,?_⟩
  intro n hn A B a b _ size inside outside triple vert line dense many
  have nb : B.card ≤ n := (card_le_card subset_union_right).trans size
  let k := n / K + 1
  have kl : n < K * k := by
    unfold k
    rw [Nat.mul_add, Nat.mul_one, add_comm]
    have := Nat.mod_add_div n K
    have := Nat.mod_lt n kp
    omega
  obtain ⟨d,c,hd,cut,small⟩ := partitionB B K k (Nat.succ_pos _)
    (nb.trans_lt kl) (fun x =>
      (card_le_card (filter_subset_filter _ subset_union_right)).trans (vert x))
  have sep (q) (hq : q ∈ A) (p) (hp : p ∈ B) : p.1 ≠ q.1 :=
    fun eq => outside p hp (eq.symm ▸ inside q hq)
  let bad := A.filter (fun q => ε / 2 * n ≤ ((lost B d q).card : ℝ))
  have low : (bad.card : ℝ) * (ε / 2 * n) ≤ (B.card : ℝ) * (k * 3) := by
    have cnt := lossCount bad B d k small
      (fun q hq => sep q (mem_filter.mp hq).1)
      (fun m t => (card_le_card (filter_subset_filter _ (union_subset_union
        (filter_subset _ A) (Subset.refl B)))).trans (line m t))
    calc
      _ = ∑ _q ∈ bad, ε / 2 * n := by simp
      _ ≤ ∑ q ∈ bad, ((lost B d q).card : ℝ) :=
        sum_le_sum (fun q hq => (mem_filter.mp hq).2)
      _ ≤ _ := by exact_mod_cast cnt
  have npos : (0 : ℝ) < n := by exact_mod_cast kp.trans_le hn
  have kbound : (K : ℝ) * k ≤ 2 * n := by
    have hh : K * k ≤ 2 * n := by
      unfold k
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div n K
      omega
    exact_mod_cast hh
  have few : (bad.card : ℝ) < ε / 2 * n := by
    have hh : 24 < (K : ℝ) * ε^2 := (div_lt_iff₀ (by positivity)).mp hK
    have kk : (k : ℝ) * 3 < ε^2 / 4 * n := by
      apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ K by positivity)
      linarith only [kbound, mul_lt_mul_of_pos_right hh npos]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ε / 2 * n by positivity)
    have bn : (B.card : ℝ) ≤ n := by exact_mod_cast nb
    linarith only [low,mul_lt_mul_of_pos_left kk npos,
      mul_le_mul_of_nonneg_right bn (show 0 ≤ (k : ℝ) * 3 by positivity)]
  let X := A.image Prod.fst \ bad.image Prod.fst
  have big : ε / 2 * n < (X.card : ℝ) := by
    have hx : (A.image Prod.fst).card ≤ X.card + bad.card := by
      have := card_le_card_sdiff_add_card (s := A.image Prod.fst) (t := bad.image Prod.fst)
      exact this.trans (Nat.add_le_add_left card_image_le _)
    have hx' : ((A.image Prod.fst).card : ℝ) ≤ X.card + (bad.card : ℝ) := by exact_mod_cast hx
    linarith
  -- Enumerate the three points in each retained column by height.
  have heights (x) (hx : x ∈ X) : ∃ y : Fin 3 → ℝ, Function.Injective y ∧
      ∀ i, (x,y i) ∈ A := by
    let e := (Finset.equivFinOfCardEq (triple x (mem_sdiff.mp hx).1)).symm
    have ex (i) : (e i).val.1 = x := (mem_filter.mp (e i).property).2
    refine ⟨fun i => (e i).val.2,?_,?_⟩
    · intro i j eq
      exact e.injective (Subtype.ext (Prod.ext ((ex i).trans (ex j).symm) eq))
    · intro i
      change (x,(e i).val.2) ∈ A
      have pair : (e i).val = (x,(e i).val.2) := Prod.ext (ex i) rfl
      rw [← pair]
      exact (mem_filter.mp (e i).property).1
  choose! y yi ya using heights
  let T := range K ×ˢ range K
  let W := Fintype.piFinset (fun _ : Fin 3 => T)
  have tc : T.card = N := by simp [T,N]
  have wc : W.card = N^3 := by simp [W,tc]
  have mass : (W.card : ℝ) * (η * n) = ε / 2 * n := by
    rw [wc,Nat.cast_pow]
    unfold η
    have : (0 : ℝ) < N := by exact_mod_cast np
    field_simp
  let P := fun (x : ℝ) (w : Fin 3 → ℕ × ℕ) => ∀ i,
    η * n < ((crossDirs B (x,y x i) (c (w i).1) (c (w i).2)).card : ℝ)
  have cover (x) (hx : x ∈ X) : ∃ w ∈ W, P x w := by
    have each (i : Fin 3) : ∃ t ∈ T,
        η * n < ((crossDirs B (x,y x i) (c t.1) (c t.2)).card : ℝ) := by
      let q : Pt := (x,y x i)
      have hq : q ∈ A := ya x hx i
      have remain : ((lost B d q).card : ℝ) < ε / 2 * n := by
        by_contra! h
        exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,h⟩,rfl⟩)
      let S := rich B q \ lost B d q
      have enough : (T.card : ℝ) * (η * n) < S.card := by
        have tw : T.card ≤ W.card := by
          rw [tc,wc]
          exact Nat.le_self_pow (by decide) _
        have ep : 0 < η := by unfold η; positivity
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tw)
          (show 0 ≤ η * n by positivity))
        rw [mass]
        have add : ((rich B q).card : ℝ) ≤ (S.card : ℝ) + (lost B d q).card := by
          exact_mod_cast (card_le_card_sdiff_add_card (s := rich B q) (t := lost B d q))
        have hq' : ε * n < ((rich B q).card : ℝ) := many q hq
        linarith only [remain,add,hq']
      obtain ⟨t,ht,U,_,h,hu⟩ := commonChoice S T
        (fun m t => m ∈ crossDirs B q (c t.1) (c t.2)) (η * n)
        (separate B q d c K hd cut) enough
      exact ⟨t,ht,h.trans_le (Nat.cast_le.mpr (card_le_card fun m hm => hu m hm))⟩
    choose w hw good using each
    exact ⟨w,Fintype.mem_piFinset.mpr hw,good⟩
  obtain ⟨w,_,U,sub,hw,good⟩ := commonChoice X W P (η * n) cover (mass.trans_lt big)
  exact ⟨U,y,fun i => c (w i).1,fun i => c (w i).2,hw,
    fun x hx => yi x (sub hx), fun x hx => ya x (sub hx),good⟩
