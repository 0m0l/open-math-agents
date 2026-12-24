import OMAStatements.S_mo_430719
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Pairing

namespace Mo430719Proof

open Classical Finset
open OMA.S_mo_430719

/-! ## Section 1: Universal Locally-Closed Countable Partial Binary Function -/

private def encList {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => Nat.pair (f x) (encList f xs) + 1

private def decList {α : Type} (g : ℕ → Option α) : ℕ → ℕ → Option (List α)
  | _, 0 => some []
  | 0, _ + 1 => none
  | fuel + 1, n + 1 =>
      let p := Nat.unpair n
      match g p.1, decList g fuel p.2 with
      | some x, some xs => some (x :: xs)
      | _, _ => none

private lemma decList_encList {α : Type} {f : α → ℕ} {g : ℕ → Option α}
    (hfg : ∀ x, g (f x) = some x) :
    ∀ (L : List α) (fuel : ℕ), encList f L ≤ fuel → decList g fuel (encList f L) = some L
  | [], _, _ => by simp [encList, decList]
  | x :: xs, 0, h => by simp [encList] at h
  | x :: xs, fuel + 1, h => by
    have hle : encList f xs ≤ fuel := by
      simp only [encList] at h
      have := Nat.right_le_pair (f x) (encList f xs); omega
    simp [encList, decList, Nat.unpair_pair, hfg x, decList_encList hfg xs fuel hle]

private abbrev RelPt := ℕ ⊕ ℕ
private abbrev RelCode := List ℕ × ℕ × List ((RelPt × RelPt) × RelPt)

private def encRelPt : RelPt → ℕ
  | Sum.inl d => Nat.pair 0 d
  | Sum.inr t => Nat.pair 1 t

private def decRelPt (n : ℕ) : Option RelPt :=
  let p := Nat.unpair n
  if p.1 = 0 then some (Sum.inl p.2) else some (Sum.inr p.2)

private lemma decRelPt_enc (a : RelPt) : decRelPt (encRelPt a) = some a := by
  cases a <;> simp [encRelPt, decRelPt, Nat.unpair_pair]

private def encEntry (e : (RelPt × RelPt) × RelPt) : ℕ :=
  Nat.pair (Nat.pair (encRelPt e.1.1) (encRelPt e.1.2)) (encRelPt e.2)

private def decEntry (n : ℕ) : Option ((RelPt × RelPt) × RelPt) :=
  let p := Nat.unpair n
  let q := Nat.unpair p.1
  match decRelPt q.1, decRelPt q.2, decRelPt p.2 with
  | some a, some b, some w => some ((a, b), w)
  | _, _, _ => none

private lemma decEntry_enc (e : (RelPt × RelPt) × RelPt) : decEntry (encEntry e) = some e := by
  rcases e with ⟨⟨a, b⟩, w⟩
  simp [encEntry, decEntry, Nat.unpair_pair, decRelPt_enc]

private def encRelCode (c : RelCode) : ℕ :=
  Nat.pair (encList id c.1) (Nat.pair c.2.1 (encList encEntry c.2.2))

private def decRelCode (n : ℕ) : Option RelCode :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  match decList some p.1 p.1, decList decEntry q.2 q.2 with
  | some L, some tbl => some (L, q.1, tbl)
  | _, _ => none

private lemma decRelCode_enc (c : RelCode) : decRelCode (encRelCode c) = some c := by
  rcases c with ⟨L, m, tbl⟩
  simp [encRelCode, decRelCode, Nat.unpair_pair,
    decList_encList (f := id) (g := some) (fun _ => rfl) L _ le_rfl,
    decList_encList decEntry_enc tbl _ le_rfl]

private def lookupRel (tbl : List ((RelPt × RelPt) × RelPt)) (u v : RelPt) : Option RelPt :=
  match tbl with
  | [] => none
  | ((a, b), w) :: rest => if a = u ∧ b = v then some w else lookupRel rest u v

private lemma lookupRel_of_fn (S : Finset RelPt) (fn : RelPt → RelPt → Option RelPt) :
    ∃ tbl : List ((RelPt × RelPt) × RelPt),
      ∀ u ∈ S, ∀ v ∈ S, lookupRel tbl u v = fn u v := by
  let build : List (RelPt × RelPt) → List ((RelPt × RelPt) × RelPt) := fun L =>
    L.filterMap (fun p => (fn p.1 p.2).map (fun w => (p, w)))
  have hmiss : ∀ (p : RelPt × RelPt) (M : List (RelPt × RelPt)),
      p ∉ M → lookupRel (build M) p.1 p.2 = none := by
    intro p M hpM
    induction M with
    | nil => rfl
    | cons q M' ih =>
      have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := by
        rintro ⟨h1, h2⟩; exact hpM (Prod.ext h1 h2 ▸ List.mem_cons_self)
      have hpM' : p ∉ M' := fun h => hpM (List.mem_cons_of_mem _ h)
      show lookupRel (List.filterMap _ (q :: M')) p.1 p.2 = none
      rw [List.filterMap_cons]
      cases fn q.1 q.2 with
      | none => exact ih hpM'
      | some w => simp only [Option.map_some, lookupRel, hne, ↓reduceIte]; exact ih hpM'
  have hbuild : ∀ L : List (RelPt × RelPt), L.Nodup →
      ∀ u v, (u, v) ∈ L → lookupRel (build L) u v = fn u v := by
    intro L hnd
    induction L with
    | nil => intro _ _ h; exact absurd h List.not_mem_nil
    | cons p rest ih =>
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      intro u v huv
      show lookupRel (List.filterMap _ (p :: rest)) u v = fn u v
      rw [List.filterMap_cons]
      rcases List.mem_cons.mp huv with heq | hmem
      · subst heq
        cases hfp : fn u v with
        | none => exact hmiss (u, v) rest hnot
        | some w => simp [lookupRel]
      · have hne : ¬ (p.1 = u ∧ p.2 = v) := by
          rintro ⟨rfl, rfl⟩; exact hnot hmem
        cases fn p.1 p.2 with
        | none => exact ih hnd' u v hmem
        | some w =>
          simp only [Option.map_some, lookupRel, hne, ↓reduceIte]
          exact ih hnd' u v hmem
  exact ⟨build (S ×ˢ S).toList, fun u hu v hv =>
    hbuild _ (nodup_toList _) u v (mem_toList.mpr (mem_product.mpr ⟨hu, hv⟩))⟩

private structure Stage where
  size : ℕ
  fn : ℕ → ℕ → Option ℕ

private def relDom (D : Finset ℕ) (m : ℕ) : Finset RelPt :=
  D.image Sum.inl ∪ (range m).image Sum.inr

private def evalRel (N : ℕ) : RelPt → ℕ
  | Sum.inl d => d
  | Sum.inr t => N + t

private def toRel (D : Finset ℕ) (N m u : ℕ) : Option RelPt :=
  if u ∈ D then some (Sum.inl u)
  else if N ≤ u ∧ u < N + m then some (Sum.inr (u - N))
  else none

private def ValidRel (st : Stage) (c : RelCode) : Prop :=
  let D : Finset ℕ := c.1.toFinset
  let m := c.2.1
  let tbl := c.2.2
  let S := relDom D m
  (∀ d ∈ D, d < st.size) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ w, lookupRel tbl a b = some w → w ∈ S) ∧
  (∀ x ∈ D, ∀ y ∈ D, (lookupRel tbl (Sum.inl x) (Sum.inl y)).map (evalRel st.size) = st.fn x y)

private noncomputable def nextStage (k : ℕ) (st : Stage) : Stage :=
  match decRelCode (Nat.unpair k).1 with
  | some c =>
      if ValidRel st c then
        let D : Finset ℕ := c.1.toFinset
        let m := c.2.1
        let tbl := c.2.2
        { size := st.size + m + 1
          fn := fun u v =>
            if u < st.size ∧ v < st.size then st.fn u v
            else match toRel D st.size m u, toRel D st.size m v with
              | some a, some b => (lookupRel tbl a b).map (evalRel st.size)
              | _, _ => none }
      else { size := st.size + 1, fn := st.fn }
  | none => { size := st.size + 1, fn := st.fn }

private noncomputable def stageAt : ℕ → Stage
  | 0 => { size := 0, fn := fun _ _ => none }
  | k + 1 => nextStage k (stageAt k)

private lemma stageAt_size_lt (k : ℕ) : (stageAt k).size < (stageAt (k + 1)).size := by
  simp only [stageAt, nextStage]
  cases decRelCode (Nat.unpair k).1 with
  | none => simp
  | some c =>
    by_cases h : ValidRel (stageAt k) c
    · simp [h]; omega
    · simp [h]

private lemma stageAt_size_ge (k : ℕ) : k ≤ (stageAt k).size := by
  induction k with
  | zero => simp [stageAt]
  | succ k ih => have := stageAt_size_lt k; omega

private lemma stageAt_size_mono {j k : ℕ} (h : j ≤ k) :
    (stageAt j).size ≤ (stageAt k).size := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (stageAt_size_lt m).le

private lemma toRel_mem_and_lt {D : Finset ℕ} {N m u : ℕ} (hD : ∀ d ∈ D, d < N) {a : RelPt}
    (h : toRel D N m u = some a) : a ∈ relDom D m ∧ u < N + m + 1 := by
  unfold toRel at h
  by_cases huD : u ∈ D
  · simp only [huD, ↓reduceIte, Option.some.injEq] at h
    subst h
    have := hD u huD
    exact ⟨mem_union_left _ (mem_image_of_mem _ huD), by omega⟩
  · simp only [huD, ↓reduceIte] at h
    by_cases hI : N ≤ u ∧ u < N + m
    · simp only [hI, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨mem_union_right _ (mem_image.mpr ⟨u - N, mem_range.mpr (by omega), rfl⟩), by omega⟩
    · simp [hI] at h

private lemma evalRel_lt {D : Finset ℕ} {N m : ℕ} (hD : ∀ d ∈ D, d < N) {w : RelPt}
    (hw : w ∈ relDom D m) : evalRel N w < N + m + 1 := by
  rcases mem_union.mp hw with h1 | h2
  · obtain ⟨d, hd, rfl⟩ := mem_image.mp h1
    have := hD d hd; simp [evalRel]; omega
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp h2
    have := mem_range.mp ht; simp [evalRel]; omega

private lemma toRel_evalRel {D : Finset ℕ} {N m : ℕ} (hD : ∀ d ∈ D, d < N) {a : RelPt}
    (ha : a ∈ relDom D m) : toRel D N m (evalRel N a) = some a := by
  rcases mem_union.mp ha with h1 | h2
  · obtain ⟨d, hd, rfl⟩ := mem_image.mp h1
    simp [evalRel, toRel, hd]
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp h2
    have htm : t < m := mem_range.mp ht
    have hnot : N + t ∉ D := fun h => by have := hD _ h; omega
    have hge : N ≤ N + t := Nat.le_add_right N t
    have hlt : N + t < N + m := Nat.add_lt_add_left htm N
    simp [evalRel, toRel, hnot, hge, hlt]

private lemma stageAt_wellFormed (k : ℕ) :
    ∀ u v w, (stageAt k).fn u v = some w →
      u < (stageAt k).size ∧ v < (stageAt k).size ∧ w < (stageAt k).size := by
  induction k with
  | zero => simp [stageAt]
  | succ k ih =>
    intro u v w hw
    simp only [stageAt, nextStage] at hw ⊢
    cases hd : decRelCode (Nat.unpair k).1 with
    | none =>
      simp only [hd] at hw ⊢
      obtain ⟨hu, hv, hw'⟩ := ih u v w hw
      exact ⟨by omega, by omega, by omega⟩
    | some c =>
      simp only [hd] at hw ⊢
      by_cases hvc : ValidRel (stageAt k) c
      · simp only [hvc, ↓reduceIte] at hw ⊢
        by_cases hlt : u < (stageAt k).size ∧ v < (stageAt k).size
        · simp only [hlt, and_self, ↓reduceIte] at hw
          obtain ⟨_, _, hw'⟩ := ih u v w hw
          exact ⟨by omega, by omega, by omega⟩
        · simp only [hlt, ↓reduceIte] at hw
          cases ha : toRel c.1.toFinset (stageAt k).size c.2.1 u with
          | none => simp [ha] at hw
          | some a =>
            cases hb : toRel c.1.toFinset (stageAt k).size c.2.1 v with
            | none => simp [ha, hb] at hw
            | some b =>
              simp only [ha, hb, Option.map_eq_some_iff] at hw
              obtain ⟨r, hr, rfl⟩ := hw
              obtain ⟨haS, hult⟩ := toRel_mem_and_lt hvc.1 ha
              obtain ⟨hbS, hvlt⟩ := toRel_mem_and_lt hvc.1 hb
              exact ⟨hult, hvlt, evalRel_lt hvc.1 (hvc.2.1 a haS b hbS r hr)⟩
      · simp only [hvc, ↓reduceIte] at hw ⊢
        obtain ⟨hu, hv, hw'⟩ := ih u v w hw
        exact ⟨by omega, by omega, by omega⟩

private lemma stageAt_agree {j k : ℕ} (hjk : j ≤ k) {u v : ℕ}
    (hu : u < (stageAt j).size) (hv : v < (stageAt j).size) :
    (stageAt k).fn u v = (stageAt j).fn u v := by
  induction hjk with
  | refl => rfl
  | @step m hjm ih =>
    have hum : u < (stageAt m).size := lt_of_lt_of_le hu (stageAt_size_mono hjm)
    have hvm : v < (stageAt m).size := lt_of_lt_of_le hv (stageAt_size_mono hjm)
    rw [← ih]
    simp only [stageAt, nextStage]
    cases decRelCode (Nat.unpair m).1 with
    | none => rfl
    | some c => by_cases h : ValidRel (stageAt m) c <;> simp [h, hum, hvm]

private noncomputable def pfun (u v : ℕ) : Option ℕ :=
  (stageAt (max u v + 1)).fn u v

private lemma pfun_eq_stageAt {k u v : ℕ} (hu : u < (stageAt k).size)
    (hv : v < (stageAt k).size) : pfun u v = (stageAt k).fn u v := by
  dsimp only [pfun]
  set j := max u v + 1
  have hju : u < (stageAt j).size := lt_of_lt_of_le (by omega) (stageAt_size_ge j)
  have hjv : v < (stageAt j).size := lt_of_lt_of_le (by omega) (stageAt_size_ge j)
  rcases le_total j k with h | h
  · exact (stageAt_agree h hju hjv).symm
  · exact stageAt_agree h hu hv

private def PClosed (B : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z, pfun x y = some z → z ∈ B

private lemma pclosed_empty : PClosed ∅ :=
  fun x hx => absurd hx (notMem_empty x)

private lemma pclosed_inter {B₁ B₂ : Finset ℕ} (h₁ : PClosed B₁) (h₂ : PClosed B₂) :
    PClosed (B₁ ∩ B₂) := by
  intro x hx y hy z hz
  rw [mem_inter] at hx hy ⊢
  exact ⟨h₁ x hx.1 y hy.1 z hz, h₂ x hx.2 y hy.2 z hz⟩

private lemma pclosed_range_stage (k : ℕ) : PClosed (range (stageAt k).size) := by
  intro x hx y hy z hz
  rw [mem_range] at hx hy ⊢
  rw [pfun_eq_stageAt hx hy] at hz
  exact (stageAt_wellFormed k x y z hz).2.2

private noncomputable def pcl (S : Finset ℕ) : Finset ℕ :=
  let R := range (stageAt (S.sup id + 1)).size
  R.filter (fun x => ∀ B : Finset ℕ, S ⊆ B → B ⊆ R → PClosed B → x ∈ B)

private lemma subset_pcl (S : Finset ℕ) : S ⊆ pcl S := by
  intro x hx
  simp only [pcl, mem_filter, mem_range]
  have h1 : x ≤ S.sup id := le_sup (f := id) hx
  exact ⟨lt_of_lt_of_le (by omega) (stageAt_size_ge (S.sup id + 1)), fun B hSB _ _ => hSB hx⟩

private lemma pcl_closed (S : Finset ℕ) : PClosed (pcl S) := by
  intro x hx y hy z hz
  simp only [pcl, mem_filter] at hx hy ⊢
  exact ⟨pclosed_range_stage _ x hx.1 y hy.1 z hz,
    fun B hSB hBR hB => hB x (hx.2 B hSB hBR hB) y (hy.2 B hSB hBR hB) z hz⟩

private lemma pcl_minimal {S B : Finset ℕ} (hSB : S ⊆ B) (hB : PClosed B) : pcl S ⊆ B := by
  intro x hx
  simp only [pcl, mem_filter] at hx
  have hSR : S ⊆ range (stageAt (S.sup id + 1)).size := fun u hu => mem_range.mpr <|
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hu)) (stageAt_size_ge _)
  exact (mem_inter.mp (hx.2 _ (subset_inter hSB hSR) inter_subset_right
    (pclosed_inter hB (pclosed_range_stage _)))).1

private lemma pcl_mono {S T : Finset ℕ} (h : S ⊆ T) : pcl S ⊆ pcl T :=
  pcl_minimal (h.trans (subset_pcl T)) (pcl_closed T)

private lemma pcl_eq_of_closed {B : Finset ℕ} (hB : PClosed B) : pcl B = B :=
  Subset.antisymm (pcl_minimal Subset.rfl hB) (subset_pcl B)

private noncomputable def pfunOn (D : Finset ℕ) (hD : PClosed D) (x y : D) : Option D :=
  match h : pfun x.1 y.1 with
  | none => none
  | some z => some ⟨z, hD x.1 x.2 y.1 y.2 z h⟩

private lemma pfunOn_map (D : Finset ℕ) (hD : PClosed D) (x y : D) :
    (pfunOn D hD x y).map Subtype.val = pfun x.1 y.1 := by
  unfold pfunOn
  split <;> simp_all

private lemma pfunOn_of_none (D : Finset ℕ) (hD : PClosed D) (x y : D)
    (h : pfun x.1 y.1 = none) : pfunOn D hD x y = none := by
  unfold pfunOn; split
  · rfl
  · next z hz => rw [h] at hz; cases hz

private lemma pfunOn_of_some (D : Finset ℕ) (hD : PClosed D) (x y : D) {z : ℕ}
    (h : pfun x.1 y.1 = some z) :
    pfunOn D hD x y = some ⟨z, hD x.1 x.2 y.1 y.2 z h⟩ := by
  unfold pfunOn; split
  · next hn => rw [h] at hn; cases hn
  · next z' hz' =>
    have : z' = z := Option.some.inj (hz'.symm.trans h)
    subst this; rfl

/-- One-shot closed extension property of `(ℕ, pfun)` over `Fin m`. -/
private lemma pfun_rich_fin (D : Finset ℕ) (hD : PClosed D) (M m : ℕ)
    (ext : (D ⊕ Fin m) → (D ⊕ Fin m) → Option (D ⊕ Fin m))
    (hext : ∀ x y : D, ext (Sum.inl x) (Sum.inl y) = (pfunOn D hD x y).map Sum.inl) :
    ∃ ι : Fin m ↪ ℕ, (∀ t, M ≤ ι t) ∧ (∀ t, ι t ∉ D) ∧
      PClosed (D ∪ univ.image ι) ∧
      (∀ a b : D ⊕ Fin m,
        pfun (Sum.elim Subtype.val ι a) (Sum.elim Subtype.val ι b) =
          (ext a b).map (Sum.elim Subtype.val ι)) := by
  let toDom : RelPt → Option (D ⊕ Fin m)
    | Sum.inl d => if h : d ∈ D then some (Sum.inl ⟨d, h⟩) else none
    | Sum.inr t => if h : t < m then some (Sum.inr ⟨t, h⟩) else none
  let fromDom : D ⊕ Fin m → RelPt
    | Sum.inl x => Sum.inl x.1
    | Sum.inr t => Sum.inr t.1
  let fn : RelPt → RelPt → Option RelPt := fun a b =>
    match toDom a, toDom b with
    | some a', some b' => (ext a' b').map fromDom
    | _, _ => none
  obtain ⟨tbl, htbl⟩ := lookupRel_of_fn (relDom D m) fn
  let c : RelCode := (D.toList, m, tbl)
  have hcD : c.1.toFinset = D := by ext x; simp [c]
  let ℓ := max M (D.sup id + 1)
  let k := Nat.pair (encRelCode c) ℓ
  have hℓk : ℓ ≤ k := Nat.right_le_pair _ _
  have hkN : k ≤ (stageAt k).size := stageAt_size_ge k
  set N := (stageAt k).size
  have hMN : M ≤ N := (le_max_left _ _).trans (hℓk.trans hkN)
  have hDN : ∀ d ∈ D, d < N := fun d hd => by
    have h1 : d ≤ D.sup id := le_sup (f := id) hd
    have h2 : D.sup id + 1 ≤ ℓ := le_max_right _ _
    omega
  let ι : Fin m ↪ ℕ := ⟨fun t => N + t.1, fun s t h => Fin.ext (Nat.add_left_cancel h)⟩
  have hfromMem : ∀ z : D ⊕ Fin m, fromDom z ∈ relDom D m := by
    rintro (⟨d, hd⟩ | ⟨t, ht⟩)
    · exact mem_union_left _ (mem_image_of_mem _ hd)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ht))
  have htoFrom : ∀ z : D ⊕ Fin m, toDom (fromDom z) = some z := by
    rintro (⟨d, hd⟩ | ⟨t, ht⟩)
    · simp [fromDom, toDom, hd]
    · simp [fromDom, toDom, ht]
  have hevalFrom : ∀ z : D ⊕ Fin m, evalRel N (fromDom z) = Sum.elim Subtype.val ι z := by
    rintro (⟨d, hd⟩ | ⟨t, ht⟩) <;> rfl
  have hvalid : ValidRel (stageAt k) c := by
    dsimp only [ValidRel]; rw [hcD]
    refine ⟨hDN, ?_, ?_⟩
    · intro a ha b hb w hw
      rw [htbl a ha b hb] at hw
      dsimp only [fn] at hw
      cases h1 : toDom a with
      | none => simp [h1] at hw
      | some a' =>
        cases h2 : toDom b with
        | none => simp [h1, h2] at hw
        | some b' =>
          simp only [h1, h2, Option.map_eq_some_iff] at hw
          obtain ⟨z, _, rfl⟩ := hw
          exact hfromMem z
    · intro x hx y hy
      have hxS : (Sum.inl x : RelPt) ∈ relDom D m := mem_union_left _ (mem_image_of_mem _ hx)
      have hyS : (Sum.inl y : RelPt) ∈ relDom D m := mem_union_left _ (mem_image_of_mem _ hy)
      rw [htbl _ hxS _ hyS, ← pfun_eq_stageAt (hDN x hx) (hDN y hy)]
      simp only [fn, toDom, hx, hy, ↓reduceDIte, hext, Option.map_map]
      simpa [Function.comp_def, fromDom, evalRel] using pfunOn_map D hD ⟨x, hx⟩ ⟨y, hy⟩
  have hdec : decRelCode (Nat.unpair k).1 = some c := by
    rw [Nat.unpair_pair, decRelCode_enc]
  have hstep : stageAt (k + 1) =
      { size := N + m + 1
        fn := fun u v =>
          if u < N ∧ v < N then (stageAt k).fn u v
          else match toRel D N m u, toRel D N m v with
            | some a, some b => (lookupRel tbl a b).map (evalRel N)
            | _, _ => none } := by
    simp only [stageAt, nextStage, hdec, hvalid, ↓reduceIte, hcD]; rfl
  have hlt1 : ∀ a : D ⊕ Fin m, Sum.elim Subtype.val ι a < (stageAt (k + 1)).size := by
    rw [hstep]; dsimp only
    rintro (⟨d, hd⟩ | ⟨t, ht⟩)
    · show d < N + m + 1; have := hDN d hd; omega
    · show N + t < N + m + 1; omega
  have hpf : ∀ a b : D ⊕ Fin m,
      pfun (Sum.elim Subtype.val ι a) (Sum.elim Subtype.val ι b) =
        (ext a b).map (Sum.elim Subtype.val ι) := by
    intro a b
    rw [pfun_eq_stageAt (hlt1 a) (hlt1 b), hstep]
    dsimp only
    by_cases hlt : Sum.elim Subtype.val ι a < N ∧ Sum.elim Subtype.val ι b < N
    · rcases a with x | t
      · rcases b with y | s
        · simp only [hlt, and_self, ↓reduceIte, ← pfun_eq_stageAt hlt.1 hlt.2, hext,
            Option.map_map]
          exact (pfunOn_map D hD x y).symm
        · exfalso; have : N + s.1 < N := hlt.2; omega
      · exfalso; have : N + t.1 < N := hlt.1; omega
    · simp only [hlt, ↓reduceIte]
      have hea := toRel_evalRel (m := m) hDN (hfromMem a)
      have heb := toRel_evalRel (m := m) hDN (hfromMem b)
      rw [hevalFrom a] at hea; rw [hevalFrom b] at heb
      rw [hea, heb]; dsimp only
      rw [htbl _ (hfromMem a) _ (hfromMem b)]
      simp only [fn, htoFrom a, htoFrom b, Option.map_map]
      congr 1; funext z; exact hevalFrom z
  refine ⟨ι, fun t => show M ≤ N + t.1 by omega,
    fun t (h : N + t.1 ∈ D) => by have := hDN _ h; omega, ?_, hpf⟩
  intro u hu v hv z hz
  have htoSum : ∀ w ∈ D ∪ univ.image ι, ∃ a : D ⊕ Fin m, Sum.elim Subtype.val ι a = w := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · exact ⟨Sum.inl ⟨w, h1⟩, rfl⟩
    · obtain ⟨t, _, rfl⟩ := mem_image.mp h2
      exact ⟨Sum.inr t, rfl⟩
  obtain ⟨a, rfl⟩ := htoSum u hu
  obtain ⟨b, rfl⟩ := htoSum v hv
  rw [hpf a b, Option.map_eq_some_iff] at hz
  obtain ⟨r, _, rfl⟩ := hz
  rcases r with ⟨d, hd⟩ | t
  · exact mem_union_left _ hd
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ t))

/-- Polymorphic finite-type wrapper around `pfun_rich_fin`. -/
private lemma pfun_rich {τ : Type} [Fintype τ] (D : Finset ℕ) (hD : PClosed D)
    (ext : (D ⊕ τ) → (D ⊕ τ) → Option (D ⊕ τ))
    (hext : ∀ x y : D, ext (Sum.inl x) (Sum.inl y) = (pfunOn D hD x y).map Sum.inl) :
    ∃ ι : τ ↪ ℕ, (∀ t, ι t ∉ D) ∧
      PClosed (D ∪ univ.image ι) ∧
      (∀ a b : D ⊕ τ,
        pfun (Sum.elim Subtype.val ι a) (Sum.elim Subtype.val ι b) =
          (ext a b).map (Sum.elim Subtype.val ι)) := by
  let e : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
  let se : (D ⊕ τ) ≃ (D ⊕ Fin (Fintype.card τ)) := Equiv.sumCongr (Equiv.refl D) e
  let ext' : (D ⊕ Fin (Fintype.card τ)) → (D ⊕ Fin (Fintype.card τ)) →
      Option (D ⊕ Fin (Fintype.card τ)) :=
    fun a b => (ext (se.symm a) (se.symm b)).map se
  have hext' : ∀ x y : D, ext' (Sum.inl x) (Sum.inl y) = (pfunOn D hD x y).map Sum.inl := by
    intro x y
    simp only [ext', se, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, hext, Option.map_map]
    rfl
  obtain ⟨ι', _, hdisj, hcl, hpf⟩ := pfun_rich_fin D hD 0 (Fintype.card τ) ext' hext'
  let ι : τ ↪ ℕ := e.toEmbedding.trans ι'
  have himg : univ.image ι = univ.image ι' := by
    ext x; simp only [mem_image, mem_univ, true_and, ι, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨e t, ht⟩, fun ⟨s, hs⟩ => ⟨e.symm s, by simpa using hs⟩⟩
  refine ⟨ι, fun t => hdisj (e t), himg ▸ hcl, fun a b => ?_⟩
  have hval : ∀ z : D ⊕ τ, Sum.elim Subtype.val ι' (se z) = Sum.elim Subtype.val ι z := by
    rintro (x | t) <;> rfl
  rw [← hval a, ← hval b, hpf (se a) (se b)]
  simp only [ext', Equiv.symm_apply_apply, Option.map_map]
  congr 1; funext z; exact hval z

/-- Partial `pfun`-isomorphism between two finite `PClosed` sets. -/
private structure PIso where
  dom : Finset ℕ
  cod : Finset ℕ
  dom_cl : PClosed dom
  cod_cl : PClosed cod
  toEquiv : dom ≃ cod
  map_pfun : ∀ x y : dom,
    pfun (toEquiv x).1 (toEquiv y).1 = (pfun x.1 y.1).map (fun z =>
      if h : z ∈ dom then (toEquiv ⟨z, h⟩).1 else 0)

private def PIso.symm (π : PIso) : PIso where
  dom := π.cod
  cod := π.dom
  dom_cl := π.cod_cl
  cod_cl := π.dom_cl
  toEquiv := π.toEquiv.symm
  map_pfun := by
    intro x y
    have h0 := π.map_pfun (π.toEquiv.symm x) (π.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h0
    cases hpf : pfun (π.toEquiv.symm x).1 (π.toEquiv.symm y).1 with
    | none => rw [hpf] at h0; simp [h0]
    | some z =>
      have hz : z ∈ π.dom := π.dom_cl _ (π.toEquiv.symm x).2 _ (π.toEquiv.symm y).2 z hpf
      rw [hpf] at h0
      simp only [Option.map_some, hz, ↓reduceDIte] at h0
      rw [h0]
      simp [(π.toEquiv ⟨z, hz⟩).2]

private def PIsoExt (π π' : PIso) : Prop :=
  ∃ (hd : π.dom ⊆ π'.dom) (_ : π.cod ⊆ π'.cod),
    ∀ x : π.dom, (π'.toEquiv ⟨x.1, hd x.2⟩).1 = (π.toEquiv x).1

private lemma piso_ext_refl (π : PIso) : PIsoExt π π :=
  ⟨Subset.rfl, Subset.rfl, fun _ => rfl⟩

private lemma piso_ext_trans {π₁ π₂ π₃ : PIso} (h₁ : PIsoExt π₁ π₂) (h₂ : PIsoExt π₂ π₃) :
    PIsoExt π₁ π₃ := by
  obtain ⟨hd₁, hc₁, he₁⟩ := h₁
  obtain ⟨hd₂, hc₂, he₂⟩ := h₂
  exact ⟨hd₁.trans hd₂, hc₁.trans hc₂, fun x => (he₂ ⟨x.1, hd₁ x.2⟩).trans (he₁ x)⟩

private lemma piso_ext_symm {π π' : PIso} (h : PIsoExt π π') : PIsoExt π.symm π'.symm := by
  obtain ⟨hd, hc, he⟩ := h
  refine ⟨hc, hd, fun y => ?_⟩
  let x : π.dom := π.toEquiv.symm y
  have h1 : π'.toEquiv ⟨x.1, hd x.2⟩ = ⟨y.1, hc y.2⟩ := by
    apply Subtype.ext
    rw [he x]; exact congrArg Subtype.val (π.toEquiv.apply_symm_apply y)
  have h2 : (π'.toEquiv.symm ⟨y.1, hc y.2⟩).1 = x.1 := by
    rw [← h1, π'.toEquiv.symm_apply_apply]
  exact h2

/-- Forward back-and-forth step: extend `π` so that `a ∈ π'.dom`. -/
private lemma piso_step_dom (π : PIso) (a : ℕ) : ∃ π' : PIso, PIsoExt π π' ∧ a ∈ π'.dom := by
  let A' := pcl (π.dom ∪ {a})
  have hsub : π.dom ⊆ A' := (subset_union_left).trans (subset_pcl _)
  have haA' : a ∈ A' := subset_pcl _ (mem_union_right _ (mem_singleton_self a))
  have hA' : PClosed A' := pcl_closed _
  let R := A' \ π.dom
  let pull : (π.cod ⊕ R) → A'
    | Sum.inl y => ⟨(π.toEquiv.symm y).1, hsub (π.toEquiv.symm y).2⟩
    | Sum.inr r => ⟨r.1, (mem_sdiff.mp r.2).1⟩
  let push : A' → (π.cod ⊕ R) := fun u =>
    if hu : u.1 ∈ π.dom then Sum.inl (π.toEquiv ⟨u.1, hu⟩)
    else Sum.inr ⟨u.1, mem_sdiff.mpr ⟨u.2, hu⟩⟩
  have hpush_pull : ∀ s : π.cod ⊕ R, push (pull s) = s := by
    rintro (y | ⟨r, hr⟩)
    · simp [pull, push, (π.toEquiv.symm y).2]
    · have hnot : r ∉ π.dom := (mem_sdiff.mp hr).2
      simp [pull, push, hnot]
  have hpull_push : ∀ u : A', pull (push u) = u := by
    intro u
    by_cases hu : u.1 ∈ π.dom <;> simp [push, pull, hu]
  let ext : (π.cod ⊕ R) → (π.cod ⊕ R) → Option (π.cod ⊕ R) := fun s t =>
    (pfunOn A' hA' (pull s) (pull t)).map push
  have hext : ∀ x y : π.cod,
      ext (Sum.inl x) (Sum.inl y) = (pfunOn π.cod π.cod_cl x y).map Sum.inl := by
    intro x y
    let x₀ := π.toEquiv.symm x
    let y₀ := π.toEquiv.symm y
    have hmap := π.map_pfun x₀ y₀
    have hx₀ : π.toEquiv x₀ = x := π.toEquiv.apply_symm_apply x
    have hy₀ : π.toEquiv y₀ = y := π.toEquiv.apply_symm_apply y
    rw [hx₀, hy₀] at hmap
    dsimp only [ext, pull]
    cases hpf0 : pfun x₀.1 y₀.1 with
    | none =>
      have hpf1 : pfun x.1 y.1 = none := by rw [hmap, hpf0]; rfl
      rw [pfunOn_of_none A' hA' ⟨x₀.1, hsub x₀.2⟩ ⟨y₀.1, hsub y₀.2⟩ hpf0,
        pfunOn_of_none π.cod π.cod_cl x y hpf1]; rfl
    | some z =>
      have hz : z ∈ π.dom := π.dom_cl _ x₀.2 _ y₀.2 z hpf0
      have hpf1 : pfun x.1 y.1 = some (π.toEquiv ⟨z, hz⟩).1 := by
        rw [hmap, hpf0]; simp [hz]
      rw [pfunOn_of_some A' hA' ⟨x₀.1, hsub x₀.2⟩ ⟨y₀.1, hsub y₀.2⟩ hpf0,
        pfunOn_of_some π.cod π.cod_cl x y hpf1]
      simp [push, hz]
  obtain ⟨ι, hdisj, hBcl, hpf⟩ := pfun_rich π.cod π.cod_cl ext hext
  let B' := π.cod ∪ univ.image ι
  have hBsub : π.cod ⊆ B' := subset_union_left
  let fwd : A' → B' := fun u =>
    match push u with
    | Sum.inl y => ⟨y.1, mem_union_left _ y.2⟩
    | Sum.inr r => ⟨ι r, mem_union_right _ (mem_image_of_mem _ (mem_univ r))⟩
  have hfwd_val : ∀ u : A', (fwd u).1 = Sum.elim Subtype.val ι (push u) := by
    intro u; dsimp only [fwd]; cases push u <;> rfl
  let bwd : B' → A' := fun v =>
    if hv : v.1 ∈ π.cod then pull (Sum.inl ⟨v.1, hv⟩)
    else
      have himg : v.1 ∈ univ.image ι := by
        rcases mem_union.mp v.2 with h1 | h2
        · exact absurd h1 hv
        · exact h2
      pull (Sum.inr (choose (mem_image.mp himg)))
  have hleft : Function.LeftInverse bwd fwd := by
    intro u
    dsimp only [bwd]
    cases hp : push u with
    | inl y =>
      have hv : (fwd u).1 = y.1 := by rw [hfwd_val, hp]; rfl
      have hmem : (fwd u).1 ∈ π.cod := hv ▸ y.2
      simp only [hmem, ↓reduceDIte]
      have : (⟨(fwd u).1, hmem⟩ : π.cod) = y := Subtype.ext hv
      rw [this, ← hp, hpull_push]
    | inr r =>
      have hv : (fwd u).1 = ι r := by rw [hfwd_val, hp]; rfl
      have hnot : (fwd u).1 ∉ π.cod := hv ▸ hdisj r
      simp only [hnot, ↓reduceDIte]
      have himg : (fwd u).1 ∈ univ.image ι := hv ▸ mem_image_of_mem _ (mem_univ r)
      have hch := (choose_spec (mem_image.mp himg)).2
      have hr : choose (mem_image.mp himg) = r := ι.injective (hch.trans hv)
      rw [hr, ← hp, hpull_push]
  have hright : Function.RightInverse bwd fwd := by
    intro v
    apply Subtype.ext
    rw [hfwd_val]
    dsimp only [bwd]
    by_cases hv : v.1 ∈ π.cod
    · simp [hv, hpush_pull]
    · simp only [hv, ↓reduceDIte, hpush_pull, Sum.elim_inr]
      have himg : v.1 ∈ univ.image ι := by
        rcases mem_union.mp v.2 with h1 | h2
        · exact absurd h1 hv
        · exact h2
      exact (choose_spec (mem_image.mp himg)).2
  let π' : PIso :=
    { dom := A'
      cod := B'
      dom_cl := hA'
      cod_cl := hBcl
      toEquiv := ⟨fwd, bwd, hleft, hright⟩
      map_pfun := by
        intro u v
        show pfun (fwd u).1 (fwd v).1 = _
        rw [hfwd_val u, hfwd_val v, hpf (push u) (push v)]
        simp only [ext, hpull_push, Option.map_map]
        cases hpfu : pfun u.1 v.1 with
        | none => rw [pfunOn_of_none A' hA' u v hpfu]; rfl
        | some z =>
          have hz : z ∈ A' := hA' u.1 u.2 v.1 v.2 z hpfu
          rw [pfunOn_of_some A' hA' u v hpfu]
          simp [hz, hfwd_val ⟨z, hz⟩] }
  refine ⟨π', ⟨hsub, hBsub, fun x => ?_⟩, haA'⟩
  show (fwd ⟨x.1, hsub x.2⟩).1 = (π.toEquiv x).1
  rw [hfwd_val]; simp [push, x.2]

/-- Automorphism group `G = Aut(ℕ, pfun)` of the universal binary Option-operation. -/
private def IsPAut (g : Equiv.Perm ℕ) : Prop :=
  ∀ u v : ℕ, pfun (g u) (g v) = (pfun u v).map g

private abbrev PAut := { g : Equiv.Perm ℕ // IsPAut g }

private def pautOne : PAut := ⟨Equiv.refl ℕ, fun u v => by simp⟩

private def pautMul (g h : PAut) : PAut :=
  ⟨h.1.trans g.1, fun u v => by
    show pfun (g.1 (h.1 u)) (g.1 (h.1 v)) = (pfun u v).map (h.1.trans g.1)
    rw [g.2, h.2, Option.map_map]; rfl⟩

private def pautInv (g : PAut) : PAut :=
  ⟨g.1.symm, fun u v => by
    have h0 := g.2 (g.1.symm u) (g.1.symm v)
    simp only [Equiv.apply_symm_apply] at h0
    cases hpf : pfun (g.1.symm u) (g.1.symm v) with
    | none => rw [hpf] at h0; simp [h0]
    | some z => rw [hpf] at h0; simp [h0]⟩

private lemma paut_mul_one (g : PAut) : pautMul g pautOne = g :=
  Subtype.ext (Equiv.ext fun _ => rfl)
private lemma paut_one_mul (g : PAut) : pautMul pautOne g = g :=
  Subtype.ext (Equiv.ext fun _ => rfl)
private lemma paut_mul_assoc (f g h : PAut) :
    pautMul (pautMul f g) h = pautMul f (pautMul g h) := Subtype.ext (Equiv.ext fun _ => rfl)
private lemma paut_inv_mul (g : PAut) : pautMul (pautInv g) g = pautOne :=
  Subtype.ext (Equiv.ext fun x => g.1.symm_apply_apply x)
private lemma paut_mul_inv (g : PAut) : pautMul g (pautInv g) = pautOne :=
  Subtype.ext (Equiv.ext fun x => g.1.apply_symm_apply x)

private def FixG (B : Finset ℕ) : Set PAut :=
  { g | ∀ b ∈ B, g.1 b = b }

private lemma fixG_one (B : Finset ℕ) : pautOne ∈ FixG B := fun _ _ => rfl

private lemma fixG_mul {B : Finset ℕ} {g h : PAut} (hg : g ∈ FixG B) (hh : h ∈ FixG B) :
    pautMul g h ∈ FixG B := fun b hb => by show g.1 (h.1 b) = b; rw [hh b hb, hg b hb]

private lemma fixG_inv {B : Finset ℕ} {g : PAut} (hg : g ∈ FixG B) : pautInv g ∈ FixG B :=
  fun b hb => g.1.injective (by show g.1 (g.1.symm b) = g.1 b; rw [g.1.apply_symm_apply, hg b hb])

private lemma fixG_anti {B₁ B₂ : Finset ℕ} (h : B₁ ⊆ B₂) {g : PAut} (hg : g ∈ FixG B₂) :
    g ∈ FixG B₁ := fun b hb => hg b (h hb)

private lemma fixG_pcl {B : Finset ℕ} {g : PAut} (hg : g ∈ FixG B) : g ∈ FixG (pcl B) := by
  let F := (pcl B).filter (fun x => g.1 x = x)
  have hBF : B ⊆ F := fun b hb => mem_filter.mpr ⟨subset_pcl B hb, hg b hb⟩
  have hFcl : PClosed F := by
    intro x hx y hy z hz
    rw [mem_filter] at hx hy ⊢
    refine ⟨pcl_closed B x hx.1 y hy.1 z hz, ?_⟩
    have h0 := g.2 x y
    rw [hx.2, hy.2, hz] at h0
    exact Option.some.inj h0.symm
  intro x hx
  exact (mem_filter.mp (pcl_minimal hBF hFcl hx)).2

private lemma pclosed_image (g : PAut) {B : Finset ℕ} (hB : PClosed B) :
    PClosed (B.image g.1) := by
  intro x hx y hy z hz
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hy
  rw [g.2 x₀ y₀, Option.map_eq_some_iff] at hz
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  exact mem_image_of_mem _ (hB x₀ hx₀ y₀ hy₀ z₀ hz₀)

private lemma fixG_image (g : PAut) {B : Finset ℕ} (hg : g ∈ FixG B) : B.image g.1 = B := by
  ext x; simp only [mem_image]
  exact ⟨fun ⟨b, hb, hbx⟩ => by rwa [← hbx, hg b hb], fun hx => ⟨x, hx, hg x hx⟩⟩

/-- Ultrahomogeneity of `(ℕ, pfun)` on finite `PClosed` sets (back-and-forth). -/
private lemma pfun_ultrahom (π₀ : PIso) :
    ∃ g : PAut, ∀ x : π₀.dom, g.1 x.1 = (π₀.toEquiv x).1 := by
  let step : ℕ → PIso → PIso := fun t π =>
    if t % 2 = 0 then choose (piso_step_dom π (t / 2))
    else (choose (piso_step_dom π.symm (t / 2))).symm
  let chain : ℕ → PIso := fun t => Nat.rec π₀ step t
  have hstep_ext : ∀ t, PIsoExt (chain t) (chain (t + 1)) := by
    intro t
    show PIsoExt (chain t) (step t (chain t))
    dsimp only [step]
    by_cases he : t % 2 = 0
    · simp only [he, ↓reduceIte]
      exact (choose_spec (piso_step_dom (chain t) (t / 2))).1
    · simp only [he, ↓reduceIte]
      have h1 := (choose_spec (piso_step_dom (chain t).symm (t / 2))).1
      exact piso_ext_symm h1
  have hext_le : ∀ {i j}, i ≤ j → PIsoExt (chain i) (chain j) := by
    intro i j hij
    induction hij with
    | refl => exact piso_ext_refl _
    | @step m _ ih => exact piso_ext_trans ih (hstep_ext m)
  have hdom_hit : ∀ a, a ∈ (chain (2 * a + 1)).dom := by
    intro a
    have he : (2 * a) % 2 = 0 := by omega
    have hd : (2 * a) / 2 = a := by omega
    show a ∈ (step (2 * a) (chain (2 * a))).dom
    dsimp only [step]; simp only [he, ↓reduceIte]
    have hsp := (choose_spec (piso_step_dom (chain (2 * a)) ((2 * a) / 2))).2
    exact Eq.mp (congrArg (· ∈ (choose (piso_step_dom (chain (2 * a)) ((2 * a) / 2))).dom) hd) hsp
  have hcod_hit : ∀ b, b ∈ (chain (2 * b + 2)).cod := by
    intro b
    have he : (2 * b + 1) % 2 ≠ 0 := by omega
    have hd : (2 * b + 1) / 2 = b := by omega
    show b ∈ (step (2 * b + 1) (chain (2 * b + 1))).cod
    dsimp only [step]; simp only [he, ↓reduceIte]
    have hsp : (2 * b + 1) / 2 ∈ (choose (piso_step_dom (chain (2 * b + 1)).symm
        ((2 * b + 1) / 2))).dom :=
      (choose_spec (piso_step_dom (chain (2 * b + 1)).symm ((2 * b + 1) / 2))).2
    exact Eq.mp (congrArg (· ∈ (choose (piso_step_dom (chain (2 * b + 1)).symm
      ((2 * b + 1) / 2))).dom) hd) hsp
  let fwd : ℕ → ℕ := fun a => ((chain (2 * a + 1)).toEquiv ⟨a, hdom_hit a⟩).1
  let bwd : ℕ → ℕ := fun b => ((chain (2 * b + 2)).toEquiv.symm ⟨b, hcod_hit b⟩).1
  have hfwd_at : ∀ t a (ha : a ∈ (chain t).dom),
      fwd a = ((chain t).toEquiv ⟨a, ha⟩).1 := by
    intro t a ha
    let M := max t (2 * a + 1)
    obtain ⟨hd₁, _, he₁⟩ := hext_le (le_max_left t (2 * a + 1))
    obtain ⟨hd₂, _, he₂⟩ := hext_le (le_max_right t (2 * a + 1))
    exact (he₂ ⟨a, hdom_hit a⟩).symm.trans (he₁ ⟨a, ha⟩)
  have hbwd_at : ∀ t b (hb : b ∈ (chain t).cod),
      bwd b = ((chain t).toEquiv.symm ⟨b, hb⟩).1 := by
    intro t b hb
    obtain ⟨hd₁, _, he₁⟩ := piso_ext_symm (hext_le (le_max_left t (2 * b + 2)))
    obtain ⟨hd₂, _, he₂⟩ := piso_ext_symm (hext_le (le_max_right t (2 * b + 2)))
    exact (he₂ ⟨b, hcod_hit b⟩).symm.trans (he₁ ⟨b, hb⟩)
  have hleft : Function.LeftInverse bwd fwd := by
    intro a
    set y := (chain (2 * a + 1)).toEquiv ⟨a, hdom_hit a⟩
    rw [show fwd a = y.1 from rfl, hbwd_at (2 * a + 1) y.1 y.2]
    exact congrArg Subtype.val ((chain (2 * a + 1)).toEquiv.symm_apply_apply ⟨a, hdom_hit a⟩)
  have hright : Function.RightInverse bwd fwd := by
    intro b
    set x := (chain (2 * b + 2)).toEquiv.symm ⟨b, hcod_hit b⟩
    rw [show bwd b = x.1 from rfl, hfwd_at (2 * b + 2) x.1 x.2]
    exact congrArg Subtype.val ((chain (2 * b + 2)).toEquiv.apply_symm_apply ⟨b, hcod_hit b⟩)
  refine ⟨⟨⟨fwd, bwd, hleft, hright⟩, ?_⟩, fun x => hfwd_at 0 x.1 x.2⟩
  intro u v
  let T := max (2 * u + 1) (2 * v + 1)
  obtain ⟨hdu, _, _⟩ := hext_le (le_max_left (2 * u + 1) (2 * v + 1))
  obtain ⟨hdv, _, _⟩ := hext_le (le_max_right (2 * u + 1) (2 * v + 1))
  have huT : u ∈ (chain T).dom := hdu (hdom_hit u)
  have hvT : v ∈ (chain T).dom := hdv (hdom_hit v)
  show pfun (fwd u) (fwd v) = (pfun u v).map fwd
  rw [hfwd_at T u huT, hfwd_at T v hvT, (chain T).map_pfun ⟨u, huT⟩ ⟨v, hvT⟩]
  cases hpf : pfun u v with
  | none => rfl
  | some z =>
    have hz : z ∈ (chain T).dom := (chain T).dom_cl u huT v hvT z hpf
    simp [hz, hfwd_at T z hz]

/-- Build `n` distinct fresh elements over a `PClosed` set `B₀` forming a `PClosed` extension. -/
private lemma exists_fresh_consts (B₀ : Finset ℕ) (hB₀ : PClosed B₀) (n : ℕ) :
    ∃ c : Fin n ↪ ℕ, (∀ j, c j ∉ B₀) ∧ PClosed (B₀ ∪ univ.image c) := by
  let ext : (B₀ ⊕ Fin n) → (B₀ ⊕ Fin n) → Option (B₀ ⊕ Fin n)
    | Sum.inl x, Sum.inl y => (pfunOn B₀ hB₀ x y).map Sum.inl
    | _, _ => none
  obtain ⟨c, hdisj, hcl, _⟩ := pfun_rich B₀ hB₀ ext (fun _ _ => rfl)
  exact ⟨c, hdisj, hcl⟩

/-- Surjection-amalgamation copy lemma: copy `B` freely over `B₀` away from `D`, prescribing
`pfun (g v) (c j) = some (y j)` for every `v ∈ S ⊆ B \ B₀` and `j : Fin n`. -/
private lemma surj_copy {B₀ B D : Finset ℕ} (hB₀ : PClosed B₀) (hB : PClosed B) (hD : PClosed D)
    (hB₀B : B₀ ⊆ B) (hB₀D : B₀ ⊆ D) (S : Finset ℕ) (hSB : S ⊆ B \ B₀)
    {n : ℕ} (c : Fin n ↪ ℕ) (hc : ∀ j, c j ∈ D \ B₀) (y : Fin n → ℕ) (hy : ∀ j, y j ∈ D) :
    ∃ g : PAut, g ∈ FixG B₀ ∧ (B.image g.1) ∩ D = B₀ ∧
      (∀ v ∈ S, ∀ j : Fin n, pfun (g.1 v) (c j) = some (y j)) := by
  let R := B \ B₀
  let inB : (B₀ ⊕ R) → B
    | Sum.inl x => ⟨x.1, hB₀B x.2⟩
    | Sum.inr r => ⟨r.1, (mem_sdiff.mp r.2).1⟩
  let outB : B → (D ⊕ R) := fun u =>
    if hu : u.1 ∈ B₀ then Sum.inl ⟨u.1, hB₀D hu⟩
    else Sum.inr ⟨u.1, mem_sdiff.mpr ⟨u.2, hu⟩⟩
  let ext : (D ⊕ R) → (D ⊕ R) → Option (D ⊕ R)
    | Sum.inl u, Sum.inl v => (pfunOn D hD u v).map Sum.inl
    | Sum.inl u, Sum.inr r =>
        if hu : u.1 ∈ B₀ then (pfunOn B hB ⟨u.1, hB₀B hu⟩ ⟨r.1, (mem_sdiff.mp r.2).1⟩).map outB
        else none
    | Sum.inr r, Sum.inl u =>
        if hu : u.1 ∈ B₀ then (pfunOn B hB ⟨r.1, (mem_sdiff.mp r.2).1⟩ ⟨u.1, hB₀B hu⟩).map outB
        else if hj : ∃ j : Fin n, c j = u.1 then
          if r.1 ∈ S then some (Sum.inl ⟨y (choose hj), hy (choose hj)⟩) else none
        else none
    | Sum.inr r₁, Sum.inr r₂ =>
        (pfunOn B hB ⟨r₁.1, (mem_sdiff.mp r₁.2).1⟩ ⟨r₂.1, (mem_sdiff.mp r₂.2).1⟩).map outB
  obtain ⟨ι, hdisj, _, hpf⟩ := pfun_rich D hD ext (fun _ _ => rfl)
  let B' := B₀ ∪ univ.image ι
  let fwd : B → B' := fun u =>
    if hu : u.1 ∈ B₀ then ⟨u.1, mem_union_left _ hu⟩
    else ⟨ι ⟨u.1, mem_sdiff.mpr ⟨u.2, hu⟩⟩,
      mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩
  have hfwd_val : ∀ u : B, (fwd u).1 = Sum.elim Subtype.val ι (outB u) := by
    intro u; dsimp only [fwd, outB]; by_cases hu : u.1 ∈ B₀ <;> simp [hu]
  have hdisj0 : ∀ r : R, ι r ∉ B₀ := fun r h => hdisj r (hB₀D h)
  have hfwd_inj : Function.Injective fwd := by
    intro u₁ u₂ heq
    apply Subtype.ext
    have hv : (fwd u₁).1 = (fwd u₂).1 := congrArg Subtype.val heq
    dsimp only [fwd] at hv
    by_cases h1 : u₁.1 ∈ B₀ <;> by_cases h2 : u₂.1 ∈ B₀
    · simp_all
    · simp only [h1, h2, ↓reduceDIte] at hv; exact absurd (hv ▸ h1) (hdisj0 _)
    · simp only [h1, h2, ↓reduceDIte] at hv; exact absurd (hv.symm ▸ h2) (hdisj0 _)
    · simp only [h1, h2, ↓reduceDIte] at hv
      have hinj : (⟨u₁.1, mem_sdiff.mpr ⟨u₁.2, h1⟩⟩ : R) = ⟨u₂.1, mem_sdiff.mpr ⟨u₂.2, h2⟩⟩ :=
        ι.injective hv
      exact congrArg (Subtype.val : R → ℕ) hinj
  have hfwd_surj : Function.Surjective fwd := by
    intro w
    rcases mem_union.mp w.2 with h1 | h2
    · refine ⟨⟨w.1, hB₀B h1⟩, Subtype.ext ?_⟩
      simp [fwd, h1]
    · obtain ⟨r, _, hr⟩ := mem_image.mp h2
      refine ⟨⟨r.1, (mem_sdiff.mp r.2).1⟩, Subtype.ext ?_⟩
      have hnot : r.1 ∉ B₀ := (mem_sdiff.mp r.2).2
      simp [fwd, hnot, hr]
  have hext_B : ∀ u v : B,
      ext (outB u) (outB v) = (pfunOn B hB u v).map outB := by
    intro u v
    dsimp only [outB]
    by_cases hu : u.1 ∈ B₀ <;> by_cases hv : v.1 ∈ B₀
    · simp only [hu, hv, ↓reduceDIte, ext]
      cases hpf0 : pfun u.1 v.1 with
      | none =>
        rw [pfunOn_of_none D hD ⟨u.1, hB₀D hu⟩ ⟨v.1, hB₀D hv⟩ hpf0,
          pfunOn_of_none B hB u v hpf0]; rfl
      | some z =>
        have hz : z ∈ B₀ := hB₀ u.1 hu v.1 hv z hpf0
        rw [pfunOn_of_some D hD ⟨u.1, hB₀D hu⟩ ⟨v.1, hB₀D hv⟩ hpf0,
          pfunOn_of_some B hB u v hpf0]
        simp only [Option.map_some, hz, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte, ext]; rfl
    · simp only [hu, hv, ↓reduceDIte, ext]; rfl
    · simp only [hu, hv, ↓reduceDIte]; rfl
  have hmap : ∀ u v : B,
      pfun (fwd u).1 (fwd v).1 = (pfun u.1 v.1).map (fun z =>
        if h : z ∈ B then (fwd ⟨z, h⟩).1 else 0) := by
    intro u v
    rw [hfwd_val u, hfwd_val v, hpf (outB u) (outB v), hext_B u v, Option.map_map]
    cases hpf0 : pfun u.1 v.1 with
    | none => rw [pfunOn_of_none B hB u v hpf0]; rfl
    | some z =>
      have hz : z ∈ B := hB u.1 u.2 v.1 v.2 z hpf0
      rw [pfunOn_of_some B hB u v hpf0]; simp [hz, hfwd_val ⟨z, hz⟩]
  have hB'cl : PClosed B' := by
    intro x hx y hy z hz
    obtain ⟨u, hu⟩ := hfwd_surj ⟨x, hx⟩
    obtain ⟨v, hv⟩ := hfwd_surj ⟨y, hy⟩
    have hx' : x = (fwd u).1 := (congrArg Subtype.val hu).symm
    have hy' : y = (fwd v).1 := (congrArg Subtype.val hv).symm
    rw [hx', hy', hmap u v, Option.map_eq_some_iff] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hzB : z₀ ∈ B := hB u.1 u.2 v.1 v.2 z₀ hz₀
    simp only [hzB, ↓reduceDIte]; exact (fwd ⟨z₀, hzB⟩).2
  let π : PIso :=
    { dom := B
      cod := B'
      dom_cl := hB
      cod_cl := hB'cl
      toEquiv := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
      map_pfun := hmap }
  obtain ⟨g, hg⟩ := pfun_ultrahom π
  have hgall : ∀ u : B, g.1 u.1 = (fwd u).1 := hg
  have hfix : g ∈ FixG B₀ := fun b hb => by
    rw [hgall ⟨b, hB₀B hb⟩]; simp [fwd, hb]
  have hinter : (B.image g.1) ∩ D = B₀ := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx1, hxD⟩ := mem_inter.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx1
      have hgb : g.1 b = (fwd ⟨b, hb⟩).1 := hgall ⟨b, hb⟩
      rw [hgb] at hxD ⊢
      dsimp only [fwd] at hxD ⊢
      by_cases hb0 : b ∈ B₀
      · simp [hb0]
      · simp only [hb0, ↓reduceDIte] at hxD
        exact absurd hxD (hdisj _)
    · intro b hb
      exact mem_inter.mpr ⟨mem_image.mpr ⟨b, hB₀B hb, hfix b hb⟩, hB₀D hb⟩
  refine ⟨g, hfix, hinter, ?_⟩
  intro v hv j
  have hvR : v ∈ R := hSB hv
  have hvB : v ∈ B := (mem_sdiff.mp hvR).1
  have hv0 : v ∉ B₀ := (mem_sdiff.mp hvR).2
  have hgv : g.1 v = ι ⟨v, hvR⟩ := by
    rw [hgall ⟨v, hvB⟩]; simp [fwd, hv0]
  have hcjD : c j ∈ D := (mem_sdiff.mp (hc j)).1
  have hcj0 : c j ∉ B₀ := (mem_sdiff.mp (hc j)).2
  have hex : ∃ j' : Fin n, c j' = c j := ⟨j, rfl⟩
  have hch : choose hex = j := c.injective (choose_spec hex)
  have h0 := hpf (Sum.inr ⟨v, hvR⟩) (Sum.inl ⟨c j, hcjD⟩)
  simpa [hgv, ext, hcj0, hex, hch, hv] using h0

/-- Free disjoint copy of `B` over `B₀` away from `D` (the `n = 0` case of `surj_copy`). -/
private lemma free_copy {B₀ B D : Finset ℕ} (hB₀ : PClosed B₀) (hB : PClosed B) (hD : PClosed D)
    (hB₀B : B₀ ⊆ B) (hB₀D : B₀ ⊆ D) :
    ∃ g : PAut, g ∈ FixG B₀ ∧ (B.image g.1) ∩ D = B₀ := by
  obtain ⟨g, hfix, hinter, _⟩ := surj_copy hB₀ hB hD hB₀B hB₀D ∅ (empty_subset _)
    ⟨Fin.elim0, fun i => i.elim0⟩ (fun i => i.elim0) Fin.elim0 (fun i => i.elim0)
  exact ⟨g, hfix, hinter⟩

/-- Joint-copy amalgamation lemma powering `support_reduction`: given `B₀ = B₁ ∩ B₂ = B₁ ∩ B₁h`
with `B₁, B₂ ⊆ C ⊆ D`, `B₁h ⊆ D`, and a `pfun`-isomorphism `h` sending `B₁` onto `B₁h` while
fixing `B₀` pointwise, build `g₁, g₂ ∈ Aut(ℕ, pfun)` copying `C` twice away from `D` so that
`g₁` fixes `B₁`, `g₂` agrees with `h` on `B₁`, `g₁ = g₂` on `B₂`, `(g₁ C) ∩ D = B₁`,
`(g₂ C) ∩ D = B₁h`, and `(g₁ C) ∩ (g₂ C) = g₁ B₂`. -/
private lemma joint_copy {D B₀ B₁ B₂ C : Finset ℕ}
    (hD : PClosed D) (hB₁ : PClosed B₁) (hB₂ : PClosed B₂) (hC : PClosed C)
    (hB₀ : B₀ = B₁ ∩ B₂) (hB₁C : B₁ ⊆ C) (hB₂C : B₂ ⊆ C) (hCD : C ⊆ D)
    (h : PAut) (hh₀ : h ∈ FixG B₀) (hB₁hD : B₁.image h.1 ⊆ D)
    (hdisj₁ : (B₁.image h.1) ∩ B₁ = B₀) :
    ∃ g₁ g₂ : PAut, g₁ ∈ FixG B₁ ∧ (∀ x ∈ B₁, g₂.1 x = h.1 x) ∧
      (∀ x ∈ B₂, g₁.1 x = g₂.1 x) ∧
      (C.image g₁.1) ∩ D = B₁ ∧
      (C.image g₂.1) ∩ D = B₁.image h.1 ∧
      (C.image g₁.1) ∩ (C.image g₂.1) = B₂.image g₁.1 := by
  let P₂ := B₂ \ B₀
  let P₃ := C \ (B₁ ∪ B₂)
  let τ := P₂ ⊕ P₃ ⊕ P₃
  let B₁h := B₁.image h.1
  let emb₁ : C → (D ⊕ τ) := fun u =>
    if h1 : u.1 ∈ B₁ then Sum.inl ⟨u.1, hCD (hB₁C h1)⟩
    else if h2 : u.1 ∈ B₂ then
      have h0 : u.1 ∉ B₀ := fun hm => h1 (mem_inter.mp (hB₀ ▸ hm)).1
      Sum.inr (Sum.inl ⟨u.1, mem_sdiff.mpr ⟨h2, h0⟩⟩)
    else Sum.inr (Sum.inr (Sum.inl ⟨u.1, mem_sdiff.mpr ⟨u.2, by simp [mem_union, h1, h2]⟩⟩))
  let emb₂ : C → (D ⊕ τ) := fun u =>
    if h1 : u.1 ∈ B₁ then Sum.inl ⟨h.1 u.1, hB₁hD (mem_image_of_mem _ h1)⟩
    else if h2 : u.1 ∈ B₂ then
      have h0 : u.1 ∉ B₀ := fun hm => h1 (mem_inter.mp (hB₀ ▸ hm)).1
      Sum.inr (Sum.inl ⟨u.1, mem_sdiff.mpr ⟨h2, h0⟩⟩)
    else Sum.inr (Sum.inr (Sum.inr ⟨u.1, mem_sdiff.mpr ⟨u.2, by simp [mem_union, h1, h2]⟩⟩))
  let inv₁ : (D ⊕ τ) → Option C
    | Sum.inl d => if hd : d.1 ∈ B₁ then some ⟨d.1, hB₁C hd⟩ else none
    | Sum.inr (Sum.inl p) => some ⟨p.1, hB₂C (mem_sdiff.mp p.2).1⟩
    | Sum.inr (Sum.inr (Sum.inl q)) => some ⟨q.1, (mem_sdiff.mp q.2).1⟩
    | Sum.inr (Sum.inr (Sum.inr _)) => none
  let inv₂ : (D ⊕ τ) → Option C
    | Sum.inl d =>
        if hd : d.1 ∈ B₁h then
          have hpre : h.1.symm d.1 ∈ B₁ := by
            obtain ⟨x, hx, hxd⟩ := mem_image.mp hd
            simpa [← hxd] using hx
          some ⟨h.1.symm d.1, hB₁C hpre⟩
        else none
    | Sum.inr (Sum.inl p) => some ⟨p.1, hB₂C (mem_sdiff.mp p.2).1⟩
    | Sum.inr (Sum.inr (Sum.inl _)) => none
    | Sum.inr (Sum.inr (Sum.inr q)) => some ⟨q.1, (mem_sdiff.mp q.2).1⟩
  have hinv₁_emb₁ : ∀ u : C, inv₁ (emb₁ u) = some u := by
    intro u; dsimp only [emb₁]
    by_cases h1 : u.1 ∈ B₁
    · simp [h1, inv₁]
    · by_cases h2 : u.1 ∈ B₂ <;> simp [h1, h2, inv₁]
  have hinv₂_emb₂ : ∀ u : C, inv₂ (emb₂ u) = some u := by
    intro u; dsimp only [emb₂]
    by_cases h1 : u.1 ∈ B₁
    · have him : h.1 u.1 ∈ B₁h := mem_image_of_mem _ h1
      simp [h1, inv₂, him]
    · by_cases h2 : u.1 ∈ B₂ <;> simp [h1, h2, inv₂]
  have hemb_eq_on_B₂ : ∀ u : C, u.1 ∈ B₂ → emb₁ u = emb₂ u := by
    intro u hu₂
    dsimp only [emb₁, emb₂]
    by_cases h1 : u.1 ∈ B₁
    · have hu₀ : u.1 ∈ B₀ := hB₀ ▸ mem_inter.mpr ⟨h1, hu₂⟩
      simp [h1, hh₀ u.1 hu₀]
    · simp [h1, hu₂]
  have hinv₁_inv₂ : ∀ (a : D ⊕ τ) (u₁ u₂ : C),
      inv₁ a = some u₁ → inv₂ a = some u₂ → u₁ = u₂ ∧ u₁.1 ∈ B₂ := by
    rintro (d | (p | (q | q))) u₁ u₂ h1 h2
    · dsimp only [inv₁, inv₂] at h1 h2
      split_ifs at h1 h2 with hd1 hd2
      have hd₀ : d.1 ∈ B₀ := hdisj₁ ▸ mem_inter.mpr ⟨hd2, hd1⟩
      have hsym : h.1.symm d.1 = d.1 := (fixG_inv hh₀) d.1 hd₀
      cases h1; cases h2
      refine ⟨Subtype.ext hsym.symm, (mem_inter.mp (hB₀ ▸ hd₀)).2⟩
    · cases h1; cases h2; exact ⟨rfl, (mem_sdiff.mp p.2).1⟩
    · simp [inv₂] at h2
    · simp [inv₁] at h1
  let ext : (D ⊕ τ) → (D ⊕ τ) → Option (D ⊕ τ) := fun a b =>
    match a, b with
    | Sum.inl x, Sum.inl y => (pfunOn D hD x y).map Sum.inl
    | _, _ =>
        match inv₁ a, inv₁ b with
        | some u, some v => (pfunOn C hC u v).map emb₁
        | _, _ =>
            match inv₂ a, inv₂ b with
            | some u, some v => (pfunOn C hC u v).map emb₂
            | _, _ => none
  have hext₁ : ∀ u v : C, ext (emb₁ u) (emb₁ v) = (pfunOn C hC u v).map emb₁ := by
    intro u v
    by_cases h1 : u.1 ∈ B₁ ∧ v.1 ∈ B₁
    · obtain ⟨hu₁, hv₁⟩ := h1
      have heu : emb₁ u = Sum.inl ⟨u.1, hCD (hB₁C hu₁)⟩ := by simp [emb₁, hu₁]
      have hev : emb₁ v = Sum.inl ⟨v.1, hCD (hB₁C hv₁)⟩ := by simp [emb₁, hv₁]
      rw [heu, hev]; dsimp only [ext]
      cases hpf0 : pfun u.1 v.1 with
      | none =>
        rw [pfunOn_of_none D hD ⟨u.1, hCD (hB₁C hu₁)⟩ ⟨v.1, hCD (hB₁C hv₁)⟩ hpf0,
          pfunOn_of_none C hC u v hpf0]; rfl
      | some z =>
        have hz₁ : z ∈ B₁ := hB₁ u.1 hu₁ v.1 hv₁ z hpf0
        rw [pfunOn_of_some D hD ⟨u.1, hCD (hB₁C hu₁)⟩ ⟨v.1, hCD (hB₁C hv₁)⟩ hpf0,
          pfunOn_of_some C hC u v hpf0]
        simp [emb₁, hz₁]
    · have hnotInl : ∀ (x y : D), ¬ (emb₁ u = Sum.inl x ∧ emb₁ v = Sum.inl y) := by
        rintro x y ⟨hx, hy⟩
        apply h1; constructor
        · by_cases hu : u.1 ∈ B₁
          · exact hu
          · by_cases hu2 : u.1 ∈ B₂ <;> simp [emb₁, hu, hu2] at hx
        · by_cases hv : v.1 ∈ B₁
          · exact hv
          · by_cases hv2 : v.1 ∈ B₂ <;> simp [emb₁, hv, hv2] at hy
      have hbr : ∀ (a b : D ⊕ τ), (∀ x y, ¬ (a = Sum.inl x ∧ b = Sum.inl y)) →
          ext a b = (match inv₁ a, inv₁ b with
            | some u', some v' => (pfunOn C hC u' v').map emb₁
            | _, _ => match inv₂ a, inv₂ b with
              | some u', some v' => (pfunOn C hC u' v').map emb₂
              | _, _ => none) := by
        rintro (x | s) (y | t) hn
        · exact absurd ⟨rfl, rfl⟩ (hn x y)
        · rfl
        · rfl
        · rfl
      rw [hbr _ _ hnotInl, hinv₁_emb₁ u, hinv₁_emb₁ v]
  have hext₂ : ∀ u v : C, ext (emb₂ u) (emb₂ v) = (pfunOn C hC u v).map emb₂ := by
    intro u v
    by_cases h1 : u.1 ∈ B₁ ∧ v.1 ∈ B₁
    · obtain ⟨hu₁, hv₁⟩ := h1
      have heu : emb₂ u = Sum.inl ⟨h.1 u.1, hB₁hD (mem_image_of_mem _ hu₁)⟩ := by simp [emb₂, hu₁]
      have hev : emb₂ v = Sum.inl ⟨h.1 v.1, hB₁hD (mem_image_of_mem _ hv₁)⟩ := by simp [emb₂, hv₁]
      rw [heu, hev]; dsimp only [ext]
      have haut := h.2 u.1 v.1
      cases hpf0 : pfun u.1 v.1 with
      | none =>
        rw [hpf0] at haut; dsimp only [Option.map] at haut
        rw [pfunOn_of_none D hD ⟨h.1 u.1, hB₁hD (mem_image_of_mem _ hu₁)⟩
              ⟨h.1 v.1, hB₁hD (mem_image_of_mem _ hv₁)⟩ haut,
          pfunOn_of_none C hC u v hpf0]; rfl
      | some z =>
        have hz₁ : z ∈ B₁ := hB₁ u.1 hu₁ v.1 hv₁ z hpf0
        rw [hpf0] at haut; dsimp only [Option.map] at haut
        rw [pfunOn_of_some D hD ⟨h.1 u.1, hB₁hD (mem_image_of_mem _ hu₁)⟩
              ⟨h.1 v.1, hB₁hD (mem_image_of_mem _ hv₁)⟩ haut,
          pfunOn_of_some C hC u v hpf0]
        simp [emb₂, hz₁]
    · have hnotInl : ∀ (x y : D), ¬ (emb₂ u = Sum.inl x ∧ emb₂ v = Sum.inl y) := by
        rintro x y ⟨hx, hy⟩
        apply h1; constructor
        · by_cases hu : u.1 ∈ B₁
          · exact hu
          · by_cases hu2 : u.1 ∈ B₂ <;> simp [emb₂, hu, hu2] at hx
        · by_cases hv : v.1 ∈ B₁
          · exact hv
          · by_cases hv2 : v.1 ∈ B₂ <;> simp [emb₂, hv, hv2] at hy
      have hbr : ∀ (a b : D ⊕ τ), (∀ x y, ¬ (a = Sum.inl x ∧ b = Sum.inl y)) →
          ext a b = (match inv₁ a, inv₁ b with
            | some u', some v' => (pfunOn C hC u' v').map emb₁
            | _, _ => match inv₂ a, inv₂ b with
              | some u', some v' => (pfunOn C hC u' v').map emb₂
              | _, _ => none) := by
        rintro (x | s) (y | t) hn
        · exact absurd ⟨rfl, rfl⟩ (hn x y)
        · rfl
        · rfl
        · rfl
      rw [hbr _ _ hnotInl]
      cases hi1u : inv₁ (emb₂ u) with
      | none => simp [hinv₂_emb₂ u, hinv₂_emb₂ v]
      | some u' =>
        cases hi1v : inv₁ (emb₂ v) with
        | none => simp [hinv₂_emb₂ u, hinv₂_emb₂ v]
        | some v' =>
          obtain ⟨rfl, hu₂⟩ := hinv₁_inv₂ (emb₂ u) u' u hi1u (hinv₂_emb₂ u)
          obtain ⟨rfl, hv₂⟩ := hinv₁_inv₂ (emb₂ v) v' v hi1v (hinv₂_emb₂ v)
          dsimp only
          cases hpf0 : pfun u'.1 v'.1 with
          | none => rw [pfunOn_of_none C hC u' v' hpf0]; rfl
          | some z =>
            have hz₂ : z ∈ B₂ := hB₂ u'.1 hu₂ v'.1 hv₂ z hpf0
            rw [pfunOn_of_some C hC u' v' hpf0]
            simp [hemb_eq_on_B₂ ⟨z, hB₂C hz₂⟩ hz₂]
  obtain ⟨ι, hdisj, _, hpf⟩ := pfun_rich D hD ext (fun _ _ => rfl)
  let eval : (D ⊕ τ) → ℕ := Sum.elim Subtype.val ι
  have heval_inj : Function.Injective eval := by
    rintro (x | s) (y | t) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · have h1 : x.1 = ι t := heq; exact absurd (h1 ▸ x.2) (hdisj t)
    · have h1 : y.1 = ι s := heq.symm; exact absurd (h1 ▸ y.2) (hdisj s)
    · exact congrArg Sum.inr (ι.injective heq)
  have buildAut : ∀ (emb : C → D ⊕ τ), Function.Injective emb →
      (∀ u v : C, ext (emb u) (emb v) = (pfunOn C hC u v).map emb) →
      ∃ g : PAut, ∀ u : C, g.1 u.1 = eval (emb u) := by
    intro emb hinj hemb_ext
    let f : C → ℕ := eval ∘ emb
    have hfinj : Function.Injective f := heval_inj.comp hinj
    let C' : Finset ℕ := univ.image f
    let fwd : C → C' := fun u => ⟨f u, mem_image_of_mem _ (mem_univ u)⟩
    have hbij : Function.Bijective fwd :=
      ⟨fun u v h => hfinj (congrArg Subtype.val h),
       fun y => let ⟨u, _, hu⟩ := mem_image.mp y.2; ⟨u, Subtype.ext hu⟩⟩
    have hmap : ∀ u v : C, pfun (fwd u).1 (fwd v).1 =
        (pfun u.1 v.1).map (fun z => if hz : z ∈ C then (fwd ⟨z, hz⟩).1 else 0) := by
      intro u v
      show pfun (eval (emb u)) (eval (emb v)) = _
      rw [hpf (emb u) (emb v), hemb_ext u v, Option.map_map]
      cases hpf0 : pfun u.1 v.1 with
      | none => rw [pfunOn_of_none C hC u v hpf0]; rfl
      | some z =>
        have hzC : z ∈ C := hC u.1 u.2 v.1 v.2 z hpf0
        rw [pfunOn_of_some C hC u v hpf0]; simp [hzC, fwd, f]; rfl
    have hC'cl : PClosed C' := by
      intro x hx y hy z hz
      obtain ⟨u, hu⟩ := hbij.2 ⟨x, hx⟩
      obtain ⟨v, hv⟩ := hbij.2 ⟨y, hy⟩
      have hx' : x = (fwd u).1 := (congrArg Subtype.val hu).symm
      have hy' : y = (fwd v).1 := (congrArg Subtype.val hv).symm
      rw [hx', hy', hmap u v, Option.map_eq_some_iff] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      have hzC : z₀ ∈ C := hC u.1 u.2 v.1 v.2 z₀ hz₀
      simp only [hzC, ↓reduceDIte]; exact (fwd ⟨z₀, hzC⟩).2
    let π : PIso := ⟨C, C', hC, hC'cl, Equiv.ofBijective fwd hbij, hmap⟩
    exact pfun_ultrahom π
  have hemb₁_inj : Function.Injective emb₁ := fun u v h =>
    Option.some.inj ((hinv₁_emb₁ u).symm.trans (h ▸ hinv₁_emb₁ v))
  have hemb₂_inj : Function.Injective emb₂ := fun u v h =>
    Option.some.inj ((hinv₂_emb₂ u).symm.trans (h ▸ hinv₂_emb₂ v))
  obtain ⟨g₁, hg₁⟩ := buildAut emb₁ hemb₁_inj hext₁
  obtain ⟨g₂, hg₂⟩ := buildAut emb₂ hemb₂_inj hext₂
  have hfix₁ : g₁ ∈ FixG B₁ := fun x hx => by
    have := hg₁ ⟨x, hB₁C hx⟩; simpa [emb₁, hx, eval] using this
  have hag₂ : ∀ x ∈ B₁, g₂.1 x = h.1 x := fun x hx => by
    have := hg₂ ⟨x, hB₁C hx⟩; simpa [emb₂, hx, eval] using this
  have hagB₂ : ∀ x ∈ B₂, g₁.1 x = g₂.1 x := fun x hx => by
    rw [hg₁ ⟨x, hB₂C hx⟩, hg₂ ⟨x, hB₂C hx⟩, hemb_eq_on_B₂ ⟨x, hB₂C hx⟩ hx]
  refine ⟨g₁, g₂, hfix₁, hag₂, hagB₂, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨hy1, hyD⟩ := mem_inter.mp hy
      obtain ⟨x, hxC, rfl⟩ := mem_image.mp hy1
      rw [hg₁ ⟨x, hxC⟩] at hyD ⊢
      by_cases hx1 : x ∈ B₁
      · simp [emb₁, hx1, eval]
      · exfalso
        by_cases hx2 : x ∈ B₂ <;> simp only [emb₁, hx1, hx2, ↓reduceDIte, eval,
          Sum.elim_inr] at hyD <;> exact hdisj _ hyD
    · intro x hx
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x, hB₁C hx, hfix₁ x hx⟩, hCD (hB₁C hx)⟩
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨hy1, hyD⟩ := mem_inter.mp hy
      obtain ⟨x, hxC, rfl⟩ := mem_image.mp hy1
      rw [hg₂ ⟨x, hxC⟩] at hyD ⊢
      by_cases hx1 : x ∈ B₁
      · simp only [emb₂, hx1, ↓reduceDIte, eval, Sum.elim_inl]
        exact mem_image_of_mem _ hx1
      · exfalso
        by_cases hx2 : x ∈ B₂ <;> simp only [emb₂, hx1, hx2, ↓reduceDIte, eval,
          Sum.elim_inr] at hyD <;> exact hdisj _ hyD
    · intro y hy
      obtain ⟨x, hx1, rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x, hB₁C hx1, hag₂ x hx1⟩, hB₁hD hy⟩
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
      obtain ⟨x₁, hx₁C, hx₁⟩ := mem_image.mp hy1
      obtain ⟨x₂, hx₂C, hx₂⟩ := mem_image.mp hy2
      have heq : emb₁ ⟨x₁, hx₁C⟩ = emb₂ ⟨x₂, hx₂C⟩ := heval_inj (by
        rw [← hg₁ ⟨x₁, hx₁C⟩, ← hg₂ ⟨x₂, hx₂C⟩, hx₁, hx₂])
      have hi1 : inv₁ (emb₂ ⟨x₂, hx₂C⟩) = some ⟨x₁, hx₁C⟩ := heq ▸ hinv₁_emb₁ ⟨x₁, hx₁C⟩
      obtain ⟨_, hx₁B₂⟩ := hinv₁_inv₂ _ _ _ hi1 (hinv₂_emb₂ ⟨x₂, hx₂C⟩)
      exact hx₁ ▸ mem_image_of_mem _ hx₁B₂
    · intro y hy
      obtain ⟨x, hx₂, rfl⟩ := mem_image.mp hy
      refine mem_inter.mpr ⟨mem_image_of_mem _ (hB₂C hx₂), ?_⟩
      rw [hagB₂ x hx₂]; exact mem_image_of_mem _ (hB₂C hx₂)

/-! ## Section 2: Cohen Poset, Regular-Open Algebra, Symmetric BVM `HS`, Support Reduction -/

/-- Finite finite-domain maps `(ℕ × ℕ) ⇀ Bool` (countable-atom Cohen forcing). -/
private structure Cond where
  dom : Finset (ℕ × ℕ)
  val : ℕ × ℕ → Bool
  norm : ∀ k, k ∉ dom → val k = false

private lemma cond_ext {p q : Cond} (hd : p.dom = q.dom)
    (hv : ∀ k ∈ p.dom, p.val k = q.val k) : p = q := by
  cases p with | mk dp vp np =>
  cases q with | mk dq vq nq =>
  dsimp only at hd hv
  subst hd
  congr 1; funext k
  by_cases hk : k ∈ dp
  · exact hv k hk
  · exact (np k hk).trans (nq k hk).symm

private def encCondEntry (e : (ℕ × ℕ) × Bool) : ℕ :=
  Nat.pair (Nat.pair e.1.1 e.1.2) (if e.2 then 1 else 0)

private def decCondEntry (n : ℕ) : Option ((ℕ × ℕ) × Bool) :=
  let p := Nat.unpair n
  let q := Nat.unpair p.1
  some ((q.1, q.2), p.2 == 1)

private lemma decCondEntry_enc (e : (ℕ × ℕ) × Bool) : decCondEntry (encCondEntry e) = some e := by
  rcases e with ⟨⟨a, m⟩, (_ | _)⟩ <;> simp [encCondEntry, decCondEntry, Nat.unpair_pair]

private noncomputable def condEncode (p : Cond) : ℕ :=
  encList encCondEntry (p.dom.toList.map (fun k => (k, p.val k)))

private noncomputable def condDecode (m : ℕ) : Option Cond :=
  (decList decCondEntry m m).map fun L =>
    let S := L.toFinset
    { dom := S.image Prod.fst
      val := fun k => if (k, true) ∈ S then true else false
      norm := fun _ hk => if_neg fun ht => hk (mem_image_of_mem Prod.fst ht) }

private lemma condDecode_encode (p : Cond) : condDecode (condEncode p) = some p := by
  simp only [condDecode, condEncode, decList_encList decCondEntry_enc _ _ le_rfl,
    Option.map_some, Option.some.injEq]
  apply cond_ext
  · ext k
    simp only [mem_image, List.mem_toFinset, List.mem_map, mem_toList]
    exact ⟨fun ⟨e, ⟨k', hk', hke⟩, he⟩ => by subst hke; exact he ▸ hk',
           fun hk => ⟨(k, p.val k), ⟨k, hk, rfl⟩, rfl⟩⟩
  · intro k hk
    simp only [mem_image, List.mem_toFinset, List.mem_map, mem_toList, Prod.mk.injEq] at hk ⊢
    obtain ⟨_, ⟨k', hk', rfl⟩, rfl⟩ := hk
    cases hvk : p.val k'
    · rw [if_neg]; rintro ⟨a, _, ha, hb⟩; subst ha; rw [hvk] at hb; cases hb
    · exact if_pos ⟨k', hk', rfl, hvk⟩

private def CondLe (q p : Cond) : Prop :=
  p.dom ⊆ q.dom ∧ ∀ k ∈ p.dom, q.val k = p.val k

private lemma condLe_refl (p : Cond) : CondLe p p := ⟨Subset.rfl, fun _ _ => rfl⟩

private lemma condLe_trans {r q p : Cond} (h₁ : CondLe r q) (h₂ : CondLe q p) : CondLe r p :=
  ⟨h₂.1.trans h₁.1, fun k hk => (h₁.2 k (h₂.1 hk)).trans (h₂.2 k hk)⟩

private def topCond : Cond := ⟨∅, fun _ => false, fun _ _ => rfl⟩

private lemma condLe_top (p : Cond) : CondLe p topCond :=
  ⟨empty_subset _, fun _ h => absurd h (notMem_empty _)⟩

private def singleCond (k : ℕ × ℕ) (b : Bool) : Cond where
  dom := {k}
  val := fun k' => if k' = k then b else false
  norm := fun _ hk' => if_neg fun h => hk' (mem_singleton.mpr h)

private def Compat (p q : Cond) : Prop :=
  ∀ k ∈ p.dom, k ∈ q.dom → p.val k = q.val k

private lemma compat_symm {p q : Cond} (h : Compat p q) : Compat q p :=
  fun k hq hp => (h k hp hq).symm

private noncomputable def merge (p q : Cond) : Cond where
  dom := p.dom ∪ q.dom
  val := fun k => if k ∈ p.dom then p.val k else if k ∈ q.dom then q.val k else false
  norm := fun k hk => by
    have h1 : k ∉ p.dom := fun h => hk (mem_union_left _ h)
    have h2 : k ∉ q.dom := fun h => hk (mem_union_right _ h)
    simp [h1, h2]

private lemma merge_le_left (p q : Cond) : CondLe (merge p q) p :=
  ⟨subset_union_left, fun k hk => by simp [merge, hk]⟩

private lemma merge_le_right {p q : Cond} (h : Compat p q) : CondLe (merge p q) q :=
  ⟨subset_union_right, fun k hk => by
    dsimp only [merge]
    by_cases hp : k ∈ p.dom
    · simp [hp, h k hp hk]
    · simp [hp, hk]⟩

private lemma merge3 {p₁ p₂ p₃ : Cond} (h₁₂ : Compat p₁ p₂) (h₁₃ : Compat p₁ p₃)
    (h₂₃ : Compat p₂ p₃) :
    ∃ s : Cond, CondLe s p₁ ∧ CondLe s p₂ ∧ CondLe s p₃ := by
  have h123 : Compat (merge p₁ p₂) p₃ := by
    intro k hk12 hk3
    dsimp only [merge] at hk12 ⊢
    by_cases hk1 : k ∈ p₁.dom
    · simp [hk1, h₁₃ k hk1 hk3]
    · have hk2 : k ∈ p₂.dom := by
        rcases mem_union.mp hk12 with h | h <;> [exact absurd h hk1; exact h]
      simp [hk1, hk2, h₂₃ k hk2 hk3]
  refine ⟨merge (merge p₁ p₂) p₃,
    condLe_trans (merge_le_left _ _) (merge_le_left _ _),
    condLe_trans (merge_le_left _ _) (merge_le_right h₁₂),
    merge_le_right h123⟩

private def domA (p : Cond) : Finset ℕ :=
  p.dom.image Prod.fst

private lemma mem_domA {p : Cond} {k : ℕ × ℕ} (hk : k ∈ p.dom) : k.1 ∈ domA p :=
  mem_image_of_mem Prod.fst hk

private noncomputable def restrictA (p : Cond) (B : Finset ℕ) : Cond where
  dom := p.dom.filter (fun k => k.1 ∈ B)
  val := fun k => if k ∈ p.dom ∧ k.1 ∈ B then p.val k else false
  norm := fun _ hk => if_neg fun h => hk (mem_filter.mpr h)

private lemma condLe_restrictA (p : Cond) (B : Finset ℕ) : CondLe p (restrictA p B) :=
  ⟨filter_subset _ _, fun k hk => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hk; simp [restrictA, h1, h2]⟩

private lemma domA_restrictA (p : Cond) (B : Finset ℕ) : domA (restrictA p B) ⊆ B := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
  exact (mem_filter.mp hk).2

private lemma restrictA_eq_self {p : Cond} {B : Finset ℕ} (h : domA p ⊆ B) :
    restrictA p B = p := by
  apply cond_ext
  · ext k; simp only [restrictA, mem_filter, and_iff_left_iff_imp]
    exact fun hk => h (mem_domA hk)
  · intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.mp hk; simp [restrictA, h1, h2]

private lemma restrictA_mono {q p : Cond} (h : CondLe q p) (B : Finset ℕ) :
    CondLe (restrictA q B) (restrictA p B) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hk; exact mem_filter.mpr ⟨h.1 h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hk
    simp [restrictA, h1, h.1 h1, h2, h.2 k h1]

private lemma compat_of_le_restrictA {q p : Cond} {B : Finset ℕ}
    (hq : CondLe q (restrictA p B)) (hdisj : ∀ a, a ∈ domA q → a ∈ domA p → a ∈ B) :
    Compat q p := by
  intro k hkq hkp
  have hkB : k.1 ∈ B := hdisj k.1 (mem_domA hkq) (mem_domA hkp)
  have hkr : k ∈ (restrictA p B).dom := mem_filter.mpr ⟨hkp, hkB⟩
  rw [hq.2 k hkr]; simp [restrictA, hkp, hkB]

private noncomputable def actCond (g : PAut) (p : Cond) : Cond where
  dom := p.dom.image (fun k => (g.1 k.1, k.2))
  val := fun k => p.val (g.1.symm k.1, k.2)
  norm := fun k hk => p.norm _ fun h => hk (mem_image.mpr ⟨(g.1.symm k.1, k.2), h, by simp⟩)

private lemma mem_actCond_dom {g : PAut} {p : Cond} {k : ℕ × ℕ} :
    k ∈ (actCond g p).dom ↔ (g.1.symm k.1, k.2) ∈ p.dom := by
  simp only [actCond, mem_image]
  refine ⟨?_, fun h => ⟨(g.1.symm k.1, k.2), h, Prod.ext (g.1.apply_symm_apply k.1) rfl⟩⟩
  rintro ⟨⟨a, m⟩, ham, heq⟩
  cases heq; simpa using ham

private lemma actCond_one (p : Cond) : actCond pautOne p = p :=
  cond_ext (by ext ⟨a, m⟩; simp [mem_actCond_dom, pautOne]) (fun _ _ => rfl)

private lemma actCond_mul (g h : PAut) (p : Cond) :
    actCond (pautMul g h) p = actCond g (actCond h p) :=
  cond_ext (by ext ⟨a, m⟩; simp [mem_actCond_dom, pautMul]) (fun _ _ => rfl)

private lemma actCond_inv_cancel (g : PAut) (p : Cond) :
    actCond (pautInv g) (actCond g p) = p := by
  rw [← actCond_mul, paut_inv_mul, actCond_one]

private lemma actCond_cancel_inv (g : PAut) (p : Cond) :
    actCond g (actCond (pautInv g) p) = p := by
  rw [← actCond_mul, paut_mul_inv, actCond_one]

private lemma actCond_le_iff (g : PAut) {q p : Cond} :
    CondLe (actCond g q) (actCond g p) ↔ CondLe q p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h1 : (g.1 k.1, k.2) ∈ (actCond g p).dom := by simp [mem_actCond_dom, hk]
      have h2 := h.1 h1; simpa [mem_actCond_dom] using h2
    · have h1 : (g.1 k.1, k.2) ∈ (actCond g p).dom := by simp [mem_actCond_dom, hk]
      have h2 := h.2 _ h1; simpa [actCond] using h2
  · refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [mem_actCond_dom] at hk ⊢; exact h.1 hk
    · rw [mem_actCond_dom] at hk; exact h.2 _ hk

private lemma domA_actCond (g : PAut) (p : Cond) : domA (actCond g p) = (domA p).image g.1 := by
  ext a; simp only [domA, actCond, mem_image]
  constructor
  · rintro ⟨_, ⟨⟨b, m⟩, hbm, rfl⟩, rfl⟩; exact ⟨b, ⟨(b, m), hbm, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨⟨b', m⟩, hbm, rfl⟩, rfl⟩; exact ⟨(g.1 b', m), ⟨(b', m), hbm, rfl⟩, rfl⟩

private lemma actCond_fix {B : Finset ℕ} {g : PAut} (hg : g ∈ FixG B) {p : Cond}
    (hp : domA p ⊆ B) : actCond g p = p := by
  have hinv := fixG_inv hg
  apply cond_ext
  · ext ⟨a, m⟩
    simp only [mem_actCond_dom]
    constructor
    · intro h
      have hb : g.1.symm a ∈ B := hp (mem_domA h)
      have ha : g.1.symm a = a := by
        have h0 := hg _ hb; rw [g.1.apply_symm_apply] at h0; exact h0.symm
      rwa [ha] at h
    · intro h
      have ha : a ∈ B := hp (mem_domA h)
      rw [show g.1.symm a = a from hinv a ha]; exact h
  · intro ⟨a, m⟩ h
    rw [mem_actCond_dom] at h
    have hb : g.1.symm a ∈ B := hp (mem_domA h)
    have ha : g.1.symm a = a := by
      have h0 := hg _ hb; rw [g.1.apply_symm_apply] at h0; exact h0.symm
    show p.val (g.1.symm a, m) = p.val (a, m); rw [ha]

private lemma actCond_single (g : PAut) (a m : ℕ) (b : Bool) :
    actCond g (singleCond (a, m) b) = singleCond (g.1 a, m) b := by
  apply cond_ext
  · ext ⟨x, l⟩; simp [actCond, singleCond]
  · intro ⟨x, l⟩ hk
    simp only [actCond, singleCond, mem_image, mem_singleton, Prod.mk.injEq] at hk ⊢
    rcases hk with ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩
    simp

/-- Regular open downward-closed subsets of `Cond` (complete Boolean algebra). -/
private def IsRegOpen (U : Set Cond) : Prop :=
  (∀ p ∈ U, ∀ q, CondLe q p → q ∈ U) ∧
  (∀ p, (∀ q, CondLe q p → ∃ r, CondLe r q ∧ r ∈ U) → p ∈ U)

private abbrev RO := { U : Set Cond // IsRegOpen U }

private lemma ro_down (U : RO) {p q : Cond} (hp : p ∈ U.1) (hq : CondLe q p) : q ∈ U.1 :=
  U.2.1 p hp q hq

private lemma ro_dense (U : RO) {p : Cond}
    (h : ∀ q, CondLe q p → ∃ r, CondLe r q ∧ r ∈ U.1) : p ∈ U.1 :=
  U.2.2 p h

private lemma ro_ext {U V : RO} (h : ∀ p, p ∈ U.1 ↔ p ∈ V.1) : U = V :=
  Subtype.ext (Set.ext h)

private def roTop : RO :=
  ⟨Set.univ, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

private def roBot : RO :=
  ⟨∅, fun _ h => False.elim h, fun p h => let ⟨_, _, hr⟩ := h p (condLe_refl p); hr⟩

private lemma roBot_ne_roTop : roBot ≠ roTop := fun h => by
  have : topCond ∈ roBot.1 := h ▸ trivial
  exact this

private lemma eq_roTop_iff {U : RO} : U = roTop ↔ topCond ∈ U.1 :=
  ⟨fun h => h ▸ trivial, fun h => ro_ext fun p =>
    ⟨fun _ => trivial, fun _ => ro_down U h (condLe_top p)⟩⟩

private def roHimp (U V : RO) : RO :=
  ⟨{ p | ∀ q, CondLe q p → q ∈ U.1 → q ∈ V.1 },
   fun _ hp _ hqp r hrq hrU => hp r (condLe_trans hrq hqp) hrU,
   fun _ hp _ hqp hqU => ro_dense V fun q' hq'q =>
     let ⟨r, hrq', hr⟩ := hp q' (condLe_trans hq'q hqp)
     ⟨r, hrq', hr r (condLe_refl r) (ro_down U hqU (condLe_trans hrq' hq'q))⟩⟩

private def roCompl (U : RO) : RO := roHimp U roBot

private lemma mem_roCompl {U : RO} {p : Cond} :
    p ∈ (roCompl U).1 ↔ ∀ q, CondLe q p → q ∉ U.1 := Iff.rfl

private def roOr (U V : RO) : RO := roHimp (roCompl U) V

private lemma mem_roOr {U V : RO} {p : Cond} :
    p ∈ (roOr U V).1 ↔ ∀ q, CondLe q p → ∃ r, CondLe r q ∧ (r ∈ U.1 ∨ r ∈ V.1) := by
  constructor
  · intro hp q hqp
    by_cases hex : ∃ r, CondLe r q ∧ r ∈ U.1
    · obtain ⟨r, hrq, hrU⟩ := hex; exact ⟨r, hrq, Or.inl hrU⟩
    · refine ⟨q, condLe_refl q, Or.inr (hp q hqp fun r hrq hrU => hex ⟨r, hrq, hrU⟩)⟩
  · intro hp q hqp hqnU
    exact ro_dense V fun q' hq'q => by
      obtain ⟨r, hrq', hrUV⟩ := hp q' (condLe_trans hq'q hqp)
      rcases hrUV with hrU | hrV
      · exact absurd hrU (hqnU r (condLe_trans hrq' hq'q))
      · exact ⟨r, hrq', hrV⟩

private def roInf (U V : RO) : RO :=
  ⟨U.1 ∩ V.1,
   fun _ hp _ hqp => ⟨ro_down U hp.1 hqp, ro_down V hp.2 hqp⟩,
   fun _ hp => ⟨ro_dense U fun q hq => let ⟨r, hr, hUV⟩ := hp q hq; ⟨r, hr, hUV.1⟩,
                ro_dense V fun q hq => let ⟨r, hr, hUV⟩ := hp q hq; ⟨r, hr, hUV.2⟩⟩⟩

private lemma roCompl_roCompl (U : RO) : roCompl (roCompl U) = U := by
  apply ro_ext; intro p; constructor
  · intro hp
    refine ro_dense U fun q hqp => ?_
    by_contra hno
    exact hp q hqp fun r hrq hrU => hno ⟨r, hrq, hrU⟩
  · intro hp q hqp hqnU
    exact hqnU q (condLe_refl q) (ro_down U hp hqp)

private lemma roAnd_eq_roInf (U V : RO) : roCompl (roHimp U (roCompl V)) = roInf U V := by
  apply ro_ext; intro p; constructor
  · intro hp
    refine ⟨ro_dense U fun q hqp => ?_, ro_dense V fun q hqp => ?_⟩
    · by_contra hno
      exact hp q hqp fun r hrq hrU _ _ _ => hno ⟨r, hrq, hrU⟩
    · by_contra hno
      exact hp q hqp fun r hrq _ s hsr hsV => hno ⟨s, condLe_trans hsr hrq, hsV⟩
  · intro ⟨hpU, hpV⟩ q hqp hq
    exact hq q (condLe_refl q) (ro_down U hpU hqp) q (condLe_refl q) (ro_down V hpV hqp)

private def roIff (U V : RO) : RO := roInf (roHimp U V) (roHimp V U)

private def roIInf {ι : Sort*} (f : ι → RO) : RO :=
  ⟨{ p | ∀ i, p ∈ (f i).1 },
   fun _ hp _ hqp i => ro_down (f i) (hp i) hqp,
   fun _ hp i => ro_dense (f i) fun q hq => let ⟨r, hr, hfi⟩ := hp q hq; ⟨r, hr, hfi i⟩⟩

private def roISup {ι : Sort*} (f : ι → RO) : RO :=
  roCompl (roIInf fun i => roCompl (f i))

private lemma mem_roISup {ι : Sort*} {f : ι → RO} {p : Cond} :
    p ∈ (roISup f).1 ↔ ∀ q, CondLe q p → ∃ r, CondLe r q ∧ ∃ i, r ∈ (f i).1 := by
  constructor
  · intro hp q hqp
    by_contra hno
    exact hp q hqp fun i r hrq hrfi => hno ⟨r, hrq, i, hrfi⟩
  · intro hp q hqp hqall
    obtain ⟨r, hrq, i, hrfi⟩ := hp q hqp
    exact hqall i r hrq hrfi

private lemma le_roISup {ι : Sort*} (f : ι → RO) (i : ι) {p : Cond} (hp : p ∈ (f i).1) :
    p ∈ (roISup f).1 :=
  mem_roISup.mpr fun q hqp => ⟨q, condLe_refl q, i, ro_down (f i) hp hqp⟩

private def prin (p₀ : Cond) : RO :=
  ⟨{ p | ∀ q, CondLe q p → ∃ r, CondLe r q ∧ CondLe r p₀ },
   fun _ hp _ hqp q' hq' => hp q' (condLe_trans hq' hqp),
   fun _ hp q hqp =>
     let ⟨r, hrq, hr⟩ := hp q hqp
     let ⟨s, hsr, hs₀⟩ := hr r (condLe_refl r)
     ⟨s, condLe_trans hsr hrq, hs₀⟩⟩

private lemma mem_prin_of_le {p p₀ : Cond} (h : CondLe p p₀) : p ∈ (prin p₀).1 :=
  fun q hqp => ⟨q, condLe_refl q, condLe_trans hqp h⟩

private noncomputable def actRO (g : PAut) (U : RO) : RO :=
  ⟨{ p | actCond (pautInv g) p ∈ U.1 },
   fun _ hp _ hqp => ro_down U hp ((actCond_le_iff _).mpr hqp),
   fun p hp => ro_dense U fun q hq => by
     have h1 : CondLe (actCond g q) p := by
       have := (actCond_le_iff g).mpr hq; rwa [actCond_cancel_inv] at this
     obtain ⟨r, hrq, hrU⟩ := hp (actCond g q) h1
     refine ⟨actCond (pautInv g) r, ?_, hrU⟩
     have := (actCond_le_iff (pautInv g)).mpr hrq; rwa [actCond_inv_cancel] at this⟩

private lemma mem_actRO_iff (g : PAut) (U : RO) (p : Cond) :
    actCond g p ∈ (actRO g U).1 ↔ p ∈ U.1 := by
  show actCond (pautInv g) (actCond g p) ∈ U.1 ↔ p ∈ U.1
  rw [actCond_inv_cancel]

private lemma actRO_one (U : RO) : actRO pautOne U = U :=
  ro_ext fun p => by
    show actCond (pautInv pautOne) p ∈ U.1 ↔ p ∈ U.1
    have h1 : pautInv pautOne = pautOne := Subtype.ext (Equiv.ext fun _ => rfl)
    rw [h1, actCond_one]

private lemma actRO_mul (g h : PAut) (U : RO) : actRO (pautMul g h) U = actRO g (actRO h U) :=
  ro_ext fun p => by
    show actCond (pautInv (pautMul g h)) p ∈ U.1 ↔
      actCond (pautInv h) (actCond (pautInv g) p) ∈ U.1
    rw [← actCond_mul]
    have : pautInv (pautMul g h) = pautMul (pautInv h) (pautInv g) :=
      Subtype.ext (Equiv.ext fun _ => rfl)
    rw [this]

private lemma actRO_bot (g : PAut) : actRO g roBot = roBot := ro_ext fun _ => Iff.rfl
private lemma actRO_top (g : PAut) : actRO g roTop = roTop := ro_ext fun _ => Iff.rfl

private lemma actRO_himp (g : PAut) (U V : RO) :
    actRO g (roHimp U V) = roHimp (actRO g U) (actRO g V) := by
  apply ro_ext; intro p; constructor
  · intro hp q hqp hqU
    exact hp (actCond (pautInv g) q) ((actCond_le_iff _).mpr hqp) hqU
  · intro hp q hqp hqU
    have h1 : CondLe (actCond g q) p := by
      simpa [actCond_cancel_inv] using (actCond_le_iff g).mpr hqp
    have h2 : actCond g q ∈ (actRO g U).1 := (mem_actRO_iff g U q).mpr hqU
    exact (mem_actRO_iff g V q).mp (hp _ h1 h2)

private lemma actRO_compl (g : PAut) (U : RO) : actRO g (roCompl U) = roCompl (actRO g U) :=
  actRO_himp g U roBot

private lemma actRO_inf (g : PAut) (U V : RO) :
    actRO g (roInf U V) = roInf (actRO g U) (actRO g V) := ro_ext fun _ => Iff.rfl

private lemma actRO_iff (g : PAut) (U V : RO) :
    actRO g (roIff U V) = roIff (actRO g U) (actRO g V) := by
  simp only [roIff, actRO_inf, actRO_himp]

private lemma actRO_iInf {ι : Sort*} (g : PAut) (f : ι → RO) :
    actRO g (roIInf f) = roIInf (fun i => actRO g (f i)) := ro_ext fun _ => Iff.rfl

private lemma actRO_iSup {ι : Sort*} (g : PAut) (f : ι → RO) :
    actRO g (roISup f) = roISup (fun i => actRO g (f i)) := by
  simp only [roISup, actRO_compl, actRO_iInf]

private lemma actRO_prin (g : PAut) (p₀ : Cond) : actRO g (prin p₀) = prin (actCond g p₀) := by
  apply ro_ext; intro p; constructor
  · intro hp q hqp
    obtain ⟨r, hrq, hr₀⟩ := hp (actCond (pautInv g) q) ((actCond_le_iff _).mpr hqp)
    refine ⟨actCond g r, ?_, (actCond_le_iff g).mpr hr₀⟩
    simpa [actCond_cancel_inv] using (actCond_le_iff g).mpr hrq
  · intro hp q hqp
    have h1 : CondLe (actCond g q) p := by
      simpa [actCond_cancel_inv] using (actCond_le_iff g).mpr hqp
    obtain ⟨r, hrq, hr₀⟩ := hp (actCond g q) h1
    refine ⟨actCond (pautInv g) r, ?_, ?_⟩
    · simpa [actCond_inv_cancel] using (actCond_le_iff (pautInv g)).mpr hrq
    · simpa [actCond_inv_cancel] using (actCond_le_iff (pautInv g)).mpr hr₀

private lemma actRO_eq_top_iff (g : PAut) (U : RO) : actRO g U = roTop ↔ U = roTop := by
  rw [eq_roTop_iff, eq_roTop_iff]
  have htop : actCond (pautInv g) topCond = topCond :=
    cond_ext (by simp [actCond, topCond]) (fun _ h => by simp [actCond, topCond] at h)
  show actCond (pautInv g) topCond ∈ U.1 ↔ topCond ∈ U.1
  rw [htop]

/-- Boolean-valued names over `RO` (with index types in `Type 0`). -/
private inductive BName : Type 1
  | mk (α : Type 0) (elem : α → BName) (val : α → RO) : BName

private noncomputable def actName (g : PAut) : BName → BName
  | BName.mk α elem val => BName.mk α (fun i => actName g (elem i)) (fun i => actRO g (val i))

private lemma actName_one : ∀ x : BName, actName pautOne x = x
  | BName.mk α elem val => by
    simp only [actName, actRO_one]
    congr; funext i; exact actName_one (elem i)

private lemma actName_mul (g h : PAut) : ∀ x : BName,
    actName (pautMul g h) x = actName g (actName h x)
  | BName.mk α elem val => by
    simp only [actName, actRO_mul]
    congr; funext i; exact actName_mul g h (elem i)

/-- Boolean-valued equality `⟦x = y⟧ ∈ RO` via mutual structural recursion. -/
private noncomputable def bEq : BName → BName → RO
  | BName.mk α ea va, BName.mk β eb vb =>
      roInf
        (roIInf fun i : α => roHimp (va i)
          (roISup fun j : β => roInf (vb j) (bEq (ea i) (eb j))))
        (roIInf fun j : β => roHimp (vb j)
          (roISup fun i : α => roInf (va i) (bEq (ea i) (eb j))))

/-- Boolean-valued membership `⟦x ∈ y⟧ ∈ RO`. -/
private noncomputable def bMem (x : BName) : BName → RO
  | BName.mk β eb vb => roISup fun j : β => roInf (vb j) (bEq x (eb j))

private lemma bEq_def (α : Type 0) (ea : α → BName) (va : α → RO)
    (β : Type 0) (eb : β → BName) (vb : β → RO) :
    bEq (BName.mk α ea va) (BName.mk β eb vb) =
      roInf
        (roIInf fun i : α => roHimp (va i) (bMem (ea i) (BName.mk β eb vb)))
        (roIInf fun j : β => roHimp (vb j)
          (roISup fun i : α => roInf (va i) (bEq (ea i) (eb j)))) := rfl

private lemma bEq_refl : ∀ x : BName, bEq x x = roTop
  | BName.mk α ea va => by
    rw [eq_roTop_iff]
    refine ⟨fun i q _ hq => ?_, fun j q _ hq => ?_⟩
    · exact le_roISup _ i ⟨hq, by rw [bEq_refl (ea i)]; trivial⟩
    · exact le_roISup _ j ⟨hq, by rw [bEq_refl (ea j)]; trivial⟩

private lemma bEq_symm : ∀ x y : BName, bEq x y = bEq y x
  | BName.mk α ea va, BName.mk β eb vb => by
    have ih : ∀ i j, bEq (ea i) (eb j) = bEq (eb j) (ea i) := fun i j => bEq_symm (ea i) (eb j)
    apply ro_ext; intro p
    simp only [bEq, ih]
    exact And.comm

private lemma mem_bEq_iff {α β : Type 0} {ea : α → BName} {va : α → RO}
    {eb : β → BName} {vb : β → RO} {p : Cond} :
    p ∈ (bEq (BName.mk α ea va) (BName.mk β eb vb)).1 ↔
      (∀ i q, CondLe q p → q ∈ (va i).1 → q ∈ (bMem (ea i) (BName.mk β eb vb)).1) ∧
      (∀ j q, CondLe q p → q ∈ (vb j).1 → q ∈ (bMem (eb j) (BName.mk α ea va)).1) := by
  simp only [bEq, bMem]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun q =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_)
  have : (fun i => roInf (va i) (bEq (ea i) (eb j))) =
      (fun i => roInf (va i) (bEq (eb j) (ea i))) :=
    funext fun i => by rw [bEq_symm]
  rw [this]

private lemma bEq_trans : ∀ {x y z : BName} {p : Cond},
    p ∈ (bEq x y).1 → p ∈ (bEq y z).1 → p ∈ (bEq x z).1
  | BName.mk α ea va, BName.mk β eb vb, BName.mk γ ec vc, p, hxy, hyz => by
    rw [mem_bEq_iff] at hxy hyz ⊢
    refine ⟨fun i q hqp hqva => ?_, fun k q hqp hqvc => ?_⟩
    · refine mem_roISup.mpr fun q₁ hq₁q => ?_
      have h1 := hxy.1 i q hqp hqva
      obtain ⟨q₂, hq₂₁, j, hq₂vb, hq₂eq⟩ := mem_roISup.mp h1 q₁ hq₁q
      have h2 := hyz.1 j q₂ (condLe_trans hq₂₁ (condLe_trans hq₁q hqp)) hq₂vb
      obtain ⟨q₃, hq₃₂, k, hq₃vc, hq₃eq⟩ := mem_roISup.mp h2 q₂ (condLe_refl q₂)
      exact ⟨q₃, condLe_trans hq₃₂ hq₂₁, k, hq₃vc,
        bEq_trans (ro_down _ hq₂eq hq₃₂) hq₃eq⟩
    · refine mem_roISup.mpr fun q₁ hq₁q => ?_
      have h1 := hyz.2 k q hqp hqvc
      obtain ⟨q₂, hq₂₁, j, hq₂vb, hq₂eq⟩ := mem_roISup.mp h1 q₁ hq₁q
      have h2 := hxy.2 j q₂ (condLe_trans hq₂₁ (condLe_trans hq₁q hqp)) hq₂vb
      obtain ⟨q₃, hq₃₂, i, hq₃va, hq₃eq⟩ := mem_roISup.mp h2 q₂ (condLe_refl q₂)
      exact ⟨q₃, condLe_trans hq₃₂ hq₂₁, i, hq₃va,
        bEq_trans (ro_down _ hq₂eq hq₃₂) hq₃eq⟩

private lemma bMem_congr_left {x x' y : BName} {p : Cond}
    (hx : p ∈ (bEq x x').1) (hm : p ∈ (bMem x y).1) : p ∈ (bMem x' y).1 := by
  cases y with | mk β eb vb =>
  refine mem_roISup.mpr fun q hqp => ?_
  obtain ⟨r, hrq, j, hrv, hreq⟩ := mem_roISup.mp hm q hqp
  have hxx' : r ∈ (bEq x' x).1 := by rw [bEq_symm]; exact ro_down _ hx (condLe_trans hrq hqp)
  exact ⟨r, hrq, j, hrv, bEq_trans hxx' hreq⟩

private lemma bMem_congr_right {x y y' : BName} {p : Cond}
    (hy : p ∈ (bEq y y').1) (hm : p ∈ (bMem x y).1) : p ∈ (bMem x y').1 := by
  cases y with | mk α ea va =>
  cases y' with | mk β eb vb =>
  rw [mem_bEq_iff] at hy
  refine mem_roISup.mpr fun q hqp => ?_
  obtain ⟨r, hrq, i, hrva, hreq⟩ := mem_roISup.mp hm q hqp
  have h1 := hy.1 i r (condLe_trans hrq hqp) hrva
  obtain ⟨s, hsr, j, hsvb, hseq⟩ := mem_roISup.mp h1 r (condLe_refl r)
  exact ⟨s, condLe_trans hsr hrq, j, hsvb, bEq_trans (ro_down _ hreq hsr) hseq⟩

private lemma bMem_congr {x x' y y' : BName} {p : Cond}
    (hx : p ∈ (bEq x x').1) (hy : p ∈ (bEq y y').1) (hm : p ∈ (bMem x y).1) :
    p ∈ (bMem x' y').1 :=
  bMem_congr_right hy (bMem_congr_left hx hm)

private lemma bEq_symm_mem {x y : BName} {p : Cond} (h : p ∈ (bEq x y).1) : p ∈ (bEq y x).1 := by
  rwa [bEq_symm]

private lemma bMem_mk_of_val {α : Type 0} (ea : α → BName) (va : α → RO) (i : α) {p : Cond}
    (hp : p ∈ (va i).1) : p ∈ (bMem (ea i) (BName.mk α ea va)).1 :=
  le_roISup _ i ⟨hp, by rw [bEq_refl]; trivial⟩

private lemma actRO_bEq (g : PAut) : ∀ x y : BName,
    actRO g (bEq x y) = bEq (actName g x) (actName g y)
  | BName.mk α ea va, BName.mk β eb vb => by
    simp only [bEq, actName, actRO_inf, actRO_iInf, actRO_himp, actRO_iSup]
    congr 1
    · congr 1; funext i; congr 2; funext j; rw [actRO_bEq g (ea i) (eb j)]
    · congr 1; funext j; congr 2; funext i; rw [actRO_bEq g (ea i) (eb j)]

private lemma actRO_bMem (g : PAut) (x : BName) : ∀ y : BName,
    actRO g (bMem x y) = bMem (actName g x) (actName g y)
  | BName.mk β eb vb => by
    simp only [bMem, actName, actRO_iSup, actRO_inf]
    congr 1; funext j; rw [actRO_bEq g x (eb j)]

/-- `x` has support `B` if every `g ∈ FixG B` fixes `x` with Boolean value `⊤`. -/
private def HasSupp (B : Finset ℕ) (x : BName) : Prop :=
  ∀ g ∈ FixG B, bEq (actName g x) x = roTop

private lemma hasSupp_mono {B₁ B₂ : Finset ℕ} (h : B₁ ⊆ B₂) {x : BName} (hx : HasSupp B₁ x) :
    HasSupp B₂ x := fun g hg => hx g (fixG_anti h hg)

private lemma hasSupp_mem {B : Finset ℕ} {x : BName} (hx : HasSupp B x) {g : PAut}
    (hg : g ∈ FixG B) (p : Cond) : p ∈ (bEq (actName g x) x).1 := by
  rw [hx g hg]; trivial

private lemma hasSupp_act (g : PAut) {B : Finset ℕ} {x : BName} (hx : HasSupp B x) :
    HasSupp (B.image g.1) (actName g x) := by
  intro h hh
  have hconj : pautMul (pautInv g) (pautMul h g) ∈ FixG B := fun b hb => by
    have := hh (g.1 b) (mem_image_of_mem _ hb)
    show g.1.symm (h.1 (g.1 b)) = b
    rw [this, g.1.symm_apply_apply]
  have h1 := hx _ hconj
  rw [← actRO_eq_top_iff g, actRO_bEq, ← actName_mul,
    ← paut_mul_assoc, paut_mul_inv, paut_one_mul, actName_mul] at h1
  exact h1

private lemma hasSupp_congr {B : Finset ℕ} {x y : BName} (hx : HasSupp B x)
    (hxy : bEq x y = roTop) : HasSupp B y := by
  intro g hg
  rw [eq_roTop_iff]
  have h1 : topCond ∈ (bEq x y).1 := eq_roTop_iff.mp hxy
  have h2 : topCond ∈ (bEq (actName g x) (actName g y)).1 :=
    eq_roTop_iff.mp (actRO_bEq g x y ▸ (actRO_eq_top_iff g _).mpr hxy)
  exact bEq_trans (bEq_symm_mem h2) (bEq_trans (hasSupp_mem hx hg topCond) h1)

private def IsSym (x : BName) : Prop :=
  ∃ B : Finset ℕ, PClosed B ∧ HasSupp B x

/-- Hereditarily symmetric Boolean-valued names `HS`. -/
private inductive IsHS : BName → Prop
  | mk {α : Type 0} {ea : α → BName} {va : α → RO} :
      IsSym (BName.mk α ea va) → (∀ i : α, IsHS (ea i)) → IsHS (BName.mk α ea va)

private lemma isHS_sym {x : BName} (hx : IsHS x) : IsSym x := by
  cases hx with | mk hs _ => exact hs

private lemma isHS_act (g : PAut) : ∀ {x : BName}, IsHS x → IsHS (actName g x)
  | BName.mk _ _ _, IsHS.mk ⟨B, hBcl, hBs⟩ hch =>
      IsHS.mk ⟨B.image g.1, pclosed_image g hBcl, hasSupp_act g hBs⟩
        (fun i => isHS_act g (hch i))

private abbrev HS := { x : BName // IsHS x }

private noncomputable def suppOf (x : HS) : Finset ℕ := choose (isHS_sym x.2)
private lemma suppOf_closed (x : HS) : PClosed (suppOf x) := (choose_spec (isHS_sym x.2)).1
private lemma suppOf_has (x : HS) : HasSupp (suppOf x) x.1 := (choose_spec (isHS_sym x.2)).2

private noncomputable def actHS (g : PAut) (x : HS) : HS := ⟨actName g x.1, isHS_act g x.2⟩

/-- Homogeneity restriction lemma for any `FixG C`-invariant `RO` value. -/
private lemma forces_restrictA {C : Finset ℕ} (hC : PClosed C) {U : RO}
    (hinv : ∀ g ∈ FixG C, actRO g U = U) {q : Cond} (hq : q ∈ U.1) :
    restrictA q C ∈ U.1 := by
  refine ro_dense U fun r hr => ?_
  let B := pcl (C ∪ domA q)
  let D := pcl (C ∪ domA r)
  have hCB : C ⊆ B := subset_union_left.trans (subset_pcl _)
  have hCD : C ⊆ D := subset_union_left.trans (subset_pcl _)
  obtain ⟨g, hgC, hinter⟩ := free_copy hC (pcl_closed _) (pcl_closed _) hCB hCD
  have hres : restrictA (actCond g q) C = restrictA q C := by
    apply cond_ext
    · ext ⟨a, m⟩; simp only [restrictA, mem_filter, mem_actCond_dom]
      exact and_congr_left fun ha => by rw [show g.1.symm a = a from fixG_inv hgC a ha]
    · intro ⟨a, m⟩ hk
      obtain ⟨hkm, ha⟩ := mem_filter.mp hk
      have hsym : g.1.symm a = a := fixG_inv hgC a ha
      have hkm' : (a, m) ∈ q.dom := by rw [mem_actCond_dom, hsym] at hkm; exact hkm
      simp only [restrictA, hkm, hkm', ha, and_self, ↓reduceIte]
      show q.val (g.1.symm a, m) = q.val (a, m); rw [hsym]
  have hcomp : Compat r (actCond g q) := by
    refine compat_of_le_restrictA (hres.symm ▸ hr) fun a har hagq => ?_
    have haD : a ∈ D := subset_pcl _ (mem_union_right _ har)
    have haB : a ∈ B.image g.1 := by
      rw [domA_actCond] at hagq
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hagq
      exact mem_image_of_mem _ (subset_pcl _ (mem_union_right _ hb))
    exact hinter ▸ mem_inter.mpr ⟨haB, haD⟩
  have hgqU : actCond g q ∈ U.1 := hinv g hgC ▸ (mem_actRO_iff g U q).mpr hq
  exact ⟨merge r (actCond g q), merge_le_left _ _, ro_down U hgqU (merge_le_right hcomp)⟩

private lemma forces_restrictA_bEq {C : Finset ℕ} (hC : PClosed C) {x y : BName}
    (hx : HasSupp C x) (hy : HasSupp C y) {q : Cond} (hq : q ∈ (bEq x y).1) :
    restrictA q C ∈ (bEq x y).1 := by
  refine forces_restrictA hC (fun g hg => ?_) hq
  rw [actRO_bEq]; apply ro_ext; intro p
  exact ⟨fun hp => bEq_trans (bEq_symm_mem (hasSupp_mem hx hg p))
            (bEq_trans hp (hasSupp_mem hy hg p)),
         fun hp => bEq_trans (hasSupp_mem hx hg p)
            (bEq_trans hp (bEq_symm_mem (hasSupp_mem hy hg p)))⟩

/-- Core step of Support Reduction: disjoint case `(h B₁) ∩ B₁ = B₁ ∩ B₂`. -/
private lemma support_reduction_disjoint {B₁ B₂ : Finset ℕ}
    (hB₁ : PClosed B₁) (hB₂ : PClosed B₂) {a₁ a₂ : BName}
    (ha₁ : HasSupp B₁ a₁) (ha₂ : HasSupp B₂ a₂) {q₀ : Cond}
    (hdom : domA q₀ ⊆ pcl (B₁ ∪ B₂)) (hq₀ : q₀ ∈ (bEq a₁ a₂).1)
    {h : PAut} (hh : h ∈ FixG (B₁ ∩ B₂)) (hdisj : (B₁.image h.1) ∩ B₁ = B₁ ∩ B₂)
    {r : Cond} (hr₁ : CondLe r q₀) (hr₂ : CondLe r (actCond h q₀)) :
    r ∈ (bEq a₁ (actName h a₁)).1 := by
  set B₀ := B₁ ∩ B₂
  set C := pcl (B₁ ∪ B₂)
  have hC : PClosed C := pcl_closed _
  have hB₁C : B₁ ⊆ C := subset_union_left.trans (subset_pcl _)
  have hB₂C : B₂ ⊆ C := subset_union_right.trans (subset_pcl _)
  refine ro_dense _ fun r' hr'r => ?_
  have hr'₁ : CondLe r' q₀ := condLe_trans hr'r hr₁
  have hr'₂ : CondLe r' (actCond h q₀) := condLe_trans hr'r hr₂
  let D := pcl (C ∪ B₁.image h.1 ∪ domA r')
  have hCD : C ⊆ D := (subset_union_left.trans subset_union_left).trans (subset_pcl _)
  have hB₁hD : B₁.image h.1 ⊆ D :=
    (subset_union_right.trans subset_union_left).trans (subset_pcl _)
  have hr'D : domA r' ⊆ D := subset_union_right.trans (subset_pcl _)
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁₂, hint₁, hint₂, hint₁₂⟩ :=
    joint_copy (pcl_closed _) hB₁ hB₂ hC rfl hB₁C hB₂C hCD h hh hB₁hD hdisj
  have hcomp_r1 : Compat r' (actCond g₁ q₀) := by
    intro ⟨a, m⟩ hkr hkg
    rw [mem_actCond_dom] at hkg
    have haD : a ∈ D := hr'D (mem_domA hkr)
    have haC1 : a ∈ C.image g₁.1 := by
      have : g₁.1.symm a ∈ C := hdom (mem_domA hkg)
      exact mem_image.mpr ⟨g₁.1.symm a, this, g₁.1.apply_symm_apply a⟩
    have haB₁ : a ∈ B₁ := hint₁ ▸ mem_inter.mpr ⟨haC1, haD⟩
    have hsym : g₁.1.symm a = a := fixG_inv hg₁ a haB₁
    show r'.val (a, m) = q₀.val (g₁.1.symm a, m)
    rw [hsym] at hkg ⊢; exact hr'₁.2 (a, m) hkg
  have hcomp_r2 : Compat r' (actCond g₂ q₀) := by
    intro ⟨a, m⟩ hkr hkg
    rw [mem_actCond_dom] at hkg
    have haD : a ∈ D := hr'D (mem_domA hkr)
    have haC2 : a ∈ C.image g₂.1 :=
      mem_image.mpr ⟨g₂.1.symm a, hdom (mem_domA hkg), g₂.1.apply_symm_apply a⟩
    have haB₁h : a ∈ B₁.image h.1 := hint₂ ▸ mem_inter.mpr ⟨haC2, haD⟩
    obtain ⟨b, hb₁, rfl⟩ := mem_image.mp haB₁h
    have hgb : g₂.1.symm (h.1 b) = b := g₂.1.injective (by rw [g₂.1.apply_symm_apply, hg₂ b hb₁])
    have hhb : (h.1 b, m) ∈ (actCond h q₀).dom := by
      rw [mem_actCond_dom, h.1.symm_apply_apply]; rwa [hgb] at hkg
    have := hr'₂.2 (h.1 b, m) hhb
    simpa [actCond, hgb] using this
  have hcomp_12 : Compat (actCond g₁ q₀) (actCond g₂ q₀) := by
    intro ⟨a, m⟩ hk1 hk2
    rw [mem_actCond_dom] at hk1 hk2
    have ha1 : a ∈ C.image g₁.1 :=
      mem_image.mpr ⟨g₁.1.symm a, hdom (mem_domA hk1), g₁.1.apply_symm_apply a⟩
    have ha2 : a ∈ C.image g₂.1 :=
      mem_image.mpr ⟨g₂.1.symm a, hdom (mem_domA hk2), g₂.1.apply_symm_apply a⟩
    obtain ⟨b, hb₂, rfl⟩ := mem_image.mp (hint₁₂ ▸ mem_inter.mpr ⟨ha1, ha2⟩)
    have hs2 : g₂.1.symm (g₁.1 b) = b :=
      g₂.1.injective (by rw [g₂.1.apply_symm_apply, ← hg₁₂ b hb₂])
    show q₀.val (g₁.1.symm (g₁.1 b), m) = q₀.val (g₂.1.symm (g₁.1 b), m)
    rw [g₁.1.symm_apply_apply, hs2]
  obtain ⟨s, hsr', hsg₁, hsg₂⟩ := merge3 hcomp_r1 hcomp_r2 hcomp_12
  have he1 : s ∈ (bEq (actName g₁ a₁) (actName g₁ a₂)).1 :=
    ro_down _ (actRO_bEq g₁ a₁ a₂ ▸ (mem_actRO_iff g₁ _ q₀).mpr hq₀) hsg₁
  have he2 : s ∈ (bEq (actName g₂ a₁) (actName g₂ a₂)).1 :=
    ro_down _ (actRO_bEq g₂ a₁ a₂ ▸ (mem_actRO_iff g₂ _ q₀).mpr hq₀) hsg₂
  have hf1 : s ∈ (bEq a₁ (actName g₁ a₁)).1 := bEq_symm_mem (hasSupp_mem ha₁ hg₁ s)
  have hf12 : s ∈ (bEq (actName g₁ a₂) (actName g₂ a₂)).1 := by
    have hfix : pautMul (pautInv g₁) g₂ ∈ FixG B₂ := fun b hb =>
      g₁.1.injective (by
        show g₁.1 (g₁.1.symm (g₂.1 b)) = g₁.1 b; rw [g₁.1.apply_symm_apply, hg₁₂ b hb])
    have ht := (actRO_eq_top_iff g₁ _).mpr (ha₂ _ hfix)
    rw [actRO_bEq, ← actName_mul, ← paut_mul_assoc, paut_mul_inv, paut_one_mul] at ht
    exact bEq_symm_mem (by rw [ht]; trivial)
  have hf2h : s ∈ (bEq (actName g₂ a₁) (actName h a₁)).1 := by
    have hfix : pautMul (pautInv h) g₂ ∈ FixG B₁ := fun b hb =>
      h.1.injective (by show h.1 (h.1.symm (g₂.1 b)) = h.1 b; rw [h.1.apply_symm_apply, hg₂ b hb])
    have ht := (actRO_eq_top_iff h _).mpr (ha₁ _ hfix)
    rw [actRO_bEq, ← actName_mul, ← paut_mul_assoc, paut_mul_inv, paut_one_mul] at ht
    rw [ht]; trivial
  exact ⟨s, hsr',
    bEq_trans hf1 (bEq_trans he1 (bEq_trans hf12 (bEq_trans (bEq_symm_mem he2) hf2h)))⟩

/-- Core step of Support Reduction for arbitrary `h ∈ FixG (B₁ ∩ B₂)`. -/
private lemma support_reduction_step {B₁ B₂ : Finset ℕ}
    (hB₁ : PClosed B₁) (hB₂ : PClosed B₂) {a₁ a₂ : BName}
    (ha₁ : HasSupp B₁ a₁) (ha₂ : HasSupp B₂ a₂) {q₀ : Cond}
    (hdom : domA q₀ ⊆ pcl (B₁ ∪ B₂)) (hq₀ : q₀ ∈ (bEq a₁ a₂).1)
    {h : PAut} (hh : h ∈ FixG (B₁ ∩ B₂))
    {r : Cond} (hr₁ : CondLe r q₀) (hr₂ : CondLe r (actCond h q₀)) :
    r ∈ (bEq a₁ (actName h a₁)).1 := by
  set B₀ := B₁ ∩ B₂
  have hB₀ : PClosed B₀ := pclosed_inter hB₁ hB₂
  set C := pcl (B₁ ∪ B₂)
  have hC : PClosed C := pcl_closed _
  have hB₁C : B₁ ⊆ C := subset_union_left.trans (subset_pcl _)
  have hB₀C : B₀ ⊆ C := inter_subset_left.trans hB₁C
  refine ro_dense _ fun r' hr'r => ?_
  let D := pcl (C ∪ C.image h.1 ∪ domA r')
  have hCD : C ⊆ D := (subset_union_left.trans subset_union_left).trans (subset_pcl _)
  have hChD : C.image h.1 ⊆ D :=
    (subset_union_right.trans subset_union_left).trans (subset_pcl _)
  have hr'D : domA r' ⊆ D := subset_union_right.trans (subset_pcl _)
  obtain ⟨h', hh', hinter⟩ := free_copy hB₀ hC (pcl_closed _) hB₀C (hB₀C.trans hCD)
  have hcomp : Compat r' (actCond h' q₀) := by
    intro ⟨a, m⟩ hkr hkh'
    rw [mem_actCond_dom] at hkh'
    have haD : a ∈ D := hr'D (mem_domA hkr)
    have haC' : a ∈ C.image h'.1 :=
      mem_image.mpr ⟨h'.1.symm a, hdom (mem_domA hkh'), h'.1.apply_symm_apply a⟩
    have ha₀ : a ∈ B₀ := hinter ▸ mem_inter.mpr ⟨haC', haD⟩
    have hsym : h'.1.symm a = a := fixG_inv hh' a ha₀
    show r'.val (a, m) = q₀.val (h'.1.symm a, m)
    rw [hsym] at hkh' ⊢
    exact (condLe_trans hr'r hr₁).2 (a, m) hkh'
  let s := merge r' (actCond h' q₀)
  have hsr' : CondLe s r' := merge_le_left _ _
  have hsq₀ : CondLe s q₀ := condLe_trans hsr' (condLe_trans hr'r hr₁)
  have hsh : CondLe s (actCond h q₀) := condLe_trans hsr' (condLe_trans hr'r hr₂)
  have hsh' : CondLe s (actCond h' q₀) := merge_le_right hcomp
  have hdisj1 : (B₁.image h'.1) ∩ B₁ = B₀ := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      exact hinter ▸ mem_inter.mpr ⟨image_subset_image hB₁C hx1, hCD (hB₁C hx2)⟩
    · intro x hx
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, hh' x hx⟩, (mem_inter.mp hx).1⟩
  have he1 : s ∈ (bEq a₁ (actName h' a₁)).1 :=
    support_reduction_disjoint hB₁ hB₂ ha₁ ha₂ hdom hq₀ hh' hdisj1 hsq₀ hsh'
  let h'' := pautMul (pautInv h) h'
  have hh'' : h'' ∈ FixG B₀ := fixG_mul (fixG_inv hh) hh'
  have hdisj2 : (B₁.image h''.1) ∩ B₁ = B₀ := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      obtain ⟨b, hb₁, hbx⟩ := mem_image.mp hx1
      have hxb : h.1 x = h'.1 b := by
        have h0 : h.1.symm (h'.1 b) = x := hbx
        rw [← h0, h.1.apply_symm_apply]
      have hhx₀ : h.1 x ∈ B₀ := hinter ▸ mem_inter.mpr
        ⟨hxb ▸ mem_image_of_mem _ (hB₁C hb₁), hChD (mem_image_of_mem _ (hB₁C hx2))⟩
      have hx_eq : x = h.1 x := by
        have h0 : h.1.symm (h.1 x) = h.1 x := fixG_inv hh (h.1 x) hhx₀
        rwa [h.1.symm_apply_apply] at h0
      rwa [hx_eq]
    · intro x hx
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, hh'' x hx⟩, (mem_inter.mp hx).1⟩
  have hs1 : CondLe (actCond (pautInv h) s) q₀ := by
    simpa [actCond_inv_cancel] using (actCond_le_iff (pautInv h)).mpr hsh
  have hs2 : CondLe (actCond (pautInv h) s) (actCond h'' q₀) := by
    simpa [h'', actCond_mul] using (actCond_le_iff (pautInv h)).mpr hsh'
  have he2' : actCond (pautInv h) s ∈ (bEq a₁ (actName h'' a₁)).1 :=
    support_reduction_disjoint hB₁ hB₂ ha₁ ha₂ hdom hq₀ hh'' hdisj2 hs1 hs2
  have he2 : s ∈ (bEq (actName h a₁) (actName h' a₁)).1 := by
    have : actCond h (actCond (pautInv h) s) ∈ (actRO h (bEq a₁ (actName h'' a₁))).1 :=
      (mem_actRO_iff h _ _).mpr he2'
    simpa [actCond_cancel_inv, actRO_bEq, h'', ← actName_mul, ← paut_mul_assoc,
      paut_mul_inv, paut_one_mul] using this
  exact ⟨s, hsr', bEq_trans he1 (bEq_symm_mem he2)⟩

/-- Support Reduction Theorem: if `a₁ ∈ HS` has support `B₁`, `a₂` has support `B₂` (both
`PClosed`), and `q₀` (with `domA q₀ ⊆ pcl (B₁ ∪ B₂)`) forces `a₁ = a₂`, then there exists
`a₀ ∈ HS` with support `B₁ ∩ B₂` such that `q₀` forces `a₀ = a₁`. -/
private lemma support_reduction {B₁ B₂ : Finset ℕ}
    (hB₁ : PClosed B₁) (hB₂ : PClosed B₂) {a₁ a₂ : BName}
    (hHS₁ : IsHS a₁) (ha₁ : HasSupp B₁ a₁) (ha₂ : HasSupp B₂ a₂)
    {q₀ : Cond} (hdom : domA q₀ ⊆ pcl (B₁ ∪ B₂)) (hq₀ : q₀ ∈ (bEq a₁ a₂).1) :
    ∃ a₀ : HS, HasSupp (B₁ ∩ B₂) a₀.1 ∧ q₀ ∈ (bEq a₀.1 a₁).1 := by
  cases hHS₁ with | @mk α ea va _ hch =>
  set B₀ := B₁ ∩ B₂
  let β : Type 0 := { h : PAut // h ∈ FixG B₀ } × α × Cond
  let ea₀ : β → BName := fun t => actName t.1.1 (ea t.2.1)
  let va₀ : β → RO := fun t =>
    if CondLe t.2.2 q₀ ∧ t.2.2 ∈ (va t.2.1).1 then prin (actCond t.1.1 t.2.2) else roBot
  let a₀ : BName := BName.mk β ea₀ va₀
  have hsupp : HasSupp B₀ a₀ := by
    intro g hg
    rw [eq_roTop_iff]; dsimp only [a₀, actName]; rw [mem_bEq_iff]
    refine ⟨fun ⟨h, i, s⟩ q _ hqv => ?_, fun ⟨h, i, s⟩ q _ hqv => ?_⟩
    · dsimp only [va₀] at hqv
      by_cases hc : CondLe s q₀ ∧ s ∈ (va i).1
      · simp only [hc, and_self, ↓reduceIte, actRO_prin, ← actCond_mul] at hqv
        let idx : β := ⟨⟨pautMul g h.1, fixG_mul hg h.2⟩, i, s⟩
        have hv : q ∈ (va₀ idx).1 := by simp [va₀, idx, hc, hqv]
        have heq : actName g (ea₀ (h, i, s)) = ea₀ idx := (actName_mul g h.1 (ea i)).symm
        rw [heq]; exact bMem_mk_of_val ea₀ va₀ idx hv
      · simp only [hc, ↓reduceIte, actRO_bot] at hqv; exact False.elim hqv
    · dsimp only [va₀] at hqv
      by_cases hc : CondLe s q₀ ∧ s ∈ (va i).1
      · simp only [hc, and_self, ↓reduceIte] at hqv
        let idx : β := ⟨⟨pautMul (pautInv g) h.1, fixG_mul (fixG_inv hg) h.2⟩, i, s⟩
        have hgh : pautMul g idx.1.1 = h.1 := by
          simp [idx, ← paut_mul_assoc, paut_mul_inv, paut_one_mul]
        have hv : q ∈ (actRO g (va₀ idx)).1 := by
          simp [va₀, idx, hc, actRO_prin, ← actCond_mul, hgh, hqv]
        have heq : ea₀ (h, i, s) = actName g (ea₀ idx) := by
          simp [ea₀, idx, ← actName_mul, hgh]
        rw [heq]
        exact bMem_mk_of_val (fun t => actName g (ea₀ t)) (fun t => actRO g (va₀ t)) idx hv
      · simp only [hc, ↓reduceIte] at hqv; exact False.elim hqv
  have hHS₀ : IsHS a₀ :=
    IsHS.mk ⟨B₀, pclosed_inter hB₁ hB₂, hsupp⟩ (fun t => isHS_act t.1.1 (hch t.2.1))
  refine ⟨⟨a₀, hHS₀⟩, hsupp, mem_bEq_iff.mpr ⟨?_, ?_⟩⟩
  · rintro ⟨h, i, s⟩ q hqq₀ hqv
    dsimp only [va₀] at hqv
    by_cases hc : CondLe s q₀ ∧ s ∈ (va i).1
    · simp only [hc, and_self, ↓reduceIte] at hqv
      refine ro_dense _ fun q' hq'q => ?_
      obtain ⟨r, hrq', hrhs⟩ := hqv q' hq'q
      have hrq₀ : CondLe r q₀ := condLe_trans hrq' (condLe_trans hq'q hqq₀)
      have hrhq₀ : CondLe r (actCond h.1 q₀) :=
        condLe_trans hrhs ((actCond_le_iff h.1).mpr hc.1)
      have hreq := support_reduction_step hB₁ hB₂ ha₁ ha₂ hdom hq₀ h.2 hrq₀ hrhq₀
      have hmem1 : s ∈ (bMem (ea i) (BName.mk α ea va)).1 := bMem_mk_of_val ea va i hc.2
      have hmem2 : actCond h.1 s ∈ (bMem (ea₀ (h, i, s)) (actName h.1 (BName.mk α ea va))).1 :=
        actRO_bMem h.1 (ea i) (BName.mk α ea va) ▸ (mem_actRO_iff h.1 _ s).mpr hmem1
      exact ⟨r, hrq', bMem_congr_right (bEq_symm_mem hreq) (ro_down _ hmem2 hrhs)⟩
    · simp only [hc, ↓reduceIte] at hqv; exact False.elim hqv
  · intro i q hqq₀ hqva
    let idx : β := ⟨⟨pautOne, fixG_one B₀⟩, i, q⟩
    have hv : q ∈ (va₀ idx).1 := by
      simp [va₀, idx, hqq₀, hqva, actCond_one, mem_prin_of_le (condLe_refl q)]
    have heq : ea i = ea₀ idx := (actName_one (ea i)).symm
    rw [heq]; exact bMem_mk_of_val ea₀ va₀ idx hv

/-! ## Section 3: Boolean-Valued Semantics, Soundness, and Full `ZF` in `HS` -/

private noncomputable def bVal : Formula → (ℕ → HS) → RO
  | Formula.bot, _ => roBot
  | Formula.eq x y, env => bEq (env x).1 (env y).1
  | Formula.mem x y, env => bMem (env x).1 (env y).1
  | Formula.imp φ ψ, env => roHimp (bVal φ env) (bVal ψ env)
  | Formula.all x φ, env => roIInf fun a : HS => bVal φ (Function.update env x a)

private lemma bVal_fnot (φ : Formula) (env : ℕ → HS) :
    bVal (fnot φ) env = roCompl (bVal φ env) := rfl

private lemma bVal_for (φ ψ : Formula) (env : ℕ → HS) :
    bVal (for_ φ ψ) env = roOr (bVal φ env) (bVal ψ env) := rfl

private lemma bVal_fand (φ ψ : Formula) (env : ℕ → HS) :
    bVal (fand φ ψ) env = roInf (bVal φ env) (bVal ψ env) := roAnd_eq_roInf _ _

private lemma bVal_fiff (φ ψ : Formula) (env : ℕ → HS) :
    bVal (fiff φ ψ) env = roIff (bVal φ env) (bVal ψ env) := roAnd_eq_roInf _ _

private lemma bVal_fex (x : ℕ) (φ : Formula) (env : ℕ → HS) :
    bVal (fex x φ) env = roISup fun a : HS => bVal φ (Function.update env x a) := rfl

private lemma bVal_congr : ∀ (φ : Formula) {env₁ env₂ : ℕ → HS} {p : Cond},
    (∀ x ∈ freeVars φ, p ∈ (bEq (env₁ x).1 (env₂ x).1).1) →
    (p ∈ (bVal φ env₁).1 ↔ p ∈ (bVal φ env₂).1)
  | Formula.bot, _, _, _, _ => Iff.rfl
  | Formula.eq x y, _, _, _, h => by
    have hx := h x (by simp [freeVars])
    have hy := h y (by simp [freeVars])
    exact ⟨fun hp => bEq_trans (bEq_symm_mem hx) (bEq_trans hp hy),
           fun hp => bEq_trans hx (bEq_trans hp (bEq_symm_mem hy))⟩
  | Formula.mem x y, _, _, _, h => by
    have hx := h x (by simp [freeVars])
    have hy := h y (by simp [freeVars])
    exact ⟨bMem_congr hx hy, bMem_congr (bEq_symm_mem hx) (bEq_symm_mem hy)⟩
  | Formula.imp φ ψ, _, _, p, h => by
    have hφ : ∀ q, CondLe q p → (q ∈ (bVal φ _).1 ↔ q ∈ (bVal φ _).1) := fun q hqp =>
      bVal_congr φ fun x hx => ro_down _ (h x (mem_union_left _ hx)) hqp
    have hψ : ∀ q, CondLe q p → (q ∈ (bVal ψ _).1 ↔ q ∈ (bVal ψ _).1) := fun q hqp =>
      bVal_congr ψ fun x hx => ro_down _ (h x (mem_union_right _ hx)) hqp
    exact ⟨fun hp q hqp hqφ => (hψ q hqp).mp (hp q hqp ((hφ q hqp).mpr hqφ)),
           fun hp q hqp hqφ => (hψ q hqp).mpr (hp q hqp ((hφ q hqp).mp hqφ))⟩
  | Formula.all x φ, env₁, env₂, p, h => by
    refine forall_congr' fun a => bVal_congr φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp only [Function.update_self]; rw [bEq_refl]; trivial
    · simp only [Function.update_of_ne hzx]
      exact h z (mem_erase.mpr ⟨hzx, hz⟩)

private lemma bVal_eq_of_agree {φ : Formula} {env₁ env₂ : ℕ → HS}
    (h : ∀ x ∈ freeVars φ, env₁ x = env₂ x) : bVal φ env₁ = bVal φ env₂ :=
  ro_ext fun p => bVal_congr φ fun x hx => by rw [h x hx, bEq_refl]; trivial

private lemma hasSupp_mk {B : Finset ℕ} {α : Type 0} {ea : α → BName} {va : α → RO}
    (h1 : ∀ (g : PAut), g ∈ FixG B → ∀ (i : α) (q : Cond),
      q ∈ (actRO g (va i)).1 → q ∈ (bMem (actName g (ea i)) (BName.mk α ea va)).1)
    (h2 : ∀ (g : PAut), g ∈ FixG B → ∀ (i : α) (q : Cond),
      q ∈ (va i).1 → q ∈ (bMem (ea i) (actName g (BName.mk α ea va))).1) :
    HasSupp B (BName.mk α ea va) := fun g hg =>
  eq_roTop_iff.mpr (mem_bEq_iff.mpr ⟨fun i q _ => h1 g hg i q, fun i q _ => h2 g hg i q⟩)

private lemma bVal_update_not_free {φ : Formula} {x : ℕ} (hx : x ∉ freeVars φ)
    (env : ℕ → HS) (a : HS) : bVal φ (Function.update env x a) = bVal φ env :=
  bVal_eq_of_agree fun z hz => Function.update_of_ne (fun h : z = x => hx (h ▸ hz)) a env

private lemma substVar_not_free (x y : ℕ) : ∀ {φ : Formula},
    x ∉ freeVars φ → substVar x y φ = φ
  | Formula.bot, _ => rfl
  | Formula.eq u v, h => by
    have hu : u ≠ x := fun he => h (by simp [freeVars, he])
    have hv : v ≠ x := fun he => h (by simp [freeVars, he])
    simp [substVar, hu, hv]
  | Formula.mem u v, h => by
    have hu : u ≠ x := fun he => h (by simp [freeVars, he])
    have hv : v ≠ x := fun he => h (by simp [freeVars, he])
    simp [substVar, hu, hv]
  | Formula.imp φ ψ, h => by
    have h1 : x ∉ freeVars φ := fun hm => h (mem_union_left _ hm)
    have h2 : x ∉ freeVars ψ := fun hm => h (mem_union_right _ hm)
    simp [substVar, substVar_not_free x y h1, substVar_not_free x y h2]
  | Formula.all z φ, h => by
    by_cases hzx : z = x
    · simp [substVar, hzx]
    · have h1 : x ∉ freeVars φ := fun hm => h (mem_erase.mpr ⟨Ne.symm hzx, hm⟩)
      simp [substVar, hzx, substVar_not_free x y h1]

private lemma bVal_substVar (x y : ℕ) : ∀ {φ : Formula}, FreeFor x y φ →
    ∀ env : ℕ → HS, bVal (substVar x y φ) env = bVal φ (Function.update env x (env y))
  | Formula.bot, _, _ => rfl
  | Formula.eq u v, _, env => by
    have hup : ∀ w, env (if w = x then y else w) = Function.update env x (env y) w := fun w => by
      by_cases hw : w = x <;> simp [hw]
    simp [bVal, substVar, hup]
  | Formula.mem u v, _, env => by
    have hup : ∀ w, env (if w = x then y else w) = Function.update env x (env y) w := fun w => by
      by_cases hw : w = x <;> simp [hw]
    simp [bVal, substVar, hup]
  | Formula.imp φ ψ, ⟨h₁, h₂⟩, env => by
    simp [bVal, substVar, bVal_substVar x y h₁ env, bVal_substVar x y h₂ env]
  | Formula.all z φ, hf, env => by
    by_cases hzx : z = x
    · subst hzx
      simp only [substVar, ↓reduceIte, bVal]
      congr 1; funext a; rw [Function.update_idem]
    · simp only [substVar, hzx, ↓reduceIte, bVal]
      congr 1; funext a
      rcases hf with rfl | hnot | ⟨hyz, hf'⟩
      · exact absurd rfl hzx
      · rw [substVar_not_free x y hnot]
        refine bVal_eq_of_agree fun w hw => ?_
        by_cases hwz : w = z
        · subst hwz; simp
        · have hwx : w ≠ x := fun he => hnot (he ▸ hw)
          simp [Function.update_of_ne hwz, Function.update_of_ne hwx]
      · rw [bVal_substVar x y hf' (Function.update env z a),
          Function.update_of_ne hyz, Function.update_comm (Ne.symm hzx)]

private lemma actRO_bVal (g : PAut) : ∀ (φ : Formula) (env : ℕ → HS),
    actRO g (bVal φ env) = bVal φ (fun x => actHS g (env x))
  | Formula.bot, _ => actRO_bot g
  | Formula.eq x y, env => actRO_bEq g (env x).1 (env y).1
  | Formula.mem x y, env => actRO_bMem g (env x).1 (env y).1
  | Formula.imp φ ψ, env => by
    simp only [bVal, actRO_himp, actRO_bVal g φ env, actRO_bVal g ψ env]
  | Formula.all x φ, env => by
    simp only [bVal, actRO_iInf]
    apply ro_ext; intro p
    have hupd : ∀ a : HS, (fun z => actHS g (Function.update env x a z)) =
        Function.update (fun z => actHS g (env z)) x (actHS g a) := fun a => by
      funext z; by_cases h : z = x <;> simp [h]
    constructor
    · intro hp b
      have h1 : p ∈ (actRO g (bVal φ (Function.update env x (actHS (pautInv g) b)))).1 :=
        hp (actHS (pautInv g) b)
      rw [actRO_bVal g φ, hupd] at h1
      have hcan : actHS g (actHS (pautInv g) b) = b :=
        Subtype.ext (by show actName g (actName (pautInv g) b.1) = b.1;
                        rw [← actName_mul, paut_mul_inv, actName_one])
      rwa [hcan] at h1
    · intro hp a
      show p ∈ (actRO g (bVal φ (Function.update env x a))).1
      rw [actRO_bVal g φ, hupd]; exact hp (actHS g a)

private lemma actRO_bVal_fix {B : Finset ℕ} {g : PAut} (hg : g ∈ FixG B)
    (φ : Formula) (env : ℕ → HS) (henv : ∀ x ∈ freeVars φ, HasSupp B (env x).1) :
    actRO g (bVal φ env) = bVal φ env := by
  rw [actRO_bVal]
  exact ro_ext fun p => bVal_congr φ fun x hx => hasSupp_mem (henv x hx) hg p

/-- Soundness of Hilbert first-order derivability in the Boolean-valued model `HS`. -/
private lemma provable_sound {T : Set Formula}
    (hT : ∀ σ ∈ T, ∀ env : ℕ → HS, bVal σ env = roTop) :
    ∀ {φ : Formula}, Provable T φ → ∀ env : ℕ → HS, bVal φ env = roTop
  | _, Provable.ax hmem, env => hT _ hmem env
  | _, Provable.kAx _ _, _ => eq_roTop_iff.mpr fun _ _ hφ _ h2 _ => ro_down _ hφ h2
  | _, Provable.sAx _ _ _, _ => eq_roTop_iff.mpr fun _ _ h1 _ h2 h2v r h3 hφ =>
      h1 r (condLe_trans h3 h2) hφ r (condLe_refl r) (h2v r h3 hφ)
  | _, Provable.dne φ, env => eq_roTop_iff.mpr fun q _ hq => by
      rwa [bVal_fnot, bVal_fnot, roCompl_roCompl] at hq
  | _, Provable.allImp _ _ _, _ => eq_roTop_iff.mpr fun _ _ h1 _ h2 h2v a =>
      (ro_down _ (h1 a) h2) _ (condLe_refl _) (h2v a)
  | _, Provable.allIntro x φ hnot, env => eq_roTop_iff.mpr fun q _ hq a => by
      change q ∈ (bVal φ (Function.update env x a)).1
      rwa [bVal_update_not_free hnot]
  | _, Provable.allElim x y φ hf, env => eq_roTop_iff.mpr fun q _ hq => by
      rw [bVal_substVar x y hf]; exact hq (env y)
  | _, Provable.eqRefl x, env => bEq_refl (env x).1
  | _, Provable.eqSubstEqL _ _ _, _ => eq_roTop_iff.mpr fun _ _ hxy _ h2 hxz =>
      bEq_trans (bEq_symm_mem (ro_down _ hxy h2)) hxz
  | _, Provable.eqSubstEqR _ _ _, _ => eq_roTop_iff.mpr fun _ _ hxy _ h2 hzx =>
      bEq_trans hzx (ro_down _ hxy h2)
  | _, Provable.eqSubstMemL _ _ _, _ => eq_roTop_iff.mpr fun _ _ hxy _ h2 hxz =>
      bMem_congr_left (ro_down _ hxy h2) hxz
  | _, Provable.eqSubstMemR _ _ _, _ => eq_roTop_iff.mpr fun _ _ hxy _ h2 hzx =>
      bMem_congr_right (ro_down _ hxy h2) hzx
  | _, Provable.mp h1 h2, env => eq_roTop_iff.mpr <|
      (eq_roTop_iff.mp (provable_sound hT h1 env)) topCond (condLe_refl _)
        (eq_roTop_iff.mp (provable_sound hT h2 env))
  | _, Provable.gen x h1, env => eq_roTop_iff.mpr fun a =>
      eq_roTop_iff.mp (provable_sound hT h1 (Function.update env x a))

/-! ### Standard `ZF` Constructors in `HS` -/

private noncomputable def bEmpty : HS :=
  let nm := BName.mk PEmpty (fun i => i.elim) (fun i => i.elim)
  ⟨nm, IsHS.mk ⟨∅, pclosed_empty, fun _ _ =>
    eq_roTop_iff.mpr (mem_bEq_iff.mpr ⟨fun i => i.elim, fun i => i.elim⟩)⟩ (fun i => i.elim)⟩

private lemma consistent_of_model {T : Set Formula}
    (hT : ∀ σ ∈ T, ∀ env : ℕ → HS, bVal σ env = roTop) : IsConsistent T :=
  fun hbot => roBot_ne_roTop (provable_sound hT hbot (fun _ => bEmpty))

private lemma bVal_closeList_top (ps : List ℕ) {φ : Formula}
    (h : ∀ env : ℕ → HS, bVal φ env = roTop) :
    ∀ env : ℕ → HS, bVal (closeList ps φ) env = roTop := by
  induction ps with
  | nil => exact h
  | cons x xs ih =>
    intro env; exact eq_roTop_iff.mpr fun a => eq_roTop_iff.mp (ih (Function.update env x a))

private lemma bMem_bEmpty (x : BName) : bMem x bEmpty.1 = roBot :=
  ro_ext fun p => ⟨fun hp => by
    dsimp only [bEmpty, bMem] at hp
    obtain ⟨_, _, i, _⟩ := mem_roISup.mp hp p (condLe_refl p)
    exact i.elim, False.elim⟩

private lemma hasSupp_bEmpty : HasSupp ∅ bEmpty.1 := fun _ _ =>
  eq_roTop_iff.mpr (mem_bEq_iff.mpr ⟨fun i => i.elim, fun i => i.elim⟩)

private noncomputable def bUPair (a b : HS) : HS :=
  let nm := BName.mk Bool (fun t => if t then a.1 else b.1) (fun _ => roTop)
  have hsupp : HasSupp (pcl (suppOf a ∪ suppOf b)) nm := by
    intro g hg
    have ha := suppOf_has a g (fixG_anti (subset_union_left.trans (subset_pcl _)) hg)
    have hb := suppOf_has b g (fixG_anti (subset_union_right.trans (subset_pcl _)) hg)
    rw [eq_roTop_iff]; dsimp only [nm, actName]; rw [mem_bEq_iff]
    refine ⟨fun t q _ _ => le_roISup _ t ⟨trivial, by cases t <;> simp [ha, hb, roTop]⟩,
            fun t q _ _ => le_roISup _ t ⟨trivial,
              bEq_symm_mem (by cases t <;> simp [ha, hb, roTop])⟩⟩
  ⟨nm, IsHS.mk ⟨_, pcl_closed _, hsupp⟩ (fun t => by cases t <;> [exact b.2; exact a.2])⟩

private lemma bMem_bUPair (z : BName) (a b : HS) :
    bMem z (bUPair a b).1 = roOr (bEq z a.1) (bEq z b.1) := by
  apply ro_ext; intro p
  dsimp only [bUPair, bMem]; rw [mem_roISup, mem_roOr]
  refine forall_congr' fun q => imp_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨(_ | _), _, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  · rintro (h | h) <;> [exact ⟨true, trivial, h⟩; exact ⟨false, trivial, h⟩]

private lemma actHS_bUPair (g : PAut) (a b : HS) :
    actHS g (bUPair a b) = bUPair (actHS g a) (actHS g b) :=
  Subtype.ext (by
    simp only [actHS, bUPair, actName, actRO_top]
    congr; funext t; cases t <;> rfl)

private lemma hasSupp_bUPair {B : Finset ℕ} {a b : HS}
    (ha : HasSupp B a.1) (hb : HasSupp B b.1) : HasSupp B (bUPair a b).1 := by
  intro g hg
  show bEq (actHS g (bUPair a b)).1 (bUPair a b).1 = roTop
  rw [actHS_bUPair, eq_roTop_iff]; dsimp only [bUPair]; rw [mem_bEq_iff]
  refine ⟨fun t q _ _ => le_roISup _ t ⟨trivial,
            by cases t <;> [exact hasSupp_mem hb hg q; exact hasSupp_mem ha hg q]⟩,
          fun t q _ _ => le_roISup _ t ⟨trivial, bEq_symm_mem
            (by cases t <;> [exact hasSupp_mem hb hg q; exact hasSupp_mem ha hg q])⟩⟩

private noncomputable def bSing (a : HS) : HS := bUPair a a

private noncomputable def bOPair (a b : HS) : HS := bUPair (bSing a) (bUPair a b)

private lemma actHS_bOPair (g : PAut) (a b : HS) :
    actHS g (bOPair a b) = bOPair (actHS g a) (actHS g b) := by
  simp only [bOPair, bSing, actHS_bUPair]

private lemma hasSupp_bOPair {B : Finset ℕ} {a b : HS}
    (ha : HasSupp B a.1) (hb : HasSupp B b.1) : HasSupp B (bOPair a b).1 :=
  hasSupp_bUPair (hasSupp_bUPair ha ha) (hasSupp_bUPair ha hb)

private lemma bEq_bUPair_elim {a b c d : HS} {p : Cond}
    (h : p ∈ (bEq (bUPair a b).1 (bUPair c d).1).1) :
    p ∈ (roOr (bEq a.1 c.1) (bEq a.1 d.1)).1 ∧
    p ∈ (roOr (bEq b.1 c.1) (bEq b.1 d.1)).1 := by
  have ha : p ∈ (bMem a.1 (bUPair a b).1).1 :=
    (bMem_bUPair a.1 a b).symm ▸ mem_roOr.mpr fun q _ =>
      ⟨q, condLe_refl q, Or.inl (by rw [bEq_refl]; trivial)⟩
  have hb : p ∈ (bMem b.1 (bUPair a b).1).1 :=
    (bMem_bUPair b.1 a b).symm ▸ mem_roOr.mpr fun q _ =>
      ⟨q, condLe_refl q, Or.inr (by rw [bEq_refl]; trivial)⟩
  exact ⟨bMem_bUPair a.1 c d ▸ bMem_congr_right h ha,
         bMem_bUPair b.1 c d ▸ bMem_congr_right h hb⟩

private lemma bEq_bSing_elim {a c d : HS} {p : Cond}
    (h : p ∈ (bEq (bSing a).1 (bUPair c d).1).1) :
    p ∈ (bEq a.1 c.1).1 ∧ p ∈ (bEq a.1 d.1).1 := by
  obtain ⟨hc, hd⟩ := bEq_bUPair_elim (bEq_symm_mem h)
  have collapse : ∀ {x : HS}, p ∈ (roOr (bEq x.1 a.1) (bEq x.1 a.1)).1 → p ∈ (bEq a.1 x.1).1 := by
    intro x hx
    refine ro_dense _ fun q hqp => ?_
    obtain ⟨r, hrq, h1 | h1⟩ := mem_roOr.mp hx q hqp <;> exact ⟨r, hrq, bEq_symm_mem h1⟩
  exact ⟨collapse hc, collapse hd⟩

/-- Kuratowski ordered-pair injectivity in `HS`. -/
private lemma bOPair_inj {a₁ b₁ a₂ b₂ : HS} {p : Cond}
    (h : p ∈ (bEq (bOPair a₁ b₁).1 (bOPair a₂ b₂).1).1) :
    p ∈ (bEq a₁.1 a₂.1).1 ∧ p ∈ (bEq b₁.1 b₂.1).1 := by
  obtain ⟨h1, h2⟩ := bEq_bUPair_elim h
  obtain ⟨_, h4⟩ := bEq_bUPair_elim (bEq_symm_mem h)
  have ha : p ∈ (bEq a₁.1 a₂.1).1 := by
    refine ro_dense _ fun q hqp => ?_
    obtain ⟨r, hrq, hr1 | hr1⟩ := mem_roOr.mp h1 q hqp
    · exact ⟨r, hrq, (bEq_bSing_elim hr1).1⟩
    · exact ⟨r, hrq, (bEq_bSing_elim hr1).1⟩
  refine ⟨ha, ro_dense _ fun q hqp => ?_⟩
  obtain ⟨q₁, hq₁q, hq1 | hq1⟩ := mem_roOr.mp h2 q hqp
  · have hb₁a₂ : q₁ ∈ (bEq b₁.1 a₂.1).1 := bEq_symm_mem (bEq_bSing_elim (bEq_symm_mem hq1)).2
    have hq₁p := condLe_trans hq₁q hqp
    obtain ⟨q₂, hq₂₁, hq2 | hq2⟩ := mem_roOr.mp h4 q₁ hq₁p
    · have ha₁b₂ : q₂ ∈ (bEq a₁.1 b₂.1).1 := (bEq_bSing_elim (bEq_symm_mem hq2)).2
      exact ⟨q₂, condLe_trans hq₂₁ hq₁q, bEq_trans (ro_down _ hb₁a₂ hq₂₁)
        (bEq_trans (bEq_symm_mem (ro_down _ ha (condLe_trans hq₂₁ hq₁p))) ha₁b₂)⟩
    · obtain ⟨_, hb₂⟩ := bEq_bUPair_elim hq2
      obtain ⟨r, hrq₂, hr | hr⟩ := mem_roOr.mp hb₂ q₂ (condLe_refl q₂)
      · have hrp := condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁p)
        exact ⟨r, condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q),
          bEq_trans (ro_down _ hb₁a₂ (condLe_trans hrq₂ hq₂₁))
            (bEq_trans (bEq_symm_mem (ro_down _ ha hrp)) (bEq_symm_mem hr))⟩
      · exact ⟨r, condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q), bEq_symm_mem hr⟩
  · obtain ⟨_, hb₁⟩ := bEq_bUPair_elim hq1
    obtain ⟨q₂, hq₂₁, hq2 | hq2⟩ := mem_roOr.mp hb₁ q₁ (condLe_refl q₁)
    · have hq₂p := condLe_trans hq₂₁ (condLe_trans hq₁q hqp)
      obtain ⟨_, hb₂⟩ := bEq_bUPair_elim (bEq_symm_mem (ro_down _ hq1 hq₂₁))
      obtain ⟨r, hrq₂, hr | hr⟩ := mem_roOr.mp hb₂ q₂ (condLe_refl q₂)
      · exact ⟨r, condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q),
          bEq_trans (ro_down _ hq2 hrq₂)
            (bEq_trans (bEq_symm_mem (ro_down _ ha (condLe_trans hrq₂ hq₂p))) (bEq_symm_mem hr))⟩
      · exact ⟨r, condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q), bEq_symm_mem hr⟩
    · exact ⟨q₂, condLe_trans hq₂₁ hq₁q, hq2⟩

private lemma bUPair_congr {x₁ y₁ x₂ y₂ : HS} {p : Cond}
    (hx : p ∈ (bEq x₁.1 x₂.1).1) (hy : p ∈ (bEq y₁.1 y₂.1).1) :
    p ∈ (bEq (bUPair x₁ y₁).1 (bUPair x₂ y₂).1).1 := by
  dsimp only [bUPair]; rw [mem_bEq_iff]
  exact ⟨fun t q hqp _ => le_roISup _ t ⟨trivial, by
          cases t <;> [exact ro_down _ hy hqp; exact ro_down _ hx hqp]⟩,
         fun t q hqp _ => le_roISup _ t ⟨trivial, bEq_symm_mem (by
          cases t <;> [exact ro_down _ hy hqp; exact ro_down _ hx hqp])⟩⟩

private lemma bOPair_congr {a₁ b₁ a₂ b₂ : HS} {p : Cond}
    (ha : p ∈ (bEq a₁.1 a₂.1).1) (hb : p ∈ (bEq b₁.1 b₂.1).1) :
    p ∈ (bEq (bOPair a₁ b₁).1 (bOPair a₂ b₂).1).1 :=
  bUPair_congr (bUPair_congr ha ha) (bUPair_congr ha hb)

private lemma isHS_children {α : Type 0} {ea : α → BName} {va : α → RO}
    (h : IsHS (BName.mk α ea va)) : ∀ i : α, IsHS (ea i) := by
  cases h with | mk _ hch => exact hch

/-- Extensionality in `HS`. -/
private lemma bExt_mem {x y : HS} {p : Cond}
    (h : ∀ z : HS, p ∈ (roIff (bMem z.1 x.1) (bMem z.1 y.1)).1) : p ∈ (bEq x.1 y.1).1 := by
  rcases x with ⟨xnm, hx⟩; cases xnm with | mk α ea va =>
  rcases y with ⟨ynm, hy⟩; cases ynm with | mk β eb vb =>
  have hcha := isHS_children hx
  have hchb := isHS_children hy
  rw [mem_bEq_iff]
  exact ⟨fun i q hqp hqv => (h ⟨ea i, hcha i⟩).1 q hqp (bMem_mk_of_val ea va i hqv),
         fun j q hqp hqv => (h ⟨eb j, hchb j⟩).2 q hqp (bMem_mk_of_val eb vb j hqv)⟩

/-- Separation constructor in `HS`. -/
private noncomputable def bSepHS (x : HS) (P : HS → RO) (B : Finset ℕ) (hB : PClosed B)
    (hx : HasSupp B x.1)
    (hcongr : ∀ {a b : HS} {p : Cond}, p ∈ (bEq a.1 b.1).1 → p ∈ (P a).1 → p ∈ (P b).1)
    (hinv : ∀ g ∈ FixG B, ∀ a : HS, actRO g (P a) = P (actHS g a)) :
    { y : HS // HasSupp B y.1 ∧ ∀ z : HS, bMem z.1 y.1 = roInf (bMem z.1 x.1) (P z) } := by
  rcases x with ⟨xnm, hxHS⟩; cases xnm with | mk α ea va =>
  have hch := isHS_children hxHS
  let vy : α → RO := fun i => roInf (va i) (P ⟨ea i, hch i⟩)
  let ynm := BName.mk α ea vy
  have hmem : ∀ z : HS, bMem z.1 ynm = roInf (bMem z.1 (BName.mk α ea va)) (P z) := by
    intro z; apply ro_ext; intro p; constructor
    · intro hp
      refine ⟨ro_dense _ fun q hqp => ?_, ro_dense _ fun q hqp => ?_⟩
      · obtain ⟨r, hrq, i, ⟨hrv, _⟩, hreq⟩ := mem_roISup.mp hp q hqp
        exact ⟨r, hrq, le_roISup _ i ⟨hrv, hreq⟩⟩
      · obtain ⟨r, hrq, i, ⟨_, hrP⟩, hreq⟩ := mem_roISup.mp hp q hqp
        exact ⟨r, hrq, hcongr (bEq_symm_mem hreq) hrP⟩
    · rintro ⟨hpm, hpP⟩
      refine mem_roISup.mpr fun q hqp => ?_
      obtain ⟨r, hrq, i, hrv, hreq⟩ := mem_roISup.mp hpm q hqp
      exact ⟨r, hrq, i, ⟨hrv, hcongr hreq (ro_down _ hpP (condLe_trans hrq hqp))⟩, hreq⟩
  have hsupp : HasSupp B ynm := by
    intro g hg
    rw [eq_roTop_iff]; dsimp only [ynm, actName]; rw [mem_bEq_iff]
    refine ⟨fun i q _ ⟨hqv, hqP⟩ => ?_, fun i q _ ⟨hqv, hqP⟩ => ?_⟩
    · have hqP' : q ∈ (P (actHS g ⟨ea i, hch i⟩)).1 := by
        rw [← hinv g hg]; exact hqP
      have h1 : q ∈ (bMem (actName g (ea i)) (actName g (BName.mk α ea va))).1 :=
        bMem_mk_of_val (fun j => actName g (ea j)) (fun j => actRO g (va j)) i hqv
      have h2 := bMem_congr_right (hasSupp_mem hx hg q) h1
      exact (hmem (actHS g ⟨ea i, hch i⟩)).symm ▸ ⟨h2, hqP'⟩
    · have h1 := bMem_congr_right (bEq_symm_mem (hasSupp_mem hx hg q))
        (bMem_mk_of_val ea va i hqv)
      refine mem_roISup.mpr fun q₁ hq₁q => ?_
      obtain ⟨r, hrq₁, j, hrv, hreq⟩ := mem_roISup.mp h1 q₁ hq₁q
      have hrP : r ∈ (P (actHS g ⟨ea j, hch j⟩)).1 :=
        hcongr hreq (ro_down _ hqP (condLe_trans hrq₁ hq₁q))
      rw [← hinv g hg] at hrP
      exact ⟨r, hrq₁, j, ⟨hrv, hrP⟩, hreq⟩
  exact ⟨⟨ynm, IsHS.mk ⟨B, hB, hsupp⟩ hch⟩, hsupp, hmem⟩

/-- Union constructor in `HS`. -/
private noncomputable def bUnionHS (x : HS) :
    { y : HS // ∀ z : HS,
      bMem z.1 y.1 = roISup fun w : HS => roInf (bMem w.1 x.1) (bMem z.1 w.1) } := by
  rcases x with ⟨xnm, hxHS⟩; cases xnm with | mk α ea va =>
  have hsx := isHS_sym hxHS
  have hch := isHS_children hxHS
  let idxOf : BName → Type 0 | BName.mk β _ _ => β
  let elOf : (w : BName) → idxOf w → BName | BName.mk _ eb _ => eb
  let vlOf : (w : BName) → idxOf w → RO | BName.mk _ _ vb => vb
  have helHS : ∀ (w : BName) (hw : IsHS w) (j : idxOf w), IsHS (elOf w j) := by
    intro w hw j; cases hw with | mk _ h => exact h j
  have hmem_el : ∀ (w : BName) (z : BName),
      bMem z w = roISup fun j : idxOf w => roInf (vlOf w j) (bEq z (elOf w j)) := by
    intro w z; cases w; rfl
  let γ : Type 0 := Σ i : α, idxOf (ea i)
  let ey : γ → BName := fun s => elOf (ea s.1) s.2
  let vy : γ → RO := fun s => roInf (va s.1) (vlOf (ea s.1) s.2)
  let ynm := BName.mk γ ey vy
  have hmem : ∀ z : HS,
      bMem z.1 ynm = roISup fun w : HS => roInf (bMem w.1 (BName.mk α ea va)) (bMem z.1 w.1) := by
    intro z; apply ro_ext; intro p; constructor
    · intro hp
      refine mem_roISup.mpr fun q hqp => ?_
      obtain ⟨r, hrq, ⟨i, j⟩, ⟨hrva, hrvb⟩, hreq⟩ := mem_roISup.mp hp q hqp
      refine ⟨r, hrq, ⟨ea i, hch i⟩, bMem_mk_of_val ea va i hrva, ?_⟩
      rw [hmem_el]; exact le_roISup _ j ⟨hrvb, hreq⟩
    · intro hp
      refine mem_roISup.mpr fun q hqp => ?_
      obtain ⟨q₁, hq₁q, w, hw1, hw2⟩ := mem_roISup.mp hp q hqp
      obtain ⟨q₂, hq₂₁, i, hq₂va, hq₂eq⟩ := mem_roISup.mp hw1 q₁ (condLe_refl q₁)
      have hz2 := bMem_congr_right hq₂eq (ro_down _ hw2 hq₂₁)
      rw [hmem_el] at hz2
      obtain ⟨r, hrq₂, j, hrvb, hreq⟩ := mem_roISup.mp hz2 q₂ (condLe_refl q₂)
      exact ⟨r, condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q), ⟨i, j⟩,
        ⟨ro_down _ hq₂va hrq₂, hrvb⟩, hreq⟩
  let B := choose hsx
  have hBcl : PClosed B := (choose_spec hsx).1
  have hBx : HasSupp B (BName.mk α ea va) := (choose_spec hsx).2
  have hsupp : HasSupp B ynm := by
    intro g hg
    rw [eq_roTop_iff]; dsimp only [ynm, actName]; rw [mem_bEq_iff]
    refine ⟨fun ⟨i, j⟩ q _ ⟨hqva, hqvb⟩ => ?_, fun ⟨i, j⟩ q _ ⟨hqva, hqvb⟩ => ?_⟩
    · have h1 : q ∈ (bMem (actName g (ea i)) (actName g (BName.mk α ea va))).1 :=
        bMem_mk_of_val (fun k => actName g (ea k)) (fun k => actRO g (va k)) i hqva
      have h2 := bMem_congr_right (hasSupp_mem hBx hg q) h1
      have h3 : q ∈ (bMem (actName g (ey ⟨i, j⟩)) (actName g (ea i))).1 := by
        have h3a : ∀ (w : BName) (l : idxOf w), q ∈ (actRO g (vlOf w l)).1 →
            q ∈ (bMem (actName g (elOf w l)) (actName g w)).1 := by
          intro w l hl; cases w with | mk β eb vb =>
          exact bMem_mk_of_val (fun k => actName g (eb k)) (fun k => actRO g (vb k)) l hl
        exact h3a (ea i) j hqvb
      rw [hmem ⟨actName g (ey ⟨i, j⟩), isHS_act g (helHS (ea i) (hch i) j)⟩]
      exact le_roISup (fun w : HS => roInf (bMem w.1 (BName.mk α ea va)) (bMem _ w.1))
        ⟨actName g (ea i), isHS_act g (hch i)⟩ ⟨h2, h3⟩
    · have h1 := bMem_congr_right (bEq_symm_mem (hasSupp_mem hBx hg q))
        (bMem_mk_of_val ea va i hqva)
      have h2 : q ∈ (bMem (ey ⟨i, j⟩) (ea i)).1 := by
        rw [hmem_el]; exact le_roISup _ j ⟨hqvb, by rw [bEq_refl]; trivial⟩
      refine mem_roISup.mpr fun q₁ hq₁q => ?_
      obtain ⟨q₂, hq₂₁, k, hq₂va, hq₂eq⟩ := mem_roISup.mp h1 q₁ hq₁q
      have h3' := bMem_congr_right hq₂eq (ro_down _ h2 (condLe_trans hq₂₁ hq₁q))
      have h4 : q₂ ∈ (actRO g (bMem (actName (pautInv g) (ey ⟨i, j⟩)) (ea k))).1 := by
        rw [actRO_bMem, ← actName_mul, paut_mul_inv, actName_one]; exact h3'
      rw [hmem_el, actRO_iSup] at h4
      obtain ⟨r, hrq₂, l, hrvb, hreq⟩ := mem_roISup.mp h4 q₂ (condLe_refl q₂)
      have hreq' : r ∈ (bEq (ey ⟨i, j⟩) (actName g (ey ⟨k, l⟩))).1 := by
        have h0 := (mem_actRO_iff g _ (actCond (pautInv g) r)).mpr hreq
        simpa [actCond_cancel_inv, actRO_bEq, ← actName_mul, paut_mul_inv, actName_one] using h0
      exact ⟨r, condLe_trans hrq₂ hq₂₁, ⟨k, l⟩,
        ⟨ro_down (actRO g (va k)) hq₂va hrq₂, hrvb⟩, hreq'⟩
  exact ⟨⟨ynm, IsHS.mk ⟨B, hBcl, hsupp⟩ (fun s => helHS _ (hch s.1) s.2)⟩, hmem⟩

/-- Power set constructor in `HS`, preserving support. -/
private noncomputable def bPowHS (x : HS) :
    { y : HS // (∀ B, HasSupp B x.1 → HasSupp B y.1) ∧
      ∀ z : HS, bMem z.1 y.1 = roIInf fun w : HS => roHimp (bMem w.1 z.1) (bMem w.1 x.1) } := by
  rcases x with ⟨xnm, hxHS⟩; cases xnm with | mk α ea va =>
  have hsx := isHS_sym hxHS
  have hch := isHS_children hxHS
  let Sub : Type 0 :=
    { f : α → RO // (∀ i p, p ∈ (f i).1 → p ∈ (va i).1) ∧ IsSym (BName.mk α ea f) }
  let ynm := BName.mk Sub (fun s => BName.mk α ea s.1) (fun _ => roTop)
  have hsub_HS : ∀ (z : HS) (p₀ : Cond),
      (∀ w : HS, p₀ ∈ (roHimp (bMem w.1 z.1) (bMem w.1 (BName.mk α ea va))).1) →
      ∃ s : Sub, p₀ ∈ (bEq z.1 (BName.mk α ea s.1)).1 := by
    intro z p₀ hsub
    obtain ⟨Bx, hBxcl, hBxs⟩ := hsx
    let f : α → RO := fun i => roInf (prin p₀) (roInf (va i) (bMem (ea i) z.1))
    have hle : ∀ i p, p ∈ (f i).1 → p ∈ (va i).1 := fun _ _ h => h.2.1
    have heq_at : ∀ q, CondLe q p₀ → q ∈ (bEq z.1 (BName.mk α ea f)).1 := by
      intro q hqp₀
      rcases z with ⟨znm, hzHS⟩; cases znm with | mk β eb vb =>
      have hchz := isHS_children hzHS
      rw [mem_bEq_iff]
      refine ⟨fun j r hrq hrvb => ?_, fun i r _ ⟨_, _, hrm⟩ => hrm⟩
      have hmx : r ∈ (bMem (eb j) (BName.mk α ea va)).1 :=
        hsub ⟨eb j, hchz j⟩ r (condLe_trans hrq hqp₀) (bMem_mk_of_val eb vb j hrvb)
      refine mem_roISup.mpr fun r₁ hr₁r => ?_
      obtain ⟨r₂, hr₂₁, i, hr₂va, hr₂eq⟩ := mem_roISup.mp hmx r₁ hr₁r
      have hmz : r₂ ∈ (bMem (ea i) (BName.mk β eb vb)).1 :=
        bMem_congr_left hr₂eq (ro_down _ (bMem_mk_of_val eb vb j hrvb) (condLe_trans hr₂₁ hr₁r))
      exact ⟨r₂, hr₂₁, i,
        ⟨mem_prin_of_le (condLe_trans hr₂₁ (condLe_trans hr₁r (condLe_trans hrq hqp₀))),
         hr₂va, hmz⟩, hr₂eq⟩
    let Bf := pcl (Bx ∪ suppOf z ∪ domA p₀)
    have hfsupp : HasSupp Bf (BName.mk α ea f) := by
      intro g hg
      have hgx : g ∈ FixG Bx :=
        fixG_anti ((subset_union_left.trans subset_union_left).trans (subset_pcl _)) hg
      have hgz : g ∈ FixG (suppOf z) :=
        fixG_anti ((subset_union_right.trans subset_union_left).trans (subset_pcl _)) hg
      have hgp : actCond g p₀ = p₀ :=
        actCond_fix hg (subset_union_right.trans (subset_pcl _))
      rw [eq_roTop_iff]; dsimp only [actName]; rw [mem_bEq_iff]
      refine ⟨fun i q _ ⟨hqp, _, hqm⟩ => ?_, fun i q _ ⟨hqp, _, hqm⟩ => ?_⟩
      · have hqp' : q ∈ (prin p₀).1 := by
          have : q ∈ (actRO g (prin p₀)).1 := hqp
          rwa [actRO_prin, hgp] at this
        have hqm' : q ∈ (bMem (actName g (ea i)) (actName g z.1)).1 := by
          have : q ∈ (actRO g (bMem (ea i) z.1)).1 := hqm
          rwa [actRO_bMem] at this
        refine ro_dense _ fun q₁ hq₁q => ?_
        obtain ⟨r, hrq₁, hrp₀⟩ := hqp' q₁ hq₁q
        have hmz : r ∈ (bMem (actName g (ea i)) z.1).1 :=
          bMem_congr_right (hasSupp_mem (suppOf_has z) hgz r)
            (ro_down _ hqm' (condLe_trans hrq₁ hq₁q))
        exact ⟨r, hrq₁, bMem_congr_right (heq_at r hrp₀) hmz⟩
      · refine ro_dense _ fun q₁ hq₁q => ?_
        obtain ⟨r, hrq₁, hrp₀⟩ := hqp q₁ hq₁q
        have hmz : r ∈ (bMem (ea i) (actName g z.1)).1 :=
          bMem_congr_right (bEq_symm_mem (hasSupp_mem (suppOf_has z) hgz r))
            (ro_down _ hqm (condLe_trans hrq₁ hq₁q))
        have hrp₀' : CondLe (actCond (pautInv g) r) p₀ := by
          have h0 := (actCond_le_iff (pautInv g)).mpr hrp₀
          have hinvp : actCond (pautInv g) p₀ = p₀ :=
            actCond_fix (fixG_inv hg) (subset_union_right.trans (subset_pcl _))
          rwa [hinvp] at h0
        have hgheq : r ∈ (bEq (actName g z.1) (actName g (BName.mk α ea f))).1 := by
          have h1 := (mem_actRO_iff g _ (actCond (pautInv g) r)).mpr (heq_at _ hrp₀')
          rwa [actCond_cancel_inv, actRO_bEq] at h1
        exact ⟨r, hrq₁, bMem_congr_right hgheq hmz⟩
    exact ⟨⟨f, hle, ⟨Bf, pcl_closed _, hfsupp⟩⟩, heq_at p₀ (condLe_refl p₀)⟩
  have hmem : ∀ z : HS,
      bMem z.1 ynm = roIInf fun w : HS => roHimp (bMem w.1 z.1) (bMem w.1 (BName.mk α ea va)) := by
    intro z; apply ro_ext; intro p; constructor
    · intro hp w q hqp hqw
      refine ro_dense _ fun q₁ hq₁q => ?_
      obtain ⟨r, hrq₁, s, _, hreq⟩ := mem_roISup.mp hp q₁ (condLe_trans hq₁q hqp)
      have hws : r ∈ (bMem w.1 (BName.mk α ea s.1)).1 :=
        bMem_congr_right hreq (ro_down _ hqw (condLe_trans hrq₁ hq₁q))
      obtain ⟨r₂, hr₂r, i, hrs, hreq₂⟩ := mem_roISup.mp hws r (condLe_refl r)
      exact ⟨r₂, condLe_trans hr₂r hrq₁, le_roISup _ i ⟨s.2.1 i r₂ hrs, hreq₂⟩⟩
    · intro hp
      obtain ⟨s, hs⟩ := hsub_HS z p hp
      exact le_roISup _ s ⟨trivial, hs⟩
  have hsupp_of : ∀ B, HasSupp B (BName.mk α ea va) → HasSupp B ynm := by
    intro B hBx g hg
    rw [eq_roTop_iff]; dsimp only [ynm, actName]; rw [mem_bEq_iff]
    refine ⟨fun s q _ _ => ?_, fun s q _ _ => ?_⟩
    · let z : HS := ⟨actName g (BName.mk α ea s.1), isHS_act g (IsHS.mk s.2.2 hch)⟩
      refine (hmem z).symm ▸ fun w r _ hrw => ?_
      refine ro_dense _ fun r₁ hr₁r => ?_
      obtain ⟨r₂, hr₂₁, i, hrs, hreq⟩ := mem_roISup.mp hrw r₁ hr₁r
      have hmx : r₂ ∈ (bMem (actName g (ea i)) (actName g (BName.mk α ea va))).1 :=
        bMem_mk_of_val (fun j => actName g (ea j)) (fun j => actRO g (va j)) i
          (by show actCond (pautInv g) r₂ ∈ (va i).1; exact s.2.1 i _ hrs)
      exact ⟨r₂, hr₂₁, bMem_congr (bEq_symm_mem hreq) (hasSupp_mem hBx hg r₂) hmx⟩
    · let z : HS := ⟨actName (pautInv g) (BName.mk α ea s.1),
        isHS_act (pautInv g) (IsHS.mk s.2.2 hch)⟩
      have hzsub : ∀ w : HS,
          topCond ∈ (roHimp (bMem w.1 z.1) (bMem w.1 (BName.mk α ea va))).1 := by
        intro w r _ hrw
        refine ro_dense _ fun r₁ hr₁r => ?_
        obtain ⟨r₂, hr₂₁, i, hrs, hreq⟩ := mem_roISup.mp hrw r₁ hr₁r
        have hmx : r₂ ∈ (bMem (actName (pautInv g) (ea i))
            (actName (pautInv g) (BName.mk α ea va))).1 :=
          bMem_mk_of_val (fun j => actName (pautInv g) (ea j))
            (fun j => actRO (pautInv g) (va j)) i
            (by show actCond (pautInv (pautInv g)) r₂ ∈ (va i).1; exact s.2.1 i _ hrs)
        exact ⟨r₂, hr₂₁,
          bMem_congr (bEq_symm_mem hreq) (hasSupp_mem hBx (fixG_inv hg) r₂) hmx⟩
      obtain ⟨s', hs'⟩ := hsub_HS z topCond hzsub
      have hgs' : topCond ∈ (bEq (BName.mk α ea s.1) (actName g (BName.mk α ea s'.1))).1 := by
        have h1 := eq_roTop_iff.mp ((actRO_eq_top_iff g _).mpr (eq_roTop_iff.mpr hs'))
        rwa [actRO_bEq, show actName g z.1 = BName.mk α ea s.1 from by
          show actName g (actName (pautInv g) _) = _
          rw [← actName_mul, paut_mul_inv, actName_one]] at h1
      exact le_roISup _ s' ⟨trivial, ro_down _ hgs' (condLe_top q)⟩
  let Bx := choose hsx
  have hBxcl : PClosed Bx := (choose_spec hsx).1
  have hBxs : HasSupp Bx (BName.mk α ea va) := (choose_spec hsx).2
  exact ⟨⟨ynm, IsHS.mk ⟨Bx, hBxcl, hsupp_of Bx hBxs⟩ (fun s => IsHS.mk s.2.2 hch)⟩,
    hsupp_of, hmem⟩

/-- Replacement constructor in `HS` (symmetric functional image). -/
private noncomputable def bRepHS (d : HS) (R : HS → HS → RO) (B : Finset ℕ) (hB : PClosed B)
    (hd : HasSupp B d.1) {p₀ : Cond}
    (hcongr : ∀ {u₁ u₂ v₁ v₂ : HS} {p : Cond},
      p ∈ (bEq u₁.1 u₂.1).1 → p ∈ (bEq v₁.1 v₂.1).1 → p ∈ (R u₁ v₁).1 → p ∈ (R u₂ v₂).1)
    (hinv : ∀ g ∈ FixG B, ∀ u v : HS, actRO g (R u v) = R (actHS g u) (actHS g v))
    (huniq : ∀ u v₁ v₂ : HS, ∀ q, CondLe q p₀ →
      q ∈ (bMem u.1 d.1).1 → q ∈ (R u v₁).1 → q ∈ (R u v₂).1 → q ∈ (bEq v₁.1 v₂.1).1) :
    { y : HS // HasSupp B y.1 ∧ ∀ v : HS,
      p₀ ∈ (roIff (bMem v.1 y.1) (roISup fun u : HS => roInf (bMem u.1 d.1) (R u v))).1 } := by
  rcases d with ⟨dnm, hdHS⟩; cases dnm with | mk α ea va =>
  have hch := isHS_children hdHS
  let Good : α → Cond → Prop := fun i q =>
    CondLe q p₀ ∧ q ∈ (va i).1 ∧ ∃ w : HS, q ∈ (R ⟨ea i, hch i⟩ w).1
  let β : Type 0 := { g : PAut // g ∈ FixG B } × (Σ i : α, { q : Cond // Good i q })
  let ey : β → BName := fun t => actName t.1.1 (choose t.2.2.2.2.2).1
  let vy : β → RO := fun t => prin (actCond t.1.1 t.2.2.1)
  let ynm := BName.mk β ey vy
  have hsupp : HasSupp B ynm := by
    intro g hg
    rw [eq_roTop_iff]; dsimp only [ynm, actName]; rw [mem_bEq_iff]
    refine ⟨fun ⟨h, s⟩ q _ hqv => ?_, fun ⟨h, s⟩ q _ hqv => ?_⟩
    · rw [actRO_prin, ← actCond_mul] at hqv
      let idx : β := ⟨⟨pautMul g h.1, fixG_mul hg h.2⟩, s⟩
      have heq : actName g (ey (h, s)) = ey idx := (actName_mul g h.1 _).symm
      rw [heq]; exact bMem_mk_of_val ey vy idx hqv
    · let idx : β := ⟨⟨pautMul (pautInv g) h.1, fixG_mul (fixG_inv hg) h.2⟩, s⟩
      have hgh : pautMul g idx.1.1 = h.1 := by
        simp [idx, ← paut_mul_assoc, paut_mul_inv, paut_one_mul]
      have hv : q ∈ (actRO g (vy idx)).1 := by
        simp [vy, idx, actRO_prin, ← actCond_mul, hgh, hqv]
      have heq : ey (h, s) = actName g (ey idx) := by simp [ey, idx, ← actName_mul, hgh]
      rw [heq]
      exact bMem_mk_of_val (fun t => actName g (ey t)) (fun t => actRO g (vy t)) idx hv
  refine ⟨⟨ynm, IsHS.mk ⟨B, hB, hsupp⟩ (fun t => isHS_act t.1.1 (choose t.2.2.2.2.2).2)⟩,
    hsupp, fun v => ⟨?_, ?_⟩⟩
  · intro q hqp₀ hqm
    refine mem_roISup.mpr fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, ⟨h, ⟨i, s, _, hsva, hsw⟩⟩, hq₂pr, hq₂eq⟩ :=
      mem_roISup.mp hqm q₁ hq₁q
    obtain ⟨r, hrq₂, hrhs⟩ := hq₂pr q₂ (condLe_refl q₂)
    set w := choose hsw
    have hswR : s ∈ (R ⟨ea i, hch i⟩ w).1 := choose_spec hsw
    have hR2 : actCond h.1 s ∈ (R (actHS h.1 ⟨ea i, hch i⟩) (actHS h.1 w)).1 :=
      hinv h.1 h.2 ⟨ea i, hch i⟩ w ▸ (mem_actRO_iff h.1 _ s).mpr hswR
    have hm1 : actCond h.1 s ∈ (bMem (actName h.1 (ea i)) (actName h.1 (BName.mk α ea va))).1 :=
      actRO_bMem h.1 (ea i) (BName.mk α ea va) ▸
        (mem_actRO_iff h.1 _ s).mpr (bMem_mk_of_val ea va i hsva)
    have hm2 : r ∈ (bMem (actName h.1 (ea i)) (BName.mk α ea va)).1 :=
      bMem_congr_right (hasSupp_mem hd h.2 r) (ro_down _ hm1 hrhs)
    exact ⟨r, condLe_trans hrq₂ hq₂₁, actHS h.1 ⟨ea i, hch i⟩, hm2,
      hcongr (by rw [bEq_refl]; trivial) (bEq_symm_mem (ro_down _ hq₂eq hrq₂))
        (ro_down _ hR2 hrhs)⟩
  · intro q hqp₀ hqex
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, u, hqu, hqR⟩ := mem_roISup.mp hqex q₁ hq₁q
    obtain ⟨r, hrq₂, i, hrva, hreq⟩ := mem_roISup.mp hqu q₂ (condLe_refl q₂)
    have hrp₀ : CondLe r p₀ := condLe_trans hrq₂ (condLe_trans hq₂₁ (condLe_trans hq₁q hqp₀))
    have hrR : r ∈ (R ⟨ea i, hch i⟩ v).1 :=
      hcongr hreq (by rw [bEq_refl]; trivial) (ro_down _ hqR hrq₂)
    have hgood : Good i r := ⟨hrp₀, hrva, ⟨v, hrR⟩⟩
    let idx : β := ⟨⟨pautOne, fixG_one B⟩, ⟨i, ⟨r, hgood⟩⟩⟩
    have hrwR : r ∈ (R ⟨ea i, hch i⟩ (choose hgood.2.2)).1 := choose_spec hgood.2.2
    have hvw : r ∈ (bEq v.1 (ey idx)).1 := by
      have h1 := huniq ⟨ea i, hch i⟩ v (choose hgood.2.2) r hrp₀
        (bMem_mk_of_val ea va i hrva) hrR hrwR
      simpa [ey, idx, actName_one] using h1
    have hvy : r ∈ (vy idx).1 := by
      simp [vy, idx, actCond_one, mem_prin_of_le (condLe_refl r)]
    exact ⟨r, condLe_trans hrq₂ hq₂₁, le_roISup _ idx ⟨hvy, hvw⟩⟩

/-- Finite von Neumann ordinals `bNat n` and `bOmega` in `HS`. -/
private noncomputable def bNatName' : ℕ → BName := fun n =>
  BName.mk (Fin n) (fun k => bNatName' k.1) (fun _ => roTop)
termination_by n => n
decreasing_by exact k.2

private lemma bNatName'_def (n : ℕ) :
    bNatName' n = BName.mk (Fin n) (fun k => bNatName' k.1) (fun _ => roTop) := by
  rw [bNatName']

private lemma actName_bNat (g : PAut) (n : ℕ) : actName g (bNatName' n) = bNatName' n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bNatName'_def]; simp only [actName, actRO_top]
    congr; funext k; exact ih k.1 k.2

private lemma hasSupp_bNat (n : ℕ) : HasSupp ∅ (bNatName' n) :=
  fun g _ => by rw [actName_bNat, bEq_refl]

private lemma isHS_bNat (n : ℕ) : IsHS (bNatName' n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bNatName'_def]
    exact IsHS.mk ⟨∅, pclosed_empty, bNatName'_def n ▸ hasSupp_bNat n⟩ fun k => ih k.1 k.2

private noncomputable def bNat (n : ℕ) : HS := ⟨bNatName' n, isHS_bNat n⟩

private lemma actHS_bNat (g : PAut) (n : ℕ) : actHS g (bNat n) = bNat n :=
  Subtype.ext (actName_bNat g n)

private lemma actName_bNat_val (g : PAut) (n : ℕ) : actName g (bNat n).1 = (bNat n).1 :=
  actName_bNat g n

private lemma bMem_bNat_iff (z : BName) (n : ℕ) (p : Cond) :
    p ∈ (bMem z (bNat n).1).1 ↔
      ∀ q, CondLe q p → ∃ r, CondLe r q ∧ ∃ k : Fin n, r ∈ (bEq z (bNat k.1).1).1 := by
  show p ∈ (bMem z (bNatName' n)).1 ↔ _
  rw [bNatName'_def, bMem, mem_roISup]
  refine forall_congr' fun q => imp_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ =>
      exists_congr fun k => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private lemma bMem_bNat_of_lt {j n : ℕ} (h : j < n) (p : Cond) :
    p ∈ (bMem (bNat j).1 (bNat n).1).1 :=
  (bMem_bNat_iff _ n p).mpr fun q _ => ⟨q, condLe_refl q, ⟨j, h⟩, by rw [bEq_refl]; trivial⟩

private lemma bNat_not_mem_self (n : ℕ) (p : Cond) : p ∉ (bMem (bNat n).1 (bNat n).1).1 := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro hp
    obtain ⟨r, _, k, hreq⟩ := (bMem_bNat_iff _ n p).mp hp p (condLe_refl p)
    have h1 : r ∈ (bMem (bNat k.1).1 (bNat n).1).1 := bMem_bNat_of_lt k.2 r
    exact ih k.1 k.2 r (bMem_congr_right hreq h1)

private lemma bNat_ne {m n : ℕ} (hmn : m ≠ n) (p : Cond) :
    p ∉ (bEq (bNat m).1 (bNat n).1).1 := by
  intro hp
  rcases lt_or_gt_of_ne hmn with h | h
  · exact bNat_not_mem_self m p (bMem_congr_right (bEq_symm_mem hp) (bMem_bNat_of_lt h p))
  · exact bNat_not_mem_self n p (bMem_congr_right hp (bMem_bNat_of_lt h p))

private noncomputable def bOmega : HS :=
  let nm := BName.mk ℕ (fun n => (bNat n).1) (fun _ => roTop)
  have hact : ∀ g, actName g nm = nm := fun g => by
    simp only [nm, actName, actRO_top]; congr; funext n; exact actName_bNat g n
  ⟨nm, IsHS.mk ⟨∅, pclosed_empty, fun g _ => by rw [hact g, bEq_refl]⟩ isHS_bNat⟩

private lemma actHS_bOmega (g : PAut) : actHS g bOmega = bOmega :=
  Subtype.ext (by
    simp only [actHS, bOmega, actName, actRO_top]; congr; funext n; exact actName_bNat g n)

private lemma hasSupp_bOmega : HasSupp ∅ bOmega.1 :=
  fun g _ => by show bEq (actHS g bOmega).1 bOmega.1 = roTop; rw [actHS_bOmega, bEq_refl]

private lemma bMem_bOmega_iff (z : BName) (p : Cond) :
    p ∈ (bMem z bOmega.1).1 ↔
      ∀ q, CondLe q p → ∃ r, CondLe r q ∧ ∃ n : ℕ, r ∈ (bEq z (bNat n).1).1 := by
  rw [bOmega, bMem, mem_roISup]
  refine forall_congr' fun q => imp_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ =>
      exists_congr fun n => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private lemma bMem_bOmega_bNat (n : ℕ) (p : Cond) : p ∈ (bMem (bNat n).1 bOmega.1).1 :=
  (bMem_bOmega_iff _ p).mpr fun q _ => ⟨q, condLe_refl q, n, by rw [bEq_refl]; trivial⟩

/-- Semantic characterization of `isInductiveF` and `isOmegaF`. -/
private lemma bVal_isEmptyF {e b : ℕ} (h : e ≠ b) (env : ℕ → HS) (p : Cond) :
    p ∈ (bVal (isEmptyF e b) env).1 ↔ ∀ z : HS, ∀ q, CondLe q p → q ∉ (bMem z.1 (env e).1).1 := by
  simp only [isEmptyF, bVal, bVal_fnot, Function.update_self, Function.update_of_ne h]
  rfl

private lemma bVal_isSuccF {a s b : ℕ} (hab : a ≠ b) (hsb : s ≠ b) (env : ℕ → HS) (p : Cond) :
    p ∈ (bVal (isSuccF a s b) env).1 ↔
      ∀ z : HS, p ∈ (roIff (bMem z.1 (env s).1)
        (roOr (bMem z.1 (env a).1) (bEq z.1 (env a).1))).1 := by
  simp only [isSuccF, bVal, bVal_fiff, bVal_for, Function.update_self,
    Function.update_of_ne hab, Function.update_of_ne hsb]
  rfl

private lemma bNat_zero_empty {e b : ℕ} (h : e ≠ b) (env : ℕ → HS) (he : env e = bNat 0)
    (p : Cond) : p ∈ (bVal (isEmptyF e b) env).1 := by
  rw [bVal_isEmptyF h, he]
  intro z q _ hqm
  obtain ⟨_, _, k, _⟩ := (bMem_bNat_iff z.1 0 q).mp hqm q (condLe_refl q)
  exact k.elim0

private lemma bNat_succ_isSucc {a s b : ℕ} (hab : a ≠ b) (hsb : s ≠ b) (n : ℕ)
    (env : ℕ → HS) (ha : env a = bNat n) (hs : env s = bNat (n + 1)) (p : Cond) :
    p ∈ (bVal (isSuccF a s b) env).1 := by
  rw [bVal_isSuccF hab hsb, ha, hs]
  intro z; refine ⟨fun q _ hqm => mem_roOr.mpr fun q₁ hq₁q => ?_,
                   fun q _ hqor => (bMem_bNat_iff _ _ q).mpr fun q₁ hq₁q => ?_⟩
  · obtain ⟨r, hrq₁, k, hreq⟩ := (bMem_bNat_iff _ _ q).mp hqm q₁ hq₁q
    by_cases hkn : k.1 < n
    · exact ⟨r, hrq₁, Or.inl ((bMem_bNat_iff _ n r).mpr fun r' hr' =>
        ⟨r', condLe_refl r', ⟨k.1, hkn⟩, ro_down _ hreq hr'⟩)⟩
    · have : k.1 = n := by omega
      exact ⟨r, hrq₁, Or.inr (this ▸ hreq)⟩
  · obtain ⟨q₂, hq₂₁, h1 | h1⟩ := mem_roOr.mp hqor q₁ hq₁q
    · obtain ⟨r, hrq₂, k, hreq⟩ := (bMem_bNat_iff _ n q₂).mp h1 q₂ (condLe_refl q₂)
      exact ⟨r, condLe_trans hrq₂ hq₂₁, ⟨k.1, by omega⟩, hreq⟩
    · exact ⟨q₂, hq₂₁, ⟨n, by omega⟩, h1⟩

private lemma bOmega_isInductive {i b : ℕ} (hib : i < b) (env : ℕ → HS) (hi : env i = bOmega)
    (p : Cond) : p ∈ (bVal (isInductiveF i b) env).1 := by
  unfold isInductiveF
  rw [bVal_fand]; refine ⟨?_, ?_⟩
  · rw [bVal_fex]; refine le_roISup _ (bNat 0) ?_
    rw [bVal_fand]
    refine ⟨bNat_zero_empty (by omega) _ (by simp) p, ?_⟩
    simp only [bVal, Function.update_self, Function.update_of_ne (show i ≠ b by omega), hi]
    exact bMem_bOmega_bNat 0 p
  · intro a q _ hqa
    simp only [bVal, Function.update_self, Function.update_of_ne (show i ≠ b by omega), hi] at hqa
    rw [bVal_fex]; refine mem_roISup.mpr fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, n, hreq⟩ := (bMem_bOmega_iff a.1 q).mp hqa q₁ hq₁q
    refine ⟨r, hrq₁, bNat (n + 1), ?_⟩
    rw [bVal_fand]
    refine ⟨?_, ?_⟩
    · rw [bVal_isSuccF (by omega) (by omega)]
      have hsucc := (bVal_isSuccF (a := b) (s := b + 1) (b := b + 2) (by omega) (by omega)
        (Function.update (Function.update env b (bNat n)) (b + 1) (bNat (n + 1))) r).mp
        (bNat_succ_isSucc (by omega) (by omega) n _
          (by simp) (by simp) r)
      intro z
      simp only [Function.update_self,
        Function.update_of_ne (show b ≠ b + 1 by omega)] at hsucc ⊢
      refine ⟨fun s hsr hsm => mem_roOr.mpr fun s₁ hs₁s => ?_,
              fun s hsr hso => (hsucc z).2 s hsr (mem_roOr.mpr fun s₁ hs₁s => ?_)⟩
      · obtain ⟨t, hts₁, h1 | h1⟩ := mem_roOr.mp ((hsucc z).1 s hsr hsm) s₁ hs₁s
        · exact ⟨t, hts₁, Or.inl (bMem_congr_right
            (bEq_symm_mem (ro_down _ hreq (condLe_trans hts₁ (condLe_trans hs₁s hsr)))) h1)⟩
        · exact ⟨t, hts₁, Or.inr (bEq_trans h1
            (bEq_symm_mem (ro_down _ hreq (condLe_trans hts₁ (condLe_trans hs₁s hsr)))))⟩
      · obtain ⟨t, hts₁, h1 | h1⟩ := mem_roOr.mp hso s₁ hs₁s
        · exact ⟨t, hts₁, Or.inl (bMem_congr_right
            (ro_down _ hreq (condLe_trans hts₁ (condLe_trans hs₁s hsr))) h1)⟩
        · exact ⟨t, hts₁, Or.inr (bEq_trans h1
            (ro_down _ hreq (condLe_trans hts₁ (condLe_trans hs₁s hsr))))⟩
    · simp only [bVal, Function.update_self,
        Function.update_of_ne (show i ≠ b + 1 by omega),
        Function.update_of_ne (show i ≠ b by omega), hi]
      exact bMem_bOmega_bNat (n + 1) r

private lemma bOmega_isOmega {w b : ℕ} (hwb : w < b) (env : ℕ → HS) (hw : env w = bOmega)
    (p : Cond) : p ∈ (bVal (isOmegaF w b) env).1 := by
  unfold isOmegaF
  rw [bVal_fand]; refine ⟨bOmega_isInductive hwb env hw p, ?_⟩
  have hnat_in : ∀ (n : ℕ) (I : HS) (q : Cond) (env' : ℕ → HS) (i c : ℕ), i < c →
      env' i = I → q ∈ (bVal (isInductiveF i c) env').1 → q ∈ (bMem (bNat n).1 I.1).1 := by
    intro n I q env' i c hic hi hind
    unfold isInductiveF at hind
    rw [bVal_fand] at hind
    obtain ⟨h0, hstep⟩ := hind
    induction n with
    | zero =>
      refine ro_dense _ fun q₁ hq₁q => ?_
      rw [bVal_fex] at h0
      obtain ⟨r, hrq₁, e, hre⟩ := mem_roISup.mp h0 q₁ hq₁q
      rw [bVal_fand] at hre
      have hemp := (bVal_isEmptyF (by omega) _ r).mp hre.1
      simp only [Function.update_self] at hemp
      have hreq : r ∈ (bEq (bNat 0).1 e.1).1 := bExt_mem fun z =>
        ⟨fun s _ hsm => by
          obtain ⟨_, _, k, _⟩ := (bMem_bNat_iff _ 0 s).mp hsm s (condLe_refl s); exact k.elim0,
         fun s hsr hsm => False.elim (hemp z s hsr hsm)⟩
      have hmem : r ∈ (bMem e.1 I.1).1 := by
        simpa [bVal, Function.update_of_ne (show i ≠ c by omega), hi] using hre.2
      exact ⟨r, hrq₁, bMem_congr_left (bEq_symm_mem hreq) hmem⟩
    | succ n ih =>
      refine ro_dense _ fun q₁ hq₁q => ?_
      have h1 := hstep (bNat n) q₁ hq₁q (by
        simpa [bVal, Function.update_of_ne (show i ≠ c by omega), hi] using ro_down _ ih hq₁q)
      rw [bVal_fex] at h1
      obtain ⟨r, hrq₁, s, hrs⟩ := mem_roISup.mp h1 q₁ (condLe_refl q₁)
      rw [bVal_fand] at hrs
      have hs1 := (bVal_isSuccF (by omega) (by omega) _ r).mp hrs.1
      have hs2 := (bVal_isSuccF (a := c) (s := c + 1) (b := c + 2) (by omega) (by omega)
        (Function.update (Function.update env' c (bNat n)) (c + 1) (bNat (n + 1))) r).mp
        (bNat_succ_isSucc (by omega) (by omega) n _
          (by simp) (by simp) r)
      have hreq : r ∈ (bEq s.1 (bNat (n + 1)).1).1 := bExt_mem fun z => by
        have a1 := hs1 z; have a2 := hs2 z
        simp only [Function.update_self,
          Function.update_of_ne (show c ≠ c + 1 by omega)] at a1 a2
        exact ⟨fun t htr htm => a2.2 t htr (a1.1 t htr htm),
               fun t htr htm => a1.2 t htr (a2.1 t htr htm)⟩
      have hmem : r ∈ (bMem s.1 I.1).1 := by
        simpa [bVal, Function.update_of_ne (show i ≠ c + 1 by omega),
          Function.update_of_ne (show i ≠ c by omega), hi] using hrs.2
      exact ⟨r, hrq₁, bMem_congr_left hreq hmem⟩
  intro z q _ hqz I r hrq hrI
  have hzw : q ∈ (bMem z.1 bOmega.1).1 := by
    simpa [bVal, Function.update_of_ne (show w ≠ b by omega), hw] using hqz
  refine ro_dense _ fun r₁ hr₁r => ?_
  obtain ⟨s, hsr₁, n, hseq⟩ := (bMem_bOmega_iff z.1 r).mp (ro_down _ hzw hrq) r₁ hr₁r
  have hnI := hnat_in n I s _ (b + 1) (b + 2) (by omega) (by simp)
    (ro_down _ hrI (condLe_trans hsr₁ hr₁r))
  have hgoal : s ∈ (bMem z.1 I.1).1 := bMem_congr_left (bEq_symm_mem hseq) hnI
  simpa [bVal, Function.update_of_ne (show b ≠ b + 1 by omega)] using ⟨s, hsr₁, hgoal⟩

/-- Full satisfaction of `zfTheory` in `HS`. -/
private lemma zf_valid : ∀ σ ∈ zfTheory, ∀ env : ℕ → HS, bVal σ env = roTop := by
  intro σ hσ env
  rcases hσ with (h7 | hsep) | hrep
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h7
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- Extensionality
      refine eq_roTop_iff.mpr fun x y q _ hq => bExt_mem fun z => ?_
      have hz : q ∈ (bVal (fiff (Formula.mem 2 0) (Formula.mem 2 1)) _).1 := hq z
      rw [bVal_fiff] at hz
      simpa [bVal] using hz
    · -- Empty Set
      refine eq_roTop_iff.mpr ?_
      rw [axEmpty, bVal_fex]
      refine le_roISup _ bEmpty ?_
      rw [bVal_isEmptyF (by omega)]
      intro z q _; simp [bMem_bEmpty, roBot]
    · -- Pairing
      refine eq_roTop_iff.mpr fun a b => ?_
      refine le_roISup _ (bUPair a b) fun z => ?_
      change topCond ∈ (bVal (fiff _ _) _).1
      rw [bVal_fiff, bVal_for]
      simp only [bVal, Function.update_self]
      have h0 : Function.update (Function.update (Function.update (Function.update env 0 a) 1 b)
          2 (bUPair a b)) 3 z 0 = a := by simp
      have h1 : Function.update (Function.update (Function.update (Function.update env 0 a) 1 b)
          2 (bUPair a b)) 3 z 1 = b := by simp
      have h2 : Function.update (Function.update (Function.update (Function.update env 0 a) 1 b)
          2 (bUPair a b)) 3 z 2 = bUPair a b := by simp
      rw [h0, h1, h2, bMem_bUPair]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · -- Union
      refine eq_roTop_iff.mpr fun x => ?_
      obtain ⟨y, hy⟩ := bUnionHS x
      refine le_roISup _ y fun z => ?_
      change topCond ∈ (bVal (fiff _ _) _).1
      rw [bVal_fiff, bVal_fex]
      have hlhs : bVal (Formula.mem 2 1)
          (Function.update (Function.update (Function.update env 0 x) 1 y) 2 z) =
          bMem z.1 y.1 := by simp [bVal]
      have hrhs : (roISup fun w : HS => bVal (fand (Formula.mem 3 0) (Formula.mem 2 3))
          (Function.update (Function.update (Function.update (Function.update env 0 x) 1 y) 2 z)
            3 w)) = roISup fun w : HS => roInf (bMem w.1 x.1) (bMem z.1 w.1) := by
        congr 1; funext w; rw [bVal_fand]; simp [bVal]
      rw [hlhs, hrhs, hy z]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · -- Power Set
      refine eq_roTop_iff.mpr fun x => ?_
      obtain ⟨y, _, hy⟩ := bPowHS x
      refine le_roISup _ y fun z => ?_
      change topCond ∈ (bVal (fiff _ _) _).1
      rw [bVal_fiff]
      have hlhs : bVal (Formula.mem 2 1)
          (Function.update (Function.update (Function.update env 0 x) 1 y) 2 z) =
          bMem z.1 y.1 := by simp [bVal]
      have hrhs : bVal (Formula.all 3 (Formula.imp (Formula.mem 3 2) (Formula.mem 3 0)))
          (Function.update (Function.update (Function.update env 0 x) 1 y) 2 z) =
          roIInf fun w : HS => roHimp (bMem w.1 z.1) (bMem w.1 x.1) := by
        simp [bVal]
      rw [hlhs, hrhs, hy z]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · -- Infinity
      refine eq_roTop_iff.mpr ?_
      rw [axInf, bVal_fex]
      exact le_roISup _ bOmega (bOmega_isInductive (by omega) _ (by simp) topCond)
    · -- Regularity
      have hreg : ∀ (w : BName), IsHS w → ∀ (x : HS) (q : Cond), q ∈ (bMem w x.1).1 →
          ∃ r, CondLe r q ∧ ∃ y : HS, r ∈ (bMem y.1 x.1).1 ∧
            ∀ z : HS, ∀ s, CondLe s r → ¬ (s ∈ (bMem z.1 x.1).1 ∧ s ∈ (bMem z.1 y.1).1) := by
        intro w hw
        induction hw with
        | @mk α ea va hsw hch ih =>
          intro x q hqw
          by_cases hex : ∃ q', CondLe q' q ∧ ∃ i : α,
              q' ∈ (va i).1 ∧ q' ∈ (bMem (ea i) x.1).1
          · obtain ⟨q', hq'q, i, _, hq'm⟩ := hex
            obtain ⟨r, hrq', y, hry⟩ := ih i x q' hq'm
            exact ⟨r, condLe_trans hrq' hq'q, y, hry⟩
          · refine ⟨q, condLe_refl q, ⟨BName.mk α ea va, IsHS.mk hsw hch⟩, hqw, ?_⟩
            rintro z s hsq ⟨hsx, hsw'⟩
            obtain ⟨t, hts, i, htva, hteq⟩ := mem_roISup.mp hsw' s (condLe_refl s)
            exact hex ⟨t, condLe_trans hts hsq, i, htva,
              bMem_congr_left hteq (ro_down _ hsx hts)⟩
      refine eq_roTop_iff.mpr fun x q _ hqex => ?_
      rw [bVal_fex] at hqex ⊢
      refine mem_roISup.mpr fun q₁ hq₁q => ?_
      obtain ⟨q₂, hq₂₁, w, hqw⟩ := mem_roISup.mp hqex q₁ hq₁q
      simp only [bVal, Function.update_self,
        Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)] at hqw
      obtain ⟨r, hrq₂, y, hry, hmin⟩ := hreg w.1 w.2 x q₂ hqw
      refine ⟨r, condLe_trans hrq₂ hq₂₁, y, ?_⟩
      rw [bVal_fand]; refine ⟨by simp [bVal, hry], ?_⟩
      rw [bVal_fnot, bVal_fex]
      intro s hsr hsex
      obtain ⟨t, hts, z, htz⟩ := mem_roISup.mp hsex s (condLe_refl s)
      rw [bVal_fand] at htz
      simp only [bVal, Function.update_self,
        Function.update_of_ne (show (0 : ℕ) ≠ 2 by omega),
        Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega),
        Function.update_of_ne (show (1 : ℕ) ≠ 2 by omega)] at htz
      exact hmin z t (condLe_trans hts hsr) htz
  · -- Separation schema
    obtain ⟨φ, x, y, z, ps, hxy, hxz, hyz, hyφ, _, rfl⟩ := hsep
    unfold axSep
    refine bVal_closeList_top ps (φ := Formula.all x _)
      (fun env' => eq_roTop_iff.mpr fun d => ?_) env
    let env₁ := Function.update env' x d
    let B := pcl (suppOf d ∪ ((freeVars φ).erase z).biUnion (fun v => suppOf (env₁ v)))
    have hdB : HasSupp B d.1 :=
      hasSupp_mono (subset_union_left.trans (subset_pcl _)) (suppOf_has d)
    let P : HS → RO := fun a => bVal φ (Function.update env₁ z a)
    have hcongr : ∀ {a b : HS} {p : Cond}, p ∈ (bEq a.1 b.1).1 → p ∈ (P a).1 → p ∈ (P b).1 :=
      fun hab hp => (bVal_congr φ fun v hv => by
        by_cases hvz : v = z
        · subst hvz; simpa using hab
        · simp only [Function.update_of_ne hvz]; rw [bEq_refl]; trivial).mp hp
    have hinv : ∀ g ∈ FixG B, ∀ a : HS, actRO g (P a) = P (actHS g a) := by
      intro g hg a
      rw [actRO_bVal]
      refine ro_ext fun p => bVal_congr φ fun v hv => ?_
      by_cases hvz : v = z
      · subst hvz; simp only [Function.update_self]; rw [bEq_refl]; trivial
      · simp only [Function.update_of_ne hvz]
        have hvB : suppOf (env₁ v) ⊆ B :=
          ((subset_biUnion_of_mem (fun w => suppOf (env₁ w))
            (mem_erase.mpr ⟨hvz, hv⟩)).trans subset_union_right).trans (subset_pcl _)
        exact hasSupp_mem (hasSupp_mono hvB (suppOf_has (env₁ v))) hg p
    obtain ⟨sub, _, hsub⟩ := bSepHS d P B (pcl_closed _) hdB hcongr hinv
    refine le_roISup _ sub fun a => ?_
    change topCond ∈ (bVal (fiff _ _) _).1
    rw [bVal_fiff, bVal_fand]
    have hφeq : bVal φ (Function.update (Function.update env₁ y sub) z a) = P a := by
      refine bVal_eq_of_agree fun v hv => ?_
      by_cases hvz : v = z
      · subst hvz; simp
      · have hvy : v ≠ y := fun h => hyφ (h ▸ hv)
        simp [Function.update_of_ne hvz, Function.update_of_ne hvy]
    have hl1 : bVal (Formula.mem z y) (Function.update (Function.update env₁ y sub) z a) =
        bMem a.1 sub.1 := by simp [bVal, Function.update_of_ne hyz]
    have hl2 : bVal (Formula.mem z x) (Function.update (Function.update env₁ y sub) z a) =
        bMem a.1 d.1 := by
      simp [bVal, env₁, Function.update_of_ne hxz, Function.update_of_ne hxy]
    rw [hφeq, hl1, hl2, hsub a]
    exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · -- Replacement schema
    obtain ⟨φ, x, u, v, v', y, ps, hxu, hxv, _, hxy, huv, _, _, hvv', hvy, _,
      hv'φ, hyφ, hff, _, rfl⟩ := hrep
    unfold axRep
    refine bVal_closeList_top ps (φ := Formula.all x _)
      (fun env' => eq_roTop_iff.mpr fun d => ?_) env
    intro p₀ _ huniq0
    let env₁ := Function.update env' x d
    let fv := ((freeVars φ).erase u).erase v
    let B := pcl (suppOf d ∪ fv.biUnion (fun w => suppOf (env₁ w)) ∪ domA p₀)
    have hdB : HasSupp B d.1 := hasSupp_mono
      ((subset_union_left.trans subset_union_left).trans (subset_pcl _)) (suppOf_has d)
    have hp₀B : domA p₀ ⊆ B := subset_union_right.trans (subset_pcl _)
    let R : HS → HS → RO := fun a b => bVal φ (Function.update (Function.update env₁ u a) v b)
    have hcongr : ∀ {a₁ a₂ b₁ b₂ : HS} {p : Cond},
        p ∈ (bEq a₁.1 a₂.1).1 → p ∈ (bEq b₁.1 b₂.1).1 → p ∈ (R a₁ b₁).1 → p ∈ (R a₂ b₂).1 :=
      fun ha hb hp => (bVal_congr φ fun w hw => by
        by_cases hwv : w = v
        · subst hwv; simpa using hb
        · by_cases hwu : w = u
          · subst hwu; simpa [Function.update_of_ne huv] using ha
          · simp only [Function.update_of_ne hwv, Function.update_of_ne hwu]
            rw [bEq_refl]; trivial).mp hp
    have hinv : ∀ g ∈ FixG B, ∀ a b : HS, actRO g (R a b) = R (actHS g a) (actHS g b) := by
      intro g hg a b; rw [actRO_bVal]
      refine ro_ext fun p => bVal_congr φ fun w hw => ?_
      by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self]; rw [bEq_refl]; trivial
      · by_cases hwu : w = u
        · subst hwu; simp only [Function.update_of_ne huv, Function.update_self]
          rw [bEq_refl]; trivial
        · simp only [Function.update_of_ne hwv, Function.update_of_ne hwu]
          have hmem : w ∈ fv := mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hw⟩⟩
          have hwB : suppOf (env₁ w) ⊆ B :=
            (((subset_biUnion_of_mem (fun t => suppOf (env₁ t)) hmem).trans
              subset_union_right).trans subset_union_left).trans (subset_pcl _)
          exact hasSupp_mem (hasSupp_mono hwB (suppOf_has (env₁ w))) hg p
    have huniq : ∀ a b₁ b₂ : HS, ∀ q, CondLe q p₀ →
        q ∈ (bMem a.1 d.1).1 → q ∈ (R a b₁).1 → q ∈ (R a b₂).1 → q ∈ (bEq b₁.1 b₂.1).1 := by
      intro a b₁ b₂ q hqp₀ hqa hqb₁ hqb₂
      have h1 := huniq0 a q hqp₀ (by
        simpa [bVal, env₁, Function.update_of_ne hxu] using hqa) b₁ b₂ q (condLe_refl q)
      rw [bVal_fand, bVal_substVar v v' hff] at h1
      have he1 : bVal φ (Function.update (Function.update (Function.update env₁ u a) v b₁) v' b₂) =
          R a b₁ := bVal_update_not_free hv'φ _ b₂
      have he2 : bVal φ (Function.update
          (Function.update (Function.update (Function.update env₁ u a) v b₁) v' b₂) v b₂) =
          R a b₂ := by
        refine bVal_eq_of_agree fun w hw => ?_
        by_cases hwv : w = v
        · subst hwv; simp
        · have hwv' : w ≠ v' := fun h => hv'φ (h ▸ hw)
          simp [Function.update_of_ne hwv, Function.update_of_ne hwv']
      rw [he1, Function.update_self, he2] at h1
      have hres := h1 ⟨hqb₁, hqb₂⟩
      simpa [bVal, Function.update_of_ne hvv'] using hres
    obtain ⟨img, _, himg⟩ := bRepHS d R B (pcl_closed _) hdB hcongr hinv huniq
    refine le_roISup _ img fun b => ?_
    change p₀ ∈ (bVal (fiff _ _) _).1
    rw [bVal_fiff, bVal_fex]
    have hlhs : bVal (Formula.mem v y)
        (Function.update (Function.update env₁ y img) v b) = bMem b.1 img.1 := by
      simp [bVal, Function.update_of_ne (Ne.symm hvy)]
    have hrhs : (roISup fun a : HS => bVal (fand (Formula.mem u x) φ)
        (Function.update (Function.update (Function.update env₁ y img) v b) u a)) =
        roISup fun a : HS => roInf (bMem a.1 d.1) (R a b) := by
      congr 1; funext a; rw [bVal_fand]
      have hm : bVal (Formula.mem u x)
          (Function.update (Function.update (Function.update env₁ y img) v b) u a) =
          bMem a.1 d.1 := by
        simp [bVal, env₁, Function.update_of_ne hxu, Function.update_of_ne hxv,
          Function.update_of_ne hxy]
      have hφ : bVal φ
          (Function.update (Function.update (Function.update env₁ y img) v b) u a) = R a b := by
        rw [Function.update_comm (Ne.symm huv)]
        refine bVal_eq_of_agree fun w hw => ?_
        by_cases hwv : w = v
        · subst hwv; simp
        · by_cases hwu : w = u
          · subst hwu; simp [Function.update_of_ne huv]
          · have hwy : w ≠ y := fun h => hyφ (h ▸ hw)
            simp [Function.update_of_ne hwv, Function.update_of_ne hwu, Function.update_of_ne hwy]
      rw [hm, hφ]
    rw [hlhs, hrhs]; exact himg b

/-! ### Semantic Bridges for Ordered Pairs, Functions, and Cartesian Powers -/

private lemma bVal_isUPairF {a c pr b0 : ℕ} (ha : a < b0) (hc : c < b0) (hp : pr < b0)
    (env : ℕ → HS) :
    bVal (isUPairF a c pr b0) env = bEq (env pr).1 (bUPair (env a) (env c)).1 := by
  apply ro_ext; intro q; constructor
  · intro hq; refine bExt_mem fun z => ?_
    have hz : q ∈ (bVal (fiff _ _) _).1 := hq z
    rw [bVal_fiff, bVal_for] at hz
    simp only [bVal, Function.update_self, Function.update_of_ne (Nat.ne_of_lt ha),
      Function.update_of_ne (Nat.ne_of_lt hc), Function.update_of_ne (Nat.ne_of_lt hp)] at hz
    rwa [bMem_bUPair]
  · intro hq z
    change q ∈ (bVal (fiff _ _) _).1
    rw [bVal_fiff, bVal_for]
    simp only [bVal, Function.update_self, Function.update_of_ne (Nat.ne_of_lt ha),
      Function.update_of_ne (Nat.ne_of_lt hc), Function.update_of_ne (Nat.ne_of_lt hp)]
    rw [← bMem_bUPair]
    exact ⟨fun r hrq hm => bMem_congr_right (ro_down _ hq hrq) hm,
           fun r hrq hm => bMem_congr_right (bEq_symm_mem (ro_down _ hq hrq)) hm⟩

private lemma bVal_isOPairF {a c pr b0 : ℕ} (ha : a < b0) (hc : c < b0) (hp : pr < b0)
    (env : ℕ → HS) :
    bVal (isOPairF a c pr b0) env = bEq (env pr).1 (bOPair (env a) (env c)).1 := by
  apply ro_ext; intro q
  unfold isOPairF; rw [bVal_fex]
  constructor
  · intro hq; refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, s₁, hs₁⟩ := mem_roISup.mp hq q₁ hq₁q
    rw [bVal_fex] at hs₁
    obtain ⟨r, hrq₂, s₂, hs₂⟩ := mem_roISup.mp hs₁ q₂ (condLe_refl q₂)
    rw [bVal_fand, bVal_fand, bVal_isUPairF (by omega) (by omega) (by omega),
      bVal_isUPairF (by omega) (by omega) (by omega),
      bVal_isUPairF (by omega) (by omega) (by omega)] at hs₂
    simp only [Function.update_self,
      Function.update_of_ne (show b0 ≠ b0 + 1 by omega),
      Function.update_of_ne (show a ≠ b0 + 1 by omega),
      Function.update_of_ne (show a ≠ b0 by omega),
      Function.update_of_ne (show c ≠ b0 + 1 by omega),
      Function.update_of_ne (show c ≠ b0 by omega),
      Function.update_of_ne (show pr ≠ b0 + 1 by omega),
      Function.update_of_ne (show pr ≠ b0 by omega)] at hs₂
    obtain ⟨e1, e2, e3⟩ := hs₂
    exact ⟨r, condLe_trans hrq₂ hq₂₁, bEq_trans e3 (bUPair_congr e1 e2)⟩
  · intro hq
    refine le_roISup _ (bSing (env a)) ?_
    rw [bVal_fex]; refine le_roISup _ (bUPair (env a) (env c)) ?_
    rw [bVal_fand, bVal_fand, bVal_isUPairF (by omega) (by omega) (by omega),
      bVal_isUPairF (by omega) (by omega) (by omega),
      bVal_isUPairF (by omega) (by omega) (by omega)]
    simp only [Function.update_self,
      Function.update_of_ne (show b0 ≠ b0 + 1 by omega),
      Function.update_of_ne (show a ≠ b0 + 1 by omega),
      Function.update_of_ne (show a ≠ b0 by omega),
      Function.update_of_ne (show c ≠ b0 + 1 by omega),
      Function.update_of_ne (show c ≠ b0 by omega),
      Function.update_of_ne (show pr ≠ b0 + 1 by omega),
      Function.update_of_ne (show pr ≠ b0 by omega)]
    exact ⟨by rw [bSing, bEq_refl]; trivial, by rw [bEq_refl]; trivial, hq⟩

private noncomputable def semMapsTo (f a c : HS) : RO :=
  bMem (bOPair a c).1 f.1

private lemma bVal_mapsToF {f a c b0 : ℕ} (hf : f < b0) (ha : a < b0) (hc : c < b0)
    (env : ℕ → HS) :
    bVal (mapsToF f a c b0) env = semMapsTo (env f) (env a) (env c) := by
  apply ro_ext; intro q
  unfold mapsToF; rw [bVal_fex]; constructor
  · intro hq; refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, pr, hpr⟩ := mem_roISup.mp hq q₁ hq₁q
    rw [bVal_fand, bVal_isOPairF (by omega) (by omega) (by omega)] at hpr
    simp only [bVal, Function.update_self, Function.update_of_ne (Nat.ne_of_lt hf),
      Function.update_of_ne (Nat.ne_of_lt ha), Function.update_of_ne (Nat.ne_of_lt hc)] at hpr
    exact ⟨r, hrq₁, bMem_congr_left hpr.1 hpr.2⟩
  · intro hq
    refine le_roISup _ (bOPair (env a) (env c)) ?_
    rw [bVal_fand, bVal_isOPairF (by omega) (by omega) (by omega)]
    simp only [bVal, Function.update_self, Function.update_of_ne (Nat.ne_of_lt hf),
      Function.update_of_ne (Nat.ne_of_lt ha), Function.update_of_ne (Nat.ne_of_lt hc)]
    exact ⟨by rw [bEq_refl]; trivial, hq⟩

private noncomputable def semFuncDom (f d : HS) : RO :=
  roInf
    (roIInf fun z : HS => roHimp (bMem z.1 f.1)
      (roISup fun u : HS => roISup fun v : HS =>
        roInf (bMem u.1 d.1) (bEq z.1 (bOPair u v).1)))
    (roIInf fun u : HS => roHimp (bMem u.1 d.1)
      (roISup fun v : HS => roInf (semMapsTo f u v)
        (roIInf fun v' : HS => roHimp (semMapsTo f u v') (bEq v'.1 v.1))))

private lemma bVal_isFuncDomF {f d b0 : ℕ} (hf : f < b0) (hd : d < b0) (env : ℕ → HS) :
    bVal (isFuncDomF f d b0) env = semFuncDom (env f) (env d) := by
  unfold isFuncDomF semFuncDom
  rw [bVal_fand]; congr 1
  · simp only [bVal]; congr 1; funext z; congr 1
    · simp [Function.update_of_ne (Nat.ne_of_lt hf)]
    · rw [bVal_fex]; congr 1; funext u; rw [bVal_fex]; congr 1; funext v
      rw [bVal_fand, bVal_isOPairF (by omega) (by omega) (by omega)]
      simp [bVal, Function.update_of_ne (show d ≠ b0 + 2 by omega),
        Function.update_of_ne (show d ≠ b0 + 1 by omega),
        Function.update_of_ne (Nat.ne_of_lt hd)]
  · simp only [bVal]; congr 1; funext u; congr 1
    · simp [Function.update_of_ne (Nat.ne_of_lt hd)]
    · rw [bVal_fex]; congr 1; funext v; rw [bVal_fand,
        bVal_mapsToF (by omega) (by omega) (by omega)]
      congr 1
      · simp [Function.update_of_ne (show f ≠ b0 + 1 by omega),
          Function.update_of_ne (Nat.ne_of_lt hf)]
      · simp only [bVal]; congr 1; funext v'
        rw [bVal_mapsToF (by omega) (by omega) (by omega)]
        simp [Function.update_of_ne (show f ≠ b0 + 2 by omega),
          Function.update_of_ne (show f ≠ b0 + 1 by omega),
          Function.update_of_ne (Nat.ne_of_lt hf)]

private noncomputable def semFunc (f d c : HS) : RO :=
  roInf (semFuncDom f d)
    (roIInf fun u : HS => roIInf fun v : HS =>
      roHimp (roInf (bMem u.1 d.1) (semMapsTo f u v)) (bMem v.1 c.1))

private lemma bVal_isFuncF {f d c b0 : ℕ} (hf : f < b0) (hd : d < b0) (hc : c < b0)
    (env : ℕ → HS) : bVal (isFuncF f d c b0) env = semFunc (env f) (env d) (env c) := by
  unfold isFuncF semFunc
  rw [bVal_fand, bVal_isFuncDomF hf hd]; congr 1
  simp only [bVal]; congr 1; funext u; congr 1; funext v
  rw [bVal_fand, bVal_mapsToF (by omega) (by omega) (by omega)]
  simp [bVal, Function.update_of_ne (show f ≠ b0 + 1 by omega),
    Function.update_of_ne (Nat.ne_of_lt hf),
    Function.update_of_ne (show d ≠ b0 + 1 by omega),
    Function.update_of_ne (Nat.ne_of_lt hd),
    Function.update_of_ne (show c ≠ b0 + 1 by omega),
    Function.update_of_ne (Nat.ne_of_lt hc)]

private lemma semFuncDom_unique {f d u v₁ v₂ : HS} {p : Cond}
    (hf : p ∈ (semFuncDom f d).1) (hu : p ∈ (bMem u.1 d.1).1)
    (h1 : p ∈ (semMapsTo f u v₁).1) (h2 : p ∈ (semMapsTo f u v₂).1) :
    p ∈ (bEq v₁.1 v₂.1).1 := by
  refine ro_dense _ fun q hqp => ?_
  have hex := hf.2 u q hqp (ro_down _ hu hqp)
  obtain ⟨r, hrq, v, _, hvuniq⟩ := mem_roISup.mp hex q (condLe_refl q)
  have hrp := condLe_trans hrq hqp
  have e1 := hvuniq v₁ r (condLe_refl r) (ro_down _ h1 hrp)
  have e2 := hvuniq v₂ r (condLe_refl r) (ro_down _ h2 hrp)
  exact ⟨r, hrq, bEq_trans e1 (bEq_symm_mem e2)⟩

private lemma semFuncDom_ext {f₁ f₂ d : HS} {p : Cond}
    (h1 : p ∈ (semFuncDom f₁ d).1) (h2 : p ∈ (semFuncDom f₂ d).1)
    (hag : ∀ u v : HS, ∀ q, CondLe q p → q ∈ (bMem u.1 d.1).1 →
      q ∈ (semMapsTo f₁ u v).1 → q ∈ (semMapsTo f₂ u v).1) :
    p ∈ (bEq f₁.1 f₂.1).1 := by
  refine bExt_mem fun z => ⟨fun q hqp hqm => ?_, fun q hqp hqm => ?_⟩
  · refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, u, hqu⟩ := mem_roISup.mp (h1.1 z q hqp hqm) q₁ hq₁q
    obtain ⟨r, hrq₂, v, hrud, hreq⟩ := mem_roISup.mp hqu q₂ (condLe_refl q₂)
    have hrf₁ : r ∈ (semMapsTo f₁ u v).1 :=
      bMem_congr_left hreq (ro_down _ hqm (condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q)))
    have hrf₂ :=
      hag u v r (condLe_trans hrq₂ (condLe_trans hq₂₁ (condLe_trans hq₁q hqp))) hrud hrf₁
    exact ⟨r, condLe_trans hrq₂ hq₂₁, bMem_congr_left (bEq_symm_mem hreq) hrf₂⟩
  · refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, u, hqu⟩ := mem_roISup.mp (h2.1 z q hqp hqm) q₁ hq₁q
    obtain ⟨q₃, hq₃₂, v, hqud, hqeq⟩ := mem_roISup.mp hqu q₂ (condLe_refl q₂)
    have hq₃p := condLe_trans hq₃₂ (condLe_trans hq₂₁ (condLe_trans hq₁q hqp))
    obtain ⟨r, hrq₃, v₁, hrf₁, _⟩ :=
      mem_roISup.mp (h1.2 u q₃ hq₃p hqud) q₃ (condLe_refl q₃)
    have hrp := condLe_trans hrq₃ hq₃p
    have hrf₂ := hag u v₁ r hrp (ro_down _ hqud hrq₃) hrf₁
    have hrf₂' : r ∈ (semMapsTo f₂ u v).1 :=
      bMem_congr_left (ro_down _ hqeq hrq₃)
        (ro_down _ hqm (condLe_trans hrq₃ (condLe_trans hq₃₂ (condLe_trans hq₂₁ hq₁q))))
    have hvv₁ : r ∈ (bEq v₁.1 v.1).1 :=
      semFuncDom_unique (ro_down _ h2 hrp) (ro_down _ hqud hrq₃) hrf₂ hrf₂'
    have hpair : r ∈ (bEq (bOPair u v₁).1 z.1).1 :=
      bEq_trans (bOPair_congr (by rw [bEq_refl]; trivial) hvv₁)
        (bEq_symm_mem (ro_down _ hqeq hrq₃))
    exact ⟨r, condLe_trans hrq₃ (condLe_trans hq₃₂ hq₂₁), bMem_congr_left hpair hrf₁⟩

private lemma actRO_semMapsTo (g : PAut) (f a c : HS) :
    actRO g (semMapsTo f a c) = semMapsTo (actHS g f) (actHS g a) (actHS g c) := by
  unfold semMapsTo; rw [actRO_bMem]; congr 1; exact congrArg Subtype.val (actHS_bOPair g a c)

private lemma actRO_semFunc (g : PAut) (f d c : HS) :
    actRO g (semFunc f d c) = semFunc (actHS g f) (actHS g d) (actHS g c) := by
  have h1 := actRO_bVal g (isFuncF 0 1 2 3)
    (fun k => if k = 0 then f else if k = 1 then d else c)
  rw [bVal_isFuncF (by omega) (by omega) (by omega),
    bVal_isFuncF (by omega) (by omega) (by omega)] at h1
  simpa using h1

private lemma semMapsTo_congr {f₁ f₂ a₁ a₂ c₁ c₂ : HS} {p : Cond}
    (hf : p ∈ (bEq f₁.1 f₂.1).1) (ha : p ∈ (bEq a₁.1 a₂.1).1) (hc : p ∈ (bEq c₁.1 c₂.1).1)
    (hm : p ∈ (semMapsTo f₁ a₁ c₁).1) : p ∈ (semMapsTo f₂ a₂ c₂).1 :=
  bMem_congr (bOPair_congr ha hc) hf hm

private lemma semFunc_congr {f₁ f₂ d₁ d₂ c₁ c₂ : HS} {p : Cond}
    (hf : p ∈ (bEq f₁.1 f₂.1).1) (hd : p ∈ (bEq d₁.1 d₂.1).1) (hc : p ∈ (bEq c₁.1 c₂.1).1)
    (hm : p ∈ (semFunc f₁ d₁ c₁).1) : p ∈ (semFunc f₂ d₂ c₂).1 := by
  let e₁ : ℕ → HS := fun k => if k = 0 then f₁ else if k = 1 then d₁ else c₁
  let e₂ : ℕ → HS := fun k => if k = 0 then f₂ else if k = 1 then d₂ else c₂
  have hb := bVal_congr (isFuncF 0 1 2 3) (env₁ := e₁) (env₂ := e₂) (p := p) fun k _ => by
    by_cases h0 : k = 0
    · subst h0; exact hf
    · by_cases h1 : k = 1
      · subst h1; simpa [e₁, e₂] using hd
      · simpa [e₁, e₂, h0, h1] using hc
  rw [bVal_isFuncF (by omega) (by omega) (by omega),
    bVal_isFuncF (by omega) (by omega) (by omega)] at hb
  simpa [e₁, e₂] using hb.mp hm

/-- Construct a function `f : d → c` in `HS` from a `FixG B`-equivariant total functional
relation `R : HS → HS → RO`. -/
private noncomputable def bFuncFromRel (d c : HS) (R : HS → HS → RO)
    (B : Finset ℕ) (hB : PClosed B) (hd : HasSupp B d.1)
    (hcongr : ∀ {u₁ u₂ v₁ v₂ : HS} {p : Cond},
      p ∈ (bEq u₁.1 u₂.1).1 → p ∈ (bEq v₁.1 v₂.1).1 → p ∈ (R u₁ v₁).1 → p ∈ (R u₂ v₂).1)
    (hinv : ∀ g ∈ FixG B, ∀ u v : HS, actRO g (R u v) = R (actHS g u) (actHS g v))
    (htot : ∀ u : HS, ∀ p, p ∈ (bMem u.1 d.1).1 →
      ∃ q, CondLe q p ∧ ∃ v : HS, q ∈ (R u v).1)
    (hcod : ∀ u v : HS, ∀ p, p ∈ (bMem u.1 d.1).1 → p ∈ (R u v).1 → p ∈ (bMem v.1 c.1).1)
    (huniq : ∀ u v₁ v₂ : HS, ∀ p, p ∈ (bMem u.1 d.1).1 →
      p ∈ (R u v₁).1 → p ∈ (R u v₂).1 → p ∈ (bEq v₁.1 v₂.1).1) :
    { f : HS // HasSupp B f.1 ∧ topCond ∈ (semFunc f d c).1 ∧
      ∀ u v : HS, ∀ p, p ∈ (bMem u.1 d.1).1 → p ∈ (R u v).1 → p ∈ (semMapsTo f u v).1 } := by
  let RP : HS → HS → RO := fun u pr =>
    roISup fun v : HS => roInf (R u v) (bEq pr.1 (bOPair u v).1)
  have hRPc : ∀ {u₁ u₂ pr₁ pr₂ : HS} {p : Cond},
      p ∈ (bEq u₁.1 u₂.1).1 → p ∈ (bEq pr₁.1 pr₂.1).1 →
      p ∈ (RP u₁ pr₁).1 → p ∈ (RP u₂ pr₂).1 := by
    intro u₁ u₂ pr₁ pr₂ p hu hpr hp
    refine mem_roISup.mpr fun q hqp => ?_
    obtain ⟨r, hrq, v, hrR, hreq⟩ := mem_roISup.mp hp q hqp
    have hrp := condLe_trans hrq hqp
    exact ⟨r, hrq, v, hcongr (ro_down _ hu hrp) (by rw [bEq_refl]; trivial) hrR,
      bEq_trans (bEq_symm_mem (ro_down _ hpr hrp))
        (bEq_trans hreq (bOPair_congr (ro_down _ hu hrp) (by rw [bEq_refl]; trivial)))⟩
  have hRPi : ∀ g ∈ FixG B, ∀ u pr : HS, actRO g (RP u pr) = RP (actHS g u) (actHS g pr) := by
    intro g hg u pr
    simp only [RP, actRO_iSup, actRO_inf, hinv g hg, actRO_bEq]
    apply ro_ext; intro p; rw [mem_roISup, mem_roISup]
    refine forall_congr' fun q => imp_congr_right fun _ =>
      exists_congr fun r => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨v, h1, h2⟩
      exact ⟨actHS g v, h1, by rwa [show actName g (bOPair u v).1 =
        (bOPair (actHS g u) (actHS g v)).1 from congrArg Subtype.val (actHS_bOPair g u v)] at h2⟩
    · rintro ⟨v, h1, h2⟩
      have hcan : actHS g (actHS (pautInv g) v) = v :=
        Subtype.ext (by show actName g (actName (pautInv g) v.1) = v.1
                        rw [← actName_mul, paut_mul_inv, actName_one])
      refine ⟨actHS (pautInv g) v, by rwa [hcan], ?_⟩
      rw [show actName g (bOPair u (actHS (pautInv g) v)).1 =
        (bOPair (actHS g u) (actHS g (actHS (pautInv g) v))).1 from
          congrArg Subtype.val (actHS_bOPair g u _), hcan]
      exact h2
  have hRPu : ∀ u pr₁ pr₂ : HS, ∀ q, CondLe q topCond →
      q ∈ (bMem u.1 d.1).1 → q ∈ (RP u pr₁).1 → q ∈ (RP u pr₂).1 → q ∈ (bEq pr₁.1 pr₂.1).1 := by
    intro u pr₁ pr₂ q _ hqu h1 h2
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, v₁, hR1, he1⟩ := mem_roISup.mp h1 q₁ hq₁q
    obtain ⟨r, hrq₂, v₂, hR2, he2⟩ := mem_roISup.mp h2 q₂ (condLe_trans hq₂₁ hq₁q)
    have hvv := huniq u v₁ v₂ r
      (ro_down _ hqu (condLe_trans hrq₂ (condLe_trans hq₂₁ hq₁q))) (ro_down _ hR1 hrq₂) hR2
    exact ⟨r, condLe_trans hrq₂ hq₂₁, bEq_trans (ro_down _ he1 hrq₂)
      (bEq_trans (bOPair_congr (by rw [bEq_refl]; trivial) hvv) (bEq_symm_mem he2))⟩
  obtain ⟨f, hfB, hfm⟩ := bRepHS d RP B hB hd hRPc hRPi hRPu
  have hmaps_of : ∀ u v : HS, ∀ p, p ∈ (bMem u.1 d.1).1 → p ∈ (R u v).1 →
      p ∈ (semMapsTo f u v).1 := fun u v p hpu hpR =>
    (hfm (bOPair u v)).2 p (condLe_top p) (le_roISup _ u
      ⟨hpu, le_roISup _ v ⟨hpR, by rw [bEq_refl]; trivial⟩⟩)
  have hR_of : ∀ u v : HS, ∀ p, p ∈ (semMapsTo f u v).1 →
      p ∈ (bMem u.1 d.1).1 ∧ p ∈ (R u v).1 := by
    intro u v p hpm
    have h1 := (hfm (bOPair u v)).1 p (condLe_top p) hpm
    refine ⟨ro_dense _ fun q hqp => ?_, ro_dense _ fun q hqp => ?_⟩
    · obtain ⟨q₂, hq₂q, u', hqu', hqRP⟩ := mem_roISup.mp h1 q hqp
      obtain ⟨r, hrq₂, v', _, hreq⟩ := mem_roISup.mp hqRP q₂ (condLe_refl q₂)
      obtain ⟨huu, _⟩ := bOPair_inj hreq
      exact ⟨r, condLe_trans hrq₂ hq₂q, bMem_congr_left (bEq_symm_mem huu) (ro_down _ hqu' hrq₂)⟩
    · obtain ⟨q₂, hq₂q, u', _, hqRP⟩ := mem_roISup.mp h1 q hqp
      obtain ⟨r, hrq₂, v', hrR, hreq⟩ := mem_roISup.mp hqRP q₂ (condLe_refl q₂)
      obtain ⟨huu, hvv⟩ := bOPair_inj hreq
      exact ⟨r, condLe_trans hrq₂ hq₂q, hcongr (bEq_symm_mem huu) (bEq_symm_mem hvv) hrR⟩
  refine ⟨f, hfB, ⟨⟨?_, ?_⟩, ?_⟩, hmaps_of⟩
  · intro z p _ hpz
    have h1 := (hfm z).1 p (condLe_top p) hpz
    refine mem_roISup.mpr fun q hqp => ?_
    obtain ⟨q₂, hq₂q, u, hqu, hqRP⟩ := mem_roISup.mp h1 q hqp
    obtain ⟨r, hrq₂, v, _, hreq⟩ := mem_roISup.mp hqRP q₂ (condLe_refl q₂)
    exact ⟨r, condLe_trans hrq₂ hq₂q, u, le_roISup _ v ⟨ro_down _ hqu hrq₂, hreq⟩⟩
  · intro u p _ hpu
    refine mem_roISup.mpr fun q hqp => ?_
    obtain ⟨r, hrq, v, hrR⟩ := htot u q (ro_down _ hpu hqp)
    have hru := ro_down _ hpu (condLe_trans hrq hqp)
    refine ⟨r, hrq, v, hmaps_of u v r hru hrR, fun v' s hsr hsm => ?_⟩
    exact huniq u v' v s (ro_down _ hru hsr) (hR_of u v' s hsm).2 (ro_down _ hrR hsr)
  · intro u v p _ ⟨hpu, hpm⟩
    exact hcod u v p hpu (hR_of u v p hpm).2

/-- Fiber `bFib A i` of an `ω`-indexed sequence `A` at `i : ℕ`. -/
private noncomputable def bFib (A : HS) (i : ℕ) (B : Finset ℕ) (hB : PClosed B)
    (hA : HasSupp B A.1) :
    { F : HS // HasSupp B F.1 ∧
      ∀ p, p ∈ (semFuncDom A bOmega).1 → p ∈ (semMapsTo A (bNat i) F).1 } := by
  obtain ⟨u1, hu1⟩ := bUnionHS A
  obtain ⟨u2, hu2⟩ := bUnionHS u1
  obtain ⟨u3, hu3⟩ := bUnionHS u2
  have hu3B : HasSupp B u3.1 := by
    have step : ∀ {s t : HS}, (∀ w : HS, bMem w.1 t.1 =
        roISup fun v : HS => roInf (bMem v.1 s.1) (bMem w.1 v.1)) →
        HasSupp B s.1 → HasSupp B t.1 := by
      intro s t ht hs g' hg'
      rw [eq_roTop_iff]; refine bExt_mem (x := actHS g' t) (y := t) fun w =>
        ⟨fun q _ hqm => ?_, fun q _ hqm => ?_⟩
      · have h1 : actCond (pautInv g') q ∈ (bMem (actName (pautInv g') w.1) t.1).1 := by
          have : q ∈ (actRO g' (bMem (actName (pautInv g') w.1) t.1)).1 := by
            rwa [actRO_bMem, ← actName_mul, paut_mul_inv, actName_one]
          exact this
        rw [ht ⟨actName (pautInv g') w.1, isHS_act _ w.2⟩] at h1
        rw [ht w]; refine mem_roISup.mpr fun q₁ hq₁q => ?_
        obtain ⟨r, hrq₁, v, hrvs, hrwv⟩ :=
          mem_roISup.mp h1 (actCond (pautInv g') q₁) ((actCond_le_iff _).mpr hq₁q)
        have hgv : actCond g' r ∈ (bMem (actName g' v.1) s.1).1 :=
          bMem_congr_right (hasSupp_mem hs hg' _)
            (actRO_bMem g' v.1 s.1 ▸ (mem_actRO_iff g' _ r).mpr hrvs)
        have hgw : actCond g' r ∈ (bMem w.1 (actName g' v.1)).1 := by
          have := (mem_actRO_iff g' _ r).mpr hrwv
          rwa [actRO_bMem, ← actName_mul, paut_mul_inv, actName_one] at this
        exact ⟨actCond g' r, by simpa [actCond_cancel_inv] using (actCond_le_iff g').mpr hrq₁,
          actHS g' v, hgv, hgw⟩
      · rw [ht w] at hqm
        refine ro_dense _ fun q₁ hq₁q => ?_
        obtain ⟨r, hrq₁, v, hrvs, hrwv⟩ := mem_roISup.mp hqm q₁ hq₁q
        have h1 : actCond (pautInv g') r ∈ (bMem (actName (pautInv g') w.1) t.1).1 := by
          rw [ht ⟨actName (pautInv g') w.1, isHS_act _ w.2⟩]
          refine le_roISup _ (actHS (pautInv g') v) ⟨?_, ?_⟩
          · exact bMem_congr_right (hasSupp_mem hs (fixG_inv hg') _)
              (actRO_bMem (pautInv g') v.1 s.1 ▸
                (mem_actRO_iff (pautInv g') _ r).mpr hrvs)
          · exact actRO_bMem (pautInv g') w.1 v.1 ▸
              (mem_actRO_iff (pautInv g') _ r).mpr hrwv
        have h2 : r ∈ (actRO g' (bMem (actName (pautInv g') w.1) t.1)).1 := by
          simpa [actCond_cancel_inv] using (mem_actRO_iff g' _ _).mpr h1
        rw [actRO_bMem, ← actName_mul, paut_mul_inv, actName_one] at h2
        exact ⟨r, hrq₁, h2⟩
    exact step hu3 (step hu2 (step hu1 hA))
  let P : HS → RO := fun z => roISup fun G : HS => roInf (semMapsTo A (bNat i) G) (bMem z.1 G.1)
  have hPc : ∀ {a b : HS} {p : Cond}, p ∈ (bEq a.1 b.1).1 → p ∈ (P a).1 → p ∈ (P b).1 := by
    intro a b p hab hp
    refine mem_roISup.mpr fun q hqp => ?_
    obtain ⟨r, hrq, G, hr1, hr2⟩ := mem_roISup.mp hp q hqp
    exact ⟨r, hrq, G, hr1, bMem_congr_left (ro_down _ hab (condLe_trans hrq hqp)) hr2⟩
  have hPi : ∀ g ∈ FixG B, ∀ a : HS, actRO g (P a) = P (actHS g a) := by
    intro g hg a
    simp only [P, actRO_iSup, actRO_inf, actRO_semMapsTo, actHS_bNat, actRO_bMem]
    apply ro_ext; intro p; rw [mem_roISup, mem_roISup]
    refine forall_congr' fun q => imp_congr_right fun _ =>
      exists_congr fun r => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨G, h1, h2⟩
      exact ⟨actHS g G, semMapsTo_congr (hasSupp_mem hA hg r)
        (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) h1, h2⟩
    · rintro ⟨G, h1, h2⟩
      have hcan : actHS g (actHS (pautInv g) G) = G :=
        Subtype.ext (by show actName g (actName (pautInv g) G.1) = G.1
                        rw [← actName_mul, paut_mul_inv, actName_one])
      exact ⟨actHS (pautInv g) G, semMapsTo_congr (bEq_symm_mem (hasSupp_mem hA hg r))
        (by rw [bEq_refl]; trivial) (by rw [hcan, bEq_refl]; trivial) h1,
        by show r ∈ (bMem (actHS g a).1 (actHS g (actHS (pautInv g) G)).1).1; rwa [hcan]⟩
  obtain ⟨F, hFB, hFm⟩ := bSepHS u3 P B hB hu3B hPc hPi
  refine ⟨F, hFB, fun p hp => ro_dense _ fun q hqp => ?_⟩
  obtain ⟨r, hrq, G, hrG, _⟩ :=
    mem_roISup.mp (hp.2 (bNat i) q hqp (bMem_bOmega_bNat i q)) q (condLe_refl q)
  have hFG : r ∈ (bEq G.1 F.1).1 := bExt_mem fun z => by
    rw [hFm z]
    refine ⟨fun s hsr hsz => ⟨?_, le_roISup _ G ⟨ro_down _ hrG hsr, hsz⟩⟩,
            fun s hsr ⟨_, hsP⟩ => ro_dense _ fun s₁ hs₁s => ?_⟩
    · have h1 : s ∈ (bMem (bUPair (bNat i) G).1 (bOPair (bNat i) G).1).1 := by
        rw [bOPair, bMem_bUPair]
        exact mem_roOr.mpr fun t _ => ⟨t, condLe_refl t, Or.inr (by rw [bEq_refl]; trivial)⟩
      have h2 : s ∈ (bMem (bUPair (bNat i) G).1 u1.1).1 :=
        (hu1 _).symm ▸ le_roISup _ (bOPair (bNat i) G) ⟨ro_down _ hrG hsr, h1⟩
      have h3 : s ∈ (bMem G.1 u2.1).1 := (hu2 _).symm ▸ le_roISup _ (bUPair (bNat i) G)
        ⟨h2, (bMem_bUPair _ _ _).symm ▸ mem_roOr.mpr fun t _ =>
          ⟨t, condLe_refl t, Or.inr (by rw [bEq_refl]; trivial)⟩⟩
      exact (hu3 _).symm ▸ le_roISup _ G ⟨h3, hsz⟩
    · obtain ⟨t, hts₁, G', htG', htz⟩ := mem_roISup.mp hsP s₁ hs₁s
      have hts := condLe_trans hts₁ hs₁s
      have hGG' := semFuncDom_unique
        (ro_down _ hp (condLe_trans hts (condLe_trans hsr (condLe_trans hrq hqp))))
        (bMem_bOmega_bNat i t) (ro_down _ hrG (condLe_trans hts hsr)) htG'
      exact ⟨t, hts₁, bMem_congr_right (bEq_symm_mem hGG') htz⟩
  exact ⟨r, hrq, semMapsTo_congr (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) hFG hrG⟩

/-! ## Section 4: The Set `bX` — Infinite, Dedekind-Finite, and `bX`-Small Choice -/

/-- Cohen real `bReal a ⊆ ω` attached to atom `a : ℕ`. -/
private noncomputable def bReal (a : ℕ) : HS :=
  let nm := BName.mk ℕ (fun m => (bNat m).1) (fun m => prin (singleCond (a, m) true))
  have hact : ∀ g : PAut, actName g nm =
      BName.mk ℕ (fun m => (bNat m).1) (fun m => prin (singleCond (g.1 a, m) true)) := fun g => by
    simp only [nm, actName, actName_bNat_val, actRO_prin, actCond_single]
  have hsupp : HasSupp (pcl {a}) nm := fun g hg => by
    have ha : g.1 a = a := hg a (subset_pcl _ (mem_singleton_self a))
    rw [hact g, ha, bEq_refl]
  ⟨nm, IsHS.mk ⟨pcl {a}, pcl_closed _, hsupp⟩ isHS_bNat⟩

private lemma actHS_bReal (g : PAut) (a : ℕ) : actHS g (bReal a) = bReal (g.1 a) :=
  Subtype.ext (by simp only [actHS, bReal, actName, actName_bNat_val, actRO_prin, actCond_single])

private lemma hasSupp_bReal (a : ℕ) : HasSupp {a} (bReal a).1 :=
  fun g hg => by
    show bEq (actHS g (bReal a)).1 (bReal a).1 = roTop
    rw [actHS_bReal, hg a (mem_singleton_self a), bEq_refl]

private lemma bReal_ne {a b : ℕ} (hab : a ≠ b) (p : Cond) :
    p ∉ (bEq (bReal a).1 (bReal b).1).1 := by
  intro hp
  let m := p.dom.sup Prod.snd + 1
  have hnot : ∀ c, (c, m) ∉ p.dom := fun c hc => by
    have : m ≤ p.dom.sup Prod.snd := le_sup (f := Prod.snd) hc; omega
  have hpa : Compat p (singleCond (a, m) true) := fun k hkp hks => by
    rw [singleCond, mem_singleton] at hks; subst hks; exact absurd hkp (hnot a)
  let p₁ := merge p (singleCond (a, m) true)
  have hp₁b : Compat p₁ (singleCond (b, m) false) := fun k hk1 hks => by
    simp only [singleCond, mem_singleton] at hks; subst hks
    rcases mem_union.mp hk1 with hkp | hka
    · exact absurd hkp (hnot b)
    · simp only [singleCond, mem_singleton, Prod.mk.injEq] at hka
      exact absurd hka.1.symm hab
  let q := merge p₁ (singleCond (b, m) false)
  have hqp : CondLe q p := condLe_trans (merge_le_left _ _) (merge_le_left _ _)
  have hqa : CondLe q (singleCond (a, m) true) :=
    condLe_trans (merge_le_left _ _) (merge_le_right hpa)
  have hqb : CondLe q (singleCond (b, m) false) := merge_le_right hp₁b
  have hma : q ∈ (bMem (bNat m).1 (bReal a).1).1 :=
    bMem_mk_of_val _ _ m (mem_prin_of_le hqa)
  have hmb : q ∈ (bMem (bNat m).1 (bReal b).1).1 :=
    bMem_congr_right (ro_down _ hp hqp) hma
  obtain ⟨q₂, hq₂q, m', hq₂pr, hq₂eq⟩ := mem_roISup.mp hmb q (condLe_refl q)
  obtain ⟨r, hrq₂, hrb⟩ := hq₂pr q₂ (condLe_refl q₂)
  have hmm : m = m' := by
    by_contra hne; exact bNat_ne hne r (ro_down _ hq₂eq hrq₂)
  subst hmm
  have ht : r.val (b, m) = true := by
    have := hrb.2 (b, m) (mem_singleton_self _); simpa [singleCond] using this
  have hf : r.val (b, m) = false := by
    have := (condLe_trans hrq₂ (condLe_trans hq₂q hqb)).2 (b, m) (mem_singleton_self _)
    simpa [singleCond] using this
  rw [ht] at hf; cases hf

/-- The symmetric set `bX = { bReal a | a : ℕ }` of Cohen reals. -/
private noncomputable def bX : HS :=
  let nm := BName.mk ℕ (fun a => (bReal a).1) (fun _ => roTop)
  have hsupp : HasSupp ∅ nm := fun g _ => by
    rw [eq_roTop_iff]; dsimp only [nm, actName]; rw [mem_bEq_iff]
    refine ⟨fun a q _ _ => le_roISup _ (g.1 a) ⟨trivial, ?_⟩,
            fun a q _ _ => le_roISup _ (g.1.symm a) ⟨trivial, ?_⟩⟩
    · show q ∈ (bEq (actHS g (bReal a)).1 (bReal (g.1 a)).1).1
      rw [actHS_bReal, bEq_refl]; trivial
    · show q ∈ (bEq (bReal a).1 (actHS g (bReal (g.1.symm a))).1).1
      rw [actHS_bReal, g.1.apply_symm_apply, bEq_refl]; trivial
  ⟨nm, IsHS.mk ⟨∅, pclosed_empty, hsupp⟩ fun a => (bReal a).2⟩

private lemma hasSupp_bX : HasSupp ∅ bX.1 := by
  intro g _
  rw [eq_roTop_iff]; dsimp only [bX, actName]; rw [mem_bEq_iff]
  refine ⟨fun a q _ _ => le_roISup _ (g.1 a) ⟨trivial, ?_⟩,
          fun a q _ _ => le_roISup _ (g.1.symm a) ⟨trivial, ?_⟩⟩
  · show q ∈ (bEq (actHS g (bReal a)).1 (bReal (g.1 a)).1).1
    rw [actHS_bReal, bEq_refl]; trivial
  · show q ∈ (bEq (bReal a).1 (actHS g (bReal (g.1.symm a))).1).1
    rw [actHS_bReal, g.1.apply_symm_apply, bEq_refl]; trivial

private lemma bMem_bX_iff (z : BName) (p : Cond) :
    p ∈ (bMem z bX.1).1 ↔
      ∀ q, CondLe q p → ∃ r, CondLe r q ∧ ∃ a : ℕ, r ∈ (bEq z (bReal a).1).1 := by
  rw [bX, bMem, mem_roISup]
  refine forall_congr' fun q => imp_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ =>
      exists_congr fun a => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private lemma bMem_bX_bReal (a : ℕ) (p : Cond) : p ∈ (bMem (bReal a).1 bX.1).1 :=
  (bMem_bX_iff _ p).mpr fun q _ => ⟨q, condLe_refl q, a, by rw [bEq_refl]; trivial⟩

/-- Finite subset `{ bReal a | a ∈ T }` of `bX`. -/
private noncomputable def bFinset (T : Finset ℕ) : HS :=
  let nm := BName.mk { a : ℕ // a ∈ T } (fun a => (bReal a.1).1) (fun _ => roTop)
  have hsupp : HasSupp (pcl T) nm := fun g hg => by
    rw [eq_roTop_iff]; dsimp only [nm, actName]; rw [mem_bEq_iff]
    refine ⟨fun a q _ _ => le_roISup _ a ⟨trivial, ?_⟩,
            fun a q _ _ => le_roISup _ a ⟨trivial, ?_⟩⟩
    · show q ∈ (bEq (actHS g (bReal a.1)).1 (bReal a.1).1).1
      rw [actHS_bReal, hg a.1 (subset_pcl T a.2), bEq_refl]; trivial
    · show q ∈ (bEq (bReal a.1).1 (actHS g (bReal a.1)).1).1
      rw [actHS_bReal, hg a.1 (subset_pcl T a.2), bEq_refl]; trivial
  ⟨nm, IsHS.mk ⟨pcl T, pcl_closed T, hsupp⟩ fun a => (bReal a.1).2⟩

private lemma actHS_bFinset_eq (g : PAut) (T : Finset ℕ) (p : Cond) :
    p ∈ (bEq (actHS g (bFinset T)).1 (bFinset (T.image g.1)).1).1 := by
  dsimp only [actHS, bFinset, actName]; rw [mem_bEq_iff]
  refine ⟨fun a q _ _ => le_roISup _ ⟨g.1 a.1, mem_image_of_mem _ a.2⟩ ⟨trivial, ?_⟩,
          fun b q _ _ => ?_⟩
  · show q ∈ (bEq (actHS g (bReal a.1)).1 (bReal (g.1 a.1)).1).1
    rw [actHS_bReal, bEq_refl]; trivial
  · obtain ⟨a, ha, hab⟩ := mem_image.mp b.2
    refine le_roISup _ ⟨a, ha⟩ ⟨trivial, ?_⟩
    show q ∈ (bEq (bReal b.1).1 (actHS g (bReal a)).1).1
    rw [actHS_bReal, hab, bEq_refl]; trivial

private lemma bFinset_mem (T : Finset ℕ) {a : ℕ} (ha : a ∈ T) (p : Cond) :
    p ∈ (bMem (bReal a).1 (bFinset T).1).1 :=
  le_roISup _ ⟨a, ha⟩ ⟨trivial, by rw [bEq_refl]; trivial⟩

private lemma bFinset_eq_imp {T₁ T₂ : Finset ℕ} {p : Cond}
    (hp : p ∈ (bEq (bFinset T₁).1 (bFinset T₂).1).1) : T₁ = T₂ := by
  ext a; constructor
  · intro ha
    have hm := bMem_congr_right hp (bFinset_mem T₁ ha p)
    obtain ⟨r, _, b, _, hreq⟩ := mem_roISup.mp hm p (condLe_refl p)
    have hab : a = b.1 := by by_contra hne; exact bReal_ne hne r hreq
    exact hab ▸ b.2
  · intro ha
    have hm := bMem_congr_right (bEq_symm_mem hp) (bFinset_mem T₂ ha p)
    obtain ⟨r, _, b, _, hreq⟩ := mem_roISup.mp hm p (condLe_refl p)
    have hab : a = b.1 := by by_contra hne; exact bReal_ne hne r hreq
    exact hab ▸ b.2

/-- The `∅`-supported graph `bFX` of the generic binary Option-operation `pfun` on `bX`. -/
private noncomputable def bFX : HS :=
  let Triple : Type 0 := { t : ℕ × ℕ × ℕ // pfun t.1 t.2.1 = some t.2.2 }
  let et : Triple → BName := fun t =>
    (bOPair (bOPair (bReal t.1.1) (bReal t.1.2.1)) (bReal t.1.2.2)).1
  let nm := BName.mk Triple et (fun _ => roTop)
  have hmap : ∀ (g : PAut) (t : Triple), pfun (g.1 t.1.1) (g.1 t.1.2.1) = some (g.1 t.1.2.2) :=
    fun g t => by rw [g.2, t.2]; rfl
  have hsupp : HasSupp ∅ nm := fun g _ => by
    rw [eq_roTop_iff]; dsimp only [nm, actName]; rw [mem_bEq_iff]
    refine ⟨fun t q _ _ => le_roISup _ ⟨(g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2), hmap g t⟩
              ⟨trivial, ?_⟩,
            fun t q _ _ => ?_⟩
    · have : actName g (et t) = (bOPair (bOPair (bReal (g.1 t.1.1)) (bReal (g.1 t.1.2.1)))
          (bReal (g.1 t.1.2.2))).1 := by
        show (actHS g (bOPair (bOPair (bReal t.1.1) (bReal t.1.2.1)) (bReal t.1.2.2))).1 = _
        simp [actHS_bOPair, actHS_bReal]
      rw [this, bEq_refl]; trivial
    · let t' : Triple :=
        ⟨(g.1.symm t.1.1, g.1.symm t.1.2.1, g.1.symm t.1.2.2), hmap (pautInv g) t⟩
      refine le_roISup _ t' ⟨trivial, ?_⟩
      have heqt : actName g (et t') = et t := by
        show (actHS g (bOPair (bOPair (bReal (g.1.symm t.1.1)) (bReal (g.1.symm t.1.2.1)))
          (bReal (g.1.symm t.1.2.2)))).1 = et t
        simp only [et, actHS_bOPair, actHS_bReal, Equiv.apply_symm_apply]
      show q ∈ (bEq (et t) (actName g (et t'))).1
      rw [heqt, bEq_refl]; trivial
  ⟨nm, IsHS.mk ⟨∅, pclosed_empty, hsupp⟩ fun t => (bOPair _ _).2⟩

private lemma hasSupp_bFX : HasSupp ∅ bFX.1 := by
  intro g _
  have hmap : ∀ (h : PAut) (t : { t : ℕ × ℕ × ℕ // pfun t.1 t.2.1 = some t.2.2 }),
      pfun (h.1 t.1.1) (h.1 t.1.2.1) = some (h.1 t.1.2.2) := fun h t => by rw [h.2, t.2]; rfl
  rw [eq_roTop_iff]; dsimp only [bFX, actName]; rw [mem_bEq_iff]
  refine ⟨fun t q _ _ => le_roISup _ ⟨(g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2), hmap g t⟩
            ⟨trivial, ?_⟩,
          fun t q _ _ =>
            le_roISup _ ⟨(g.1.symm t.1.1, g.1.symm t.1.2.1, g.1.symm t.1.2.2),
              hmap (pautInv g) t⟩ ⟨trivial, ?_⟩⟩
  · show q ∈ (bEq (actHS g (bOPair (bOPair (bReal t.1.1) (bReal t.1.2.1)) (bReal t.1.2.2))).1 _).1
    simp only [actHS_bOPair, actHS_bReal, bEq_refl]; trivial
  · show q ∈ (bEq _ (actHS g (bOPair (bOPair (bReal _) (bReal _)) (bReal _))).1).1
    simp only [actHS_bOPair, actHS_bReal, Equiv.apply_symm_apply, bEq_refl]; trivial

private lemma bFX_mem {u v w : ℕ} (h : pfun u v = some w) (p : Cond) :
    p ∈ (semMapsTo bFX (bOPair (bReal u) (bReal v)) (bReal w)).1 :=
  le_roISup _ ⟨(u, v, w), h⟩ ⟨trivial, by rw [bEq_refl]; trivial⟩

private lemma bFX_unique {x y z₁ z₂ : HS} {p : Cond}
    (h1 : p ∈ (semMapsTo bFX (bOPair x y) z₁).1)
    (h2 : p ∈ (semMapsTo bFX (bOPair x y) z₂).1) : p ∈ (bEq z₁.1 z₂.1).1 := by
  refine ro_dense _ fun q hqp => ?_
  obtain ⟨q₂, hq₂q, t₁, _, he1⟩ := mem_roISup.mp h1 q hqp
  obtain ⟨r, hrq₂, t₂, _, he2⟩ := mem_roISup.mp h2 q₂ (condLe_trans hq₂q hqp)
  obtain ⟨hxy1, hz1⟩ := bOPair_inj (ro_down _ he1 hrq₂)
  obtain ⟨hx1, hy1⟩ := bOPair_inj hxy1
  obtain ⟨hxy2, hz2⟩ := bOPair_inj he2
  obtain ⟨hx2, hy2⟩ := bOPair_inj hxy2
  have hu : t₁.1.1 = t₂.1.1 := by
    by_contra hne; exact bReal_ne hne r (bEq_trans (bEq_symm_mem hx1) hx2)
  have hv : t₁.1.2.1 = t₂.1.2.1 := by
    by_contra hne; exact bReal_ne hne r (bEq_trans (bEq_symm_mem hy1) hy2)
  have hw : t₁.1.2.2 = t₂.1.2.2 := Option.some.inj (t₁.2.symm.trans (hu ▸ hv ▸ t₂.2))
  exact ⟨r, condLe_trans hrq₂ hq₂q, bEq_trans hz1 (hw ▸ bEq_symm_mem hz2)⟩

/-- Extract concrete values `y : Fin n → ℕ` below some `q ≤ p` from `p ⊩ semFunc f (bNat n) bX`. -/
private lemma extract_fin_values (n : ℕ) {f : HS} {p : Cond}
    (hf : p ∈ (semFunc f (bNat n) bX).1) :
    ∃ q, CondLe q p ∧ ∃ y : Fin n → ℕ,
      ∀ j : Fin n, q ∈ (semMapsTo f (bNat j.1) (bReal (y j))).1 := by
  have haux : ∀ k ≤ n, ∃ q, CondLe q p ∧ ∃ y : Fin k → ℕ,
      ∀ j : Fin k, q ∈ (semMapsTo f (bNat j.1) (bReal (y j))).1 := by
    intro k hkn
    induction k with
    | zero => exact ⟨p, condLe_refl p, Fin.elim0, fun j => j.elim0⟩
    | succ k ih =>
      obtain ⟨q, hqp, y, hy⟩ := ih (by omega)
      have hkn' : k < n := by omega
      obtain ⟨q₁, hq₁q, v, hqv, _⟩ := mem_roISup.mp
        (hf.1.2 (bNat k) q hqp (bMem_bNat_of_lt hkn' q)) q (condLe_refl q)
      have hvX : q₁ ∈ (bMem v.1 bX.1).1 :=
        hf.2 (bNat k) v q₁ (condLe_trans hq₁q hqp) ⟨bMem_bNat_of_lt hkn' q₁, hqv⟩
      obtain ⟨r, hrq₁, a, hreq⟩ := (bMem_bX_iff v.1 q₁).mp hvX q₁ (condLe_refl q₁)
      refine ⟨r, condLe_trans hrq₁ (condLe_trans hq₁q hqp),
        fun j => if h : j.1 < k then y ⟨j.1, h⟩ else a, fun j => ?_⟩
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceDIte]
        exact ro_down _ (hy ⟨j.1, hjk⟩) (condLe_trans hrq₁ hq₁q)
      · have hjeq : j.1 = k := by omega
        simp only [hjk, ↓reduceDIte]
        rw [hjeq]
        exact semMapsTo_congr (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)
          hreq (ro_down _ hqv hrq₁)
  exact haux n le_rfl

/-- `bX` is infinite in `HS`. -/
private lemma bX_infinite {x w b0 : ℕ} (hx : x < b0) (hw : w < b0) (env : ℕ → HS)
    (hxe : env x = bX) (hwe : env w = bOmega) :
    topCond ∈ (bVal (isInfiniteF x w b0) env).1 := by
  unfold isInfiniteF
  rw [bVal_fnot, bVal_fex]
  intro p _ hpex
  obtain ⟨p₁, _, m, hpm⟩ := mem_roISup.mp hpex p (condLe_refl p)
  rw [bVal_fand] at hpm
  have hmω : p₁ ∈ (bMem m.1 bOmega.1).1 := by
    simpa [bVal, Function.update_of_ne (Nat.ne_of_lt hw), hwe] using hpm.1
  obtain ⟨p₂, hp₂₁, n, hmneq⟩ := (bMem_bOmega_iff m.1 p₁).mp hmω p₁ (condLe_refl p₁)
  have hfex := ro_down _ hpm.2 hp₂₁
  rw [bVal_fex] at hfex
  obtain ⟨p₃, hp₃₂, f, hfbij⟩ := mem_roISup.mp hfex p₂ (condLe_refl p₂)
  unfold isBijF isInjF at hfbij
  rw [bVal_fand, bVal_fand, bVal_isFuncF (by omega) (by omega) (by omega)] at hfbij
  have hfn : p₃ ∈ (semFunc f (bNat n) bX).1 := by
    have h1 := hfbij.1.1
    simp only [Function.update_self, Function.update_of_ne (show b0 ≠ b0 + 1 by omega),
      Function.update_of_ne (show x ≠ b0 + 1 by omega),
      Function.update_of_ne (Nat.ne_of_lt hx), hxe] at h1
    exact semFunc_congr (by rw [bEq_refl]; trivial) (ro_down _ hmneq hp₃₂)
      (by rw [bEq_refl]; trivial) h1
  obtain ⟨q, hqp₃, y, hy⟩ := extract_fin_values n hfn
  let a := (univ.image y).sup id + 1
  have hsurj := hfbij.2 (bReal a) q hqp₃ (by
    simp only [bVal, Function.update_self,
      Function.update_of_ne (show x ≠ b0 + 3 by omega),
      Function.update_of_ne (show x ≠ b0 + 1 by omega),
      Function.update_of_ne (Nat.ne_of_lt hx), hxe]
    exact bMem_bX_bReal a q)
  rw [bVal_fex] at hsurj
  obtain ⟨q₁, hq₁q, u, hqu⟩ := mem_roISup.mp hsurj q (condLe_refl q)
  rw [bVal_fand, bVal_mapsToF (by omega) (by omega) (by omega)] at hqu
  have hum : q₁ ∈ (bMem u.1 (bNat n).1).1 := by
    have h1 := hqu.1
    simp only [bVal, Function.update_self,
      Function.update_of_ne (show b0 ≠ b0 + 2 by omega),
      Function.update_of_ne (show b0 ≠ b0 + 3 by omega),
      Function.update_of_ne (show b0 ≠ b0 + 1 by omega)] at h1
    exact bMem_congr_right (ro_down _ hmneq (condLe_trans hq₁q (condLe_trans hqp₃ hp₃₂))) h1
  obtain ⟨r, hrq₁, j, hrj⟩ := (bMem_bNat_iff u.1 n q₁).mp hum q₁ (condLe_refl q₁)
  have hmap1 : r ∈ (semMapsTo f (bNat j.1) (bReal a)).1 := by
    have h1 := ro_down _ hqu.2 hrq₁
    simp only [Function.update_self,
      Function.update_of_ne (show b0 + 1 ≠ b0 + 2 by omega),
      Function.update_of_ne (show b0 + 1 ≠ b0 + 3 by omega),
      Function.update_of_ne (show b0 + 3 ≠ b0 + 2 by omega)] at h1
    exact semMapsTo_congr (by rw [bEq_refl]; trivial) hrj (by rw [bEq_refl]; trivial) h1
  have hmap2 : r ∈ (semMapsTo f (bNat j.1) (bReal (y j))).1 :=
    ro_down _ (hy j) (condLe_trans hrq₁ hq₁q)
  have hay : a ≠ y j := by
    have : y j ≤ (univ.image y).sup id := le_sup (f := id) (mem_image_of_mem y (mem_univ j))
    omega
  exact bReal_ne hay r (semFuncDom_unique
    (ro_down _ hfn.1 (condLe_trans hrq₁ (condLe_trans hq₁q hqp₃)))
    (bMem_bNat_of_lt j.2 r) hmap1 hmap2)

/-- `bX` is Dedekind-finite in `HS`. -/
private lemma bX_dedekindFinite {x w b0 : ℕ} (hx : x < b0) (hw : w < b0) (env : ℕ → HS)
    (hxe : env x = bX) (hwe : env w = bOmega) :
    topCond ∈ (bVal (isDedekindFiniteF x w b0) env).1 := by
  unfold isDedekindFiniteF
  rw [bVal_fnot, bVal_fex]
  intro p _ hpex
  obtain ⟨p₁, _, f, hfinj⟩ := mem_roISup.mp hpex p (condLe_refl p)
  unfold isInjF at hfinj
  rw [bVal_fand, bVal_isFuncF (by omega) (by omega) (by omega)] at hfinj
  have hf : p₁ ∈ (semFunc f bOmega bX).1 := by
    simpa [Function.update_of_ne (Nat.ne_of_lt hw), Function.update_of_ne (Nat.ne_of_lt hx),
      hwe, hxe] using hfinj.1
  let B₁ := pcl (suppOf f ∪ domA p₁)
  have hB₁ : PClosed B₁ := pcl_closed _
  have hfB₁ : HasSupp B₁ f.1 :=
    hasSupp_mono (subset_union_left.trans (subset_pcl _)) (suppOf_has f)
  have hp₁B₁ : domA p₁ ⊆ B₁ := subset_union_right.trans (subset_pcl _)
  have hland : ∀ (m a : ℕ) (q : Cond), CondLe q p₁ →
      q ∈ (semMapsTo f (bNat m) (bReal a)).1 → a ∈ B₁ := by
    intro m a q hqp₁ hqm
    by_contra ha
    let C := pcl (B₁ ∪ {a})
    have hC : PClosed C := pcl_closed _
    have hB₁C : B₁ ⊆ C := subset_union_left.trans (subset_pcl _)
    have haC : a ∈ C := subset_pcl _ (mem_union_right _ (mem_singleton_self a))
    have hq₀ : restrictA q C ∈ (semMapsTo f (bNat m) (bReal a)).1 := by
      refine forces_restrictA hC (fun g hg => ?_) hqm
      rw [actRO_semMapsTo, actHS_bNat, actHS_bReal, hg a haC]
      exact ro_ext fun r =>
        ⟨semMapsTo_congr (hasSupp_mem hfB₁ (fixG_anti hB₁C hg) r)
          (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial),
         semMapsTo_congr (bEq_symm_mem (hasSupp_mem hfB₁ (fixG_anti hB₁C hg) r))
          (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)⟩
    set q₀ := restrictA q C
    have hq₀p₁ : CondLe q₀ p₁ :=
      (restrictA_eq_self (hp₁B₁.trans hB₁C)) ▸ restrictA_mono hqp₁ C
    obtain ⟨g, hgB₁, hinter⟩ := free_copy hB₁ hC hC hB₁C hB₁C
    have hga : g.1 a ≠ a := fun heq =>
      ha (hinter ▸ mem_inter.mpr ⟨heq ▸ mem_image_of_mem _ haC, haC⟩)
    have hcomp : Compat q₀ (actCond g q₀) := by
      intro ⟨u, l⟩ hk1 hk2
      rw [mem_actCond_dom] at hk2
      have huC : u ∈ C := domA_restrictA q C (mem_domA hk1)
      have hugC : u ∈ C.image g.1 :=
        mem_image.mpr ⟨g.1.symm u, domA_restrictA q C (mem_domA hk2), g.1.apply_symm_apply u⟩
      have huB₁ : u ∈ B₁ := hinter ▸ mem_inter.mpr ⟨hugC, huC⟩
      show q₀.val (u, l) = q₀.val (g.1.symm u, l)
      rw [show g.1.symm u = u from fixG_inv hgB₁ u huB₁]
    let r := merge q₀ (actCond g q₀)
    have hrm1 : r ∈ (semMapsTo f (bNat m) (bReal a)).1 := ro_down _ hq₀ (merge_le_left _ _)
    have hrm2 : r ∈ (semMapsTo f (bNat m) (bReal (g.1 a))).1 := by
      have h1 := (mem_actRO_iff g _ q₀).mpr hq₀
      rw [actRO_semMapsTo, actHS_bNat, actHS_bReal] at h1
      exact semMapsTo_congr (hasSupp_mem hfB₁ hgB₁ r)
        (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)
        (ro_down _ h1 (merge_le_right hcomp))
    exact bReal_ne hga.symm r (semFuncDom_unique
      (ro_down _ hf.1 (condLe_trans (merge_le_left _ _) hq₀p₁))
      (bMem_bOmega_bNat m r) hrm1 hrm2)
  let K := B₁.card + 1
  have hpull : ∀ k, ∃ q, CondLe q p₁ ∧ ∃ y : Fin k → ℕ,
      ∀ j : Fin k, q ∈ (semMapsTo f (bNat j.1) (bReal (y j))).1 := by
    intro k; induction k with
    | zero => exact ⟨p₁, condLe_refl p₁, Fin.elim0, fun j => j.elim0⟩
    | succ k ih =>
      obtain ⟨q, hqp₁, y, hy⟩ := ih
      obtain ⟨q₁, hq₁q, v, hqv, _⟩ :=
        mem_roISup.mp (hf.1.2 (bNat k) q hqp₁ (bMem_bOmega_bNat k q)) q (condLe_refl q)
      have hvX := hf.2 (bNat k) v q₁ (condLe_trans hq₁q hqp₁) ⟨bMem_bOmega_bNat k q₁, hqv⟩
      obtain ⟨r, hrq₁, a, hra⟩ := (bMem_bX_iff v.1 q₁).mp hvX q₁ (condLe_refl q₁)
      refine ⟨r, condLe_trans hrq₁ (condLe_trans hq₁q hqp₁),
        fun j => if h : j.1 < k then y ⟨j.1, h⟩ else a, fun j => ?_⟩
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceDIte]; exact ro_down _ (hy ⟨j.1, hjk⟩) (condLe_trans hrq₁ hq₁q)
      · have hjeq : j.1 = k := by omega
        simp only [hjk, ↓reduceDIte]
        rw [hjeq]
        exact semMapsTo_congr (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)
          hra (ro_down _ hqv hrq₁)
  obtain ⟨q, hqp₁, y, hy⟩ := hpull K
  let yB : Fin K → B₁ := fun j => ⟨y j, hland j.1 (y j) q hqp₁ (hy j)⟩
  have hlt : Fintype.card B₁ < Fintype.card (Fin K) := by
    simp [Fintype.card_coe, Fintype.card_fin, K]
  obtain ⟨j₁, j₂, hjne, hyeq⟩ := Fintype.exists_ne_map_eq_of_card_lt yB hlt
  have hyeq' : y j₁ = y j₂ := congrArg Subtype.val hyeq
  have hinj := hfinj.2 (bNat j₁.1) (bNat j₂.1) (bReal (y j₁)) q hqp₁
  rw [bVal_fand, bVal_fand, bVal_fand,
    bVal_mapsToF (by omega) (by omega) (by omega),
    bVal_mapsToF (by omega) (by omega) (by omega)] at hinj
  have hres := hinj ⟨by simpa [bVal, Function.update_of_ne (show w ≠ b0 + 3 by omega),
      Function.update_of_ne (show w ≠ b0 + 2 by omega),
      Function.update_of_ne (show w ≠ b0 + 1 by omega),
      Function.update_of_ne (Nat.ne_of_lt hw),
      Function.update_of_ne (show b0 + 1 ≠ b0 + 3 by omega),
      Function.update_of_ne (show b0 + 1 ≠ b0 + 2 by omega), hwe] using bMem_bOmega_bNat j₁.1 q,
    by simpa [bVal, Function.update_of_ne (show w ≠ b0 + 3 by omega),
      Function.update_of_ne (show w ≠ b0 + 2 by omega),
      Function.update_of_ne (show w ≠ b0 + 1 by omega),
      Function.update_of_ne (Nat.ne_of_lt hw),
      Function.update_of_ne (show b0 + 2 ≠ b0 + 3 by omega), hwe] using bMem_bOmega_bNat j₂.1 q,
    by simpa [Function.update_of_ne (show b0 ≠ b0 + 3 by omega),
      Function.update_of_ne (show b0 ≠ b0 + 2 by omega),
      Function.update_of_ne (show b0 ≠ b0 + 1 by omega),
      Function.update_of_ne (show b0 + 1 ≠ b0 + 3 by omega),
      Function.update_of_ne (show b0 + 1 ≠ b0 + 2 by omega)] using hy j₁,
    by simpa [Function.update_of_ne (show b0 ≠ b0 + 3 by omega),
      Function.update_of_ne (show b0 ≠ b0 + 2 by omega),
      Function.update_of_ne (show b0 ≠ b0 + 1 by omega),
      Function.update_of_ne (show b0 + 2 ≠ b0 + 3 by omega), hyeq'] using hy j₂⟩
  simp only [bVal, Function.update_self,
    Function.update_of_ne (show b0 + 1 ≠ b0 + 3 by omega),
    Function.update_of_ne (show b0 + 1 ≠ b0 + 2 by omega),
    Function.update_of_ne (show b0 + 2 ≠ b0 + 3 by omega)] at hres
  exact bNat_ne (Fin.val_ne_of_ne hjne) q hres

/-- Case A of `bX_smallSeqChoice`: construct a `B₀`-supported choice function whenever every
fiber `F i` has densely many `B₀`-supported elements below `p₀`. -/
private lemma choice_of_dense_supp {B₀ : Finset ℕ} (hB₀ : PClosed B₀) {p₀ : Cond}
    (hp₀B₀ : domA p₀ ⊆ B₀) (F : ℕ → HS) (hFB₀ : ∀ i, HasSupp B₀ (F i).1)
    (hdense : ∀ (i : ℕ) (q : Cond), CondLe q p₀ →
      ∃ r, CondLe r q ∧ ∃ y : HS, HasSupp B₀ y.1 ∧ r ∈ (bMem y.1 (F i).1).1) :
    ∃ ch : HS, p₀ ∈ (semFuncDom ch bOmega).1 ∧
      ∀ (i : ℕ) (v : HS) (q : Cond), CondLe q p₀ →
        q ∈ (semMapsTo ch (bNat i) v).1 → q ∈ (bMem v.1 (F i).1).1 := by
  have mixB₀ : ∀ i : ℕ, ∃ ci : HS, HasSupp B₀ ci.1 ∧ p₀ ∈ (bMem ci.1 (F i).1).1 := by
    intro i
    let GoodQ : Cond → Prop := fun r =>
      CondLe r p₀ ∧ ∃ y : HS, HasSupp B₀ y.1 ∧ r ∈ (bMem y.1 (F i).1).1
    let yOf : ℕ → HS := fun m =>
      match condDecode m with
      | some r => if h : GoodQ r then choose h.2 else bEmpty
      | none => bEmpty
    have hyB₀ : ∀ m, HasSupp B₀ (yOf m).1 := by
      intro m; dsimp only [yOf]
      cases condDecode m with
      | none => exact hasSupp_mono (empty_subset _) hasSupp_bEmpty
      | some r =>
        by_cases h : GoodQ r
        · simp only [h, ↓reduceDIte]; exact (choose_spec h.2).1
        · simp only [h, ↓reduceDIte]; exact hasSupp_mono (empty_subset _) hasSupp_bEmpty
    let uOf : ℕ → RO := fun m =>
      roInf (prin p₀) (roInf (bMem (yOf m).1 (F i).1)
        (roIInf fun l : Fin m => roCompl (bMem (yOf l.1).1 (F i).1)))
    have hu_inv : ∀ g ∈ FixG B₀, ∀ m, actRO g (uOf m) = uOf m := by
      intro g hg m
      have hmem_inv : ∀ k, actRO g (bMem (yOf k).1 (F i).1) = bMem (yOf k).1 (F i).1 := fun k => by
        rw [actRO_bMem]; exact ro_ext fun q =>
          ⟨bMem_congr (hasSupp_mem (hyB₀ k) hg q) (hasSupp_mem (hFB₀ i) hg q),
           bMem_congr (bEq_symm_mem (hasSupp_mem (hyB₀ k) hg q))
            (bEq_symm_mem (hasSupp_mem (hFB₀ i) hg q))⟩
      simp only [uOf, actRO_inf, actRO_prin, actCond_fix hg hp₀B₀, hmem_inv,
        actRO_iInf, actRO_compl]
    have hu_disj : ∀ {m₁ m₂ : ℕ} {q : Cond}, m₁ ≠ m₂ →
        q ∈ (uOf m₁).1 → q ∈ (uOf m₂).1 → False := by
      intro m₁ m₂ q hne h1 h2
      rcases lt_or_gt_of_ne hne with h | h
      · exact h2.2.2 ⟨m₁, h⟩ q (condLe_refl q) h1.2.1
      · exact h1.2.2 ⟨m₂, h⟩ q (condLe_refl q) h2.2.1
    have hu_cover : ∀ q, CondLe q p₀ → ∃ r, CondLe r q ∧ ∃ m, r ∈ (uOf m).1 := by
      intro q hqp₀
      have hex : ∃ m : ℕ, ∃ r, CondLe r q ∧ r ∈ (bMem (yOf m).1 (F i).1).1 := by
        obtain ⟨r, hrq, y, hyB, hrm⟩ := hdense i q hqp₀
        have hg : GoodQ r := ⟨condLe_trans hrq hqp₀, y, hyB, hrm⟩
        refine ⟨condEncode r, r, hrq, ?_⟩
        have hdec : condDecode (condEncode r) = some r := condDecode_encode r
        dsimp only [yOf]; simp only [hdec, hg, ↓reduceDIte]
        exact (choose_spec hg.2).2
      let m₀ := Nat.find hex
      obtain ⟨r, hrq, hrm⟩ := Nat.find_spec hex
      refine ⟨r, hrq, m₀, mem_prin_of_le (condLe_trans hrq hqp₀), hrm, fun l s hsr hsl => ?_⟩
      exact Nat.find_min hex l.2 ⟨s, condLe_trans hsr hrq, hsl⟩
    -- Mix the family `(yOf m, uOf m)` into a single name `ci : HS`!
    let idxOf : BName → Type 0 | BName.mk α _ _ => α
    let elOf : (w : BName) → idxOf w → BName | BName.mk _ ea _ => ea
    let vlOf : (w : BName) → idxOf w → RO | BName.mk _ _ va => va
    have helHS : ∀ (w : BName) (hw : IsHS w) (j : idxOf w), IsHS (elOf w j) := by
      intro w hw j; cases hw with | mk _ h => exact h j
    let γ : Type 0 := Σ m : ℕ, idxOf (yOf m).1
    let ec : γ → BName := fun s => elOf (yOf s.1).1 s.2
    let vc : γ → RO := fun s => roInf (uOf s.1) (vlOf (yOf s.1).1 s.2)
    let cnm := BName.mk γ ec vc
    have hceq_aux : ∀ (w : BName) (m : ℕ) (hw : (yOf m).1 = w) (q : Cond),
        q ∈ (uOf m).1 → q ∈ (bEq cnm w).1 := by
      intro w m hw q hqu
      cases w with | mk α ea va =>
      rw [mem_bEq_iff]
      refine ⟨fun ⟨m', j⟩ r hrq ⟨hru, hrv⟩ => ?_, fun j r hrq hrv => ?_⟩
      · have hmm : m' = m := by
          by_contra hne; exact hu_disj hne hru (ro_down _ hqu hrq)
        subst hmm
        have haux : ∀ (z : BName) (j' : idxOf z), r ∈ (vlOf z j').1 →
            r ∈ (bMem (elOf z j') z).1 := by
          intro z j' hj'; cases z with | mk α' ea' va' => exact bMem_mk_of_val ea' va' j' hj'
        exact hw ▸ haux (yOf m').1 j hrv
      · have haux : ∀ (z : BName) (hz : z = BName.mk α ea va) (k : α),
            r ∈ (va k).1 → ∃ j' : idxOf z, elOf z j' = ea k ∧ r ∈ (vlOf z j').1 := by
          intro z hz k hk; subst hz; exact ⟨k, rfl, hk⟩
        obtain ⟨j', hej', hvj'⟩ := haux (yOf m).1 hw j hrv
        have : ea j = ec ⟨m, j'⟩ := hej'.symm
        rw [this]; exact bMem_mk_of_val ec vc ⟨m, j'⟩ ⟨ro_down _ hqu hrq, hvj'⟩
    have hceq : ∀ m q, q ∈ (uOf m).1 → q ∈ (bEq cnm (yOf m).1).1 :=
      fun m q hqu => hceq_aux (yOf m).1 m rfl q hqu
    have hcsupp : HasSupp B₀ cnm := by
      intro g hg
      rw [eq_roTop_iff]; dsimp only [cnm, actName]; rw [mem_bEq_iff]
      refine ⟨fun ⟨m, j⟩ q _ ⟨hqu, hqv⟩ => ?_, fun ⟨m, j⟩ q _ ⟨hqu, hqv⟩ => ?_⟩
      · have hqu' : q ∈ (uOf m).1 := hu_inv g hg m ▸ (show q ∈ (actRO g (uOf m)).1 from hqu)
        have h1a : ∀ (w : BName) (l : idxOf w), q ∈ (actRO g (vlOf w l)).1 →
            q ∈ (bMem (actName g (elOf w l)) (actName g w)).1 := by
          intro w l hl; cases w with | mk α ea va =>
          exact bMem_mk_of_val (fun k => actName g (ea k)) (fun k => actRO g (va k)) l hl
        have h2 := bMem_congr_right (hasSupp_mem (hyB₀ m) hg q) (h1a (yOf m).1 j hqv)
        exact bMem_congr_right (bEq_symm_mem (hceq m q hqu')) h2
      · have h1a : ∀ (w : BName) (l : idxOf w), q ∈ (vlOf w l).1 →
            q ∈ (bMem (elOf w l) w).1 := by
          intro w l hl; cases w with | mk α ea va => exact bMem_mk_of_val ea va l hl
        have h2 := bMem_congr_right (bEq_symm_mem (hasSupp_mem (hyB₀ m) hg q))
          (h1a (yOf m).1 j hqv)
        have h3 : q ∈ (bEq (actName g cnm) (actName g (yOf m).1)).1 := by
          have := (mem_actRO_iff g _ (actCond (pautInv g) q)).mpr
            (hceq m _ (by show q ∈ (actRO g (uOf m)).1; rwa [hu_inv g hg m]))
          rwa [actCond_cancel_inv, actRO_bEq] at this
        exact bMem_congr_right (bEq_symm_mem h3) h2
    refine ⟨⟨cnm, IsHS.mk ⟨B₀, hB₀, hcsupp⟩ (fun s => helHS _ (yOf s.1).2 s.2)⟩, hcsupp, ?_⟩
    refine ro_dense _ fun q hqp₀ => ?_
    obtain ⟨r, hrq, m, hru⟩ := hu_cover q hqp₀
    exact ⟨r, hrq, bMem_congr_left (bEq_symm_mem (hceq m r hru)) hru.2.1⟩
  let c : ℕ → HS := fun i => choose (mixB₀ i)
  have hcB₀ : ∀ i, HasSupp B₀ (c i).1 := fun i => (choose_spec (mixB₀ i)).1
  have hcF : ∀ i, p₀ ∈ (bMem (c i).1 (F i).1).1 := fun i => (choose_spec (mixB₀ i)).2
  let chnm := BName.mk ℕ (fun i => (bOPair (bNat i) (c i)).1) (fun _ => roTop)
  have hchsupp : HasSupp B₀ chnm := fun g hg => by
    rw [eq_roTop_iff]; dsimp only [chnm, actName]; rw [mem_bEq_iff]
    have hpair : ∀ i q, q ∈ (bEq (actName g (bOPair (bNat i) (c i)).1)
        (bOPair (bNat i) (c i)).1).1 := fun i q => by
      show q ∈ (bEq (actHS g (bOPair (bNat i) (c i))).1 (bOPair (bNat i) (c i)).1).1
      rw [actHS_bOPair, actHS_bNat]
      exact bOPair_congr (by rw [bEq_refl]; trivial) (hasSupp_mem (hcB₀ i) hg q)
    exact ⟨fun i q _ _ => le_roISup _ i ⟨trivial, hpair i q⟩,
           fun i q _ _ => le_roISup _ i ⟨trivial, bEq_symm_mem (hpair i q)⟩⟩
  let ch : HS := ⟨chnm, IsHS.mk ⟨B₀, hB₀, hchsupp⟩ fun i => (bOPair (bNat i) (c i)).2⟩
  have hch_eq : ∀ i v q, q ∈ (semMapsTo ch (bNat i) v).1 → q ∈ (bEq v.1 (c i).1).1 := by
    intro i v q hqm
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, i', _, hreq⟩ := mem_roISup.mp hqm q₁ hq₁q
    obtain ⟨hii, hvc⟩ := bOPair_inj hreq
    have : i = i' := by by_contra hne; exact bNat_ne hne r hii
    subst this; exact ⟨r, hrq₁, hvc⟩
  refine ⟨ch, ⟨?_, ?_⟩, fun i v q hqp₀ hqm =>
    bMem_congr_left (bEq_symm_mem (hch_eq i v q hqm)) (ro_down _ (hcF i) hqp₀)⟩
  · intro z q _ hqz
    refine mem_roISup.mpr fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, i, _, hreq⟩ := mem_roISup.mp hqz q₁ hq₁q
    exact ⟨r, hrq₁, bNat i, le_roISup _ (c i) ⟨bMem_bOmega_bNat i r, hreq⟩⟩
  · intro u q _ hqu
    refine mem_roISup.mpr fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, i, hreq⟩ := (bMem_bOmega_iff u.1 q).mp hqu q₁ hq₁q
    have hmap : r ∈ (semMapsTo ch u (c i)).1 :=
      semMapsTo_congr (by rw [bEq_refl]; trivial) (bEq_symm_mem hreq)
        (by rw [bEq_refl]; trivial)
        (bMem_mk_of_val (fun k => (bOPair (bNat k) (c k)).1) (fun _ => roTop) i trivial)
    refine ⟨r, hrq₁, c i, hmap, fun v' s hsr hsm => ?_⟩
    exact hch_eq i v' s (semMapsTo_congr (by rw [bEq_refl]; trivial)
      (ro_down _ hreq hsr) (by rw [bEq_refl]; trivial) hsm)

/-- Minimal-support signature relation helper for Case B of `bX_smallSeqChoice`. -/
private lemma exists_min_sig {B₀ : Finset ℕ} (hB₀ : PClosed B₀) {p₁ : Cond} (Fi : HS)
    (hFi_ne : ∃ q, CondLe q p₁ ∧ ∃ a : HS, q ∈ (bMem a.1 Fi.1).1)
    (hno : ∀ r, CondLe r p₁ → ∀ y : HS, HasSupp B₀ y.1 → r ∉ (bMem y.1 Fi.1).1) :
    ∃ (p₂ : Cond) (Ba : Finset ℕ) (a bSig : HS),
      CondLe p₂ p₁ ∧ PClosed Ba ∧ B₀ ⊆ Ba ∧ HasSupp Ba a.1 ∧
      p₂ ∈ (bMem a.1 Fi.1).1 ∧ HasSupp B₀ bSig.1 ∧
      (∀ (g : PAut), g ∈ FixG B₀ → ∀ r, CondLe r (actCond g p₂) →
        r ∈ (semMapsTo bSig (actHS g a) (bFinset ((Ba \ B₀).image g.1))).1) ∧
      (∀ (b T₁ T₂ : HS) (q : Cond),
        q ∈ (semMapsTo bSig b T₁).1 → q ∈ (semMapsTo bSig b T₂).1 → q ∈ (bEq T₁.1 T₂.1).1) ∧
      (∀ (b T : HS) (q : Cond), q ∈ (semMapsTo bSig b T).1 →
        ∃ r, CondLe r q ∧ ∃ v : HS, r ∈ (bMem v.1 T.1).1) := by
  let HasK : ℕ → Prop := fun k =>
    ∃ (p₂ : Cond) (Ba : Finset ℕ) (a : HS),
      CondLe p₂ p₁ ∧ PClosed Ba ∧ B₀ ⊆ Ba ∧ HasSupp Ba a.1 ∧
      p₂ ∈ (bMem a.1 Fi.1).1 ∧ (Ba \ B₀).card = k
  have hexK : ∃ k, HasK k := by
    obtain ⟨q, hqp₁, a, hqa⟩ := hFi_ne
    let Ba := pcl (B₀ ∪ suppOf a)
    exact ⟨(Ba \ B₀).card, q, Ba, a, hqp₁, pcl_closed _,
      subset_union_left.trans (subset_pcl _),
      hasSupp_mono (subset_union_right.trans (subset_pcl _)) (suppOf_has a), hqa, rfl⟩
  let k₀ := Nat.find hexK
  obtain ⟨p₂, Ba, a, hp₂₁, hBa, hB₀Ba, haBa, hp₂a, hk₀⟩ := Nat.find_spec hexK
  let S := Ba \ B₀
  have hS_ne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro hemp
    exact hno p₂ hp₂₁ a (hasSupp_mono (sdiff_eq_empty_iff_subset.mp hemp) haBa) hp₂a
  obtain ⟨v₀, hv₀S⟩ := hS_ne
  let G₀ : Type 0 := { g : PAut // g ∈ FixG B₀ }
  let esig : G₀ → BName := fun g => (bOPair (actHS g.1 a) (bFinset (S.image g.1.1))).1
  let vsig : G₀ → RO := fun g => prin (actCond g.1 p₂)
  have hbSigB₀ : HasSupp B₀ (BName.mk G₀ esig vsig) := fun g hg => by
    rw [eq_roTop_iff]; dsimp only [actName]; rw [mem_bEq_iff]
    refine ⟨fun h q _ hqv => ?_, fun h q _ hqv => ?_⟩
    · rw [actRO_prin, ← actCond_mul] at hqv
      let h' : G₀ := ⟨pautMul g h.1, fixG_mul hg h.2⟩
      have himg : (S.image h.1.1).image g.1 = S.image h'.1.1 := by
        ext u; simp [mem_image, h', pautMul]
      have heq : q ∈ (bEq (actName g (esig h)) (esig h')).1 := by
        show q ∈ (bEq (actHS g (bOPair (actHS h.1 a) (bFinset (S.image h.1.1)))).1 _).1
        rw [actHS_bOPair]
        have ha' : actHS g (actHS h.1 a) = actHS h'.1 a :=
          Subtype.ext (actName_mul g h.1 a.1).symm
        rw [ha']
        exact bOPair_congr (by rw [bEq_refl]; trivial)
          (himg ▸ actHS_bFinset_eq g (S.image h.1.1) q)
      exact bMem_congr_left (bEq_symm_mem heq) (bMem_mk_of_val esig vsig h' hqv)
    · let h' : G₀ := ⟨pautMul (pautInv g) h.1, fixG_mul (fixG_inv hg) h.2⟩
      have hgh : pautMul g h'.1 = h.1 := by
        simp [h', ← paut_mul_assoc, paut_mul_inv, paut_one_mul]
      have hv : q ∈ (actRO g (vsig h')).1 := by
        simp [vsig, h', actRO_prin, ← actCond_mul, hgh, hqv]
      have himg : (S.image h'.1.1).image g.1 = S.image h.1.1 := by
        ext u; simp only [mem_image]; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          have he : (pautMul g h'.1).1 w = h.1.1 w := by rw [hgh]
          exact ⟨w, hw, he.symm⟩
        · rintro ⟨w, hw, rfl⟩
          have he : (pautMul g h'.1).1 w = h.1.1 w := by rw [hgh]
          exact ⟨h'.1.1 w, ⟨w, hw, rfl⟩, he⟩
      have heq : q ∈ (bEq (actName g (esig h')) (esig h)).1 := by
        show q ∈ (bEq (actHS g (bOPair (actHS h'.1 a) (bFinset (S.image h'.1.1)))).1 _).1
        rw [actHS_bOPair]
        have ha' : actHS g (actHS h'.1 a) = actHS h.1 a :=
          Subtype.ext (by show actName g (actName h'.1 a.1) = actName h.1 a.1
                          rw [← actName_mul, hgh])
        rw [ha']
        exact bOPair_congr (by rw [bEq_refl]; trivial)
          (himg ▸ actHS_bFinset_eq g (S.image h'.1.1) q)
      exact bMem_congr_left heq
        (bMem_mk_of_val (fun t => actName g (esig t)) (fun t => actRO g (vsig t)) h' hv)
  let bSig : HS := ⟨BName.mk G₀ esig vsig, IsHS.mk ⟨B₀, hB₀, hbSigB₀⟩ fun _ => (bOPair _ _).2⟩
  refine ⟨p₂, Ba, a, bSig, hp₂₁, hBa, hB₀Ba, haBa, hp₂a, hbSigB₀,
    fun g hg r hr => bMem_mk_of_val esig vsig ⟨g, hg⟩ (mem_prin_of_le hr), ?_, ?_⟩
  · intro b T₁ T₂ q h1 h2
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, g₁, hpr₁, heq₁⟩ := mem_roISup.mp h1 q₁ hq₁q
    obtain ⟨q₃, hq₃₂, hle₁⟩ := hpr₁ q₂ (condLe_refl q₂)
    obtain ⟨q₄, hq₄₃, g₂, hpr₂, heq₂⟩ :=
      mem_roISup.mp (ro_down _ h2 (condLe_trans hq₃₂ (condLe_trans hq₂₁ hq₁q))) q₃ (condLe_refl q₃)
    obtain ⟨r, hrq₄, hle₂⟩ := hpr₂ q₄ (condLe_refl q₄)
    have hrle₁ : CondLe r (actCond g₁.1 p₂) := condLe_trans hrq₄ (condLe_trans hq₄₃ hle₁)
    obtain ⟨hb1, hT1⟩ := bOPair_inj (ro_down _ heq₁ (condLe_trans hrq₄ (condLe_trans hq₄₃ hq₃₂)))
    obtain ⟨hb2, hT2⟩ := bOPair_inj (ro_down _ heq₂ hrq₄)
    have hgg : r ∈ (bEq (actName g₁.1 a.1) (actName g₂.1 a.1)).1 :=
      bEq_trans (bEq_symm_mem hb1) hb2
    let g := pautMul (pautInv g₁.1) g₂.1
    have hgB₀ : g ∈ FixG B₀ := fixG_mul (fixG_inv g₁.2) g₂.2
    let r' := actCond (pautInv g₁.1) r
    have hr'p₂ : CondLe r' p₂ := by
      simpa [actCond_inv_cancel] using (actCond_le_iff (pautInv g₁.1)).mpr hrle₁
    have hr'eq : r' ∈ (bEq a.1 (actName g a.1)).1 := by
      have h0 : r' ∈ (actRO (pautInv g₁.1) (bEq (actName g₁.1 a.1) (actName g₂.1 a.1))).1 :=
        (mem_actRO_iff (pautInv g₁.1) _ r).mpr hgg
      simpa [actRO_bEq, g, ← actName_mul, paut_inv_mul, actName_one] using h0
    let Bg := Ba.image g.1
    have hBg : PClosed Bg := pclosed_image g hBa
    have hagBg : HasSupp Bg (actName g a.1) := hasSupp_act g haBa
    let C := pcl (Ba ∪ Bg)
    let q₀ := restrictA r' C
    have hq₀eq : q₀ ∈ (bEq a.1 (actName g a.1)).1 :=
      forces_restrictA_bEq (pcl_closed _)
        (hasSupp_mono (subset_union_left.trans (subset_pcl _)) haBa)
        (hasSupp_mono (subset_union_right.trans (subset_pcl _)) hagBg) hr'eq
    obtain ⟨a₀, ha₀supp, hq₀a₀⟩ :=
      support_reduction hBa hBg a.2 haBa hagBg (domA_restrictA r' C) hq₀eq
    have hcomp : Compat q₀ p₂ := fun k hkq hkp =>
      ((condLe_restrictA r' C).2 k hkq).symm.trans (hr'p₂.2 k hkp)
    let m := merge q₀ p₂
    have hmp₁ : CondLe m p₁ := condLe_trans (merge_le_right hcomp) hp₂₁
    have hma₀ : m ∈ (bMem a₀.1 Fi.1).1 :=
      bMem_congr_left (bEq_symm_mem (ro_down _ hq₀a₀ (merge_le_left _ _)))
        (ro_down _ hp₂a (merge_le_right hcomp))
    have hB₀sub : B₀ ⊆ Ba ∩ Bg := subset_inter hB₀Ba fun u hu =>
      mem_image.mpr ⟨u, hB₀Ba hu, hgB₀ u hu⟩
    have hmin : k₀ ≤ ((Ba ∩ Bg) \ B₀).card := Nat.find_min' hexK
      ⟨m, Ba ∩ Bg, a₀, hmp₁, pclosed_inter hBa hBg, hB₀sub, ha₀supp, hma₀, rfl⟩
    have heqS : (Ba ∩ Bg) \ B₀ = S :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff inter_subset_left Subset.rfl) (hk₀ ▸ hmin)
    have hSgS : S ⊆ S.image g.1 := by
      intro u hu
      have hu' : u ∈ (Ba ∩ Bg) \ B₀ := heqS.symm ▸ hu
      obtain ⟨huInt, hu0⟩ := mem_sdiff.mp hu'
      have huBg : u ∈ Bg := (mem_inter.mp huInt).2
      obtain ⟨w, hwBa, hwu⟩ := mem_image.mp huBg
      have hw0 : w ∉ B₀ := fun hw => hu0 (by rwa [← hwu, hgB₀ w hw])
      exact mem_image.mpr ⟨w, mem_sdiff.mpr ⟨hwBa, hw0⟩, hwu⟩
    have hSgSeq : S.image g.1 = S :=
      (eq_of_subset_of_card_le hSgS (card_image_of_injective S g.1.injective).le).symm
    have himg12 : S.image g₁.1.1 = S.image g₂.1.1 := by
      have h1 : (S.image g.1).image g₁.1.1 = S.image g₁.1.1 := by rw [hSgSeq]
      have hcomp_img : (S.image g.1).image g₁.1.1 = S.image g₂.1.1 := by
        ext u; simp only [mem_image]; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w, hw, (g₁.1.1.apply_symm_apply (g₂.1.1 w)).symm⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨g.1 w, ⟨w, hw, rfl⟩, g₁.1.1.apply_symm_apply (g₂.1.1 w)⟩
      exact (hcomp_img.symm.trans h1).symm
    exact ⟨r, condLe_trans hrq₄ (condLe_trans hq₄₃ (condLe_trans hq₃₂ hq₂₁)),
      bEq_trans hT1 (himg12 ▸ bEq_symm_mem hT2)⟩
  · intro b T q hq
    obtain ⟨r, hrq, g, _, hreq⟩ := mem_roISup.mp hq q (condLe_refl q)
    obtain ⟨_, hT⟩ := bOPair_inj hreq
    exact ⟨r, hrq, bReal (g.1.1 v₀),
      bMem_congr_right (bEq_symm_mem hT) (bFinset_mem (S.image g.1.1) (mem_image_of_mem _ hv₀S) r)⟩

/-- Case B of `bX_smallSeqChoice`: if some fiber `Fi` has a condition `p₁ ≤ p₀` admitting no
`B₀`-supported element below it, then for every `n : ℕ` there exist `p* ≤ p₀` and `f : HS`
forcing `f : Fi ↠ Pn` (where `Pn = bX^(bNat n)`). -/
private lemma surj_of_no_supp {B₀ : Finset ℕ} (hB₀ : PClosed B₀) {p₀ p₁ : Cond}
    (hp₀B₀ : domA p₀ ⊆ B₀) (hp₁₀ : CondLe p₁ p₀)
    (Fi Pn : HS) (hFiB₀ : HasSupp B₀ Fi.1)
    (hFi_ne : ∃ q, CondLe q p₁ ∧ ∃ a : HS, q ∈ (bMem a.1 Fi.1).1)
    (hno : ∀ r, CondLe r p₁ → ∀ y : HS, HasSupp B₀ y.1 → r ∉ (bMem y.1 Fi.1).1)
    (n : ℕ) (hPn : ∀ g : HS, p₀ ∈ (roIff (bMem g.1 Pn.1) (semFunc g (bNat n) bX)).1) :
    ∃ pStar, CondLe pStar p₀ ∧ ∃ f : HS,
      pStar ∈ (semFunc f Fi Pn).1 ∧
      ∀ w : HS, ∀ q, CondLe q pStar → q ∈ (bMem w.1 Pn.1).1 →
        ∃ r, CondLe r q ∧ ∃ b : HS,
          r ∈ (bMem b.1 Fi.1).1 ∧ r ∈ (semMapsTo f b w).1 := by
  obtain ⟨p₂, Ba, a, bSig, hp₂₁, _, hB₀Ba, _, hp₂a, hbSigB₀, hbSig_mk, hbSig_uniq, hbSig_ne⟩ :=
    exists_min_sig hB₀ Fi hFi_ne hno
  let S := Ba \ B₀
  -- Pick `n` fresh constants `c : Fin n ↪ ℕ` over `B₀` forming a `PClosed` extension `B₀⁺`.
  obtain ⟨c, hcdisj, hBplus⟩ := exists_fresh_consts B₀ hB₀ n
  set Bplus := B₀ ∪ univ.image c
  have hB₀Bp : B₀ ⊆ Bplus := subset_union_left
  have hcBp : ∀ j : Fin n, c j ∈ Bplus := fun j =>
    mem_union_right _ (mem_image_of_mem c (mem_univ j))
  -- Coordinate evaluation `Psi j b z` along the signature of `b`.
  let Psi : Fin n → HS → HS → RO := fun j b z =>
    roInf (bMem z.1 bX.1)
      (roISup fun T : HS => roInf (semMapsTo bSig b T)
        (roIInf fun v : HS => roHimp (bMem v.1 T.1)
          (semMapsTo bFX (bOPair v (bReal (c j))) z)))
  have hPsi_c : ∀ (j : Fin n) {b₁ b₂ z₁ z₂ : HS} {q : Cond},
      q ∈ (bEq b₁.1 b₂.1).1 → q ∈ (bEq z₁.1 z₂.1).1 →
      q ∈ (Psi j b₁ z₁).1 → q ∈ (Psi j b₂ z₂).1 := by
    intro j b₁ b₂ z₁ z₂ q hb hz ⟨hzX, hex⟩
    refine ⟨bMem_congr_left hz hzX, mem_roISup.mpr fun q₁ hq₁q => ?_⟩
    obtain ⟨r, hrq₁, T, hrT, hrall⟩ := mem_roISup.mp hex q₁ hq₁q
    have hrq := condLe_trans hrq₁ hq₁q
    refine ⟨r, hrq₁, T, semMapsTo_congr (by rw [bEq_refl]; trivial) (ro_down _ hb hrq)
      (by rw [bEq_refl]; trivial) hrT, fun v s hsr hsv => ?_⟩
    exact semMapsTo_congr (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)
      (ro_down _ hz (condLe_trans hsr hrq)) (hrall v s hsr hsv)
  have hPsi_inv : ∀ (j : Fin n), ∀ g ∈ FixG Bplus, ∀ b z : HS,
      actRO g (Psi j b z) = Psi j (actHS g b) (actHS g z) := by
    intro j g hg b z
    have hg₀ : g ∈ FixG B₀ := fixG_anti hB₀Bp hg
    have hgc : g.1 (c j) = c j := hg (c j) (hcBp j)
    have hcan : ∀ w : HS, actHS g (actHS (pautInv g) w) = w := fun w =>
      Subtype.ext (by show actName g (actName (pautInv g) w.1) = w.1
                      rw [← actName_mul, paut_mul_inv, actName_one])
    apply ro_ext; intro q
    simp only [Psi, actRO_inf, actRO_bMem, actRO_iSup, actRO_semMapsTo,
      actRO_iInf, actRO_himp, actHS_bOPair, actHS_bReal, hgc]
    refine and_congr
      ⟨bMem_congr_right (hasSupp_mem hasSupp_bX (fun _ h => absurd h (notMem_empty _)) q),
       bMem_congr_right (bEq_symm_mem (hasSupp_mem hasSupp_bX
        (fun _ h => absurd h (notMem_empty _)) q))⟩ ?_
    rw [mem_roISup, mem_roISup]
    refine forall_congr' fun q₁ => imp_congr_right fun _ =>
      exists_congr fun r => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨T, hrT, hrall⟩
      refine ⟨actHS g T, semMapsTo_congr (hasSupp_mem hbSigB₀ hg₀ r)
        (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) hrT, fun v s hsr hsv => ?_⟩
      have hsv' : s ∈ (bMem (actName g (actHS (pautInv g) v).1) (actName g T.1)).1 := by
        have hcv : actName g (actHS (pautInv g) v).1 = v.1 := congrArg Subtype.val (hcan v)
        rwa [hcv]
      have h1 := hrall (actHS (pautInv g) v) s hsr hsv'
      rw [hcan] at h1
      exact semMapsTo_congr (hasSupp_mem hasSupp_bFX (fun _ h => absurd h (notMem_empty _)) s)
        (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) h1
    · rintro ⟨T, hrT, hrall⟩
      refine ⟨actHS (pautInv g) T, semMapsTo_congr (bEq_symm_mem (hasSupp_mem hbSigB₀ hg₀ r))
        (by rw [bEq_refl]; trivial) (by rw [hcan, bEq_refl]; trivial) hrT, fun v s hsr hsv => ?_⟩
      have hsv' : s ∈ (bMem (actHS g v).1 T.1).1 := by
        have hct : actName g (actHS (pautInv g) T).1 = T.1 := congrArg Subtype.val (hcan T)
        rwa [hct] at hsv
      exact semMapsTo_congr
        (bEq_symm_mem (hasSupp_mem hasSupp_bFX (fun _ h => absurd h (notMem_empty _)) s))
        (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) (hrall (actHS g v) s hsr hsv')
  have hPsi_u : ∀ (j : Fin n) (b z₁ z₂ : HS) (q : Cond),
      q ∈ (Psi j b z₁).1 → q ∈ (Psi j b z₂).1 → q ∈ (bEq z₁.1 z₂.1).1 := by
    intro j b z₁ z₂ q ⟨_, h1⟩ ⟨_, h2⟩
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, T₁, hT₁, ha₁⟩ := mem_roISup.mp h1 q₁ hq₁q
    obtain ⟨q₃, hq₃₂, T₂, hT₂, ha₂⟩ := mem_roISup.mp h2 q₂ (condLe_trans hq₂₁ hq₁q)
    have hTT := hbSig_uniq b T₁ T₂ q₃ (ro_down _ hT₁ hq₃₂) hT₂
    obtain ⟨r, hrq₃, v, hrv⟩ := hbSig_ne b T₁ q₃ (ro_down _ hT₁ hq₃₂)
    have hrv₂ := bMem_congr_right (ro_down _ hTT hrq₃) hrv
    exact ⟨r, condLe_trans hrq₃ (condLe_trans hq₃₂ hq₂₁),
      bFX_unique (ha₁ v r (condLe_trans hrq₃ hq₃₂) hrv) (ha₂ v r hrq₃ hrv₂)⟩
  -- Totalized coordinate evaluation `Phi j b z` defaulting to `bReal (c j)`.
  let Phi : Fin n → HS → HS → RO := fun j b z =>
    roOr (Psi j b z)
      (roInf (roCompl (roISup fun z' : HS => Psi j b z')) (bEq z.1 (bReal (c j)).1))
  have hPhi_c : ∀ (j : Fin n) {b₁ b₂ z₁ z₂ : HS} {q : Cond},
      q ∈ (bEq b₁.1 b₂.1).1 → q ∈ (bEq z₁.1 z₂.1).1 →
      q ∈ (Phi j b₁ z₁).1 → q ∈ (Phi j b₂ z₂).1 := by
    intro j b₁ b₂ z₁ z₂ q hb hz hq
    refine mem_roOr.mpr fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, h1 | ⟨hno', heq⟩⟩ := mem_roOr.mp hq q₁ hq₁q
    · have hrq := condLe_trans hrq₁ hq₁q
      exact ⟨r, hrq₁, Or.inl (hPsi_c j (ro_down _ hb hrq) (ro_down _ hz hrq) h1)⟩
    · have hrq := condLe_trans hrq₁ hq₁q
      refine ⟨r, hrq₁, Or.inr ⟨fun s hsr hsex => ?_,
        bEq_trans (bEq_symm_mem (ro_down _ hz hrq)) heq⟩⟩
      obtain ⟨t, hts, z', htz'⟩ := mem_roISup.mp hsex s (condLe_refl s)
      exact hno' t (condLe_trans hts hsr) (le_roISup _ z'
        (hPsi_c j (bEq_symm_mem (ro_down _ hb (condLe_trans hts (condLe_trans hsr hrq))))
          (by rw [bEq_refl]; trivial) htz'))
  have hPhi_inv : ∀ (j : Fin n), ∀ g ∈ FixG Bplus, ∀ b z : HS,
      actRO g (Phi j b z) = Phi j (actHS g b) (actHS g z) := by
    intro j g hg b z
    have hgc : g.1 (c j) = c j := hg (c j) (hcBp j)
    have hsup : actRO g (roISup fun z' : HS => Psi j b z') =
        roISup fun z' : HS => Psi j (actHS g b) z' := by
      rw [actRO_iSup]; apply ro_ext; intro q; rw [mem_roISup, mem_roISup]
      refine forall_congr' fun q₁ => imp_congr_right fun _ =>
        exists_congr fun r => and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨z', hz'⟩; rw [hPsi_inv j g hg] at hz'; exact ⟨actHS g z', hz'⟩
      · rintro ⟨z', hz'⟩
        refine ⟨actHS (pautInv g) z', ?_⟩
        rw [hPsi_inv j g hg]
        have : actHS g (actHS (pautInv g) z') = z' :=
          Subtype.ext (by show actName g (actName (pautInv g) z'.1) = z'.1
                          rw [← actName_mul, paut_mul_inv, actName_one])
        rwa [this]
    simp only [Phi, roOr, actRO_himp, actRO_compl, actRO_inf, hPsi_inv j g hg, hsup, actRO_bEq]
    have hcr : actName g (bReal (c j)).1 = (bReal (c j)).1 := by
      show (actHS g (bReal (c j))).1 = _; rw [actHS_bReal, hgc]
    rw [hcr]; rfl
  have hPhi_tot : ∀ (j : Fin n) (b : HS) (q : Cond),
      ∃ r, CondLe r q ∧ ∃ z : HS, r ∈ (bMem z.1 bX.1).1 ∧ r ∈ (Phi j b z).1 := by
    intro j b q
    by_cases hex : ∃ r, CondLe r q ∧ ∃ z : HS, r ∈ (Psi j b z).1
    · obtain ⟨r, hrq, z, hrz⟩ := hex
      exact ⟨r, hrq, z, hrz.1,
        mem_roOr.mpr fun s hsr => ⟨s, condLe_refl s, Or.inl (ro_down _ hrz hsr)⟩⟩
    · refine ⟨q, condLe_refl q, bReal (c j), bMem_bX_bReal (c j) q,
        mem_roOr.mpr fun s hsq => ⟨s, condLe_refl s, Or.inr ⟨fun t hts htex => ?_,
          by rw [bEq_refl]; trivial⟩⟩⟩
      obtain ⟨u, hut, z', huz'⟩ := mem_roISup.mp htex t (condLe_refl t)
      exact hex ⟨u, condLe_trans hut (condLe_trans hts hsq), z', huz'⟩
  have hPhi_u : ∀ (j : Fin n) (b z₁ z₂ : HS) (q : Cond),
      q ∈ (Phi j b z₁).1 → q ∈ (Phi j b z₂).1 → q ∈ (bEq z₁.1 z₂.1).1 := by
    intro j b z₁ z₂ q h1 h2
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨q₂, hq₂₁, h1a | ⟨h1no, h1eq⟩⟩ := mem_roOr.mp h1 q₁ hq₁q
    · obtain ⟨r, hrq₂, h2a | ⟨h2no, _⟩⟩ := mem_roOr.mp h2 q₂ (condLe_trans hq₂₁ hq₁q)
      · exact ⟨r, condLe_trans hrq₂ hq₂₁, hPsi_u j b z₁ z₂ r (ro_down _ h1a hrq₂) h2a⟩
      · exact False.elim (h2no r (condLe_refl r) (le_roISup _ z₁ (ro_down _ h1a hrq₂)))
    · obtain ⟨r, hrq₂, h2a | ⟨_, h2eq⟩⟩ := mem_roOr.mp h2 q₂ (condLe_trans hq₂₁ hq₁q)
      · exact False.elim (h1no r hrq₂ (le_roISup _ z₂ h2a))
      · exact ⟨r, condLe_trans hrq₂ hq₂₁, bEq_trans (ro_down _ h1eq hrq₂) (bEq_symm_mem h2eq)⟩
  -- For each `b : HS`, build `w_b : bNat n → bX` realizing `j ↦ Phi j b`.
  let Rfun : HS → HS → RO := fun b w =>
    roInf (semFunc w (bNat n) bX)
      (roIInf fun j : Fin n => roIInf fun z : HS =>
        roHimp (semMapsTo w (bNat j.1) z) (Phi j b z))
  have hRfun_c : ∀ {b₁ b₂ w₁ w₂ : HS} {q : Cond},
      q ∈ (bEq b₁.1 b₂.1).1 → q ∈ (bEq w₁.1 w₂.1).1 →
      q ∈ (Rfun b₁ w₁).1 → q ∈ (Rfun b₂ w₂).1 := by
    intro b₁ b₂ w₁ w₂ q hb hw ⟨hfw, hall⟩
    refine ⟨semFunc_congr hw (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) hfw,
      fun j z s hsq hsm => hPhi_c j (ro_down _ hb hsq) (by rw [bEq_refl]; trivial)
        (hall j z s hsq (semMapsTo_congr (bEq_symm_mem (ro_down _ hw hsq))
          (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial) hsm))⟩
  have hRfun_inv : ∀ g ∈ FixG Bplus, ∀ b w : HS,
      actRO g (Rfun b w) = Rfun (actHS g b) (actHS g w) := by
    intro g hg b w
    have hcan : ∀ z : HS, actHS g (actHS (pautInv g) z) = z := fun z =>
      Subtype.ext (by show actName g (actName (pautInv g) z.1) = z.1
                      rw [← actName_mul, paut_mul_inv, actName_one])
    apply ro_ext; intro q
    simp only [Rfun, actRO_inf, actRO_semFunc, actHS_bNat, actRO_iInf, actRO_himp,
      actRO_semMapsTo, hPhi_inv _ g hg]
    refine and_congr
      ⟨semFunc_congr (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)
        (hasSupp_mem hasSupp_bX (fun _ h => absurd h (notMem_empty _)) q),
       semFunc_congr (by rw [bEq_refl]; trivial) (by rw [bEq_refl]; trivial)
        (bEq_symm_mem (hasSupp_mem hasSupp_bX (fun _ h => absurd h (notMem_empty _)) q))⟩
      (forall_congr' fun j => ⟨fun h z s hsq hsm => ?_, fun h z s hsq hsm => ?_⟩)
    · have := h (actHS (pautInv g) z) s hsq (by rwa [hcan])
      rwa [hcan] at this
    · exact h (actHS g z) s hsq hsm
  have hRfun_tot : ∀ b : HS, ∀ q, ∃ w : HS, q ∈ (Rfun b w).1 := by
    intro b q
    let Bb := pcl (Bplus ∪ suppOf b)
    have hBpBb : Bplus ⊆ Bb := subset_union_left.trans (subset_pcl _)
    have hbBb : HasSupp Bb b.1 :=
      hasSupp_mono (subset_union_right.trans (subset_pcl _)) (suppOf_has b)
    let Rb : HS → HS → RO := fun u z =>
      roISup fun j : Fin n => roInf (bEq u.1 (bNat j.1).1) (roInf (bMem z.1 bX.1) (Phi j b z))
    have hRbc : ∀ {u₁ u₂ z₁ z₂ : HS} {s : Cond},
        s ∈ (bEq u₁.1 u₂.1).1 → s ∈ (bEq z₁.1 z₂.1).1 →
        s ∈ (Rb u₁ z₁).1 → s ∈ (Rb u₂ z₂).1 := by
      intro u₁ u₂ z₁ z₂ s hu hz hs
      refine mem_roISup.mpr fun s₁ hs₁s => ?_
      obtain ⟨t, hts₁, j, ht1, ht2, ht3⟩ := mem_roISup.mp hs s₁ hs₁s
      have hts := condLe_trans hts₁ hs₁s
      exact ⟨t, hts₁, j, bEq_trans (bEq_symm_mem (ro_down _ hu hts)) ht1,
        bMem_congr_left (ro_down _ hz hts) ht2,
        hPhi_c j (by rw [bEq_refl]; trivial) (ro_down _ hz hts) ht3⟩
    have hRbi : ∀ g ∈ FixG Bb, ∀ u z : HS, actRO g (Rb u z) = Rb (actHS g u) (actHS g z) := by
      intro g hg u z
      have hgBp : g ∈ FixG Bplus := fixG_anti hBpBb hg
      simp only [Rb, actRO_iSup, actRO_inf, actRO_bEq, actName_bNat_val, actRO_bMem,
        hPhi_inv _ g hgBp]
      congr 1; funext j; apply ro_ext; intro s
      have hbFix : s ∈ (bEq (actHS g b).1 b.1).1 := hasSupp_mem hbBb hg s
      exact and_congr_right fun _ => and_congr
        ⟨bMem_congr_right (hasSupp_mem hasSupp_bX (fun _ h => absurd h (notMem_empty _)) s),
         bMem_congr_right (bEq_symm_mem (hasSupp_mem hasSupp_bX
          (fun _ h => absurd h (notMem_empty _)) s))⟩
        ⟨hPhi_c j hbFix (by rw [bEq_refl]; trivial),
         hPhi_c j (bEq_symm_mem hbFix) (by rw [bEq_refl]; trivial)⟩
    have hRbt : ∀ u : HS, ∀ s, s ∈ (bMem u.1 (bNat n).1).1 →
        ∃ t, CondLe t s ∧ ∃ z : HS, t ∈ (Rb u z).1 := by
      intro u s hsu
      obtain ⟨s₁, hs₁s, j, hsj⟩ := (bMem_bNat_iff u.1 n s).mp hsu s (condLe_refl s)
      obtain ⟨t, hts₁, z, htzX, htz⟩ := hPhi_tot j b s₁
      exact ⟨t, condLe_trans hts₁ hs₁s, z, le_roISup _ j ⟨ro_down _ hsj hts₁, htzX, htz⟩⟩
    have hRbcod : ∀ u z : HS, ∀ s, s ∈ (bMem u.1 (bNat n).1).1 →
        s ∈ (Rb u z).1 → s ∈ (bMem z.1 bX.1).1 := fun _ z s _ hs =>
      ro_dense _ fun s₁ hs₁s => by
        obtain ⟨t, hts₁, _, _, htzX, _⟩ := mem_roISup.mp hs s₁ hs₁s; exact ⟨t, hts₁, htzX⟩
    have hRbu : ∀ u z₁ z₂ : HS, ∀ s, s ∈ (bMem u.1 (bNat n).1).1 →
        s ∈ (Rb u z₁).1 → s ∈ (Rb u z₂).1 → s ∈ (bEq z₁.1 z₂.1).1 := by
      intro u z₁ z₂ s _ h1 h2
      refine ro_dense _ fun s₁ hs₁s => ?_
      obtain ⟨s₂, hs₂₁, j₁, he1, _, hp1⟩ := mem_roISup.mp h1 s₁ hs₁s
      obtain ⟨t, hts₂, j₂, he2, _, hp2⟩ := mem_roISup.mp h2 s₂ (condLe_trans hs₂₁ hs₁s)
      have hjj : j₁ = j₂ := Fin.ext (by
        by_contra hne
        exact bNat_ne hne t (bEq_trans (bEq_symm_mem (ro_down _ he1 hts₂)) he2))
      subst hjj
      exact ⟨t, condLe_trans hts₂ hs₂₁, hPhi_u j₁ b z₁ z₂ t (ro_down _ hp1 hts₂) hp2⟩
    obtain ⟨w, _, hwf, hwmap⟩ := bFuncFromRel (bNat n) bX Rb Bb (pcl_closed _)
      (hasSupp_mono (empty_subset _) (hasSupp_bNat n)) hRbc hRbi hRbt hRbcod hRbu
    refine ⟨w, ro_down _ hwf (condLe_top q), fun j z s _ hsm => ?_⟩
    refine ro_dense _ fun s₁ hs₁s => ?_
    obtain ⟨t, hts₁, z', htzX, htz⟩ := hPhi_tot j b s₁
    have hwm' : t ∈ (semMapsTo w (bNat j.1) z').1 :=
      hwmap (bNat j.1) z' t (bMem_bNat_of_lt j.2 t)
        (le_roISup _ j ⟨by rw [bEq_refl]; trivial, htzX, htz⟩)
    have hzz' : t ∈ (bEq z'.1 z.1).1 := semFuncDom_unique (ro_down _ hwf.1 (condLe_top t))
      (bMem_bNat_of_lt j.2 t) hwm' (ro_down _ hsm (condLe_trans hts₁ hs₁s))
    exact ⟨t, hts₁, hPhi_c j (by rw [bEq_refl]; trivial) hzz' htz⟩
  have hRfun_u : ∀ b w₁ w₂ : HS, ∀ q,
      q ∈ (Rfun b w₁).1 → q ∈ (Rfun b w₂).1 → q ∈ (bEq w₁.1 w₂.1).1 := by
    intro b w₁ w₂ q ⟨hf1, ha1⟩ ⟨hf2, ha2⟩
    refine semFuncDom_ext hf1.1 hf2.1 fun u z s hsq hsu hsm => ro_dense _ fun s₁ hs₁s => ?_
    obtain ⟨s₂, hs₂₁, j, hsj⟩ := (bMem_bNat_iff u.1 n s).mp hsu s₁ hs₁s
    have hs₂q := condLe_trans hs₂₁ (condLe_trans hs₁s hsq)
    obtain ⟨t, hts₂, z₂, htm2, _⟩ := mem_roISup.mp
      (hf2.1.2 (bNat j.1) s₂ hs₂q (bMem_bNat_of_lt j.2 s₂)) s₂ (condLe_refl s₂)
    have htq := condLe_trans hts₂ hs₂q
    have htm1 : t ∈ (semMapsTo w₁ (bNat j.1) z).1 :=
      semMapsTo_congr (by rw [bEq_refl]; trivial) (ro_down _ hsj hts₂)
        (by rw [bEq_refl]; trivial)
        (ro_down _ hsm (condLe_trans hts₂ (condLe_trans hs₂₁ hs₁s)))
    have hzz : t ∈ (bEq z₂.1 z.1).1 :=
      hPhi_u j b z₂ z t (ha2 j z₂ t htq htm2) (ha1 j z t htq htm1)
    exact ⟨t, condLe_trans hts₂ hs₂₁, semMapsTo_congr (by rw [bEq_refl]; trivial)
      (bEq_symm_mem (ro_down _ hsj hts₂)) hzz htm2⟩
  -- Assemble the `Bplus`-supported function `f` with domain `Fi`.
  let u0 := (bUnionHS (bUPair (bNat n) bX)).1
  have hu0 : ∀ z : HS, bMem z.1 u0.1 =
      roISup fun w : HS => roInf (bMem w.1 (bUPair (bNat n) bX).1) (bMem z.1 w.1) :=
    (bUnionHS (bUPair (bNat n) bX)).2
  have hu0_left : ∀ {e : HS} {s : Cond}, s ∈ (bMem e.1 (bNat n).1).1 → s ∈ (bMem e.1 u0.1).1 :=
    fun hs => (hu0 _).symm ▸ le_roISup _ (bNat n)
      ⟨(bMem_bUPair _ _ _).symm ▸ mem_roOr.mpr fun t _ =>
        ⟨t, condLe_refl t, Or.inl (by rw [bEq_refl]; trivial)⟩, hs⟩
  have hu0_right : ∀ {e : HS} {s : Cond}, s ∈ (bMem e.1 bX.1).1 → s ∈ (bMem e.1 u0.1).1 :=
    fun hs => (hu0 _).symm ▸ le_roISup _ bX
      ⟨(bMem_bUPair _ _ _).symm ▸ mem_roOr.mpr fun t _ =>
        ⟨t, condLe_refl t, Or.inr (by rw [bEq_refl]; trivial)⟩, hs⟩
  let p1 := (bPowHS u0).1
  have hp1 : ∀ z : HS,
      bMem z.1 p1.1 = roIInf fun e : HS => roHimp (bMem e.1 z.1) (bMem e.1 u0.1) :=
    (bPowHS u0).2.2
  let p2 := (bPowHS p1).1
  have hp2 : ∀ z : HS,
      bMem z.1 p2.1 = roIInf fun e : HS => roHimp (bMem e.1 z.1) (bMem e.1 p1.1) :=
    (bPowHS p1).2.2
  let p3 := (bPowHS p2).1
  have hp3 : ∀ z : HS,
      bMem z.1 p3.1 = roIInf fun e : HS => roHimp (bMem e.1 z.1) (bMem e.1 p2.1) :=
    (bPowHS p2).2.2
  obtain ⟨f, _, hff, hfmap⟩ := bFuncFromRel Fi p3 Rfun Bplus hBplus (hasSupp_mono hB₀Bp hFiB₀)
    hRfun_c hRfun_inv
    (fun b q _ => let ⟨w, hw⟩ := hRfun_tot b q; ⟨q, condLe_refl q, w, hw⟩)
    (fun _ w q _ ⟨hfw, _⟩ => by
      rw [hp3 w]; intro z r hrq hrz
      refine ro_dense _ fun r₁ hr₁r => ?_
      obtain ⟨r₂, hr₂₁, u, hru⟩ := mem_roISup.mp (hfw.1.1 z r hrq hrz) r₁ hr₁r
      obtain ⟨s, hsr₂, v, hsud, hseq⟩ := mem_roISup.mp hru r₂ (condLe_refl r₂)
      have hsv : s ∈ (bMem v.1 bX.1).1 := hfw.2 u v s
        (condLe_trans hsr₂ (condLe_trans hr₂₁ (condLe_trans hr₁r hrq)))
        ⟨hsud, bMem_congr_left hseq
          (ro_down _ hrz (condLe_trans hsr₂ (condLe_trans hr₂₁ hr₁r)))⟩
      have hpair : s ∈ (bMem (bOPair u v).1 p2.1).1 := by
        rw [hp2]; intro t s' hss' hst
        rw [bOPair, bMem_bUPair] at hst
        refine ro_dense _ fun t₁ ht₁ => ?_
        obtain ⟨t₂, ht₂₁, h1 | h1⟩ := mem_roOr.mp hst t₁ ht₁
        · refine ⟨t₂, ht₂₁, bMem_congr_left (bEq_symm_mem h1) ?_⟩
          rw [hp1]; intro e u' hu' hue
          rw [bSing, bMem_bUPair] at hue
          refine ro_dense _ fun u₁ hu₁ => ?_
          obtain ⟨u₂, hu₂₁, h2 | h2⟩ := mem_roOr.mp hue u₁ hu₁ <;>
            exact ⟨u₂, hu₂₁, hu0_left (bMem_congr_left (bEq_symm_mem h2)
              (ro_down _ hsud (condLe_trans hu₂₁ (condLe_trans hu₁
                (condLe_trans hu' (condLe_trans ht₂₁ (condLe_trans ht₁ hss')))))))⟩
        · refine ⟨t₂, ht₂₁, bMem_congr_left (bEq_symm_mem h1) ?_⟩
          rw [hp1]; intro e u' hu' hue
          rw [bMem_bUPair] at hue
          refine ro_dense _ fun u₁ hu₁ => ?_
          obtain ⟨u₂, hu₂₁, h2 | h2⟩ := mem_roOr.mp hue u₁ hu₁
          · exact ⟨u₂, hu₂₁, hu0_left (bMem_congr_left (bEq_symm_mem h2)
              (ro_down _ hsud (condLe_trans hu₂₁ (condLe_trans hu₁
                (condLe_trans hu' (condLe_trans ht₂₁ (condLe_trans ht₁ hss')))))))⟩
          · exact ⟨u₂, hu₂₁, hu0_right (bMem_congr_left (bEq_symm_mem h2)
              (ro_down _ hsv (condLe_trans hu₂₁ (condLe_trans hu₁
                (condLe_trans hu' (condLe_trans ht₂₁ (condLe_trans ht₁ hss')))))))⟩
      exact ⟨s, condLe_trans hsr₂ hr₂₁, bMem_congr_left (bEq_symm_mem hseq) hpair⟩)
    (fun b w₁ w₂ q _ => hRfun_u b w₁ w₂ q)
  -- Upgrade codomain of `f` to `Pn` below `p₀` (and hence below `pStar := restrictA p₂ B₀ ≤ p₀`)!
  let pStar := restrictA p₂ B₀
  have hpStar₀ : CondLe pStar p₀ :=
    (restrictA_eq_self hp₀B₀) ▸ restrictA_mono (condLe_trans hp₂₁ hp₁₀) B₀
  have hfPn : pStar ∈ (semFunc f Fi Pn).1 := by
    refine ⟨ro_down _ hff.1 (condLe_top pStar), fun b w q hqpS ⟨hqb, hqm⟩ => ?_⟩
    obtain ⟨w', hw'⟩ := hRfun_tot b q
    have hqm' := hfmap b w' q hqb hw'
    have hww' := semFuncDom_unique (ro_down _ hff.1 (condLe_top q)) hqb hqm' hqm
    exact bMem_congr_left hww' ((hPn w').2 q (condLe_trans hqpS hpStar₀) hw'.1)
  -- Surjectivity of `f : Fi → Pn` below `pStar` via `surj_copy`!
  refine ⟨pStar, hpStar₀, f, hfPn, fun w q hqpS hqw => ?_⟩
  have hwf : q ∈ (semFunc w (bNat n) bX).1 := (hPn w).1 q (condLe_trans hqpS hpStar₀) hqw
  obtain ⟨q₁, hq₁q, y, hy⟩ := extract_fin_values n hwf
  let B := pcl (Ba ∪ domA p₂)
  let D := pcl (Bplus ∪ univ.image y ∪ domA q₁)
  have hB₀B : B₀ ⊆ B := hB₀Ba.trans (subset_union_left.trans (subset_pcl _))
  have hBpD : Bplus ⊆ D := (subset_union_left.trans subset_union_left).trans (subset_pcl _)
  have hB₀D : B₀ ⊆ D := hB₀Bp.trans hBpD
  have hSB : S ⊆ B \ B₀ := fun u hu =>
    mem_sdiff.mpr ⟨subset_pcl _ (mem_union_left _ (mem_sdiff.mp hu).1), (mem_sdiff.mp hu).2⟩
  have hcD : ∀ j : Fin n, c j ∈ D \ B₀ := fun j => mem_sdiff.mpr ⟨hBpD (hcBp j), hcdisj j⟩
  have hyD : ∀ j : Fin n, y j ∈ D := fun j =>
    subset_pcl _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem y (mem_univ j))))
  obtain ⟨g, hgB₀, hinter, hpfun⟩ :=
    surj_copy hB₀ (pcl_closed _) (pcl_closed _) hB₀B hB₀D S hSB c hcD y hyD
  have hres : restrictA (actCond g p₂) B₀ = pStar := by
    apply cond_ext
    · ext ⟨u, l⟩; simp only [pStar, restrictA, mem_filter, mem_actCond_dom]
      exact and_congr_left fun hu => by rw [show g.1.symm u = u from fixG_inv hgB₀ u hu]
    · intro ⟨u, l⟩ hk
      obtain ⟨hkm, hu⟩ := mem_filter.mp hk
      have hsym : g.1.symm u = u := fixG_inv hgB₀ u hu
      have hkm' : (u, l) ∈ p₂.dom := by rw [mem_actCond_dom, hsym] at hkm; exact hkm
      simp only [pStar, restrictA, hkm, hkm', hu, and_self, ↓reduceIte]
      show p₂.val (g.1.symm u, l) = p₂.val (u, l); rw [hsym]
  have hcomp : Compat q₁ (actCond g p₂) := by
    refine compat_of_le_restrictA (hres.symm ▸ condLe_trans hq₁q hqpS) fun u huq hug => ?_
    have huD : u ∈ D := subset_pcl _ (mem_union_right _ huq)
    have huB : u ∈ B.image g.1 := by
      rw [domA_actCond] at hug
      obtain ⟨u₀, hu₀, rfl⟩ := mem_image.mp hug
      exact mem_image_of_mem _ (subset_pcl _ (mem_union_right _ hu₀))
    exact hinter ▸ mem_inter.mpr ⟨huB, huD⟩
  let r := merge q₁ (actCond g p₂)
  have hrq₁ : CondLe r q₁ := merge_le_left _ _
  have hrgp₂ : CondLe r (actCond g p₂) := merge_le_right hcomp
  let b := actHS g a
  have hrbFi : r ∈ (bMem b.1 Fi.1).1 := by
    have h1 : actCond g p₂ ∈ (bMem b.1 (actName g Fi.1)).1 :=
      actRO_bMem g a.1 Fi.1 ▸ (mem_actRO_iff g _ p₂).mpr hp₂a
    exact bMem_congr_right (hasSupp_mem hFiB₀ hgB₀ r) (ro_down _ h1 hrgp₂)
  have hrbSig : r ∈ (semMapsTo bSig b (bFinset (S.image g.1))).1 :=
    hbSig_mk g hgB₀ r hrgp₂
  have hrPsi : ∀ j : Fin n, r ∈ (Psi j b (bReal (y j))).1 := by
    intro j
    refine ⟨bMem_bX_bReal (y j) r,
      le_roISup _ (bFinset (S.image g.1)) ⟨hrbSig, fun v s hsr hsv => ?_⟩⟩
    refine ro_dense _ fun s₁ hs₁s => ?_
    obtain ⟨t, hts₁, u, _, hteq⟩ := mem_roISup.mp hsv s₁ hs₁s
    obtain ⟨v₁, hv₁S, hv₁u⟩ := mem_image.mp u.2
    have hfx := bFX_mem (hv₁u ▸ hpfun v₁ hv₁S j) t
    exact ⟨t, hts₁, semMapsTo_congr (by rw [bEq_refl]; trivial)
      (bEq_symm_mem (bOPair_congr hteq (by rw [bEq_refl]; trivial)))
      (by rw [bEq_refl]; trivial) hfx⟩
  have hrRfun : r ∈ (Rfun b w).1 := by
    refine ⟨ro_down _ hwf (condLe_trans hrq₁ hq₁q), fun j z s hsr hsm => ?_⟩
    have hzy : s ∈ (bEq (bReal (y j)).1 z.1).1 := semFuncDom_unique
      (ro_down _ hwf.1 (condLe_trans hsr (condLe_trans hrq₁ hq₁q)))
      (bMem_bNat_of_lt j.2 s) (ro_down _ (hy j) (condLe_trans hsr hrq₁)) hsm
    refine mem_roOr.mpr fun s₁ hs₁s => ⟨s₁, condLe_refl s₁, Or.inl ?_⟩
    exact hPsi_c j (by rw [bEq_refl]; trivial) (ro_down _ hzy hs₁s)
      (ro_down _ (hrPsi j) (condLe_trans hs₁s hsr))
  exact ⟨r, condLe_trans hrq₁ hq₁q, b, hrbFi, hfmap b w r hrbFi hrRfun⟩

/-- Full satisfaction of `smallSeqChoiceSentence` in the symmetric Boolean-valued model `HS`. -/
private lemma smallSeqChoice_valid (env : ℕ → HS) :
    bVal smallSeqChoiceSentence env = roTop := by
  rw [eq_roTop_iff]
  unfold smallSeqChoiceSentence
  rw [bVal_fex]; refine le_roISup _ bOmega ?_
  rw [bVal_fand]; refine ⟨bOmega_isOmega (by omega) _ (by simp) topCond, ?_⟩
  rw [bVal_fex]; refine le_roISup _ bX ?_
  rw [bVal_fand]; refine ⟨bX_infinite (by omega) (by omega) _ (by simp) (by simp), ?_⟩
  rw [bVal_fand]; refine ⟨bX_dedekindFinite (by omega) (by omega) _ (by simp) (by simp), ?_⟩
  intro A p _ hpA
  set envA := Function.update (Function.update (Function.update env 0 bOmega) 1 bX) 2 A
  have he0 : envA 0 = bOmega := by simp [envA]
  have he1 : envA 1 = bX := by simp [envA]
  have he2 : envA 2 = A := by simp [envA]
  unfold isXSmallSeqF at hpA
  rw [bVal_fand, bVal_fand, bVal_isFuncDomF (by omega) (by omega)] at hpA
  obtain ⟨⟨hAdom, hAne⟩, hAsmall⟩ := hpA
  rw [he2, he0] at hAdom
  refine ro_dense _ fun p' hp'p => ?_
  rw [bVal_fex] at hAsmall
  obtain ⟨p₁', hp₁'p', mHS, hmHS⟩ := mem_roISup.mp hAsmall p' hp'p
  rw [bVal_fand] at hmHS
  have hmω : p₁' ∈ (bMem mHS.1 bOmega.1).1 := by
    simpa [bVal, Function.update_of_ne (show (0 : ℕ) ≠ 10 by omega), he0] using hmHS.1
  obtain ⟨p₂', hp₂'₁, n, hmneq⟩ := (bMem_bOmega_iff mHS.1 p₁').mp hmω p₁' (condLe_refl p₁')
  have hPnex := ro_down _ hmHS.2 hp₂'₁
  rw [bVal_fex] at hPnex
  obtain ⟨p₀, hp₀₂, Pn, hPnall⟩ := mem_roISup.mp hPnex p₂' (condLe_refl p₂')
  have hp₀p' : CondLe p₀ p' := condLe_trans hp₀₂ (condLe_trans hp₂'₁ hp₁'p')
  have hp₀p : CondLe p₀ p := condLe_trans hp₀p' hp'p
  rw [bVal_fand] at hPnall
  have hPn : ∀ g : HS, p₀ ∈ (roIff (bMem g.1 Pn.1) (semFunc g (bNat n) bX)).1 := by
    intro g
    have hg : p₀ ∈ (bVal (fiff _ _) _).1 := hPnall.1 g
    rw [bVal_fiff, bVal_isFuncF (by omega) (by omega) (by omega)] at hg
    simp only [bVal, Function.update_self,
      Function.update_of_ne (show (11 : ℕ) ≠ 15 by omega),
      Function.update_of_ne (show (10 : ℕ) ≠ 15 by omega),
      Function.update_of_ne (show (10 : ℕ) ≠ 11 by omega),
      Function.update_of_ne (show (1 : ℕ) ≠ 15 by omega),
      Function.update_of_ne (show (1 : ℕ) ≠ 11 by omega),
      Function.update_of_ne (show (1 : ℕ) ≠ 10 by omega), he1] at hg
    exact ⟨fun q hqp₀ hqm => semFunc_congr (by rw [bEq_refl]; trivial)
            (ro_down _ hmneq (condLe_trans hqp₀ hp₀₂)) (by rw [bEq_refl]; trivial)
            (hg.1 q hqp₀ hqm),
           fun q hqp₀ hqf => hg.2 q hqp₀ (semFunc_congr (by rw [bEq_refl]; trivial)
            (bEq_symm_mem (ro_down _ hmneq (condLe_trans hqp₀ hp₀₂)))
            (by rw [bEq_refl]; trivial) hqf)⟩
  let B₀ := pcl (suppOf A ∪ domA p₀)
  have hB₀ : PClosed B₀ := pcl_closed _
  have hAB₀ : HasSupp B₀ A.1 :=
    hasSupp_mono (subset_union_left.trans (subset_pcl _)) (suppOf_has A)
  have hp₀B₀ : domA p₀ ⊆ B₀ := subset_union_right.trans (subset_pcl _)
  let F : ℕ → HS := fun i => (bFib A i B₀ hB₀ hAB₀).1
  have hFB₀ : ∀ i, HasSupp B₀ (F i).1 := fun i => (bFib A i B₀ hB₀ hAB₀).2.1
  have hFmap : ∀ i, p₀ ∈ (semMapsTo A (bNat i) (F i)).1 :=
    fun i => (bFib A i B₀ hB₀ hAB₀).2.2 p₀ (ro_down _ hAdom hp₀p)
  have hFne : ∀ (i : ℕ) (q : Cond), CondLe q p₀ →
      ∃ r, CondLe r q ∧ ∃ a : HS, r ∈ (bMem a.1 (F i).1).1 := by
    intro i q hqp₀
    have h1 := hAne (bNat i) (F i) q (condLe_trans hqp₀ hp₀p)
    rw [bVal_fand, bVal_mapsToF (by omega) (by omega) (by omega), bVal_fex] at h1
    have h2 := h1 ⟨by simpa [bVal, he0] using bMem_bOmega_bNat i q,
                   by simpa [he2] using ro_down _ (hFmap i) hqp₀⟩
    obtain ⟨r, hrq, a, hra⟩ := mem_roISup.mp h2 q (condLe_refl q)
    exact ⟨r, hrq, a, by simpa [bVal] using hra⟩
  by_cases hcase : ∀ (i : ℕ) (q : Cond), CondLe q p₀ →
      ∃ r, CondLe r q ∧ ∃ y : HS, HasSupp B₀ y.1 ∧ r ∈ (bMem y.1 (F i).1).1
  · -- Case A: assemble a choice function for `A` below `p₀`!
    obtain ⟨ch, hchdom, hchmem⟩ := choice_of_dense_supp hB₀ hp₀B₀ F hFB₀ hcase
    refine ⟨p₀, hp₀p', ?_⟩
    unfold hasChoiceFuncF; rw [bVal_fex]
    refine le_roISup _ ch ?_
    rw [bVal_fand, bVal_isFuncDomF (by omega) (by omega)]
    refine ⟨by simpa [he0] using hchdom, fun u G v q hqp₀ hqall => ?_⟩
    rw [bVal_fand, bVal_fand, bVal_mapsToF (by omega) (by omega) (by omega),
      bVal_mapsToF (by omega) (by omega) (by omega)] at hqall
    obtain ⟨huω, huG, huv⟩ := hqall
    have huω' : q ∈ (bMem u.1 bOmega.1).1 := by simpa [bVal, he0] using huω
    have huG' : q ∈ (semMapsTo A u G).1 := by simpa [he2] using huG
    have huv' : q ∈ (semMapsTo ch u v).1 := by simpa using huv
    show q ∈ (bMem v.1 G.1).1
    refine ro_dense _ fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, i, hri⟩ := (bMem_bOmega_iff u.1 q).mp huω' q₁ hq₁q
    have hrq := condLe_trans hrq₁ hq₁q
    have hrp₀ := condLe_trans hrq hqp₀
    have hrv : r ∈ (bMem v.1 (F i).1).1 := hchmem i v r hrp₀
      (semMapsTo_congr (by rw [bEq_refl]; trivial) hri (by rw [bEq_refl]; trivial)
        (ro_down _ huv' hrq))
    have hrFG : r ∈ (bEq (F i).1 G.1).1 := semFuncDom_unique
      (ro_down _ hAdom (condLe_trans hrp₀ hp₀p)) (bMem_bOmega_bNat i r)
      (ro_down _ (hFmap i) hrp₀)
      (semMapsTo_congr (by rw [bEq_refl]; trivial) hri (by rw [bEq_refl]; trivial)
        (ro_down _ huG' hrq))
    exact ⟨r, hrq₁, bMem_congr_right hrFG hrv⟩
  · -- Case B: some fiber `F i` surjects onto `Pn` below `pStar ≤ p₀`, contradiction.
    exfalso
    have hex : ∃ (i : ℕ) (p₁ : Cond), CondLe p₁ p₀ ∧
        ∀ r, CondLe r p₁ → ∀ y : HS, HasSupp B₀ y.1 → r ∉ (bMem y.1 (F i).1).1 := by
      by_contra hno
      apply hcase; intro i q hqp₀
      by_contra hno'
      exact hno ⟨i, q, hqp₀, fun r hrq y hy hrm => hno' ⟨r, hrq, y, hy, hrm⟩⟩
    obtain ⟨i, p₁, hp₁₀, hno⟩ := hex
    obtain ⟨pStar, hpStar₀, f, hfPn, hfsurj⟩ :=
      surj_of_no_supp hB₀ hp₀B₀ hp₁₀ (F i) Pn (hFB₀ i) (hFne i p₁ hp₁₀) hno n hPn
    have hnosurj := hPnall.2 (bNat i) (F i) pStar hpStar₀
    rw [bVal_fand, bVal_mapsToF (by omega) (by omega) (by omega), bVal_fnot, bVal_fex] at hnosurj
    refine hnosurj ⟨by simpa [bVal, he0] using bMem_bOmega_bNat i pStar,
                    by simpa [he2] using ro_down _ (hFmap i) hpStar₀⟩
      pStar (condLe_refl pStar) (le_roISup _ f ?_)
    unfold isSurjF
    rw [bVal_fand, bVal_isFuncF (by omega) (by omega) (by omega)]
    refine ⟨by simpa using hfPn, fun w q hqpS hqw => ?_⟩
    have hqw' : q ∈ (bMem w.1 Pn.1).1 := by simpa [bVal] using hqw
    rw [bVal_fex]; refine mem_roISup.mpr fun q₁ hq₁q => ?_
    obtain ⟨r, hrq₁, b, hrb, hrm⟩ :=
      hfsurj w q₁ (condLe_trans hq₁q hqpS) (ro_down _ hqw' hq₁q)
    refine ⟨r, hrq₁, b, ?_⟩
    rw [bVal_fand, bVal_mapsToF (by omega) (by omega) (by omega)]
    exact ⟨by simpa [bVal] using hrb, by simpa using hrm⟩

/-- Main theorem: `ZF + smallSeqChoiceSentence` is consistent. -/
private theorem main_proof : IsConsistent zfWithSmallSeqChoiceTheory := by
  refine consistent_of_model fun σ hσ env => ?_
  rcases hσ with hzf | hsc
  · exact zf_valid σ hzf env
  · rw [Set.mem_singleton_iff] at hsc; subst hsc; exact smallSeqChoice_valid env

end Mo430719Proof

theorem OMA.solution : type_of% @OMA.S_mo_430719.main :=
  Mo430719Proof.main_proof
