import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# A cone, a four-point frame and seven outside points

This proves H1 of the reduction in PR #276322. The same contributor
proposed a split in PR #287129 that asks for four checks
of a catalog of twelve-point systems. This direct argument uses only a
seven-point coloring lemma and Hall's theorem.

The finite lemma specializes our SevenOutside method for H3 of
PR #306964 (https://lefttosolve.com/r/110458) to
the pairs of seven points and at most four tagged matchings.
We check 210 possible nonsingleton matchings,
154 proper colorings and a search with 6,722 nodes by kernel reduction.
The matching associated to each frame point must receive distinct colors.

A color used at most once on the tagged pairs and never on a singleton
matching can be freed at the frame by changing at most one pair. The seven
original missing-color slots at the outside points survive. Use them on
three pairs from the cone and two from each blank frame point. The eighth
color handles one more pair from every frame point with at most one tag.
The remaining cross pairs then have maximum degree at most four.
-/

namespace PairRainbow
open Finset
open scoped Classical

private abbrev Small := Finset (Fin 7)
private abbrev Board := Finset Small
private abbrev Labels := Finset Board

private def linear {α : Type} [DecidableEq α] (D : Finset (Finset α)) : Prop :=
  ∀ e ∈ D, ∀ b ∈ D, e ≠ b → (e ∩ b).card ≤ 1

private def proper {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (c : Finset α → Fin 7) : Prop :=
  ∀ e ∈ D, ∀ b ∈ D, e ≠ b → (e ∩ b).Nonempty → c e ≠ c b

private def shape (D : Board) (G : Labels) : Prop :=
  (∀ e ∈ D, e.card = 2) ∧ linear D ∧
  (∀ i j : Fin 7, i ≠ j → ∃ e ∈ D, i ∈ e ∧ j ∈ e) ∧
  (∀ g ∈ G, g ⊆ D) ∧
  (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → Disjoint e b) ∧
  (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h) ∧
  G.card ≤ 4

private def bSel (n : ℕ) : List (Fin 7) :=
  (List.finRange 7).filter fun i => n.testBit i.val

private def bMask (n : ℕ) : Small := (bSel n).toFinset

private def bSys (B : List ℕ) : Board := (B.map bMask).toFinset

private def bStarts (B : List ℕ) : List (List ℕ) :=
  if B.length = 21 then [[3, 12, 48], [3, 12]]
  else []

private def bReady (B : List ℕ) (G : Labels) : Prop :=
  bStarts B = [] ∨ (∀ g ∈ G, g.card ≤ 1) ∨
    (∃ S ∈ bStarts B, bSys S ∈ G ∧ ∀ g ∈ G, g.card ≤ (bSys S).card)

private def bSol (D : Board) (G : Labels) : Prop :=
  ∃ c : Small → Fin 7, proper D c ∧ (∀ i, ∃ e ∈ D, c e = i) ∧
    (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → c e ≠ c b)

private def bGoal (B : List ℕ) : Prop :=
  ∀ G : Labels, shape (bSys B) G → bReady B G → bSol (bSys B) G

private structure Book where
  width : ℕ
  loc : ℕ
  clash : ℕ
  small : ℕ
  totals : ℕ
  hits : ℕ

private def low (w : ℕ) := 2^w - 1

private def word (w u i : ℕ) := (u >>> (w*i)) &&& low w

private def column (R : Book) (x : ℕ) := word R.width R.loc x

private def removals (R : Book) (i : ℕ) := word R.width R.clash i

private def failures (R : Book) (t : ℕ) := word R.width R.hits t

private def paintCheck (R : Book) (H : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, seen => seen == 127
  | x :: X, q, used, busy, seen =>
    let i := q % 7
    let pos := x <<< (7*i)
    let shift := R.width * i
    let col := column R x
    let dirty := (busy >>> shift) &&& col
    used &&& pos == 0 && (dirty ||| H) == H &&
      paintCheck R H X (q / 7) (used ||| pos) (busy ||| (col <<< shift)) (seen ||| (1 <<< i))

private def certifies (R : Book) (B : List ℕ) (H : ℕ) : Prop :=
  ∃ c : Small → Fin 7, proper (bSys B) c ∧ (∀ i, ∃ e ∈ bSys B, c e = i) ∧
    ∀ i < R.width, H.testBit i = false →
      ∀ a ∈ B, ∀ b ∈ B, (column R a).testBit i = true → (column R b).testBit i = true →
        bMask a ≠ bMask b → c (bMask a) ≠ c (bMask b)

/- A row represents a matching of two or three pairs tagged by the same frame point.
   At most four such rows can be active. The search keeps the rows already chosen,
   the remaining compatible rows and the number of frame points still available. -/
private def price (R : Book) (i : ℕ) := if R.small.testBit i then 2 else 3

private def known (R : Book) (B : List ℕ) (g : Board) (i : ℕ) : Prop :=
  i < R.width ∧ price R i = g.card ∧
  (∀ a ∈ B, (column R a).testBit i = true ↔ bMask a ∈ g) ∧
  (∀ j, (removals R i).testBit j = true →
    ∃ a ∈ B, bMask a ∈ g ∧ (column R a).testBit j = true)

private def ready (R : Book) (B : List ℕ) (G K : Labels) (P F r : ℕ) : Prop :=
  K ⊆ G ∧ K.card ≤ r ∧
    (∀ g ∈ G, g ∉ K → ∃ i, known R B g i ∧ P.testBit i = true) ∧
    (∀ g ∈ K, ∃ i, known R B g i ∧ F.testBit i = true)

private def noPaint (R : Book) (B : List ℕ) (G : Labels) : Prop :=
  ∀ t < R.totals, ∃ g ∈ G, ∀ i, known R B g i → (failures R t).testBit i = true

private def canPay (R : Book) (r : ℕ) : ℕ :=
  if r < 2 then 0 else if r = 2 then R.small else low R.width

private def beyond (R : Book) (F i : ℕ) :=
  F &&& (low R.width ^^^ removals R i)

private abbrev Probe := ℕ → ℕ → ℕ → ℕ → ℕ

private def walk (R : Book) (next : Probe) : ℕ → ℕ → Probe
  | 0, bits, _, _, _, z => if bits == 0 then z else 0
  | n+1, bits, P, F, r, z =>
    if bits == 0 then z else
    let i := bits.log2
    let tag := 2 ^ i
    let w := next (P ||| tag) (beyond R F i) (r - 1) z
    if w == 0 then 0 else walk R next n (bits ^^^ tag) P (F ^^^ tag) r w

private def seek (R : Book) : ℕ → Probe
  | 0, _, _, _, _ => 0
  | d+1, P, F, r, z =>
    let t := z % 256
    let H := failures R t
    if t < R.totals && H &&& P == 0 then
      walk R (seek R d) R.width (if r = 0 then 0 else H &&& F) P F r (z / 256)
    else 0

private def bundles : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: B =>
    let rest := bundles B
    rest ++ ((rest.filter (fun S => S.all (fun b => a &&& b == 0))).map (a :: ·))

private def entries (B : List ℕ) : List (List ℕ × ℕ) :=
  ((bundles B).filter fun S => 2 ≤ S.length).zipIdx

private def rowTest (R : Book) (B S : List ℕ) (i : ℕ) : Bool :=
  i < R.width && price R i == S.length &&
  B.all (fun a => (column R a).testBit i == S.contains a) &&
  removals R i == S.foldr (fun a z => column R a ||| z) 0

private def allRows (R : Book) (B : List ℕ) : Bool :=
  (entries B).all (fun p => rowTest R B p.1 p.2)

private def paintAll (R : Book) (B : List ℕ) (L : List ℕ) : Bool :=
  L.length == R.totals &&
  L.zipIdx.all (fun p => paintCheck R (failures R p.2) B p.1 0 0 0)

private def initCheck (R : Book) (B : List ℕ) (S : List ℕ) (i z : ℕ) : Bool :=
  2 ≤ S.length && decide S.Nodup && S.all B.contains && rowTest R B S i &&
  seek R 4 (2^i) (beyond R (canPay R S.length) i) 3 z != 0

private def rootCheck (R : Book) (B : List ℕ) (roots : List (ℕ × ℕ)) : Bool :=
  if (bStarts B).isEmpty then seek R 4 0 (low R.width) 4 (roots.headD (0,0)).2 != 0
  else (bStarts B).all (fun S => roots.any (fun p => initCheck R B S p.1 p.2))

private def rowsCheck (R : Book) (B : List ℕ) : Bool :=
  0 < R.totals && decide B.Nodup && B.all (· < 128) && allRows R B

private def checkBoard (B : List ℕ) (R : Book) (L : List ℕ) (roots : List (ℕ × ℕ)) : Bool :=
  rowsCheck R B && paintAll R B L && rootCheck R B roots

private def apart (G : Labels) : Prop :=
  ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h

private theorem saved_index {R : Book} {B : List ℕ} {g h : Board} {i j F : ℕ}
    (gi : known R B g i) (hj : known R B h j) (dis : Disjoint g h)
    (hf : F.testBit j = true) : (beyond R F i).testBit j = true := by
  have z : (removals R i).testBit j = false := by
    by_contra! nz
    simp only [Bool.not_eq_false] at nz
    obtain ⟨a,ha,hag,har⟩ := gi.2.2.2 j nz
    exact disjoint_left.mp dis hag ((hj.2.2.1 a ha).mp har)
  simp [beyond,low,Nat.testBit_two_pow_sub_one,hj.1,hf,z]

private theorem choose_index {R : Book} {B : List ℕ} {G K : Labels} {P F r : ℕ}
    (dis : apart G) (state : ready R B G K P F r)
    {g : Board} (hg : g ∈ K) {i : ℕ} (hi : known R B g i) :
    ready R B G (K.erase g) (P ||| 2^i) (beyond R F i) (r - 1) := by
  obtain ⟨incl,budget,old,now⟩ := state
  refine ⟨(erase_subset _ _).trans incl, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem hg]
    omega
  · intro h hG hK
    by_cases eq : h = g
    · subst h
      exact ⟨i,hi,by simp⟩
    obtain ⟨j, hj, jp⟩ := old h hG (fun hh => hK (mem_erase.mpr ⟨eq,hh⟩))
    exact ⟨j,hj,by simp [jp]⟩
  · intro h hh
    obtain ⟨ne,hk⟩ := mem_erase.mp hh
    obtain ⟨j,hj,jf⟩ := now h hk
    exact ⟨j,hj,saved_index hi hj (dis g (incl hg) h (incl hk) ne.symm) jf⟩

private theorem reject_walk {R : Book} {B : List ℕ} {G K : Labels} {next : Probe}
    (dis : apart G)
    (fail : ∀ (U : Labels) (p f r z : ℕ), ready R B G U p f r → next p f r z = 0)
    (n bits P F r z : ℕ) (state : ready R B G K P F r)
    (hit : ∃ g ∈ K, ∃ i, known R B g i ∧ bits.testBit i = true) :
    walk R next n bits P F r z = 0 := by
  induction n generalizing bits F z with
  | zero =>
    obtain ⟨g,hg,i,_,hi⟩ := hit
    have h : bits ≠ 0 := by rintro rfl; simp at hi
    simp [walk,h]
  | succ n ih =>
    obtain ⟨g,hg,j,gj,active⟩ := hit
    have hn : bits ≠ 0 := by rintro rfl; simp at active
    rw [walk]
    simp only [beq_iff_eq,hn,if_false]
    let i := bits.log2
    by_cases marked : ∃ h ∈ K, known R B h i
    · obtain ⟨h,hh,ihh⟩ := marked
      have bad := fail _ _ _ _ z (choose_index dis state hh ihh)
      simp only [i] at bad
      simp [bad]
    · split
      · rfl
      · apply ih
        · refine ⟨state.1,state.2.1,state.2.2.1,?_⟩
          intro h hh
          obtain ⟨k,hk,fk⟩ := state.2.2.2 h hh
          have neq : bits.log2 ≠ k := fun eq => marked ⟨h,hh,by rw [show i = k from eq]; exact hk⟩
          exact ⟨k,hk,by simp [neq,fk]⟩
        · have neq : bits.log2 ≠ j := fun eq => marked ⟨g,hg,by rw [show i = j from eq]; exact gj⟩
          exact ⟨g,hg,j,gj,by simp [neq,active]⟩

private theorem price_available {R : Book} {i r : ℕ}
    (hi : i < R.width) (h : price R i ≤ r) : (canPay R r).testBit i = true := by
  unfold price at h
  split at h
  · rename_i he
    have hr : ¬r < 2 := by omega
    by_cases eq : r = 2 <;> simp [canPay,hr,eq,he,low,Nat.testBit_two_pow_sub_one,hi]
  · have hr : ¬r < 2 := by omega
    have neq : r ≠ 2 := by omega
    simp [canPay,hr,neq,low,Nat.testBit_two_pow_sub_one,hi]

private theorem reject_seek {R : Book} {B : List ℕ} {G : Labels}
    (dis : apart G) (bad : noPaint R B G)
    (d : ℕ) (K : Labels) (P F r z : ℕ)
    (state : ready R B G K P F r) : seek R d P F r z = 0 := by
  induction d generalizing K P F r z with
  | zero => rfl
  | succ d ih =>
    rw [seek]
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    split
    · rename_i good
      obtain ⟨g,hg,hfail⟩ := bad _ good.1
      have hk : g ∈ K := by
        by_contra out
        obtain ⟨i,gi,ip⟩ := state.2.2.1 g hg out
        have hc := congrArg (fun n : ℕ => n.testBit i) good.2
        simp [hfail i gi,ip] at hc
      obtain ⟨i,gi,ifree⟩ := state.2.2.2 g hk
      have hr : r ≠ 0 := by
        have := state.2.1
        have := card_pos.mpr (show K.Nonempty from ⟨g,hk⟩)
        omega
      apply reject_walk dis ih _ _ _ _ _ _ state
      exact ⟨g,hk,i,gi,by simp [hfail i gi,ifree,hr]⟩
    · rfl

/-
Read the base-seven digits from left to right. The two masks record
points and label groups already used by each colour. A recurring group
is allowed precisely when the corresponding bit in H admits it.
-/

private def pHit (R : Book) (H a b : ℕ) : Prop :=
  (bMask a ∩ bMask b).Nonempty ∨ ∃ j < R.width, H.testBit j = false ∧
    (column R a).testBit j = true ∧ (column R b).testBit j = true

private theorem pFlip {R : Book} {H a b : ℕ} (h : pHit R H a b) : pHit R H b a := by
  rcases h with h|⟨j,hj,hh,ha,hb⟩
  · rw [inter_comm] at h
    exact Or.inl h
  · exact Or.inr ⟨j,hj,hh,hb,ha⟩

private def pFree (R : Book) (H used busy x : ℕ) (i : Fin 7) : Prop :=
  (∀ v ∈ bMask x, used.testBit (7*i.val + v.val) = false) ∧
  (∀ j < R.width, H.testBit j = false → (column R x).testBit j = true →
    busy.testBit (R.width*i.val + j) = false)

private theorem pMaskBit {x : ℕ} {v : Fin 7} (h : v ∈ bMask x) :
    x.testBit v.val = true := by
  simpa [bMask, bSel] using h

private theorem pCheck {R : Book} {H used busy x : ℕ} {i : Fin 7}
    (hu : used &&& (x <<< (7*i.val)) = 0)
    (hb : (((busy >>> (R.width*i.val)) &&& column R x) ||| H) = H) :
    pFree R H used busy x i := by
  constructor
  · intro v hv
    have h := congrArg (fun u : ℕ => u.testBit (7*i.val + v.val)) hu
    simpa [pMaskBit hv] using h
  · intro j _ hj hx
    have h := congrArg (fun u : ℕ => u.testBit j) hb
    simpa [hj,hx] using h

private theorem pWeaken {R : Book} {H used busy s t x : ℕ} {i : Fin 7}
    (h : pFree R H (used ||| s) (busy ||| t) x i) : pFree R H used busy x i := by
  constructor
  · intro v hv
    exact (Bool.or_eq_false_iff.mp ((Nat.testBit_or ..) ▸ h.1 v hv)).1
  · intro j hj hH hx
    exact (Bool.or_eq_false_iff.mp ((Nat.testBit_or ..) ▸ h.2 j hj hH hx)).1

private theorem pApart {R : Book} {H used busy x y : ℕ} {i : Fin 7}
    (h : pFree R H (used ||| (x <<< (7*i.val)))
      (busy ||| (column R x <<< (R.width*i.val))) y i) : ¬ pHit R H x y := by
  rintro (⟨v,hv⟩|⟨j,hj,hH,hx,hy⟩)
  · obtain ⟨hx,hy⟩ := mem_inter.mp hv
    have hv' := h.1 v hy
    simp [pMaskBit hx] at hv'
  · have h' := h.2 j hj hH hy
    simp [hx] at h'

private theorem pBuild {R : Book} {B : List ℕ} {H q used busy seen : ℕ}
    (nd : B.Nodup) (inj : Set.InjOn bMask {a | a ∈ B})
    (good : paintCheck R H B q used busy seen = true) :
    ∃ c : Small → Fin 7,
      (∀ x ∈ B, pFree R H used busy x (c (bMask x))) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → pHit R H a b → c (bMask a) ≠ c (bMask b)) ∧
      (∀ i : Fin 7, seen.testBit i.val = false → ∃ a ∈ B, c (bMask a) = i) := by
  induction B generalizing q used busy seen with
  | nil =>
    have h : seen = 127 := eq_of_beq good
    subst seen
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    intro i hi
    have h : ∀ k : Fin 7, (127 : ℕ).testBit k.val = true := by decide
    rw [h i] at hi
    contradiction
  | cons x X ih =>
    let i : Fin 7 := ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have inX : ∀ a ∈ X, a ∈ x :: X := fun a ha => List.mem_cons_of_mem _ ha
    have hX : Set.InjOn bMask {a | a ∈ X} :=
      fun a ha b hb => inj (inX a ha) (inX b hb)
    simp only [paintCheck, Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨hu,hb⟩,tail⟩ := good
    obtain ⟨c,hfree,hcol,hseen⟩ := ih hn hX tail
    let d := Function.update c (bMask x) i
    have hd : d (bMask x) = i := Function.update_self _ _ _
    have rest : ∀ y ∈ X, d (bMask y) = c (bMask y) := by
      intro y hy
      apply Function.update_of_ne
      intro heq
      have hyx : y = x := inj (inX y hy) (List.mem_cons_self ..) heq
      exact hx (hyx ▸ hy)
    have apart : ∀ y ∈ X, pHit R H x y → d (bMask x) ≠ d (bMask y) := by
      intro y hy hhit heq
      rw [hd,rest y hy] at heq
      have hf := hfree y hy
      rw [← heq] at hf
      exact pApart (i := i) hf hhit
    refine ⟨d,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [hd]
        exact pCheck hu hb
      · rw [rest a ha]
        exact pWeaken (hfree _ ha)
    · intro a ha0 b hb0 hne hhit
      rcases List.mem_cons.mp ha0 with rfl|ha <;> rcases List.mem_cons.mp hb0 with rfl|hb'
      · exact (hne rfl).elim
      · exact apart b hb' hhit
      · exact (apart a ha (pFlip hhit)).symm
      · rw [rest a ha,rest b hb']
        exact hcol _ ha _ hb' hne hhit
    · intro j hj
      by_cases heq : i = j
      · exact ⟨x,List.mem_cons_self ..,hd.trans heq⟩
      have hbit : (1 <<< i.val : ℕ).testBit j.val = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        exact decide_eq_false (fun h => heq (Fin.ext h))
      obtain ⟨a,ha,ha'⟩ := hseen j (show (seen ||| (1 <<< i.val)).testBit j.val = false by
        rw [Nat.testBit_or, hj, hbit]; rfl)
      exact ⟨a,inX _ ha,(rest _ ha).trans ha'⟩

private theorem palette_valid {R : Book} {B : List ℕ} {H q : ℕ}
    (nd : B.Nodup) (inj : Set.InjOn bMask {a | a ∈ B})
    (good : paintCheck R H B q 0 0 0 = true) : certifies R B H := by
  obtain ⟨c,_,hcol,hseen⟩ := pBuild nd inj good
  refine ⟨c,?_,?_,?_⟩
  · intro e he b hb hne hm
    rw [bSys,List.mem_toFinset,List.mem_map] at he hb
    obtain ⟨x,hx,rfl⟩ := he
    obtain ⟨y,hy,rfl⟩ := hb
    exact hcol _ hx _ hy (fun h => hne (congrArg bMask h)) (Or.inl hm)
  · intro i
    obtain ⟨a,ha,h⟩ := hseen i (by simp)
    exact ⟨bMask a,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),h⟩
  · intro j hj hH a ha b hb hx hy hne
    exact hcol _ ha _ hb (fun h => hne (congrArg bMask h)) (Or.inr ⟨j,hj,hH,hx,hy⟩)

/- The row checker lists disjoint subfamilies. A tag with several blocks
   is represented by the sublist of their masks in the order of the board. -/
private theorem read_removed_column {R : Book} {S : List ℕ} {j : ℕ}
    (h : (S.foldr (fun a z => column R a ||| z) 0).testBit j = true) :
    ∃ a ∈ S, (column R a).testBit j = true := by
  induction S with
  | nil => simp at h
  | cons a S ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, ht⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, ht⟩

private theorem valid_bundle {S B : List ℕ} (sub : S.Sublist B)
    (hp : S.Pairwise (fun a b => a &&& b = 0)) : S ∈ bundles B := by
  induction sub with
  | slnil => simp [bundles]
  | cons a h ih =>
    rw [bundles]
    exact List.mem_append_left _ (ih hp)
  | @cons_cons S B a h ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    rw [bundles]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨S, List.mem_filter.mpr
      ⟨ih ht, List.all_eq_true.mpr (fun b hb => beq_iff_eq.mpr (ha b hb))⟩, rfl⟩)

private theorem separate_masks {a b : ℕ} (ha : a < 128) (hd : Disjoint (bMask a) (bMask b)) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : j < 7
  · by_contra he
    have hboth : a.testBit j = true ∧ b.testBit j = true := by
      simpa using Bool.eq_true_of_not_eq_false he
    have hja : (⟨j, h⟩ : Fin 7) ∈ bMask a := by simp [bMask, bSel, hboth.1]
    exact disjoint_left.mp hd hja (by simp [bMask, bSel, hboth.2])
  · have hj : a < 2 ^ j :=
      lt_of_lt_of_le (show a < 2 ^ 7 from ha) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hj, Bool.false_and]

private theorem locate_start {R : Book} {B S : List ℕ} {i : ℕ}
    (inj : Set.InjOn bMask {a | a ∈ B}) (ht : rowTest R B S i = true)
    (sub : ∀ a ∈ S, a ∈ B) (nd : S.Nodup) :
    known R B (bSys S) i := by
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
  obtain ⟨⟨⟨hw, hp⟩, hc⟩, hr⟩ := ht
  have hn : (S.map bMask).Nodup := nd.map_on
    (fun a ha b hb eq => inj (sub a ha) (sub b hb) eq)
  refine ⟨hw, ?_, ?_, ?_⟩
  · rw [bSys, List.toFinset_card_of_nodup hn, List.length_map, hp]
  · intro a ha
    rw [hc a ha, List.contains_iff_mem]
    constructor
    · exact fun h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, h, rfl⟩)
    · intro h
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have hba : b = a := inj (sub b hb) ha eq
      exact hba ▸ hb
  · intro j hj
    rw [hr] at hj
    obtain ⟨a, ha, h⟩ := read_removed_column hj
    exact ⟨a, sub a ha, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), h⟩

private theorem locate_row {R : Book} {B : List ℕ}
    (hsmall : ∀ a ∈ B, a < 128) (inj : Set.InjOn bMask {a | a ∈ B}) (ht : allRows R B = true)
    {g : Board} (sub : g ⊆ bSys B) (hd : ∀ e ∈ g, ∀ f ∈ g, e ≠ f → Disjoint e f)
    (h2 : 2 ≤ g.card) : ∃ i, known R B g i := by

  let S := (B.filter fun a => decide (bMask a ∈ g)).dedup
  have hsub : S.Sublist B := (List.dedup_sublist _).trans List.filter_sublist
  have hn : S.Nodup := List.nodup_dedup _
  have hs : ∀ a, a ∈ S ↔ a ∈ B ∧ bMask a ∈ g := by simp [S]
  have hg : bSys S = g := by
    ext e
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ((hs a).mp ha).2
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub h))
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, (hs a).mpr ⟨ha, h⟩, rfl⟩)
  have hp : S.Pairwise (fun a b => a &&& b = 0) := by
    refine List.Pairwise.imp_of_mem ?_ hn
    intro a b ha hb ne
    obtain ⟨x, y⟩ := (hs a).mp ha
    obtain ⟨z, w⟩ := (hs b).mp hb
    exact separate_masks (hsmall a x) (hd _ y _ w (fun eq => ne (inj x z eq)))
  have hlen : 2 ≤ S.length := by
    rw [← hg, bSys] at h2
    simpa using h2.trans (List.toFinset_card_le _)
  have hm : S ∈ (bundles B).filter (fun s => decide (2 ≤ s.length)) :=
    List.mem_filter.mpr ⟨valid_bundle hsub hp, decide_eq_true hlen⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hi' : (S,i) ∈ entries B := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  have hrow : rowTest R B S i = true := List.all_eq_true.mp ht _ hi'
  rw [← hg]
  exact ⟨i, locate_start inj hrow (fun _ h => hsub.subset h) hn⟩

private theorem maskInj {B : List ℕ} (small : ∀ a ∈ B, a < 128) :
    Set.InjOn bMask {a | a ∈ B} := by
  intro a ha b hb hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have hp := Finset.ext_iff.mp hab ⟨i,hi⟩
    simpa [bMask,bSel] using hp
  · have ub : 128 ≤ 2^i := by
      change 2^7 ≤ (2 : ℕ)^i
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((small a ha).trans_le ub),
      Nat.testBit_lt_two_pow ((small b hb).trans_le ub)]

private theorem requires_clash {R : Book} {B : List ℕ} {G : Labels} {H : ℕ}
    (hs : shape (bSys B) G) (hc : certifies R B H) (hn : ¬ bSol (bSys B) G) :
    ∃ g ∈ G.filter (fun g => 2 ≤ g.card), ∀ i, known R B g i → H.testBit i = true := by
  obtain ⟨c,pr,on,ok⟩ := hc
  have conflict : ¬ (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → c e ≠ c b) :=
    fun clean => hn ⟨c,pr,on,clean⟩
  push Not at conflict
  obtain ⟨g,hg,e,eg,f,fg,ne,eq⟩ := conflict
  have sub := hs.2.2.2.1 g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub eg))
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub fg))
  refine ⟨g,mem_filter.mpr ⟨hg,one_lt_card.mpr ⟨_,eg,_,fg,ne⟩⟩,?_⟩
  intro i gi
  by_cases hp : H.testBit i = false
  · exact (ok i gi.1 hp a ha b hb ((gi.2.2.1 a ha).mpr eg) ((gi.2.2.1 b hb).mpr fg)
      ne eq).elim
  · simpa using hp

private theorem init_blocked {R : Book} {B S : List ℕ} {G : Labels} {r i z : ℕ}
    (inj : Set.InjOn bMask {a | a ∈ B}) (dis : apart G) (bad : noPaint R B G)
    (state : ready R B G G 0 (canPay R r) 4)
    (hS : bSys S ∈ G) (test : initCheck R B S i z = true)
    (eq : r = (bSys S).card) : False := by
  simp only [initCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,bne_iff_ne] at test
  obtain ⟨⟨⟨⟨_,nd⟩,sub⟩,ok⟩,pass⟩ := test
  have link := locate_start inj ok sub nd
  have len : (bSys S).card = S.length := by
    rw [bSys,List.toFinset_card_of_nodup, List.length_map]
    exact nd.map_on (fun _ a _ b => inj (sub _ a) (sub _ b))
  have next := choose_index dis state hS link
  rw [eq,len] at next
  simp only [Nat.zero_or] at next
  exact pass (reject_seek dis bad _ _ _ _ _ z next)

private theorem solved_board {B : List ℕ} {R : Book} {L : List ℕ} {roots : List (ℕ × ℕ)}
    (h : checkBoard B R L roots = true) : bGoal B := by
  simp only [checkBoard,rowsCheck,paintAll,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨pos,nd⟩,small⟩,rows⟩,⟨len,paints⟩⟩,root⟩ := h
  have inj := maskInj small
  intro G hs hr
  by_contra hn
  let K := G.filter (fun g => 2 ≤ g.card)
  have sub : K ⊆ G := filter_subset _ _
  have bad : noPaint R B K := by
    intro i hi
    have li : i < L.length := by omega
    have hi' : (L[i],i) ∈ L.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem li)
    exact requires_clash hs (palette_valid nd inj (paints _ hi')) hn
  obtain ⟨mem,thin,disG,total⟩ := hs.2.2.2
  have dis : apart K := fun g hg b hb => disG g (sub hg) b (sub hb)
  have budget : K.card ≤ 4 := (card_le_card sub).trans total
  have prepared (f : ℕ) (permit : ∀ g ∈ K, ∀ i, known R B g i → f.testBit i = true) :
      ready R B K K 0 f 4 := by
    refine ⟨Subset.refl _,budget,fun _ hg no => (no hg).elim,?_⟩
    intro g hg
    obtain ⟨i,gi⟩ := locate_row small inj rows (mem g (sub hg)) (thin g (sub hg))
      (mem_filter.mp hg).2
    exact ⟨i,gi,permit g hg i gi⟩
  rcases hr with empty | trivial | ⟨S,hsS,memb,card⟩
  · have state := prepared (low R.width)
      (fun g _ i gi => by simp [low,Nat.testBit_two_pow_sub_one,gi.1])
    simp only [rootCheck,empty,List.isEmpty,if_true,bne_iff_ne] at root
    exact root (reject_seek dis bad _ _ _ _ _ _ state)
  · obtain ⟨g,hg,_⟩ := bad 0 pos
    exact (trivial g (sub hg)).not_gt (mem_filter.mp hg).2
  · have state := prepared (canPay R (bSys S).card) (fun g hg i gi =>
      price_available gi.1 (gi.2.1.trans_le (card g (sub hg))))
    have nonempty : (bStarts B).isEmpty = false := by
      exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hsS)
    simp only [rootCheck,nonempty,Bool.false_eq_true,if_false,List.all_eq_true,
      List.any_eq_true] at root
    obtain ⟨⟨i,z⟩,_,hz⟩ := root S hsS
    obtain ⟨g,hg,_⟩ := bad 0 pos
    have lg : 2 ≤ (bSys S).card := le_trans (mem_filter.mp hg).2 (card g (sub hg))
    exact init_blocked inj dis bad state (mem_filter.mpr ⟨memb,lg⟩) hz rfl

private def oBoard (T : Small) : Board :=
  ((univ : Small).powersetCard 2).filter (fun s => ¬s ⊆ T) ∪
    (if T = ∅ then ∅ else {T})

private def oRows (B : List ℕ) : List (List ℕ) :=
  (B.sublistsLen 2 ++ B.sublistsLen 3).filter fun xs =>
    decide (xs.Pairwise fun x y => (x &&& y) % 128 = 0)

private def oPt (p : ℕ) (i : Fin 7) : Fin 7 :=
  ⟨(p / (7^i.val)) % 7, Nat.mod_lt _ (by decide)⟩

private def oMove (p a : ℕ) : ℕ :=
  (bSel a).foldr (fun i s => 2^(oPt p i).val ||| s) 0

private def oTest (B : List ℕ) (t : ℕ) (l : List ℕ) (p : ℕ) : Bool :=
  decide (((List.finRange 7).map (oPt p)).Nodup) &&
    (oMove p t == t) && (bStarts B).contains (l.map (oMove p))

private def oAudit (B : List ℕ) (t : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l::ls, p::ps => oTest B t l p && oAudit B t ls ps
  | _, _ => false

private def oConf (B : List ℕ) (t : ℕ) (Z : List ℕ) : Bool :=
  decide (bSys B = oBoard (bMask t)) && decide (B.map bMask).Nodup &&
    oAudit B t (oRows B) Z

private def oB21 : List ℕ := [3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]
private def oZ21 : List ℕ :=
  [173205,374889,389295,174969,183201,226419,376653,384885,730629,391059,456915,759441,
   401349,458973,761499,175179,183411,226629,184293,227511,231627,376863,385095,730839,
   385977,731721,735837,391269,457125,759651,458007,760533,793461,401559,459183,761709,
   466239,768765,797577,402735,460359,762885,466533,769059,797871,175203,183435,226653,
   184317,227535,231651,184401,227619,231735,232029,376887,385119,730863,386001,731745,
   735861,386085,731829,735945,736239,391293,457149,759675,458031,760557,793485,458115,
   760641,793569,793863,401583,459207,761733,466263,768789,797601,466347,768873,797685,
   800037,402759,460383,762909,466557,769083,797895,467229,769755,798567,800625,402885,
   460509,763035,466683,769209,798021,467271,769797,798609,800667,181551,210363,212421,
   383235,613731,615789,440859,642543,659007,447033,648717,663123,447327,649011,663417,
   181587,210399,212457,181755,182343,184401,210567,211155,227619,212625,217329,231735,
   213507,217623,232029,383271,613767,615825,383439,384027,386085,613935,614523,731829,
   615993,620697,735945,616875,620991,736239,440895,642579,659043,441063,441651,458115,
   642747,643335,760641,659211,692727,793569,660093,693021,793863,447069,648753,663159,
   447237,451941,466347,648921,653625,768873,663327,696843,797685,670383,699195,800037,
   447363,649047,663453,448707,452823,467229,650391,654507,769755,664797,697725,798567,
   670971,699783,800625,447573,649257,663663,448749,452865,467271,650433,654549,769797,
   664839,697767,798609,671013,699825,800667]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem oCheck21 : oConf oB21 0 oZ21 = true := by decide +kernel

private abbrev oAction (p : Equiv.Perm (Fin 7)) (D : Board) :=
  D.image (Finset.map p.toEmbedding)

private theorem oShape (p : Equiv.Perm (Fin 7)) {D : Board} {G : Labels}
    (h : shape D G) : shape (oAction p D) (G.image (oAction p)) := by
  obtain ⟨size,line,cover,sub,within,apart,cap⟩ := h
  have inj := Finset.map_injective p.toEmbedding
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    simpa using size b hb
  · intro e he b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact line x hx y hy (fun eq => ne (by rw [eq]))
  · intro i j ne
    obtain ⟨e,he,hi,hj⟩ := cover (p.symm i) (p.symm j) (p.symm.injective.ne ne)
    exact ⟨_,mem_image_of_mem _ he,
      mem_map.mpr ⟨_,hi,p.apply_symm_apply i⟩,
      mem_map.mpr ⟨_,hj,p.apply_symm_apply j⟩⟩
  · intro g hg
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    exact image_mono _ (sub b hb)
  · intro g hg e he b hb ne
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (disjoint_map _).mpr (within k hk x hx y hy (fun eq => ne (by rw [eq])))
  · intro g hg k hk ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact (disjoint_image inj).mpr (apart x hx y hy (fun eq => ne (by rw [eq])))
  · exact card_image_le.trans cap

private theorem oBack (p : Equiv.Perm (Fin 7)) {D : Board} {G : Labels}
    (h : bSol (oAction p D) (G.image (oAction p))) : bSol D G := by
  obtain ⟨c,ok,sur,unique⟩ := h
  have inj := Finset.map_injective p.toEmbedding
  refine ⟨fun e => c (e.map p.toEmbedding),?_,?_,?_⟩
  · intro e he b hb ne meet
    apply ok _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hb) (inj.ne ne)
    obtain ⟨v,hv⟩ := meet
    rw [← map_inter]
    exact ⟨_,mem_map_of_mem _ hv⟩
  · intro i
    obtain ⟨e,he,hi⟩ := sur i
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact ⟨b,hb,hi⟩
  · intro g hg e he b hb ne
    exact unique _ (mem_image_of_mem _ hg) _ (mem_image_of_mem _ he)
      _ (mem_image_of_mem _ hb) (inj.ne ne)
private theorem oBit {i : Fin 7} {a : ℕ} : i ∈ bMask a ↔ a.testBit i.val = true := by
  simp [bMask,bSel]

private theorem oApart {a b : ℕ} (h : Disjoint (bMask a) (bMask b)) :
    (a &&& b) % 128 = 0 := by
  change (a &&& b) % (2^7) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_and]
  by_cases hi : i < 7
  · by_cases ha : a.testBit i = true
    · have hb : b.testBit i ≠ true := fun e =>
        disjoint_left.mp h ((oBit (i:=⟨i,hi⟩)).mpr ha) ((oBit (i:=⟨i,hi⟩)).mpr e)
      simp [hi,ha,Bool.eq_false_iff.mpr hb]
    · simp [Bool.eq_false_iff.mpr ha]
  · simp [hi]

private theorem oChoose {B : List ℕ} {g : Board} (nodup : (B.map bMask).Nodup)
    (hg : g ⊆ bSys B) (large : 2 ≤ g.card)
    (size : ∀ e ∈ g, 2 ≤ e.card)
    (apart : ∀ e ∈ g, ∀ f ∈ g, e ≠ f → Disjoint e f) :
    ∃ l ∈ oRows B, bSys l = g := by
  let l := B.filter fun x => decide (bMask x ∈ g)
  have sub : List.Sublist l B := List.filter_sublist
  have nd : (l.map bMask).Nodup := nodup.sublist (sub.map _)
  have good : ∀ x ∈ l, bMask x ∈ g :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have found : bSys l = g := by
    ext s
    constructor
    · intro hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact good _ hx
    · intro hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hg hs))
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true hs⟩,rfl⟩)
  have len : g.card = l.length := by
    rw [← found,bSys,List.toFinset_card_of_nodup nd,List.length_map]
  have upper : g.card * 2 ≤ 7 := by
    have pw : (↑g : Set Small).PairwiseDisjoint id := fun a ha b hb h => apart a ha b hb h
    calc
      _ = ∑ _e ∈ g, (2:ℕ) := by simp
      _ ≤ ∑ e ∈ g, (id e).card := sum_le_sum size
      _ = (g.biUnion id).card := (card_biUnion pw).symm
      _ ≤ 7 := by simpa using card_le_univ (g.biUnion id)
  refine ⟨l,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,found⟩
  · rw [List.mem_append,List.mem_sublistsLen,List.mem_sublistsLen]
    rcases (show l.length = 2 ∨ l.length = 3 by omega) with h|h
    · exact Or.inl ⟨sub,h⟩
    · exact Or.inr ⟨sub,h⟩
  · refine (List.Nodup.of_map _ nd).pairwise_of_forall_ne ?_
    intro a ha b hb ne
    exact oApart (apart _ (good _ ha) _ (good _ hb)
      (fun eq => ne (List.inj_on_of_nodup_map nd ha hb eq)))

private theorem oFixed {T : Small} (p : Equiv.Perm (Fin 7))
    (ht : T.map p.toEmbedding = T) :
    oAction p (oBoard T) = oBoard T := by
  have inj := map_injective p.toEmbedding
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    rcases mem_union.mp hs with pair|triple
    · obtain ⟨two,no⟩ := mem_filter.mp pair
      refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨?_,?_⟩))
      · exact mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_map]; exact (mem_powersetCard.mp two).2⟩
      · exact fun sub => no (map_subset_map.mp (by rwa [ht] : s.map p.toEmbedding ⊆ T.map p.toEmbedding))
    · apply mem_union.mpr
      right
      split at triple
      · simp at triple
      · rename_i ne
        rw [if_neg ne,mem_singleton.mp triple,ht]
        exact mem_singleton_self _
  · unfold oAction
    exact (card_image_of_injective _ inj).symm.le

private theorem oFind {B : List ℕ} {t : ℕ} {l : List ℕ} {X : List (List ℕ)}
    {Z : List ℕ} (good : oAudit B t X Z) (hl : l ∈ X) :
    ∃ p, oTest B t l p := by
  induction X generalizing Z with
  | nil => simp at hl
  | cons y ys ih =>
    cases Z with
    | nil => simp [oAudit] at good
    | cons p ps =>
      simp only [oAudit,Bool.and_eq_true] at good
      obtain ⟨check,tail⟩ := good
      rcases List.mem_cons.mp hl with eq|hl
      · exact ⟨p,eq.symm ▸ check⟩
      · exact ih tail hl

private theorem oMoveBit (p a : ℕ) (i : Fin 7) :
    (oMove p a).testBit i.val ↔ ∃ j ∈ bSel a, oPt p j = i := by
  unfold oMove
  generalize bSel a = S
  induction S with
  | nil => simp
  | cons j S ih =>
    have hbit : ((2:ℕ)^(oPt p j).val).testBit i.val = true ↔ oPt p j = i := by
      simp [Nat.testBit_two_pow, Fin.ext_iff]
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, hbit, List.mem_cons]
    constructor
    · rintro (h | ⟨k,hk,he⟩)
      · exact ⟨j,Or.inl rfl,h⟩
      · exact ⟨k,Or.inr hk,he⟩
    · rintro ⟨k,rfl|hk,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k,hk,he⟩

private theorem oUse {B : List ℕ} {t p : ℕ} {l : List ℕ}
    (ht : bSys B = oBoard (bMask t)) (h : oTest B t l p) :
    ∃ (π : Equiv.Perm (Fin 7)) (S : List ℕ), S ∈ bStarts B ∧
      oAction π (bSys B) = bSys B ∧ oAction π (bSys l) = bSys S := by
  unfold oTest at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨nd,fixT⟩,mem⟩ := h
  have inj : Function.Injective (oPt p) :=
    fun _ _ h => List.inj_on_of_nodup_map nd (by simp) (by simp) h
  let π := Equiv.ofBijective (oPt p) (Finite.injective_iff_bijective.mp inj)
  have moved (n : ℕ) : bMask (oMove p n) = (bMask n).map π.toEmbedding := by
    ext i
    rw [oBit,oMoveBit,Finset.mem_map]
    simp only [bMask,List.mem_toFinset]
    rfl
  refine ⟨π,_,mem,?_,?_⟩
  · rw [ht]
    apply oFixed
    rw [← moved,fixT]
  · ext e
    simp only [oAction,Finset.mem_image,bSys,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨x,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,moved a⟩
    · rintro ⟨x,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,(moved a).symm⟩

private theorem oFocused {B : List ℕ} {G : Labels} {t : ℕ} {Z : List ℕ}
    (check : oConf B t Z) (goal : bGoal B) (good : shape (bSys B) G) :
    bSol (bSys B) G := by
  by_cases trivial : ∀ g ∈ G, g.card ≤ 1
  · exact goal G good (Or.inr (Or.inl trivial))
  push Not at trivial
  obtain ⟨g0,h0,lo⟩ := trivial
  obtain ⟨g,hg,largest⟩ := Finset.exists_max_image G Finset.card ⟨g0,h0⟩
  have large := lo.trans_le (largest _ h0)
  unfold oConf at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨ht,nd⟩,acc⟩ := check
  have old := good
  obtain ⟨size,_,_,sub,apart,_⟩ := old
  have two (e : Small) (he : e ∈ g) : 2 ≤ e.card := by
    have := size e (sub g hg he)
    omega
  obtain ⟨l,hl,eq⟩ := oChoose nd (sub g hg) large two (apart g hg)
  obtain ⟨p,hp⟩ := oFind acc hl
  obtain ⟨π,S,hs,aut,rep⟩ := oUse ht hp
  rw [eq] at rep
  have hnew := oShape π good
  rw [aut] at hnew
  refine oBack π ?_
  rw [aut]
  refine goal _ hnew (Or.inr (Or.inr ⟨S,hs,mem_image.mpr ⟨g,hg,rep⟩,?_⟩))
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  rw [← rep]
  unfold oAction
  rw [card_image_of_injective _ (map_injective _),card_image_of_injective _ (map_injective _)]
  exact largest x hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board21 : bGoal oB21 := by
  have h : checkBoard oB21 ⟨0xd2,0x880202440101220080910040400000000000080c0602000012040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100808480404240202100000008802020000002110801010020420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011003008801800000020101090080840000000c000844200048100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0000000004400c022006011003000000000060301800003800000000000000000000000000000000000000000000000000000000000001e00000f000007800003c00000000000000000ff800000000000000000000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200082900041480020a00000000000004401010a050000080c009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010c010086000000040010500000008040423000028002108120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000080430040218000000008801800180c0000c01c00000000000000000000000000000000000000000000000000000000000001e00000f0000078000000000001e000000001ff0000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223000111800000000000002000829000414c000000140a0124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000000088c000000002010c0100860006000060300e00000000000000000000000000000000000000000000000000000000000001e00000f0000000000003c00001e00000003fe000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000044600022300011180000030180c0700000000000000000000000000000000000000000000000000000000000001e0000000000007800003c00001e0000007fc00000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000007800003c00001e00000ff80000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffc0010520008280111800088c011446042814c060303c027fffffe80404240202100446008a23020111802110b0181c07042ffffff91004048802024511810088c000446020301c0e0301c813fffffe0000000000000044600022300011180000030180c07000ffffff84021800223010004140804302412188c1800a180c4384bfffffe0880180088c020101092090c41008600c6008462300e81ffffff91004048a23024401010804300402182038180980c07813fffffe0000000088c000000002010c0100860006000060300e00ffffff80446002010c010086080020a4221073006030050380793fffffe08801808043024121890080840880180c180c4420c05c1ffffffa0101092090c4100860220080822006084623040430870bfffffe000000080430040218000000008801800180c0000c01c0ffffff804460011003008801884420e400105300180c0702804f3fffffe10086004400c422107011003080404230060381821083affffffc00105211083808801804400c1100404281c0c0620300e7fffffe00000004400c0220060110030000000000603018000038ffffff914460488020244010180020a4001053030180850284c93fffffe0111800000000000002000829000414c000000140a0124ffffffa412189008085000414220080a010108c4420a40484a14bfffffe1008600000004001050000000804042300002800210812ffffffc221072000828804042402021110040438142110a031227fffffe08801800000020101090080840000000c0008442000481ffffffc0010520008280000000000001100404281400002030027fffffe8040424020210000000880202000000211080101002042ffffff91004048802024401010000000000002030180800004812000829ffffff80020a07800003c00005e01010a7fc000080c0094020217fffffd0080841e00002f0080878000085ff00404008108880203ffffff22008097804043c00001e000080ffe02000012040000007fffffc0000001e00000f0000078000001ff000000000002010c1ffffff0f0000400105003c00081e04230003fe0021081204400c7fffffc3c000080404240f02100780003000ff908001204880203ffffff2f0080910040403c00001e00080c07fe000012040000007fffffc3c000000000000f00000780000000ff800000000022301ffffff00f0000078002000829001e14c000001ff0a012404400c7fffffc03c00081e04240202100078003000217fc001205008085ffffff40f0210078000880202001e002110801ff0020420000007fffffc03c00001e00000000000078000000007fc000000022301ffffff000f000007802003c29000414c00000014ff81240804307fffffc003c01001e14000f002010108c0000a003fe204a000829ffffff800f0a0007800003c004401010a0500000ffc0090000007fffffc003c00001e00000f000000000000000003fe00008a2303ffffff2200809100406000829000414c0c0602140a13240088c07fffffc00000000000080020a40010530000000502804912090c5ffffff40202140010508802028040423110829012128520804307fffffc0000010004140000002010108c0000a00084204a110839ffffff80020a20101090080844401010e050844280c48904400c7fffffc0000008040424020210000000300021108001206000829ffffff80020a00000000000004401010a050000080c0094020217fffffd0080840000002200808000000844200404008108880203ffffff220080910040400000000000080c06020000120480020a4001053ffffffe00000f000007900407fe1400002030025008084804042fffffff800003c80203e00000ff90801010020422200809100407ffffffe40101f000007800003ff0180800004810000000000000fffffff800003c00001e00000ff800000000000000f0000780003fffffe10086000f00002780600060ff800300700003c001e0000ffffff822006013c03001e00000063fe180000382200809780407fffffe44010100f00000780020301ff8000048100000001e0000ffffff800000003c00001e00000003fe000000000f00000078003fffffe01e00008043004079800180007fcc03800003c0001e000ffffff8278060110030001e000006031ff000038402021207810bfffffe01e00022008080078008442007fc00810800000001e000ffffff8078000000000001e000000001ff0000000f00000007803fffffe001e00080f300402180018000183fe380003c000001e00ffffff8407980003c0008801800180c000ff81c080020a4007853fffffe001e00000f001100404281400003ff0024000000001e00ffffff8007800003c00000000000000000ff80002f00809100407fffffe4401010804300402182038180980c078103c0000000000ffffff80000002010c0100860006000060300e0040f021201010bfffffe100860220080822006084623040430870803c000000000ffffff840218000000008801800180c0000c01c0800f0a4001053fffffe08801804400c1100404281c0c0620300e4003c00000000ffffff822006011003000000000060301800003880020a4001053fffffe0000000000001100404281400002030025008084804042ffffff80000008802020000002110801010020422200809100407fffffe44010100000000000020301808000048102010c0100860f000007ffffffc00001e04042ff800280021081204400c0220063c00001fffffff020217800003fe0021108001204880202440101f20080fffffffc00001e00000ffc0602000012040000000000003c00001fffffff000007800003fe000000000000003c001e000000804307fffffc3c00001e8018007fcc0000c01c0000f007800000110031ffffff0f400c078000001ff0c0600000e0880203e40101220080ffffffc3c00001e000080ffe02000012040000007800000000001ffffff0f0000078000001ff00000000003c0000001e00000f0007fffffc022300011f800000301ffc07000000f00007800013c031ffffff04400c000780000180c7fc0000e011003009e01800f0007fffffd008084001e000c00085ff000481000000007800003c001ffffff00000000078000000007fc000003c00000001e00000f007fffffc023f00011180000030180fff00000f0000007800203cc1ffffff000f000220060006030003fe07002010c0101e60000f007fffffc003c00804042300002800ff88120000000007800003c01ffffff000f000000000000000003fe0003c80202440101220080ffffffc02230001118080c070380c07204f000000000000000001ffffff0088c000446000000c060301c00013c0300880180804307fffffd0080840880180c180c4420c05c100f00000000002010c1ffffff0000000220060006030000300700203cc010086004400c7fffffc11003080404230060381821083a000f000000000110031ffffff04400c000000000180c0600000e02010c01008600000007fffffc00000080404230000280021081204400c0220060000001ffffff4020210000000300021108001204880202440101220080ffffffc00000000000080c0602000012040088c00044603c00001e00000fffffff801053fe0000050280490110030088018f00000781010bffffffe00000ff8008442000481402021201010bc08085e00000fffffff800003fe4200404008108000000000000f000007800003ffffffe00000ff80000000000000f000078000000223001e0000ffffff878218001ff00180c03800003c01e0000004400c07a0063fffffe1e0000007fc301800003840202178101090080841e0000ffffff878000085ff00404008108000001e000000000000780003fffffe1e0000007fc0000000000f0000007800003c0000011180ffffff807c6000000ffe0301c000003c001e00000f400c0220063fffffe01e00000063fe1800003804400c07a00603c0000804042ffffff80780003000ff9080012040000001e00000f00000000003fffffe01e00000003fe00000000f000000007800003c00011f80ffffff80446000000c0603ffc0003c0000001e00008fc00007803fffffe100860006000060ff8e000088c00047e00003c00001e00ffffffc001053000000053fe0490000000001e00000f000007803fffffe000000000000000ff8000f020212010109008084011180ffffff80446008442c060701c10bc000000000000000000044603fffffe011180000030180c070000f400c0220060022300804042ffffff8402180318021188c03a043c00000000000088c00000003fffffe100860006000060300e00008fc00044600110030088018ffffffc00105300180c0702804f0003c0000000004400c0220063fffffe0000000006030180000380088c00044600000000000000ffffffc001053000000050280490110030088018000000201010bfffffe0000000c00084420004814020212010109008084000000ffffff8000000844200404008108022300011180f000007800003c00829ffffffff80000140a01240804300402183c00001e00414f000007fffffffe000a00084204a000829000414f0020a7800003c00001ffffffff850000080c0090000000000003c00001e00000f000007fffffffe00000000000003c0001e000000088c007800003c10c1ffffff007fc0060300e0000f00078000002010c01e08600f00007fffffc01ff30000300702000829e0041480020a07800003c0001ffffff0a7fc000080c00900000078000000000001e00000f00007fffffc01ff00000000003c000001e00000f0000004460003e301ffffff00003ff80c0700000f00007800003c10c010086000f0007fffffc0060ff8003007002010c01e08600f0000400105003c001ffffff30003fe0021081200000007800003c000000000000f0007fffffc0000ff800000003c0000001e00000f000007c600022301ffffff0000301ffc070000f0000007800003e30001e0000804307fffffc0180007fcc0380002230001f18000f0000078002000829ffffffc000001ff0a0124000000007800003c00001e0000000007fffffc0000007fc000003c0082900041480020a0044600022301ffffff0a0530180c0f009f0000000000000000000111800088c07fffffc0000c060301c0003c10c01008600088c040010502010c1ffffff306002860310e120f000000000000223000000000804307fffffc018000180c0380003e3000111800804300402182000829ffffffc0180c0140e01e400f00000000002010c01008600000007fffffc0060300003007000223000111800000000000002000829ffffffc000000140a012408043004021800000010004140000007fffffcc0000a00084204a00082900041480020a0000000000001ffffff0a050000080c0092288c09144607c80203e40101f0020a7801053ff0180850284c90022300011180f000007800003c00829e00414ff80000140a0124482431241218bc08085e00414f20080f81010bfe420a40484a1482010c0100860f000007801053c00001e04042ff800280021081284420e4221073c00829e04042f020217900407fe142110a031224110030088018f00000781010bc08085e00000ff800844200048180020a4001053c00829e00000f000007900407fe1400002030025008084804042f020217800003c80203e00000ff90801010020422200809100407c80203e40101f000007800003ff0180800004810bc0203e401012288c097804043c10c01e086080ffe0260301e040f000078000000223001e00000f0430078218001ff00180c0380103c085e040424824310782180bc02021e8018217fcc1010c21c200f00078000002010c01e08600f000007a006001ff30000300702003c29e0041484420e07a00603d00305e01010a7fc301880c039000f0078000001100301e80180f400c078000001ff0c0600000e2000829e0041480020a07800003c00005e01010a7fc000080c00940202178101090080841e00002f0080878000085ff00404008108880203e4010122008097804043c00001e000080ffe0200001204f200809780404bc020245118100f8c0007c6020301ffe0301c813c000001e00000f0000004460003e30001f18000003ff80c0700004f00c07a00603c10c090486240f02102780603060ff90830170403c0001e00000f0430040218003c00009e01800183fe000c01c0080f3007821803d003108841c04f00c2078108c018ff8608420e8003c001e00000f400c022006013c03001e00000063fe1800003808043007821803c000100041400f0002078108c000ff8008420481100301e80180f0000201010903c08401e0000c003fe420004812200809780404bc020244010100f00000780020301ff800004813c0808481e04240f021007c6008a2302011f802110b01ffc07042f00000007800003c00001f1800088c00047e000000c07ff01c0003d003009e01800f8c020781092090c4101e600c60085ff300e810f0000007800003e30001e00008043004079800180007fcc03800023f0001f18004f00c0278062110839001e14c006031ff0a013c000f00007800013c03009e01804400c000780000180c7fc0000e002230001f18000f0000078002000829001e14c000001ff0a012404400c027806003c00081e04240202100078003000217fc00120500808481e04240f0210078000880202001e002110801ff002042f0020a4007852003c28011f80008fc011446042814c0603ffc027c00000001e00000f000047e00023f00011180000030180fff0000f04300407980023f01001e14080f302412188c1800a183fe38483c0000001e00008fc00007800203cc0100860006000060ff8e0000f8c00047e00203cc0101e60800f0a4221073006030053fe079003c000001e00080f300407980003c0008801800180c000ff81c00088c00047e00003c00001e00800f0a4001053000000053fe04902010c0101e60000f004007850003c00804042300002800ff881280020a4007852003c28001e00000f001100404281400003ff0027c0082900041480020a00446000223004511810a0530180c0f009f0202120101090080840111802288c080446008442c060701c10bc80202440101220080914460402230001118080c070380c072040f043004021800223010004140804302412188c1800a180c438483d00300880180088c020101092090c41008600c6008462300e812f008091004048a23024401010804300402182038180980c0781003e300011180080430040218200082908841cc0180c0140e01e404f00c02200602010c0904862402021022006030603110830170503c084804042482431040218088020208801821188c1010c21c2008fc0004460011003008801884420e400105300180c0702804f0203cc010086004400c422107011003080404230060381821083a800f0a400105211083808801804400c1100404281c0c0620300e48a23024511812200809100406000829000414c0c0602140a13244824312412189008085000414220080a010108c4420a40484a14a11083908841c80020a20101090080844401010e050844280c489,0x44455e2222af1111578888abc44455e2222af57abd5eaf57ffff,0x9a,0xf2c3017e00632190c45e910100afc8790150429412107380218208bc289f80182288e8fc050500abf01881e14305c88414c0024824f8c060278503f08314551812f40a0f812148c0428c18a225400a0bcc1049e144a2631207854a3e10c1f10414c070322428090504c0f307911050bc9202111e70c824b17905053001488f04309041033f01ec0901f8820a41079508aa322509e600a404c5702120a00f40ac5144705213cc109e81820f8e037c0406c414c01603010193d0231101f602f443012790628a23835e8101c0850c158212404408fc87d0044603f300941e606288c8b07a10839010a5c03080841be0305e4860c0f0a10147f02312839f441010a604a911c002a02f088884179c303c2849e0c60c4c20e127c6003960c0444840884bd0a031e1860f020a9265218a903c28055f8021470a9800a028848a43917805461bc030819f804f0c305621070b9808086320040c0abf0049e818c824b1411785023e321f501010a707005221026020cfc005179830bc084904d620f84387d404042980e0c4484428193c084151e60f2022a07a14613290c5411e140a16302542114404f480c4447980bd10c1e485012288e897a14060214305708490803c98c089f018a4422e7d104060a3c2809f1c0809cb00422a08484ca4317805150bd1031e509014866310147e4282140c70038140823e3205e4111c2f0212247e013d2030d048720e0620301e80901af2080a7a406013c2b1f08414822f0a3344604c1622106229090020bce041f190c82c313780445223cc041f5800e5072014300051822f0a27c21808a23a2911f80f22821421785031720a05300092113d031111f8024f8c079005448b2b025e490180850b9600a20902f402c255218bc81828181f600fc02c5047850a818c095030500893e031111e14f062211164704bc10e091e44221602a81c8090a00f46304147e01bc0222994862f602808147f00841ca0e00a822209a2383e00554484f30427a061a290c485f180b105300580c0406088f38217814abc8202811f904f0c305621070398088c0720044520b0e509845cf2488097a2180223ce009f580a8983001c3000234f04b007a1462813c2859e018a2a8c0c7a016302602146282a0108b2b03101f6040f8c8261318bda020205f980a1073806021008c8cf00c217a108bca2021e8458f4060a51447070018a0c06c5220013ca3091e142a4620e1047f023c30c191e042c0e40a901c0008c44f20c1792406198839011e548f04b07c050530190a0e048482210bc8851f08602288e8fa14109123f01045e140c5702814c0024808cfc07b01407203c2805f1c0f22088a4361888501316428222803f00b1905862f24480927a06003eb805f0111a085300580e050220afc0037a0632890c5005f140f84387d4040429c0c0948844182023ca85e805840f8c8578440482bf01888c1c314448460c8010a68f0217a0305013e0b0459581c0f42179011530054a1060c461013d10c1e451018f600c255218a013e29e411410a404b1812a288044f0a1780345093c0b1409e14c8a431417c6030254c0160841110be120309f018f024a1423307083eb005f01112145320420e03106826310147f021b08389e0960f0a2210647980b070c09802840299a2303e045140f640c44479812192c5e45042b005031c10c24040cf08c51466053d203001f5c0f24480978450684142c600c4221183d08419e418840f2a11546463d10c1f04414c07023842809050844a2e24521cbe90202419f800f0c380679062a3803007300008c22bf01881e14f202a0947c6010bc0a4985862809888590a08860048fe07901151bc1203111e606824392147e00c41480f403010883d12c04d1581c80f0a07e0163d88202019fc0a1060c580a088844f480c1447983e108285e85012288e892790602901305708490811bc031015f8026a8c0f84115013ca30de110130450b1810a2280048fe0643218bca1202505e6000f8e817c24068214c01c830108893c0b0944c62828f0a07a0563d20829111e60e006382608090822f4880fc41053c1828490d862208fc8217910885142a073000a812192c44d11c1f8820a07a416012bf00509e60aa060c460c0008620fac047b006103e0a54d11810c2f307910148c01ca1404e0442320b0c41e8458f28280978618211a838181f60a09808470c0c0222f420c217c602191839101f602f80a0f851108c052c095030502013c2b04515c1c08f0a47a016093e300911e60b1063806080808682f8c01607983c182840de41868f0211544644858121062a50c0183e084191e60f0422a116560523c0a45e0c600a702841c21106024f40c7c05053d280844511d1a04f0a05179808414ae18028424123c0a405f190af00a0a247e013d2030d04c620e1620214e0084124f40c4147e010be30108855cf2828097c24048414e89802842410bc8851e18602288e8fa5010b103c28055f800c57029800a02484866314047f03ca0222d8486204fac00547982821ce0180280228123f81401e544f063057c0405a090e4819f8031404c1d08084220f8438217814abc8202891f804f480c5221170381880c07a0240483f3000de418c20f0a4231473ea02021f0870216032242889110486631027c702b10839e4114108afc007a318283903105300022893d03105f180f228214221570a23cc05f050121053a2143010900cf80c7941051bd0202019fc0f20888a5131888414a087380228013e0b0954862af40808067f003c30e1f405012a602821cc000a2af00a087a416113c2311e8860a02f0a3344604c5602106229080a3f0030de110106f40c7823050bc0a82c511913010a02588e450042f2211447e02110ab885f180f82221247c10831d10a60028092093e03085e842f2220a4007d523308385f08600a60383112110a00fc20c7d0440711183805f980f202a0a07c14885110a7003814208aa322101f70c8643122790613e10c051f1808e70300182100450f448c6078508bc90c148941c808fe057a04070214385070010503d1231005f1460f221562107203e3811f8018c098321418084140cf80c37c0407c90828019fc02f0888b4131882842a087380228123c885e50901844a2e791110903f301011e540c5470014310848448fc04792180a0bcc1e509014824b9179440602140a7443090803d12c1005f1460f221361218a3f003101f1c0c08638101a08884448fc01427983e208285e45012288e8927a0602901305c88490813098c45e814186c20e0796182023f81e80c14e01c20262c0040a0a4f302247e02aa230201f1d02f2280f924404294239600280a40293cc1405e1440f2a125121cbe2082911f180c0607a101808290c8a43107a416083f301ec09010f620c114664682182118239040893c831e4484286c20e4007d53ca0829111e60c014b82602110880fc40c607c10bc89203488c1c00fae017c04460214c85043814413e10c00df018af048087b20609a2b03e401510a06203422e2900c824b107a0560a13cc049e8188f24305544607838021062310019203ce148c41c0f2c3017c0446203ec1e09414c8404e181302011480fb0115560620bc29e140524f04b0067c062318038606028050833f0085e442822f0a64125883e10e1f140423060383118090a00fc40c7d01407103c2805f190f240a0c23507085010e702221440213ec0cd118188f8c00047f40bca203e489018a108e460c0009424f40c441785113c8844511d18f44307c110530180ae40602424003f320de0111828fc06261071bc1202411f900e10a23803801114c0f30179140608bc281f0870c824b17a05053006088f060290403d1231801f142f06305261072bc0283019f80c0908e1c080841424f40c79410510a3f0108855cf28480c1478508414e8850c04240293cc1e904146a88c08047f43c8a203049e1421450e414c002900c8f30781505183d085e4091148a631017c6420214c8504381441bc22031f0860084fb078321098a23225e45010c450291c0c222048f0a1514660413e0b1e0c44240fcc017c05063054c0060c421123d8030de110106f02c7c21052083ca8cd11813018a02588a4440228ae08278563111839105e602f8430247c602c590c0108300039223f0109e8182f0c3079114048a33225e814180850c1523128200c0fb0207950a80bc285e0870c8a431427c6030260c8506021050be02221e4870c0f0a12247e013d203148c41c0e4602901c8030148f8217941050bd0282819f80f0282925131883054808738021812192c5e005542fc00c341618a033f01141e60e0850b060c00086484f304117850bc8a02914872f8028a47861830180a8e0602824033e030c1e842f02a0a178150613183841f1c00a40781113108a08f480c2179108bc8a031e1860844a2e7a10508c06080d470310813c30c11f8018284f3079224048aa3225e054180850851c2c282002cfc02607982aa230201f5c02f2088f924404294231640840a8183d085051f8002f8e06221473c288845f09010c15322600a10500f8438791014abd020289f018428fc05221170384280863a024070bc0845e186004f0ac793010b203c285551810c70428188a42402f4880fa1110a203e29e1045486620e2067e00c14231642020a81023f21e4091188f8c061078518a232249e8180e404c1702120214c24b11164707e20828095f800f482c127a062a8183018b00101803e3a0944872af8080a7a4061123f00501e702e0620260c8010320afc02783182023ca8d51181f22029061798030628a1c20241801bc0b0d05862f0428a0378162223c2851f1802a60780180a028248a43917805460be300891f804f480c5223070b8188098320040c8b2383001f544f420c6452188bd10c0911f80b1600b1808080866f028087b4062118a39f10414802f8a27a4060c1702160428882030bcc15e81014aa4310057e43c028a95e0901c01522262c004508cc20e781414bc9120249e81802fac024521ca2242c0060b8240412bf00de0501820f2a7c410512890e4891f803018a03d080846022a8c887825c32290c49e9018448fc0141798238580a183000116023f800de0586f0480c417980bc10e0d511813160202528c40224824b94221570a13cc049e81888f8c047c2183a380c006030001c0a3f81e084546a88c0e07c108823f208de01831450c052c002228c620e178244528b0c41f8418f4060a4047f03205880e00c42105123f00149e60af808087931808a23a3ec09010a18203722124204864b1134470623e3001e905804afc07922406a8183118300021a111a385511914c0f30007e643e902021e5860a960039800c001508afc0127a06320b0c45e450100fcc879405042941c0148c42182803ca8091fc040f8c8554460583c8849e8818311c284600a100a2a8ac0a07a50a11a839f0444240fcc007e01623070c0404c420323d803011f5806826317b044043d20b081e542809602854c0c4404f063007b4062918839f50101802f8a07a4162027021604a8a022203ec0459581f82221207c148bc30c019e118a1600e042c0c0140fc02c7901151bd020309f018208fe06321070c41480963201409223cc11e901820fcc079024448aab025e091180850a5600e2110⟩ [0x412481556b5a0fd,0x33086f81093e215,0x191aedd3c30df85,0x451e3f0acf16b0b,0x3c6c2b36be2b045,0x374323e23cb1c7,0x44973c8c9226681,0x3c1e4c1623e4023,0x1be3532a0224321,0x13d63ffc4290379,0x2faf36c7b4bcf21,0x16d41d93ce66d13,0x332ea486dbf0229,0x6ab9879a947a9b3,0x348671d72ea8c0d,0x78ca738f1d47a9,0x21db1b03847ac85,0x260280180d5d293,0x18e6d448877bbed,0xffceaf72879eeb,0xfbf6146a774871,0x1433ed4aeef22ab,0x6d922986cf46007,0x4546a88ac84b9c9,0x2874053c8045287,0x12c0979c2d9456b,0x1e57e63f5f090e9,0x3975b6479c520d,0x6c47892b12ef7cd,0x2873811afd2dd7b,0x6c57c36a6791aa1,0x2faf3a2c8bb2ae1,0x4124b67e64e145d,0x282d5dd49287901,0x3874a68828ba1a9,0x33246115f01173b,0x6ad3f197af87469,0x240c16dc8d49a1d,0x78e0db5e2a48b7,0x6dc59b2eeb95b7f,0x412e339965a2d1b,0x10017f6134cce1d,0x22bd0f079a14883,0x13b9d86da7938df,0xc1a0da68262a49,0x3aca03c3c4a4a21,0x2e3c6ddd56c41a9,0x74d17fc45d1aee3,0x74d1c73cab04c21,0x21d6c56f7d3be7b,0x1e57fcd518296b5,0x3aa06218af7be35,0x1df5f15eb33f151,0x1c9d8bcdefd1d93,0x6dc0357d69edff1,0x21c87ab114985bf,0x44c1dc6dc4b0eb3,0x6c2bc993d419fb3,0x2f6cf43e5cc117b,0x27cd8a9036850af,0x6d95e6afeb0dddb,0x3704d9d08134685,0x6fe33b69227f70b,0x2fad9ba846d5197,0x12c1956da731617,0x405132490b7484d,0x6fe3ebda2753d2b,0x465c5465d72d7a3,0x12a53b2a235b2a1,0x1c9be740300932f,0x6fc1e3ec6be8b35,0x6eac2e186e79377,0x78ca709611d8b9,0x1c9bc73c7bdf8ef,0x6d95fa6c7be2a1b,0x6b45cfdc9acda7b,0x1dadb1b27ed9537,0x1118448861eddc5,0x27c9d9461da5eed,0x2df701025a77f5d,0x7132c6770af9adf,0x362fd9b3270f5bf,0x7539f0b1d060d2b,0x28738af0db6089b,0x44f3843b584d51b,0x25c2e92170b1cc9,0x25c59732d70f88f,0x7642ad9034bffe1,0x25f3eecfb714f8f,0x3aa01d39cd03b2f,0x3618c34627be505,0x71639f6a0571a9d,0x21ac3b5a109e447,0x7530bd1fc436727,0x25a93249f205879,0x3c7930fa4a79799,0x12c08efb437a5eb,0x59f73d2132f43b,0x6d922958d279827,0x28175b84eaa7a3b,0x3473f5c48360665,0x4003b37e38faf8d,0x1ce05d054d09a79,0x333bdb5ada30b15,0x3339fc1dd6e26dd,0x25fb0da3fc8a08b,0x35fa4457de35e69,0x1db1fbc46508d65,0xfcab6ee2608cc1,0x6b3c61f6b3fa1b9,0x6f362f2fedb94b,0x6ae6d1365e930b1,0x22df0bae68083a3,0x35c5386833c05ef,0x4470a5469caf301,0x713f9fce49682d5,0x27c9c35be2cd43b,0x1ce96d49dde8dcf,0x25c5dc4184d002f,0x21a79ae108ffab7,0x6d9a37c65c9598f,0x27d2a3fa1f18069,0xc7501817c57bef,0x7535ea637cdec8d,0x23dafd4780a60c5,0x28736444cbfefdb,0xfcca2f54bc7a23,0x2fe2b72d8a099b7,0x3a9ec394feb8893,0x6d927b87811c185,0x412177098e599f5,0x32d736011552f27,0x3cb1e9ced287a6d,0x11129df4449a029,0x194be6f1901acab,0x35ba2ffe040f0a7,0x451e406bb8476f3,0x411960df7aedf27,0x6b3f5f59642b46f,0x71564c7109ca72d,0x713fa026a4b0e55,0x1433d9f4e74164b,0x7662df2c41a95d,0x78dc5daabec00b,0x712fd8b3265bb8b,0x1e5baaa21e99a1d,0x76404225e3addb5,0x22c1eec5f8621e3,0x1ce5a61df5151c1,0x3331df32b59df6f,0x6fe37eb6a580e5b,0x3ffc3cd1f3f6b8f,0x32b3519589cea8b,0x3c14cefd32eafc5] [(209,0x103000000000300039500000700030007960707070a951d050a03920707075c0707077e037e0a0a0a0a140c037e03030303030a0303670303030a0367030303030703031693031d00000300001d000300001d0300000300001d0300000300001d000000001d0c057b05050505650907074f09090a050507054e05050505540a0909090a14090c0507050707090c47050505070705050c920000070a0505760000000000030024000000070a000076050505050f67000005000000032400000007000500000000050903050000000500001800030700000367000000000300005307070907072e0305070303030303055003030303030a03530c000003002400003b053b05090f050505056e0909090909970909090997000009001800000900180f09090f097000050014000500050905001400050005090909030303030357000000000003001200404703030303032505050525030305030303037d0d0d0d0d7d03030303030325030314030303501d030003000003031a000303000000033500000000000000050900000000000903140d0d0305510005000535030307030300000003350303030000003507070707070709350303050303030305350303030303030f490303050303037e0f140f1614160f0f090c0303030307030a03032509000000000d0018050507070505920909000f00740300050000000000035300000000000003530300000000000000030305093800000a000900000900471d03030703034f050507054f030500000003530000000353030005030300030335030503030000000303180000000009007d03030303030303054600000000070707000000036b0000000000000a0a761d03030707039205050707920305000000035300000003530000000000030303711d4f000a0a001e00007e0000030300001e0000000000004b000000004f0000000003034f0000000000004f0a0c0a0a0a4f0000000000000000095800030000030019000003000505030300000589000303000d09000003240303030503030305890909070707074f00000300000009090c2500070095000d006c00000000000025006c0d0d142500000d000d006c07000d00079500000000000025001f0095000000000000000000004f00000d000d00950000000000000700250a140a0a0a0a140a0a1200000000000007002500000700070007002400000000070d00070007070009070a0d0d00000000000d000018670967096707070a07091e07070707094b07070707670909070707074f0a0f0a0a0a4f07070d076707070709095d07070d0707070707890d0d090909090d2407070707672500050a0003470303000000000300470000000093050505930303030305053a030003000a000000001e0000050303005700000a001e000000000000090303070047070707070709030303050503030a03470303030a0a030a03470c00000000003c000000001040070707100d2020140d07070f0714100f4007200000003c000000000000250707250a0a5900000000001400070000070000400a0f0f14140f400707074000070d000700000d0700000f070707070d070750000000200000742407070707220f1407140707361416141436071409140f070707070907146207071f0707220f07070707090716070909070907670707071407143a0907090914073a07091407073a091b09093a1f0f1f0f0960070914073a1803030303920505052f03050005001800050018030005030300030335030503030003180d0d000d1803050303030318000000000d000000036b0000000d0015921d4f000c0c001e007e0000030300001e0000000000004b000000004f000000004f0c0c0c4f00000005000303007f0000000f00000c6103030303030305890000030000140c25000000051f000000032e00000000003f00000000000000001d030500000000001d000000000000051f00000000051f0700000700000000002e07070707093f03050000000000001d0000000000051f070000000000003207070709090f3a0000000003002e0c0007000700009500000d0095000000007f0000950505054f0000000700070014050005000500079500000500000000007f000500000795050000050007950000050000006c050505050795050000000500007400000500050500070000050087000000000000000000003a0000000d0000000d0d00190d1f6705074f0505056705052e0505074f0505053205050505050505320505050725050a050505054f05050707075305050505050567070707070707300505050d07050505072505050507071405050d2f00001558004f0000001b005300000058001530001e0000004b00000000004f00000000004f0a0000000d0000350000000000009300000000002e0d00000000740a0d0a0a0a0a3a00000a000000003c000a000a1b0a00742503030303030395090d090d0d0d1805050705054e090974030905090303035309090303035303050303030303030303260909030303030303095807070d0707070995090907070916681009151013091046030303030303057407070d070d9507160707070907181d00070000006c00000003030000004f030303035405050505540303030303054f00000300000000055400030503000007950000000000070000250000000700250003050000070095000300006c030503030705950300050305030505870000000000000000000003000700004f0000000000000000000000250000000000000000004f00000a000000000000007f0a0a0a0a0a0a0a0a14120a0a140c0000000000000000000025030305030303070395000003000000000307030024030a03030303050305030a058f672503037f03030303750525030303030a250303070c0305140a0303070c03030a03050305050c15070707150a03030303030307250303030303032503030503030303030367030303050303036c030303030307030a4e05050505050587030a0a030a0a0a244f0000050000004f0303030303620505056200000000056000000000050000004a000000030000002400000000000a2507070707074703030500030000037d0909000000097d0707070707090953000000000000000067050505050505810000000a0a1b004a0000000000000000050a0000000000074e0000000000000700000000000a00000005000007030003000300004f030000090000030300033a050505050507050705050555180010000025009503030303540f0909540000000000000f5403030900030009950309000009950000001a250000000000006f0009090087000000000000004f0000151b00004a0000000000000025030303030f03031b0303030303030303098a67000000003c000000007000050000058705050505052d050a05051005050570000005003c000005000a000055070a10077000000500000000002200000000000a0a7607070707070753000005000005590000000000000067050505059500000a0000007f0000050587000003000000030003008124030300058b00000c007d000000007d00000000000303000514100510107d0000000300122500000505780000000500000514030500001700177d0000050014000000000000000000250000000c00004a0000120017001763000010000c00000300000000140000000500000303030045000010000000000c70000010000c0000000014000010000000030023050c05050505050c054a4e09097f0d25070707077f070707070a07240f097f09070907090f750d07070f250707090707070a0a2e0707070907070a1607071d070765090909070707090a090707090707070707250d090d091d097f07070707070707230d0a0a0a0a0a0a184f00000000003c00050000070705870305050303050505700505030305050570000000000003006103030303030503600505050505050540000303050000003c000000000003050070000505000003050000050070000000000000090914400000000305000000030561000000000305700305050303050505057007090707090719074000000003050005610000000500000000000000000042050d0d0710050507074400000d00000000000000004200000000000000000061000005050005000587000000000000000000000000000000006f000000000303000300000300030300001a0307000300000007000007002d09030303090707030f030303032b00000000000000090300030300940d000d00000000000000000d0000370707070709070707070d077e2405050303033c0305070705870303030305036003030305036005050707058703050505033c03070303050f7003050503030505050570030303057003030303030f870505050505070505070787050d070507074403030303030375050505050587030303030d030303070307036f03050703030303050f03050d2d03070703030307070d2d03030307030f030303032b0303030f030f030303940d0d0d0d0d0d0d0d0d0d0d3707070707120707077e240a0a07070707530a0a0f0a0a4a0c0c0c0c670707072e0a0a1007073507070707070a0707070a0a1b070a070707070a760707070707070a0747070707070a07470c0c0f0c0c0c5207070707070f0707070c670a170a0a1b0a4a070c0c07070707075007070707070707070c6707070707070f07181b0707070c0a07071b070707070707073b0a0a0a0c0a0c0c0a0a0a0a0a070707070707070f07073b0c0c0c0f0c0c0c0c180707070707070707622f0309030703030303450300000005000035030000000000072f030000000700050035000000090005003500000000056600000000000000000500001b00030300070000053c030003030000000000003407070d070707070734030000000007000000050000120300000000001203030503030305030335030303030505050f0003030303030303070303030503039003030303030303030390000300030300000300000005340303030303030303031b000000000000070700000c05000500050505002d030303030303050515036103070007070007000007002d03030000030507070000000000002d00000000000000000000036109070507090707050505050909030000030c000c0f0c00000303000c742e070707430707030343030307070303030005070707054303030303030503036f050505056f000707000000007e0303161605035107070d07094303000000070707000037030005050000000000590305050000000059050507070507051a0d0d0d171b17170005050000070509030300000007000700003303070303030303050342090709070705050505090307070707070709070707093e0707070709070d077e0707070707090707073e050d071a05050705050d2209000000000000001700000009342d000000070c00000000000760000000008e000009097c00000000070000001b000000000000074200000d000000090c000000090c000000000c00090000000d0d2f000000000000000000001f070710070707072e000000001500007a07070907070707091b07070707000707070007000007002d000000000007070707070000002c070007070007000007002d07090707070707070707560000000000000000100900001b000000000c0d0000002c07070707070d07077e00000c0c000c0f0c000c0c7461000015000015000000000000008d00001500000003031010006300000000000086000000000086000000000086000000000000030016000032000000000027008d0000000000000090030303030303900000050000000005160000000000051e1700000000220000002903000003051000000000002d00161616270000001616030000000000000500901616161622161622460005000010100000050015152264000000101000000015152713100000000000000000001510352605050705054905050505050575050505050505051a05050505051a05050505051205090554050509090505053505050505050575050505050505053505090505097107070714100f31050505050507051205050f090505050505070705050f9305050505050775121212151b1212930f0f0f0f0f0f120f35050505050505050f93051005051007051005050512051070050505050505070505910505050505050f05050f050905050909050505070512052f0909090909090915092f050505051005050705050591050505050505050512051005147e03030303030305037009000000000d0018050505050509053c00150000009503000500000000000353000000000000035303000000000000000509380000000000000a00000325000d0d0009000000240d0d090909092400000a0000090047030003000500000047000d0d0000241b1b0909090918000000000500000000006f05050505050a056f00000a000000003c0000050005000000030000050a051b03030303030a03030a03250000000005000009000005003c000000000000000009002500000500000a00050000240000050000030005000005231d000012030386000000005d00000000000007860307000700078600001286000000030300039407121010075d0000000000000300730000000000000300120303030303732d2d070707070707101a00001e00002d0077000000000007000003500000000007000350070700000007031e070000000700000000490000000007000707070000005003030303070703030350000307000000000000035d07070707070707070707580003030300000000000000033400000000070707070000000000006b071007070707071210070710076b4505050505050705055a050505058705050705050c2405052705052d2405050505050505050c821f07070707221f2d050505050505050505050c820c0c0c0c0c140c0c640505050505050516820c070c0707070c0c05070707070707070c070c7807070707070714147807071b070707071b9705050505050705050587050705051407050d780d0d1b1b1f0d0d82050505051b05880707070707070d070d3b0c07070c07070c07070707070c4b0707070716070d07160d6c0d07070d070707070707164b070c0c0c0c070c07070d07070c0c0c22070c0c070707070707070c0c0c415100000000050a0322000000070000000a480000000000037c05050505050905057c0705050707050a4800000000000005000903220000050000000f00600505050a050505074b050500030500008800000003030007036000000303070360000700000d0707003a00000000050000050000008a00000505050005090005007400000000000500000000050a0a2205050505050505058a00000000000a000a0a004a000005000505000500740000000000050000030005000a004a03030305030303030303450000030007030000000000031900000000000500000000000300030045000000000000000000005a00000000050000000500004a030303030303030305030f03030307070a070707070a0707070a07070f03030503050303050305070303050a0503030009090909070707090712090f090707090905030305030503030503050903050a0503030016130a0a050a0a050553050505055113000000000051050a05050d05880a050d880000000a00510a0a0a510a0a000a0a130a000000000a0a0d56000005000500000005000000510000000000000500007d000000000a0000000000050a0a0a0a0a0a050553000000000000006d0a0a0a0a0f0a0a8800000005000000050000004e0a0a0a0d0d0a0a0a0a0d0a0a290a0a0a0a0a0a0a0a0a290a0a0a0a0a0a0d0a78000a0a000000001f00000a000f00000d0d0d0d0d0d0d140d0d0d0d0d170a0a0a0a0a0a0a0a0a0a0a0a0f0000000000000d0d000000001f0300000000006a0000098c03000900000300096e000003098c0909000000096e000000000d9900000000006a030d0d9900000000098c0003030003000d000300030f0000000000000d8400000f0f00000f0003000d00000000006a0a00000a000a000a0012030000000000000309840a0a0f0a0f0a0a8400000000000984090909090909090a09090a090a48000000000000000000840000130000000000005c0909090909140909090a73030300000000030000000000000009150903090303030303090303097f030303030303030f0303030a0000000000000000000029260701),(206,0x10101853d02042c020282020202032001012c02040228010202057b2001010103010301060101012801010328820201390102280101010203010128200101890101012801010128010501890101012882040202020302020202030204020472020202020302040202020302020205020502040202020207033d0501090102010112010101013f0201010701011905010501014c01010101020209050101010105090101010257010501010501011c3413010201015f0101880101010101880201010101510101010101130101010102015f02020202020271020101010201025f03020204022d0402020434020102015e020104027201020202015f020201010101150102020101150201010102015f3d02020202060201020401390102010106010102010185010101010101040101010701030201020101012a02010101025f3d01018501020102022e0101018501010101018301010101017601010101017602020202027602020202050202090201010101010109020502020202023298020202075f020201011502020206090101010101990101010101021a0102020101150202020202024d0707070707070709020602020202063272030204027b03010101200101017b0203020202025e0201010201020d0101010101010107020101020101010e020101020101010d010101030101010b020302020202025e03030303030303030739010402030101430101280101010128020202040202030101020201011201010101010102030101010101029901010101010188020101010101010139010101010101029920040401690101800501010101190101040104480401010404040c0404040404054804080404049601010101010196040104010401045b050101050501055b04050505040404050f0101010105080101010604010101010401010106020202021d020204027e02020c020204020c020202021d040404041d020202021d02020202020204110404040404070411020202020202027902050202020202022104050404040404040a020205020202020502040100)] = true := by
    decide +kernel
  exact solved_board h

/- A proper coloring of the pairs on seven vertices by seven colors
   misses precisely one vertex for each color, and each vertex misses
   a different color. -/
private theorem missing {D : Board} {G : Labels} (hs : shape D G)
    {c : Small → Fin 7} (hc : proper D c) :
    ∃ p : Fin 7 → Fin 7, Function.Injective p ∧ ∀ i, ∀ a ∈ D, p i ∈ a → c a ≠ i := by
  have skip (i : Fin 7) : ∃ v : Fin 7, ∀ a ∈ D, v ∈ a → c a ≠ i := by
    let F := D.filter fun a => c a = i
    have dis : (F : Set Small).PairwiseDisjoint id := by
      intro a ha b hb ne
      obtain ⟨ha',ia⟩ := mem_filter.mp ha
      obtain ⟨hb',ib⟩ := mem_filter.mp hb
      exact disjoint_left.mpr fun v hv hw =>
        hc a ha' b hb' ne ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩ (ia.trans ib.symm)
    have size : (F.biUnion id).card = F.card * 2 := by
      rw [card_biUnion dis, sum_congr (show F = F from rfl) (f := fun a => (id a).card) (g := fun _ => 2)
        (fun a ha => hs.1 a (mem_filter.mp ha).1)]
      simp
    have ub := card_le_univ (F.biUnion id)
    rw [Fintype.card_fin] at ub
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show (F.biUnion id).card < (univ : Small).card by
        rw [card_univ,Fintype.card_fin]; omega)
    exact ⟨v, fun a ha va eq => hv (mem_biUnion.mpr
      ⟨a,mem_filter.mpr ⟨ha,eq⟩,va⟩)⟩
  choose p hp using skip
  refine ⟨p,?_,hp⟩
  intro i j eq
  by_contra ne
  let v := p i
  let A := D.filter fun a => v ∈ a
  have lowA : 6 ≤ A.card := by
    have cov : (univ : Small).erase v ⊆ A.biUnion (fun a => a.erase v) := by
      intro w hw
      obtain ⟨a,ha,w',v'⟩ := hs.2.2.1 w v (mem_erase.mp hw).1
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,v'⟩,mem_erase.mpr ⟨(mem_erase.mp hw).1,w'⟩⟩
    have ub := (card_le_card cov).trans card_biUnion_le
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      sum_congr (show A = A from rfl) (g := fun _ => 1) (fun a ha => by
        rw [card_erase_of_mem (mem_filter.mp ha).2,hs.1 _ (mem_filter.mp ha).1])] at ub
    simpa using ub
  have inj : Set.InjOn c ↑A := by
    intro a ha b hb e
    obtain ⟨ha',va⟩ := mem_filter.mp ha
    obtain ⟨hb',vb⟩ := mem_filter.mp hb
    by_contra z
    exact hc a ha' b hb' z ⟨v,mem_inter.mpr ⟨va,vb⟩⟩ e
  have sub : A.image c ⊆ univ \ ({i,j} : Small) := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨ha',va⟩ := mem_filter.mp ha
    have vb : p j ∈ a := eq ▸ (show p i ∈ a from va)
    exact mem_sdiff.mpr ⟨mem_univ _, by simp [hp i a ha' va,hp j a ha' vb]⟩
  have ub := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,card_pair ne] at ub
  omega

private theorem realize (cert : bGoal oB21) {D : Board} {G : Labels} (hs : shape D G) :
    ∃ (c : Small → Fin 7) (p : Fin 7 → Fin 7),
      proper D c ∧ (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → c e ≠ c b) ∧
      Function.Injective p ∧ ∀ i, ∀ a ∈ D, p i ∈ a → c a ≠ i := by
  have allPairs : D = (univ : Small).powersetCard 2 := by
    apply Subset.antisymm
    · exact fun e h => mem_powersetCard.mpr ⟨subset_univ _,hs.1 e h⟩
    · intro e he
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
      obtain ⟨a,ha,hx,hy⟩ := hs.2.2.1 x y ne
      have sub : ({x,y} : Small) ⊆ a := insert_subset hx (singleton_subset_iff.mpr hy)
      rw [eq_of_subset_of_card_le sub (by rw [hs.1 a ha,card_pair ne])]
      exact ha
  have eq : D = bSys oB21 := allPairs.trans (by decide +kernel)
  rw [eq] at hs ⊢
  obtain ⟨c,hc,_,ok⟩ := oFocused oCheck21 cert hs
  obtain ⟨p,hp,unused⟩ := missing hs hc
  exact ⟨c,p,hc,ok,hp,unused⟩

end PairRainbow

namespace ConeSeven
open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Blocks := Finset Block
private abbrev Grid := Finset (Point × Point)

private def frame : Block := univ.filter (fun x => x.val < 4)
private def outer : Block := univ.filter (fun x => 5 ≤ x.val)
private def cone : Point := 4
private def row (S : Blocks) (x : Point) : Blocks := S.filter fun e => x ∈ e
private def low (S : Blocks) : Block := frame.filter fun x => (row S x).card ≤ 1
private def blank (S : Blocks) : Block := frame.filter fun x => (row S x).card = 0
private def shade {n : ℕ} (S : Blocks) (c : Block → Fin n) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
private def clearAt {n : ℕ} (S : Blocks) (c : Block → Fin n) (x : Point) (i : Fin n) : Prop :=
  ∀ a ∈ S, x ∈ a → c a ≠ i
private def avail (p : Fin 7 → Point) : Prop :=
  Function.Injective p ∧ ∀ i, p i ∈ outer
private def cross (S : Blocks) : Grid :=
  ((univ \ outer) ×ˢ outer).filter fun (x, y) =>
    ∀ a ∈ S, ¬ ({x, y} : Block) ⊆ a

private lemma frame_card : frame.card = 4 := by decide
private lemma outer_card : outer.card = 7 := by decide
private lemma frame_disjoint_outer : Disjoint frame outer := by decide
private lemma cone_not_mem_frame : cone ∉ frame := by decide
private lemma cone_not_mem_outer : cone ∉ outer := by decide
private lemma univ_partition : frame ∪ insert cone outer = univ := by decide

private structure Preset (S : Blocks) where
  k : Fin 7
  C : Block → Fin 8
  z : Point → Fin 8
  W : Block
  proper : shade S C
  base : ∀ x ∈ frame, clearAt S C x k.castSucc
  z_inj : Set.InjOn z (frame : Set Point)
  z_k : ∀ x ∈ frame, z x ≠ k.castSucc
  z_ok : ∀ x ∈ frame, clearAt S C x (z x)
  z_low : ∀ x ∈ low S, z x ≠ 7
  sp_low : ∀ x ∈ low S, clearAt S C x 7
  sp_sub : W ⊆ outer
  sp_card : 2 + (low S).card ≤ W.card
  sp_ok : ∀ v ∈ W, clearAt S C v 7

open PairRainbow (linear bGoal oB21 Board Small shape realize)

private lemma split_point (x : Point) : x ∈ frame ∨ x = cone ∨ x ∈ outer := by
  have h : x ∈ frame ∪ insert cone outer := by rw [univ_partition]; exact mem_univ _
  simpa only [mem_union,mem_insert] using h

/- Tag each pair by its unique frame point if it has one. -/
private theorem project (cert : bGoal oB21) {E : Blocks}
    (hpair : ∀ a ∈ E, (a ∩ outer).card = 2)
    (hl : linear E)
    (ha : ∀ a ∈ E, (a ∩ frame).card ≤ 1)
    (hcone : ∀ a ∈ E, cone ∉ a)
    (hcov : ∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ a ∈ E, x ∈ a ∧ y ∈ a) :
    ∃ (c : Block → Fin 7) (p : Fin 7 → Point), shade E c ∧ avail p ∧
      ∀ i, clearAt E c (p i) i := by
  have h7 : Fintype.card ↥outer = 7 := by simpa using outer_card
  let b : Fin 7 ≃ ↥outer := (Fintype.equivFinOfCardEq h7).symm
  let f : Fin 7 → Point := fun j => (b j).1
  have hfi : Function.Injective f := fun _ _ h => b.injective (Subtype.ext h)
  have hfC : ∀ j, f j ∈ outer := fun j => (b j).2
  have honto : ∀ v ∈ outer, ∃ j, f j = v := by
    intro v hv
    exact ⟨b.symm ⟨v, hv⟩, congrArg Subtype.val (b.apply_symm_apply ⟨v, hv⟩)⟩
  have hnot : ∀ j, f j ∉ frame := fun j h =>
    disjoint_left.mp frame_disjoint_outer h (hfC j)
  let proj : Block → Small := fun e => univ.filter fun j => f j ∈ e
  have hp : ∀ e j, j ∈ proj e ↔ f j ∈ e := by simp [proj]
  have hcard : ∀ e, (proj e).card = (e ∩ outer).card := by
    intro e
    have eq : (proj e).image f = e ∩ outer := by
      ext v
      constructor
      · intro hv
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
        exact mem_inter.mpr ⟨(hp e j).mp hj, hfC j⟩
      · intro hv
        obtain ⟨hj, hc⟩ := mem_inter.mp hv
        obtain ⟨j, rfl⟩ := honto v hc
        exact mem_image.mpr ⟨j, (hp e j).mpr hj, rfl⟩
    rw [← eq, card_image_of_injective _ hfi]
  have heq : ∀ e ∈ E, ∀ d ∈ E, e ≠ d → (proj e ∩ proj d).card ≤ 1 := by
    intro e x d y h
    apply card_le_one_iff.mpr
    intro j k hj hk
    rw [mem_inter, hp, hp] at hj hk
    exact hfi (card_le_one_iff.mp (hl e x d y h)
      (mem_inter.mpr hj) (mem_inter.mpr hk))
  have hinj : Set.InjOn proj ↑E := by
    intro e x d y h
    by_contra ne
    have ht := heq e x d y ne
    rw [← h, inter_self, hcard, hpair e x] at ht
    omega
  let group : Point → Board := fun a => (E.filter fun e => a ∈ e).image proj
  let D := E.image proj
  let G := frame.image group
  have hs : shape D G := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s h
      obtain ⟨e, x, rfl⟩ := mem_image.mp h
      exact (hcard e).trans (hpair e x)
    · intro s x t y ne
      obtain ⟨e, he', rfl⟩ := mem_image.mp x
      obtain ⟨d, hd', rfl⟩ := mem_image.mp y
      exact heq e he' d hd' (fun h => ne (congrArg proj h))
    · intro i j h
      obtain ⟨e, x, hi, hj⟩ := hcov _ (hfC i) _ (hfC j) (hfi.ne h)
      exact ⟨proj e, mem_image_of_mem proj x, (hp e i).mpr hi, (hp e j).mpr hj⟩
    · intro g hg s x
      obtain ⟨a, _, rfl⟩ := mem_image.mp hg
      obtain ⟨e, z, rfl⟩ := mem_image.mp x
      exact mem_image_of_mem proj (mem_filter.mp z).1
    · intro g hg s x t y h
      obtain ⟨a, htag, rfl⟩ := mem_image.mp hg
      obtain ⟨e, z, rfl⟩ := mem_image.mp x
      obtain ⟨d, w, rfl⟩ := mem_image.mp y
      obtain ⟨he', h1⟩ := mem_filter.mp z
      obtain ⟨hd', h2⟩ := mem_filter.mp w
      have bound := hl _ he' _ hd' (fun eq => h (congrArg proj eq))
      apply disjoint_left.mpr
      intro j hj hj'
      have hja : f j = a := card_le_one_iff.mp bound
        (mem_inter.mpr ⟨(hp e j).mp hj, (hp d j).mp hj'⟩) (mem_inter.mpr ⟨h1, h2⟩)
      exact hnot j (hja.symm ▸ htag)
    · intro g hg k hk h
      obtain ⟨a, ha', rfl⟩ := mem_image.mp hg
      obtain ⟨u, hu', rfl⟩ := mem_image.mp hk
      apply disjoint_left.mpr
      intro s x y
      obtain ⟨e, z, rfl⟩ := mem_image.mp x
      obtain ⟨d, w, eq⟩ := mem_image.mp y
      obtain ⟨he', h1⟩ := mem_filter.mp z
      obtain ⟨hd', h2⟩ := mem_filter.mp w
      have hde : d = e := hinj hd' he' eq
      subst d
      have bound := ha e he'
      have hau : a = u := card_le_one_iff.mp bound
        (mem_inter.mpr ⟨h1, ha'⟩) (mem_inter.mpr ⟨h2, hu'⟩)
      exact h (congrArg group hau)
    · exact card_image_le.trans frame_card.le
  obtain ⟨c,p,hc,hr,hi,unused⟩ := realize cert hs
  refine ⟨fun e => c (proj e), fun i => f (p i), ?_, ⟨hfi.comp hi,fun i => hfC (p i)⟩, ?_⟩
  · intro e x d y h hemeet
    obtain ⟨v, hv⟩ := hemeet
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    have ne : proj e ≠ proj d := fun eq => h (hinj x y eq)
    by_cases htag : v ∈ frame
    · exact hr _ (mem_image_of_mem group htag) _
        (mem_image_of_mem proj (mem_filter.mpr ⟨x, hv1⟩)) _
        (mem_image_of_mem proj (mem_filter.mpr ⟨y, hv2⟩)) ne
    · have hvC : v ∈ outer := by
        rcases split_point v with h|rfl|h
        · exact (htag h).elim
        · exact (hcone _ x hv1).elim
        · exact h
      obtain ⟨j, rfl⟩ := honto v hvC
      exact hc _ (mem_image_of_mem proj x) _ (mem_image_of_mem proj y) ne
        ⟨j, mem_inter.mpr ⟨(hp e j).mpr hv1, (hp d j).mpr hv2⟩⟩
  · intro i a ha v
    exact unused i (proj a) (mem_image_of_mem proj ha) ((hp _ _).mpr v)

private def base : Blocks := insert frame (frame.image fun x => {cone,x})
private def crossPairs (R : Grid) : Blocks := R.image fun (x,v) => {x,v}
private def Fits (G : Grid) (k : ℕ) : Prop :=
  (∀ x : Point, (G.filter fun p => p.1 = x).card ≤ k) ∧
  (∀ y : Point, (G.filter fun p => p.2 = y).card ≤ k)
private def Proper {k : ℕ} {S : Blocks} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private def touched (S : Blocks) (x : Point) : Block :=
  (row S x).biUnion fun a => a ∩ outer

private lemma row_count {S : Blocks} (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hl : linear S) {x : Point} (hx : x ∉ outer) :
    (touched S x).card = 2 * (row S x).card ∧ (row S x).card ≤ 3 := by
  have hd : ((row S x : Blocks) : Set Block).PairwiseDisjoint (fun a => a ∩ outer) := by
    intro a ha b hb ne
    obtain ⟨ha',xa⟩ := mem_filter.mp ha
    obtain ⟨hb',xb⟩ := mem_filter.mp hb
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨va,vo⟩ := mem_inter.mp hv
    have eq := card_le_one_iff.mp (hl _ ha' _ hb' ne) (mem_inter.mpr ⟨xa,xb⟩)
      (mem_inter.mpr ⟨va,(mem_inter.mp hw).1⟩)
    exact hx (eq.symm ▸ vo)
  have eq : (touched S x).card = 2 * (row S x).card := by
    rw [touched, card_biUnion hd, sum_congr (show row S x = row S x from rfl) (g := fun _ => 2)
      (fun a ha => hpair a (mem_filter.mp ha).1)]
    simp [Nat.mul_comm]
  have sub : touched S x ⊆ outer := by
    intro v hv
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp h).2
  have ub := card_le_card sub
  rw [outer_card,eq] at ub
  exact ⟨eq,by omega⟩

private lemma tagged {S : Blocks} (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hcone : ∀ a ∈ S, cone ∉ a)
    (hsupp : ∀ v ∈ outer, ∃ a ∈ S, 3 ≤ a.card ∧ v ∈ a) :
    ∀ v ∈ outer, ∃ x ∈ frame, v ∈ touched S x := by
  intro v hv
  obtain ⟨a,ha,n,va⟩ := hsupp v hv
  obtain ⟨x,xa,nx⟩ := exists_mem_notMem_of_card_lt_card
    (show (a ∩ outer).card < a.card by rw [hpair a ha]; omega)
  have xf : x ∈ frame := by
    rcases split_point x with h|rfl|h
    · exact h
    · exact (hcone a ha xa).elim
    · exact (nx (mem_inter.mpr ⟨xa,h⟩)).elim
  exact ⟨x,xf,mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,xa⟩,mem_inter.mpr ⟨va,hv⟩⟩⟩

private lemma few_blank {S : Blocks} (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hl : linear S) (ht : ∀ v ∈ outer, ∃ x ∈ frame, v ∈ touched S x) :
    (blank S).card ≤ 2 := by
  have sub : outer ⊆ (frame \ blank S).biUnion (touched S) := by
    intro v hv
    obtain ⟨x,hx,m⟩ := ht v hv
    have nx : x ∉ blank S := by
      intro h
      have zero := card_eq_zero.mp (mem_filter.mp h).2
      simp [touched,zero] at m
    exact mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hx,nx⟩,m⟩
  have le : outer.card ≤ (frame \ blank S).card * 6 := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have aux := sum_le_sum (s := frame \ blank S) (f := fun x => (touched S x).card)
      (g := fun _ => 6) (by
        intro x hx
        have no := disjoint_left.mp frame_disjoint_outer (mem_sdiff.mp hx).1
        obtain ⟨eq,ub⟩ := row_count hpair hl no
        omega)
    simpa using aux
  have bsub : blank S ⊆ frame := filter_subset _ _
  rw [outer_card,card_sdiff_of_subset bsub,frame_card] at le
  omega

private lemma cross_side {S : Blocks} {x v : Point} (h : (x,v) ∈ cross S) :
    x ∉ outer ∧ v ∈ outer ∧ v ∉ touched S x := by
  obtain ⟨u,avoid⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp u
  refine ⟨(mem_sdiff.mp a).2,b,?_⟩
  intro m
  obtain ⟨e,ee,ve⟩ := mem_biUnion.mp m
  exact avoid e (mem_filter.mp ee).1
    (insert_subset (mem_filter.mp ee).2 (singleton_subset_iff.mpr (mem_inter.mp ve).1))

private lemma fits_after {S : Blocks} {R : Grid}
    (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hl : linear S) (ht : ∀ v ∈ outer, ∃ x ∈ frame, v ∈ touched S x)
    (hr : R ⊆ cross S) (hc : 3 ≤ (R.filter fun p => p.1 = cone).card)
    (ha : ∀ x ∈ frame, 3 ≤ 2 * (row S x).card + (R.filter fun p => p.1 = x).card) :
    Fits (cross S \ R) 4 := by
  constructor
  · intro x
    by_cases hx : x ∈ outer
    · have emp : ((cross S \ R).filter fun p => p.1 = x) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨y,v⟩ h
        obtain ⟨m,rfl⟩ := mem_filter.mp h
        exact (cross_side (mem_sdiff.mp m).1).1 hx
      simp [emp]
    have sub : ((cross S).filter fun p => p.1 = x) ⊆
        (outer \ touched S x).image fun v => (x,v) := by
      rintro ⟨y,v⟩ h
      obtain ⟨m,rfl⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨v,mem_sdiff.mpr (cross_side m).2,rfl⟩
    have touch : touched S x ⊆ outer := by
      intro v hv
      obtain ⟨a,_,h⟩ := mem_biUnion.mp hv
      exact (mem_inter.mp h).2
    have ub := (card_le_card sub).trans card_image_le
    have tb := card_le_card touch
    have count := (row_count hpair hl hx).1
    rw [card_sdiff_of_subset touch,count,outer_card] at ub
    rw [count,outer_card] at tb
    have diff : ((cross S \ R).filter fun p => p.1 = x) =
        ((cross S).filter fun p => p.1 = x) \ (R.filter fun p => p.1 = x) := by
      ext p
      simp only [mem_filter,mem_sdiff]
      tauto
    rw [diff,card_sdiff_of_subset (filter_subset_filter _ hr)]
    rcases split_point x with h|rfl|h
    · have := ha _ h
      omega
    · omega
    · exact (hx h).elim
  · intro v
    by_cases hv : v ∈ outer
    · obtain ⟨x,hx,m⟩ := ht v hv
      have sub : ((cross S \ R).filter fun p => p.2 = v) ⊆
          ((univ \ outer).erase x).image fun y => (y,v) := by
        rintro ⟨y,u⟩ h
        obtain ⟨s,rfl⟩ := mem_filter.mp h
        have h1 := cross_side (mem_sdiff.mp s).1
        have ne : y ≠ x := fun eq => h1.2.2 (eq.symm ▸ m)
        exact mem_image.mpr ⟨_,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_univ _,h1.1⟩⟩,rfl⟩
      have xmem : x ∈ univ \ outer :=
        mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp frame_disjoint_outer hx⟩
      have ub := (card_le_card sub).trans card_image_le
      rw [card_erase_of_mem xmem,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin,outer_card] at ub
      exact ub
    · have emp : ((cross S \ R).filter fun p => p.2 = v) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨x,w⟩ h
        obtain ⟨m,rfl⟩ := mem_filter.mp h
        exact hv (cross_side (mem_sdiff.mp m).1).2.1
      simp [emp]

/-- Give each used color weight two in rows of size at most one, weight one in
larger rows. The four rows contribute at most twelve in all, so one of the
seven colors has total weight less than two. -/
private theorem rare_color {S : Blocks} (c : Block → Fin 7)
    (rows : ∀ x ∈ frame, (row S x).card ≤ 3) :
    ∃ k : Fin 7,
      (∀ x ∈ frame, k ∈ (row S x).image c → 2 ≤ (row S x).card) ∧
      (frame.filter fun x => k ∈ (row S x).image c).card ≤ 1 := by
  let weight (x : Point) := if 2 ≤ (row S x).card then 1 else 2
  let incidence (x : Point) (i : Fin 7) : ℕ :=
    if i ∈ (row S x).image c then weight x else 0
  have row_sum (x : Point) (hx : x ∈ frame) : ∑ i, incidence x i ≤ 3 := by
    change (∑ i : Fin 7, if i ∈ (row S x).image c then weight x else 0) ≤ 3
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
    have hn := card_image_le (s := row S x) (f := c)
    have hm := rows x hx
    dsimp only [weight]
    split <;> omega
  obtain ⟨k, hk⟩ : ∃ k : Fin 7, (∑ x ∈ frame, incidence x k) ≤ 1 := by
    by_contra! h
    have hl : 14 ≤ ∑ i : Fin 7, ∑ x ∈ frame, incidence x i := by
      calc
        14 = ∑ _i : Fin 7, (2 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => h i
    rw [sum_comm] at hl
    have hu : (∑ x ∈ frame, ∑ i, incidence x i) ≤ ∑ _x ∈ frame, 3 :=
      sum_le_sum row_sum
    have hf : frame.card = 4 := by decide
    simp only [sum_const, hf, smul_eq_mul] at hu
    omega
  refine ⟨k, ?_, ?_⟩
  · intro x hx huse
    have h := le_trans (single_le_sum (f := fun y => incidence y k)
      (fun _ _ => Nat.zero_le _) hx) hk
    by_contra hbad
    simp only [incidence, if_pos huse, weight, if_neg hbad] at h
    omega
  · refine le_trans ?_ hk
    calc
      _ = ∑ x ∈ frame, if k ∈ (row S x).image c then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        dsimp only [incidence, weight]
        split <;> first | split <;> decide | decide

/-- Four cone-frame edges can use distinct colors even when low rows must
leave the spare color unused. Each of their lists has size at least four. -/
private theorem cone_choices {S : Blocks}
    (hrow : ∀ x ∈ frame, (row S x).card ≤ 3)
    (C : Block → Fin 8) (k : Fin 7) :
    ∃ z : Point → Fin 8, Set.InjOn z (frame : Set Point) ∧
      (∀ x ∈ frame, z x ≠ k.castSucc) ∧
      (∀ x ∈ frame, clearAt S C x (z x)) ∧
      (∀ x ∈ low S, z x ≠ 7) := by
  let used (x : Point) := insert k.castSucc ((row S x).image C)
  let ban (x : Point) := if x ∈ low S then insert 7 (used x) else used x
  let palette (x : ↑frame) := univ \ ban x
  have hsize (x : ↑frame) : 4 ≤ (palette x).card := by
    have hi : (used x).card ≤ (row S x).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    have hb : (ban x).card ≤ 4 := by
      dsimp only [ban]
      split
      next hl =>
        have h := (mem_filter.mp hl).2
        have h' := card_insert_le (7 : Fin 8) (used x)
        omega
      next =>
        have := hrow x x.property
        omega
    have h := card_sdiff_add_card_eq_card (subset_univ (ban x))
    rw [card_univ, Fintype.card_fin] at h
    dsimp only [palette]
    omega
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' palette).mp
    (by
      intro T
      rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      have ht := card_le_univ T
      rw [Fintype.card_coe, frame_card] at ht
      apply le_trans (ht.trans (hsize x))
      exact card_le_card (fun i hi => mem_biUnion.mpr ⟨x, hx, hi⟩))
  let z (x : Point) : Fin 8 := if h : x ∈ frame then f ⟨x,h⟩ else 0
  have avoid (x : Point) (hx : x ∈ frame) : z x ∉ ban x := by
    simpa only [z, dif_pos hx] using (mem_sdiff.mp (hm ⟨x,hx⟩)).2
  have hu (x : Point) (hx : x ∈ frame) : z x ∉ used x := by
    intro h
    apply avoid x hx
    dsimp only [ban]
    split
    · exact mem_insert_of_mem h
    · exact h
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy he
    change x ∈ frame at hx
    change y ∈ frame at hy
    simp only [z, dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (hf he)
  · intro x hx he
    exact hu x hx (mem_insert.mpr (Or.inl he))
  · intro x hx e he hxe heq
    exact hu x hx (mem_insert_of_mem (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hxe⟩, heq⟩))
  · intro x hx he
    apply avoid x (mem_filter.mp hx).1
    simp only [ban, if_pos hx]
    exact mem_insert.mpr (Or.inl he)
private theorem prepare {S : Blocks} (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hrow : ∀ x ∈ frame, (row S x).card ≤ 3)
    {c : Block → Fin 7} (hc : shade S c) {p : Fin 7 → Point}
    (hp : ∀ i, clearAt S c (p i) i) :
    ∃ D : Preset S, ∀ i, clearAt S D.C (p i) i.castSucc := by
  obtain ⟨k, hlarge, hatmost⟩ := rare_color c hrow
  let mark (a : Block) := c a = k ∧ (a ∩ frame).Nonempty
  let C (a : Block) : Fin 8 := if mark a then 7 else (c a).castSucc
  have spare (a : Block) : C a = 7 ↔ mark a := by
    dsimp only [C]
    constructor
    · intro he
      by_contra hm
      rw [if_neg hm] at he
      exact Fin.castSucc_ne_last (c a) he
    · exact fun h => if_pos h
  have recover {a : Block} {i : Fin 7} (h : C a = i.castSucc) :
      c a = i ∧ ¬ mark a := by
    dsimp only [C] at h
    split at h
    · exact False.elim (Fin.castSucc_ne_last i h.symm)
    · exact ⟨Fin.ext (congrArg (fun v : Fin 8 => v.val) h), by assumption⟩
  have large {a : Block} {x : Point} (ha : a ∈ S) (hx : x ∈ frame)
      (hxa : x ∈ a) (he : c a = k) : 2 ≤ (row S x).card :=
    hlarge x hx (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, he⟩)
  have proper : shade S C := by
    intro a ha b hb hab hit h
    have hne := hc a ha b hb hab hit
    by_cases hm : mark a
    · have hn := (spare b).mp (h.symm.trans ((spare a).mpr hm))
      exact hne (hm.1.trans hn.1.symm)
    · rw [show C a = (c a).castSucc by simp only [C, if_neg hm]] at h
      exact hne (recover h.symm).1.symm
  have base : ∀ x ∈ frame, clearAt S C x k.castSucc := by
    intro x hx a ha hxa h
    obtain ⟨he, hm⟩ := recover h
    exact hm ⟨he, x, mem_inter.mpr ⟨hxa, hx⟩⟩
  have free : ∀ x ∈ low S, clearAt S C x 7 := by
    intro x hx a ha hxa h
    obtain ⟨hf, hs⟩ := mem_filter.mp hx
    have := large ha hf hxa ((spare a).mp h).1
    omega
  have unique : ∀ a ∈ S, mark a → ∀ b ∈ S, mark b → a = b := by
    rintro a ha ⟨hka, x, hx⟩ b hb ⟨hkb, y, hy⟩
    obtain ⟨xa, xf⟩ := mem_inter.mp hx
    obtain ⟨yb, yf⟩ := mem_inter.mp hy
    have xy : x = y := card_le_one_iff.mp hatmost
      (mem_filter.mpr ⟨xf, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, xa⟩, hka⟩⟩)
      (mem_filter.mpr ⟨yf, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, yb⟩, hkb⟩⟩)
    by_contra ne
    subst y
    exact hc a ha b hb ne ⟨x, mem_inter.mpr ⟨xa, yb⟩⟩ (hka.trans hkb.symm)
  have ls : low S ⊆ frame := filter_subset _ _
  obtain ⟨W, hsub, hcount, hw⟩ : ∃ W : Block, W ⊆ outer ∧
      2 + (low S).card ≤ W.card ∧ ∀ v ∈ W, clearAt S C v 7 := by
    by_cases hex : ∃ a ∈ S, mark a
    · obtain ⟨a, ha, hma⟩ := hex
      obtain ⟨x, hx⟩ := hma.2
      obtain ⟨xa, xf⟩ := mem_inter.mp hx
      have hn : x ∉ low S := fun hx => free x hx a ha xa ((spare a).mpr hma)
      have lt := card_lt_card (show low S ⊂ frame from ⟨ls, fun h => hn (h xf)⟩)
      rw [frame_card] at lt
      refine ⟨outer \ a, sdiff_subset, ?_, ?_⟩
      · rw [card_sdiff, outer_card, hpair a ha]
        omega
      · intro v hv b hb hvb eq
        have := unique a ha hma b hb ((spare b).mp eq)
        subst b
        exact (mem_sdiff.mp hv).2 hvb
    · refine ⟨outer, Subset.rfl, ?_, ?_⟩
      · have hle := card_le_card ls
        rw [frame_card] at hle
        rw [outer_card]
        omega
      · intro v _ a ha _ he
        exact hex ⟨a, ha, (spare a).mp he⟩
  obtain ⟨z, zi, zk, zo, zl⟩ := cone_choices hrow C k
  refine ⟨⟨k, C, z, W, proper, base, zi, zk, zo, zl, free, hsub, hcount, hw⟩, ?_⟩
  intro i a ha hit h
  exact hp i a ha hit (recover h).1

/- Two finite systems of distinct representatives, one for ordinary colors and
one for the extra color on rows with at most one prescribed block. -/
private theorem rep_exists {α β : Type} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (s : Finset α) (pool : α → Finset β)
    (hall : ∀ t ⊆ s, t.card ≤ (t.biUnion pool).card) :
    ∃ f : α → β, Set.InjOn f (s : Set α) ∧ ∀ x ∈ s, f x ∈ pool x := by
  have h : ∀ t : Finset s, t.card ≤ (t.biUnion (fun x => pool x.1)).card := by
    intro t
    have hsub : t.image Subtype.val ⊆ s := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact x.2
    have hh := hall _ hsub
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at hh
    exact hh
  obtain ⟨r,hr,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : s => pool x.1)).mp h
  let f (x : α) := if hx : x ∈ s then r ⟨x,hx⟩ else Classical.arbitrary β
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy eq
    change x ∈ s at hx
    change y ∈ s at hy
    simp only [f, dif_pos hx, dif_pos hy] at eq
    exact congrArg Subtype.val (hr eq)
  · intro x hx
    simpa only [f, dif_pos hx] using hmem ⟨x,hx⟩

private abbrev AbsSlot := Point × Fin 3
private def coneSlots : Finset AbsSlot := {cone} ×ˢ univ
private def frameSlots (X : Block) : Finset AbsSlot := X ×ˢ {0,1}
private def slots (S : Blocks) : Finset AbsSlot := coneSlots ∪ frameSlots (blank S)
private def choices {S : Blocks} (D : Preset S) (d : AbsSlot) : Finset (Fin 7) :=
  univ.filter fun i => if d.1 = cone then ∀ x ∈ frame, i.castSucc ≠ D.z x
    else i.castSucc ≠ D.k.castSucc ∧ i.castSucc ≠ D.z d.1

private theorem slots_cone : coneSlots.card = 3 := by
  simp [coneSlots]
private theorem slots_frame (X : Block) : (frameSlots X).card = X.card * 2 := by
  rw [frameSlots, card_product]
  rfl

private theorem slot_cases {S : Blocks} {d : AbsSlot} (hd : d ∈ slots S) :
    d.1 = cone ∨ d.1 ∈ blank S ∧ d.2 ∈ ({0,1} : Finset (Fin 3)) := by
  rw [slots, mem_union] at hd
  exact hd.imp (fun h => mem_singleton.mp (mem_product.mp h).1) mem_product.mp

private theorem choices_bound {S : Blocks} (D : Preset S) (d : AbsSlot) :
    3 ≤ (choices D d).card ∧ (d.1 ≠ cone → 5 ≤ (choices D d).card) := by
  let miss := (univ : Finset (Fin 7)) \ choices D d
  let image := miss.image Fin.castSucc
  have hcount : image.card + (choices D d).card = 7 := by
    rw [show image = miss.image Fin.castSucc from rfl, card_image_of_injective _ (Fin.castSucc_injective 7)]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have hbad : ∀ i ∈ miss, i ∉ choices D d := fun _ hi => (mem_sdiff.mp hi).2
  by_cases hc : d.1 = cone
  · have hs : image ⊆ frame.image D.z := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      by_contra he
      refine hbad i hi (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [if_pos hc]
      exact fun x hx eq => he (mem_image.mpr ⟨x,hx,eq.symm⟩)
    have hh := (card_le_card hs).trans card_image_le
    rw [frame_card] at hh
    exact ⟨by omega, fun h => False.elim (h hc)⟩
  · have hs : image ⊆ ({D.k.castSucc,D.z d.1} : Finset (Fin 8)) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      by_contra he
      refine hbad i hi (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [if_neg hc]
      simpa using he
    have hh := (card_le_card hs).trans (card_insert_le _ _)
    rw [card_singleton] at hh
    omega

private theorem ordinary_slots {S : Blocks} (D : Preset S) (hblank : (blank S).card ≤ 2) :
    ∃ f : AbsSlot → Fin 7, Set.InjOn f (slots S : Set AbsSlot) ∧
      ∀ d ∈ slots S, f d ∈ choices D d := by
  apply rep_exists
  intro t ht
  have htot := (card_le_card ht).trans (card_union_le coneSlots (frameSlots (blank S)))
  rw [slots_cone, slots_frame] at htot
  have mono : ∀ d ∈ t, (choices D d).card ≤ (t.biUnion (choices D)).card := by
    intro d hd
    exact card_le_card fun i hi => mem_biUnion.mpr ⟨d,hd,hi⟩
  by_cases small : t.card ≤ 3
  · rcases t.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
    · simp
    exact small.trans ((choices_bound D d).1.trans (mono d hd))
  have b : ∃ d ∈ t, d.1 ≠ cone := by
    by_contra! h
    have sub : t ⊆ coneSlots := fun d hd =>
      mem_product.mpr ⟨mem_singleton.mpr (h d hd), mem_univ _⟩
    exact small ((card_le_card sub).trans slots_cone.le)
  obtain ⟨w,hw,hwn⟩ := b
  by_cases mid : t.card ≤ 5
  · exact mid.trans (((choices_bound D w).2 hwn).trans (mono w hw))
  have c : ∃ d ∈ t, d.1 = cone := by
    by_contra! h
    have sub : t ⊆ frameSlots (blank S) := fun d hd =>
      mem_product.mpr ((slot_cases (ht hd)).resolve_left (h d hd))
    have := card_le_card sub
    rw [slots_frame] at this
    omega
  obtain ⟨u,hu,huc⟩ := c
  have all : t.biUnion (choices D) = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hn
    have absent (d : AbsSlot) (hd : d ∈ t) : i ∉ choices D d :=
      fun h => hn (mem_biUnion.mpr ⟨d,hd,h⟩)
    have haz : ∃ x ∈ frame, i.castSucc = D.z x := by
      by_contra! h
      apply absent _ hu
      exact mem_filter.mpr ⟨mem_univ _, by rw [if_pos huc]; exact h⟩
    obtain ⟨x,hx,eq⟩ := haz
    have sub : t ⊆ coneSlots ∪ frameSlots {x} := by
      intro d hd
      apply mem_union.mpr
      by_cases dc : d.1 = cone
      · exact Or.inl (mem_product.mpr ⟨mem_singleton.mpr dc, mem_univ _⟩)
      obtain ⟨db,dt⟩ := (slot_cases (ht hd)).resolve_left dc
      refine Or.inr (mem_product.mpr ⟨mem_singleton.mpr ?_,dt⟩)
      by_contra ne
      apply absent d hd
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [if_neg dc,eq]
      exact ⟨D.z_k x hx,fun he => ne (D.z_inj (mem_filter.mp db).1 hx he.symm)⟩
    have hh := (card_le_card sub).trans (card_union_le _ _)
    rw [slots_cone,slots_frame,card_singleton] at hh
    omega
  rw [all,card_univ,Fintype.card_fin]
  omega

private def reserved (S : Blocks) (p : Fin 7 → Point) (f : AbsSlot → Fin 7) (x : Point) : Block :=
  if (row S x).card = 0 then ({0,1} : Finset (Fin 3)).image (fun j => p (f (x,j)))
  else (row S x).biUnion (fun e => e ∩ outer)

private theorem extra_slots {S : Blocks} (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (D : Preset S) (p : Fin 7 → Point) (f : AbsSlot → Fin 7) :
    ∃ j : Point → Point, Set.InjOn j (low S : Set Point) ∧
      ∀ x ∈ low S, j x ∈ D.W \ reserved S p f x := by
  apply rep_exists (low S) (fun x => D.W \ reserved S p f x)
  intro t ht
  rcases t.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  have bound : (reserved S p f x).card ≤ 2 := by
    unfold reserved
    split
    · exact card_image_le.trans (by decide)
    · have one := (mem_filter.mp (ht hx)).2
      refine (card_biUnion_le_card_mul _ _ 2 ?_).trans (by omega)
      intro e he
      exact (hpair e (mem_filter.mp he).1).le
  have hsize := D.sp_card
  have total := card_le_card ht
  refine le_trans ?_ (card_le_card (show D.W \ reserved S p f x ⊆ _ from
    fun i hi => mem_biUnion.mpr ⟨x,hx,hi⟩))
  have hh := card_le_card_sdiff_add_card (s := D.W) (t := reserved S p f x)
  omega

private theorem blank_clear {S : Blocks} {x : Point} (hx : x ∈ blank S) :
    ∀ a ∈ S, x ∉ a := by
  intro a ha hxa
  have hm : a ∈ row S x := mem_filter.mpr ⟨ha,hxa⟩
  rw [card_eq_zero.mp (mem_filter.mp hx).2] at hm
  exact notMem_empty _ hm

private theorem no_collision {S : Blocks} {p : Fin 7 → Point} {f : AbsSlot → Fin 7}
    {D : Preset S} {j : Point → Point}
    (hj : ∀ x ∈ low S, j x ∈ D.W \ reserved S p f x)
    (d : AbsSlot) (hd : d ∈ slots S) (hx : d.1 ∈ low S) : p (f d) ≠ j d.1 := by
  have dn : d.1 ≠ cone := by
    intro he
    exact cone_not_mem_frame (he ▸ (mem_filter.mp hx).1)
  obtain ⟨db,dt⟩ := (slot_cases hd).resolve_left dn
  intro he
  apply (mem_sdiff.mp (hj _ hx)).2
  rw [reserved, if_pos (mem_filter.mp db).2]
  exact mem_image.mpr ⟨d.2,dt,he⟩

private def ordinaryEdge (p : Fin 7 → Point) (f : AbsSlot → Fin 7) (d : AbsSlot) :
    Point × Point := (d.1, p (f d))

private def absorbSet (S : Blocks) (p : Fin 7 → Point) (f : AbsSlot → Fin 7)
    (j : Point → Point) : Grid :=
  (slots S).image (ordinaryEdge p f) ∪ (low S).image (fun x => (x,j x))

private theorem row_bound {S : Blocks} (D : Preset S) {p : Fin 7 → Point} (ha : avail p)
    {f : AbsSlot → Fin 7} (hf : Set.InjOn f (slots S : Set AbsSlot))
    {j : Point → Point} (hj : ∀ x ∈ low S, j x ∈ D.W \ reserved S p f x)
    (x : Point) (I : Finset (Fin 3)) (hI : ∀ a ∈ I, (x,a) ∈ slots S) :
    I.card + (if x ∈ low S then 1 else 0) ≤
      ((absorbSet S p f j).filter fun e => e.1 = x).card := by
  let e (a : Fin 3) := ordinaryEdge p f (x,a)
  have sub : I.image e ⊆ (absorbSet S p f j).filter fun e => e.1 = x := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨(x,a), hI _ ha, rfl⟩)), rfl⟩
  have he : (I.image e).card = I.card := by
    apply card_image_of_injOn
    intro a h b k eq
    have ee := ha.1 (congrArg Prod.snd eq : p (f (x,a)) = p (f (x,b)))
    exact congrArg Prod.snd (hf (hI _ h) (hI _ k) ee)
  rw [← he]
  split
  · rename_i hx
    have hm : (x,j x) ∈ (absorbSet S p f j).filter fun e => e.1 = x :=
      mem_filter.mpr ⟨mem_union.mpr (Or.inr (mem_image.mpr ⟨x,hx,rfl⟩)),rfl⟩
    have hnot : (x,j x) ∉ I.image e := by
      intro h
      obtain ⟨a,hm,eq⟩ := mem_image.mp h
      exact no_collision (D := D) hj (x,a) (hI _ hm) hx (congrArg Prod.snd eq)
    rw [← card_insert_of_notMem hnot]
    exact card_le_card (insert_subset hm sub)
  · rw [Nat.add_zero]
    exact card_le_card sub
private theorem absorb {S : Blocks} (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hcone : ∀ a ∈ S, cone ∉ a) (hblank : (blank S).card ≤ 2)
    (D : Preset S) {p : Fin 7 → Point} (ha : avail p)
    (hp : ∀ i, clearAt S D.C (p i) i.castSucc) :
    ∃ (R : Grid) (g : Point → Point → Fin 8),
      R ⊆ cross S ∧
      (∀ x v, (x,v) ∈ R → clearAt S D.C x (g x v) ∧ clearAt S D.C v (g x v)) ∧
      (∀ x ∈ frame, ∀ v, (x,v) ∈ R → g x v ≠ D.k.castSucc ∧ g x v ≠ D.z x) ∧
      (∀ v, (cone,v) ∈ R → ∀ x ∈ frame, g cone v ≠ D.z x) ∧
      (∀ x v w, (x,v) ∈ R → (x,w) ∈ R → g x v = g x w → v = w) ∧
      (∀ x y v, (x,v) ∈ R → (y,v) ∈ R → g x v = g y v → x = y) ∧
      3 ≤ (R.filter fun p => p.1 = cone).card ∧
      ∀ x ∈ frame, 3 ≤ 2 * (row S x).card + (R.filter fun p => p.1 = x).card := by
  obtain ⟨f,hf,hchoice⟩ := ordinary_slots D hblank
  obtain ⟨j,hj,havoid⟩ := extra_slots hpair D p f
  let R := absorbSet S p f j
  let g (x v : Point) : Fin 8 := if x ∈ low S ∧ v = j x then 7
    else (Function.invFun p v).castSucc
  have casesR (x v : Point) (h : (x,v) ∈ R) :
      (∃ d ∈ slots S, x = d.1 ∧ v = p (f d) ∧ g x v = (f d).castSucc) ∨
      (x ∈ low S ∧ v = j x ∧ g x v = 7) := by
    rcases mem_union.mp h with ho | he
    · obtain ⟨d,hd,eq⟩ := mem_image.mp ho
      have ex : x = d.1 := (congrArg Prod.fst eq).symm
      have ev : v = p (f d) := (congrArg Prod.snd eq).symm
      refine Or.inl ⟨d,hd,ex,ev,?_⟩
      have hn : ¬ (x ∈ low S ∧ v = j x) := by
        rw [ex,ev]
        exact fun h => no_collision (D := D) havoid d hd h.1 h.2
      change (if x ∈ low S ∧ v = j x then 7 else (Function.invFun p v).castSucc) = _
      rw [if_neg hn, ev, Function.leftInverse_invFun ha.1 (f d)]
    · obtain ⟨a,ha,eq⟩ := mem_image.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Or.inr ⟨ha,rfl,by simp [g,ha]⟩
  have nonseven (i : Fin 7) : i.castSucc ≠ (7 : Fin 8) := Fin.castSucc_ne_last i
  have valid (x v : Point) (h : (x,v) ∈ R) :
      (x,v) ∈ cross S ∧ clearAt S D.C x (g x v) ∧ clearAt S D.C v (g x v) ∧
      (x ∈ frame → g x v ≠ D.k.castSucc ∧ g x v ≠ D.z x) ∧
      (x = cone → ∀ y ∈ frame, g x v ≠ D.z y) := by
    rcases casesR x v h with ⟨d,hd,rfl,rfl,eq⟩ | ⟨hx,rfl,eq⟩
    · rw [eq]
      have ch := (mem_filter.mp (hchoice _ hd)).2
      have hd0 : d.1 ∉ outer ∧ ∀ a ∈ S, d.1 ∉ a := by
        rcases slot_cases hd with hc | ⟨hb,_⟩
        · rw [hc]
          exact ⟨cone_not_mem_outer,hcone⟩
        exact ⟨disjoint_left.mp frame_disjoint_outer (mem_filter.mp hb).1,blank_clear hb⟩
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hd0.1⟩,
          ha.2 _⟩,?_⟩, ?_, hp _, ?_, ?_⟩
      · exact fun a ha hs => hd0.2 a ha (hs (by simp))
      · exact fun a ha hm => False.elim (hd0.2 a ha hm)
      · intro hframe
        have hn : d.1 ≠ cone := fun he => cone_not_mem_frame (he ▸ hframe)
        rw [if_neg hn] at ch
        exact ch
      · intro he
        rw [if_pos he] at ch
        exact ch
    · rw [eq]
      have hf0 := (mem_filter.mp hx).1
      obtain ⟨hw,hv⟩ := mem_sdiff.mp (havoid x hx)
      have ho := D.sp_sub hw
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
        disjoint_left.mp frame_disjoint_outer hf0⟩,ho⟩,?_⟩,D.sp_low x hx,D.sp_ok _ hw,?_,?_⟩
      · intro a ha hs
        have hxa : x ∈ a := hs (by simp)
        by_cases hz : (row S x).card = 0
        · exact blank_clear (mem_filter.mpr ⟨hf0,hz⟩) a ha hxa
        apply hv
        rw [reserved,if_neg hz]
        exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hxa⟩,mem_inter.mpr ⟨hs (by simp),ho⟩⟩
      · exact fun _ => ⟨(nonseven _).symm,(D.z_low _ hx).symm⟩
      · intro he
        exact False.elim (cone_not_mem_frame (he ▸ hf0))
  refine ⟨R,g,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,v⟩ h
    exact (valid x v h).1
  · intro x v h
    exact ⟨(valid x v h).2.1,(valid x v h).2.2.1⟩
  · intro x hx v h
    exact (valid x v h).2.2.2.1 hx
  · intro v h
    exact (valid cone v h).2.2.2.2 rfl
  · intro x v w h k eq
    rcases casesR x v h with ⟨a,_,_,rfl,ea⟩ | ⟨_,rfl,ea⟩ <;>
      rcases casesR x w k with ⟨b,_,_,rfl,eb⟩ | ⟨_,rfl,eb⟩
    · exact congrArg p (Fin.castSucc_injective 7 (ea.symm.trans (eq.trans eb)))
    · exact False.elim (nonseven _ (ea.symm.trans (eq.trans eb)))
    · exact False.elim (nonseven _ (eb.symm.trans (eq.symm.trans ea)))
    · rfl
  · intro x y v h k eq
    rcases casesR x v h with ⟨a,ha',rfl,eva,ea⟩ | ⟨hx,eva,ea⟩ <;>
      rcases casesR y v k with ⟨b,hb',rfl,evb,eb⟩ | ⟨hy,evb,eb⟩
    · exact congrArg Prod.fst (hf ha' hb' (ha.1 (eva.symm.trans evb)))
    · exact False.elim (nonseven _ (ea.symm.trans (eq.trans eb)))
    · exact False.elim (nonseven _ (eb.symm.trans (eq.symm.trans ea)))
    · exact hj hx hy (eva.symm.trans evb)
  · have bound := row_bound D ha hf havoid cone univ (fun _ _ =>
      mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩)))
    exact (Nat.le_add_right 3 _).trans bound
  · intro x hx
    by_cases hz : (row S x).card = 0
    · have hl : x ∈ low S := mem_filter.mpr ⟨hx,by omega⟩
      have hb : x ∈ blank S := mem_filter.mpr ⟨hx,hz⟩
      have bound := row_bound D ha hf havoid x {0,1} (fun _ ht =>
        mem_union.mpr (Or.inr (mem_product.mpr ⟨hb,ht⟩)))
      rw [if_pos hl,show ({0,1} : Finset (Fin 3)).card = 2 by decide] at bound
      exact bound.trans (Nat.le_add_left _ _)
    by_cases h1 : (row S x).card ≤ 1
    · have hl : x ∈ low S := mem_filter.mpr ⟨hx,h1⟩
      have bound := row_bound D ha hf havoid x ∅ (by simp)
      rw [if_pos hl,card_empty] at bound
      change 3 ≤ 2 * (row S x).card + ((absorbSet S p f j).filter fun e => e.1 = x).card
      omega
    · omega

/- Each point of the displayed domain has at least one color witness.
   Check all intersections of the four kinds of blocks before choosing witnesses. -/
private def Ink {S : Blocks} (D : Preset S) (R : Grid) (g : Point → Point → Fin 8)
    (a : Block) (i : Fin 8) : Prop :=
  (a = frame ∧ i = D.k.castSucc) ∨
    (∃ x ∈ frame, a = {cone,x} ∧ i = D.z x) ∨
    (a ∈ S ∧ i = D.C a) ∨
    (∃ x v, (x,v) ∈ R ∧ a = {x,v} ∧ i = g x v)

private theorem join {S : Blocks} (D : Preset S) {R : Grid} {g : Point → Point → Fin 8}
    (hc : ∀ a ∈ S, cone ∉ a) (hr : R ⊆ cross S)
    (hg : ∀ x v, (x,v) ∈ R → clearAt S D.C x (g x v) ∧ clearAt S D.C v (g x v))
    (hf : ∀ x ∈ frame, ∀ v, (x,v) ∈ R → g x v ≠ D.k.castSucc ∧ g x v ≠ D.z x)
    (hb : ∀ v, (cone,v) ∈ R → ∀ x ∈ frame, g cone v ≠ D.z x)
    (hrow : ∀ x v w, (x,v) ∈ R → (x,w) ∈ R → g x v = g x w → v = w)
    (hcol : ∀ x y v, (x,v) ∈ R → (y,v) ∈ R → g x v = g y v → x = y) :
    ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c := by
  have chooseInk (a : ↑(base ∪ S ∪ crossPairs R)) : ∃ i, Ink D R g a.val i := by
    rcases mem_union.mp a.property with m|m
    · rcases mem_union.mp m with h|h
      · rcases mem_insert.mp h with h|h
        · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
        · obtain ⟨x,hx,eq⟩ := mem_image.mp h
          exact ⟨_,Or.inr (Or.inl ⟨x,hx,eq.symm,rfl⟩)⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))⟩
    · obtain ⟨⟨x,v⟩,m',eq⟩ := mem_image.mp m
      exact ⟨_,Or.inr (Or.inr (Or.inr ⟨x,v,m',eq.symm,rfl⟩))⟩
  have fs {a : Block} (m : a ∈ S) (meet : (frame ∩ a).Nonempty) :
      D.C a ≠ D.k.castSucc := by
    obtain ⟨v,h⟩ := meet
    exact D.base v (mem_inter.mp h).1 a m (mem_inter.mp h).2
  have fr {a v : Point} (m : (a,v) ∈ R)
      (meet : (frame ∩ ({a,v} : Block)).Nonempty) : g a v ≠ D.k.castSucc := by
    obtain ⟨w,h⟩ := meet
    obtain ⟨wf,wm⟩ := mem_inter.mp h
    rcases (show w = a ∨ w = v by simpa using wm) with rfl|rfl
    · exact (hf _ wf _ m).1
    · exact (disjoint_left.mp frame_disjoint_outer wf (cross_side (hr m)).2.1).elim
  have bs {x : Point} (hx : x ∈ frame) {a : Block} (m : a ∈ S)
      (meet : (({cone,x} : Block) ∩ a).Nonempty) : D.C a ≠ D.z x := by
    obtain ⟨v,h⟩ := meet
    obtain ⟨vm,va⟩ := mem_inter.mp h
    rcases (show v = cone ∨ v = x by simpa using vm) with rfl|rfl
    · exact (hc a m va).elim
    · exact D.z_ok _ hx _ m va
  have br {x : Point} (hx : x ∈ frame) {a v : Point} (m : (a,v) ∈ R)
      (meet : (({cone,x} : Block) ∩ {a,v}).Nonempty) : g a v ≠ D.z x := by
    obtain ⟨w,h⟩ := meet
    obtain ⟨wm,wn⟩ := mem_inter.mp h
    have wm' : w = cone ∨ w = x := by simpa using wm
    have wn' : w = a ∨ w = v := by simpa using wn
    rcases wm' with rfl|rfl <;> rcases wn' with rfl|rfl
    · exact hb _ m _ hx
    · exact (cone_not_mem_outer (cross_side (hr m)).2.1).elim
    · exact (hf _ hx _ m).2
    · exact (disjoint_left.mp frame_disjoint_outer hx (cross_side (hr m)).2.1).elim
  have sr {b : Block} (mb : b ∈ S) {a v : Point} (m : (a,v) ∈ R)
      (meet : (b ∩ {a,v}).Nonempty) : D.C b ≠ g a v := by
    obtain ⟨w,h⟩ := meet
    obtain ⟨wb,wn⟩ := mem_inter.mp h
    rcases (show w = a ∨ w = v by simpa using wn) with rfl|rfl
    · exact (hg _ _ m).1 b mb wb
    · exact (hg _ _ m).2 b mb wb
  have rr {x y v w : Point} (m : (x,v) ∈ R) (n : (y,w) ∈ R)
      (ne : ({x,v} : Block) ≠ {y,w})
      (meet : (({x,v} : Block) ∩ {y,w}).Nonempty) : g x v ≠ g y w := by
    intro eq
    obtain ⟨u,h⟩ := meet
    obtain ⟨a,b⟩ := mem_inter.mp h
    have a' : u = x ∨ u = v := by simpa using a
    have b' : u = y ∨ u = w := by simpa using b
    rcases a' with rfl|rfl <;> rcases b' with rfl|rfl
    · exact ne (by rw [hrow _ _ _ m n eq])
    · exact (cross_side (hr m)).1 (cross_side (hr n)).2.1
    · exact (cross_side (hr n)).1 (cross_side (hr m)).2.1
    · exact ne (by rw [hcol _ _ _ m n eq])
  have safe {a b : Block} {i j : Fin 8} (hm : Ink D R g a i) (hn : Ink D R g b j)
      (ne : a ≠ b) (meet : (a ∩ b).Nonempty) : i ≠ j := by
    rcases hm with ⟨rfl,rfl⟩|⟨x,hx,rfl,rfl⟩|⟨ha,rfl⟩|⟨x,v,hm,rfl,rfl⟩ <;>
      rcases hn with ⟨rfl,rfl⟩|⟨y,hy,rfl,rfl⟩|⟨he,rfl⟩|⟨y,w,hn,rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (D.z_k _ hy).symm
    · exact (fs he meet).symm
    · exact (fr hn meet).symm
    · exact D.z_k _ hx
    · exact fun eq => ne (by rw [D.z_inj hx hy eq])
    · exact (bs hx he meet).symm
    · exact (br hx hn meet).symm
    · exact fs ha (by rwa [inter_comm])
    · exact bs hy ha (by rwa [inter_comm])
    · exact D.proper _ ha _ he ne meet
    · exact sr ha hn meet
    · exact fr hm (by rwa [inter_comm])
    · exact br hy hm (by rwa [inter_comm])
    · exact (sr he hm (by rwa [inter_comm])).symm
    · exact rr hm hn ne meet
  choose c h using chooseInk
  exact ⟨c, fun a b ne meet => safe (h a) (h b) (ne ∘ Subtype.ext) meet⟩

private theorem solve (cert : bGoal oB21) (S : Blocks)
    (hpair : ∀ a ∈ S, (a ∩ outer).card = 2)
    (hshape : ∀ a ∈ S, cone ∉ a ∧ 2 ≤ (a ∩ outer).card ∧ (a ∩ frame).card ≤ 1 ∧ a.card ≤ 4)
    (hl : linear S)
    (hcov : ∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ a ∈ S, x ∈ a ∧ y ∈ a)
    (hsupp : ∀ v ∈ outer, ∃ a ∈ S, 3 ≤ a.card ∧ v ∈ a) :
    ∃ R : Grid, R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c := by
  have hcone := fun a h => (hshape a h).1
  have ht := tagged hpair hcone hsupp
  have hblank := few_blank hpair hl ht
  have hrow : ∀ x ∈ frame, (row S x).card ≤ 3 :=
    fun _ h => (row_count hpair hl (disjoint_left.mp frame_disjoint_outer h)).2
  obtain ⟨c,p,hc,hp,free⟩ := project cert hpair hl (fun a h => (hshape a h).2.2.1) hcone hcov
  obtain ⟨D,ok⟩ := prepare hpair hrow hc free
  obtain ⟨R,g,sub,allow,base_ok,cone_ok,rows,cols,large,enough⟩ :=
    absorb hpair hcone hblank D hp ok
  exact ⟨R,sub, fits_after hpair hl ht sub large enough,
    join D hcone sub allow base_ok cone_ok rows cols⟩

end ConeSeven

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro S hp hs hl cov _ _ supp _
  exact ConeSeven.solve PairRainbow.board21 S hp hs hl cov supp
