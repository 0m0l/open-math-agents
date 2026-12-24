import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-!
# The eight-point interval for Erdős Problem 19

Proof by @sturdy4days of H3 in @wqty123's PR #284148. This proves the
full interval, including the subdivisions of PR #284145.

Deleting the designated block leaves five to ten blocks on eight points.
We check a list of representatives by adding one block at a time. For
each representative we verify an explicit relabeling for every allowed
extension. The tables cover a larger family than necessary, since this
argument uses only linearity and the block sizes.

The original family covers twelve points. Four points occur only in the
deleted block. Give that block color 12. On every residual representative
we verify a coloring with colors 0 through 11, including the pairs except
those internal to a residual block or to the four private points. Adding
another point to the deleted block can only remove more pairs. This
color-saving observation was developed in parallel for the neighboring
nine-point case.

The proof uses kernel computation for the finite tables. The lemmas below
justify the representation, the extension test and the color test.
-/

namespace E19Eight

open Finset

-- A block is the bit mask of its points. A row is a list of blocks.
private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val

private def choices (L : List ℕ) : List ℕ :=
  (List.range 256).filter fun a =>
    let r := (sel a).length
    3 ≤ r && r ≤ 5 && L.all (fun b => (sel (a &&& b)).length ≤ 1)

private def point (p : ℕ) (i : Fin 13) : Fin 13 :=
  if i.val < 8 then ⟨(p >>> (3 * i.val)) % 8, Nat.lt_trans
    (Nat.mod_lt _ (by decide : 0 < 8)) (by decide : 8 < 13)⟩ else i

private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0

-- Each extension record stores the new block and the child index in
-- the low two bytes, then the permutation and its inverse in three-bit
-- fields. The inverse check is enough to prove bijectivity on a finite set.
private def related (L : List ℕ) (R : List (List ℕ)) (z : ℕ) : Bool :=
  let a := z % 256
  let j := (z >>> 8) % 256
  let p := z >>> 16
  let q := z >>> 40
  let T := (a :: L).map (move p)
  let K := R[j]?.getD []
  (verts.all fun i => point q (point p i) == i) &&
    j < R.length && (T.all fun x => K.contains x) && (K.all fun x => T.contains x)

private def grows (L : List ℕ) (R : List (List ℕ)) (Z : List ℕ) : Bool :=
  (Z.map (fun z => z % 256) == choices L) && Z.all (related L R)

private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i ≠ j)).map (fun j => one i ||| one j)

-- Each color has six 13-bit slots. Empty slots are zero. Membership
-- in the union of colors is recorded by a bit indexed by the block mask.
private def lines (t : ℕ) (i : Fin 13) : List ℕ :=
  (List.range 6).map (fun j => (t >>> (13 * (6 * i.val + j))) % 8192)

private def seen (L : List ℕ) : ℕ :=
  L.foldr (fun a b => (1 <<< a) ||| b) 0

private def palette := verts.filter (fun i => i ≠ 12)

-- Mask 3840 consists of points 8, 9, 10, 11. Pairs among these
-- four points are covered by the deleted block. Every other required
-- pair and every residual block must appear among colors 0 through 11.
private def paints (L : List ℕ) (t : ℕ) : Bool :=
  let s := seen (palette.flatMap (lines t))
  (L.all fun a => s.testBit a) &&
    (pairs.all fun a => s.testBit a || (3840 :: L).any fun b => a &&& b == a) &&
    (verts.all fun i => (lines t i).all fun a =>
      (lines t i).all fun b => a == b || a &&& b == 0)

private def finishes (L T : List ℕ) : Bool := T.any (paints L)

private def audit (S : List (List ℕ)) (Z : List (List ℕ))
    (f : List ℕ → List ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2

private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 8
private def paintable (F : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    B ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

private theorem vmem (i : Fin 13) : i ∈ verts := by simp [verts]

private theorem emem {i : Fin 13} {a : ℕ} : i ∈ edge a ↔ a.testBit i.val = true := by
  simp [edge, sel, vmem]

private theorem ecard (a : ℕ) : (edge a).card = (sel a).length := by
  apply List.toFinset_card_of_nodup
  exact (List.nodup_finRange 13).filter _

private theorem einter (a b : ℕ) : edge (a &&& b) = edge a ∩ edge b := by
  ext i
  simp [emem]

private theorem eadd (a : ℕ) (j : Fin 13) : edge (one j ||| a) = insert j (edge a) := by
  ext i
  simp only [emem, one, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
  rw [eq_comm]

private theorem eempty : edge 0 = ∅ := by
  ext i
  simp [emem]

private theorem scode (A : Finset (Fin 13)) (ha : A ⊆ smallSet) :
    ∃ a < 256, edge a = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by decide, eempty⟩
  | @insert i A _ ih =>
    obtain ⟨a, ha', hA⟩ := ih (Finset.insert_subset_iff.mp ha).2
    have hi := (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ha).1).2
    refine ⟨one i ||| a, ?_, by rw [eadd, hA]⟩
    exact Nat.or_lt_two_pow (n := 8) (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) ha'

private theorem pair_mem {A : Finset (Fin 13)} (h : A.card = 2) :
    ∃ a ∈ pairs, edge a = A := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
  refine ⟨one i ||| one j, List.mem_flatMap.mpr ⟨i, vmem i,
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨vmem j, by simpa using hij⟩, rfl⟩⟩, ?_⟩
  rw [eadd]
  have h1 : edge (one j) = {j} := by simpa [eempty] using eadd 0 j
  rw [h1]

private theorem smem {A : Finset (Fin 13)} {L : List ℕ} :
    A ∈ sys L ↔ ∃ a ∈ L, edge a = A := by simp [sys]

private theorem seen_iff (L : List ℕ) (a : ℕ) : (seen L).testBit a ↔ a ∈ L := by
  induction L with
  | nil => simp [seen]
  | cons x xs ih =>
    change ((1 <<< x) ||| seen xs).testBit a ↔ _
    rw [Nat.shiftLeft_eq, one_mul]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons]
    rw [eq_comm]

private theorem cover_of_paints (L : List ℕ) (t : ℕ) (ht : paints L t)
    (X : Finset (Fin 13)) (hx : edge 3840 ⊆ X) :
    paintable (insert X (sys L)) := by
  simp only [paints, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at ht
  let F := insert X (sys L)
  let D := F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
  have cov (A : Finset (Fin 13)) (ha : A ∈ D) :
      ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
    by_cases heq : A = X
    · exact ⟨12, Or.inl ⟨rfl, heq⟩⟩
    have aux (a : ℕ) (h : (seen (palette.flatMap (lines t))).testBit a) (he : edge a = A) :
        ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
      obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp ((seen_iff _ _).mp h)
      have hn : i ≠ 12 := of_decide_eq_true (List.mem_filter.mp hi).2
      exact ⟨i, Or.inr ⟨hn, smem.mpr ⟨a, hm, he⟩⟩⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a, hL, he⟩ := smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
      exact aux a (ht.1.1 a hL) he
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨a, hp, he⟩ := pair_mem (Finset.mem_powersetCard.mp ha).2
    rcases ht.1.2 a hp with h | h
    · exact aux a h he
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    have hand : a &&& b = a := eq_of_beq h
    have hc := einter a b
    rw [hand, he] at hc
    have hsub : A ⊆ edge b :=
      fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hh)).2
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hnot X (Finset.mem_insert_self _ _) (hsub.trans hx)).elim
    · exact (hnot (edge b) (Finset.mem_insert_of_mem
        (smem.mpr ⟨b, hb, rfl⟩)) hsub).elim
  classical
  choose c hc using cov
  refine ⟨fun A => if h : A ∈ D then c A h else 0, ?_⟩
  intro A B ha hb hne meet heq
  change A ∈ D at ha
  change B ∈ D at hb
  simp only [dif_pos ha, dif_pos hb] at heq
  have hb' := hc B hb
  rw [← heq] at hb'
  rcases hc A ha with ⟨h, hA⟩ | ⟨h, hA⟩
  · rcases hb' with ⟨_, hB⟩ | ⟨hn, _⟩
    · exact hne (hA.trans hB.symm)
    · exact hn h
  rcases hb' with ⟨he, _⟩ | ⟨_, hB⟩
  · exact h he
  obtain ⟨a, ha', rfl⟩ := smem.mp hA
  obtain ⟨b, hb'', rfl⟩ := smem.mp hB
  rcases ht.2 (c _ ha) (vmem _) a ha' b hb'' with h | h
  · exact hne (congrArg edge (eq_of_beq h))
  have h0 : a &&& b = 0 := eq_of_beq h
  rw [← einter, h0, eempty] at meet
  exact Finset.not_nonempty_empty meet

private theorem testmove (p a : ℕ) (i : Fin 13) :
    (move p a).testBit i.val ↔ ∃ j ∈ sel a, point p j = i := by
  unfold move
  generalize sel a = S
  induction S with
  | nil => simp
  | cons j S ih =>
    have hbit : (one (point p j)).testBit i.val = true ↔ point p j = i := by
      simp [one, Nat.testBit_two_pow, Fin.ext_iff]
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, hbit, List.mem_cons]
    constructor
    · rintro (h | ⟨k, hk, he⟩)
      · exact ⟨j, Or.inl rfl, h⟩
      · exact ⟨k, Or.inr hk, he⟩
    · rintro ⟨k, rfl | hk, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k, hk, he⟩

private theorem moved (p : ℕ) (e : Equiv.Perm (Fin 13)) (he : ∀ i, e i = point p i)
    (a : ℕ) : edge (move p a) = (edge a).map e.toEmbedding := by
  ext i
  rw [emem, testmove, Finset.mem_map]
  simp only [edge, List.mem_toFinset, Equiv.toEmbedding_apply, he]

private def represented (G : Finset (Finset (Fin 13))) (S : List (List ℕ)) : Prop :=
  ∃ L ∈ S, ∃ e : Equiv.Perm (Fin 13), (∀ i, 8 ≤ i.val → e i = i) ∧
    G.image (Finset.map e.toEmbedding) = sys L

private theorem cons_sys (a : ℕ) (L : List ℕ) : sys (a :: L) = insert (edge a) (sys L) := by
  simp [sys]

private theorem audit_sound {S Z : List (List ℕ)} {f : List ℕ → List ℕ → Bool}
    (h : audit S Z f) (L : List ℕ) (hl : L ∈ S) : ∃ z, f L z := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at h
  have he : S.length = Z.length := eq_of_beq h.1
  have hm : L ∈ (S.zip Z).map Prod.fst := by rw [List.map_fst_zip he.le]; exact hl
  obtain ⟨⟨_, z⟩, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, h.2 _ hz⟩

private theorem expands {S R Z : List (List ℕ)}
    (h : audit S Z (fun L => grows L R)) (L : List ℕ) (hl : L ∈ S)
    (a : ℕ) (ha : a ∈ choices L) : represented (sys (a :: L)) R := by
  obtain ⟨zs, hzs⟩ := audit_sound h L hl
  simp only [grows, Bool.and_eq_true, List.all_eq_true] at hzs
  rw [← eq_of_beq hzs.1] at ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have hr := hzs.2 z hz
  let p := z >>> 16
  let q := z >>> 40
  let j := (z >>> 8) % 256
  let K := R[j]?.getD []
  let M := (z % 256 :: L).map (move p)
  simp only [related, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hinv, hj⟩, hmk⟩, hkm⟩ := hr
  have hi : Function.LeftInverse (point q) (point p) := fun i => eq_of_beq (hinv i (vmem i))
  let e := Equiv.ofBijective (point p) (Finite.injective_iff_bijective.mp hi.injective)
  have hK : K ∈ R := by
    dsimp only [K, j]
    rw [List.getElem?_eq_getElem hj]
    exact List.getElem_mem _
  refine ⟨K, hK, e, ?_, ?_⟩
  · intro i hi
    change point p i = i
    exact if_neg (not_lt.mpr hi)
  have he : sys M = sys K := by
    ext A
    rw [smem, smem]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hmk b hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hkm b hb, h⟩⟩
  rw [← he]
  ext A
  rw [Finset.mem_image, smem]
  constructor
  · rintro ⟨B, hb, rfl⟩
    obtain ⟨b, hbm, rfl⟩ := smem.mp hb
    exact ⟨move p b, List.mem_map.mpr ⟨b, hbm, rfl⟩, moved p e (fun _ => rfl) b⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb
    exact ⟨edge c, smem.mpr ⟨c, hcm, rfl⟩, (moved p e (fun _ => rfl) c).symm⟩

private theorem ready {S Z : List (List ℕ)}
    (h : audit S Z finishes) (L : List ℕ) (hl : L ∈ S)
    (X : Finset (Fin 13)) (hx : edge 3840 ⊆ X) : paintable (insert X (sys L)) := by
  obtain ⟨ts, hts⟩ := audit_sound h L hl
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hts
  exact cover_of_paints L t ht X hx

private def regular (H : Finset (Finset (Fin 13))) : Prop :=
  (∀ A ∈ H, (3 ≤ A.card ∧ A.card ≤ 5) ∧ A ⊆ smallSet) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1

private def exhaustive (r : ℕ) (S : List (List ℕ)) : Prop :=
  ∀ H : Finset (Finset (Fin 13)), regular H → H.card = r → represented H S

private theorem maps_twice {F : Finset (Finset (Fin 13))} (e d : Equiv.Perm (Fin 13)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)

private theorem fixed_small (e : Equiv.Perm (Fin 13))
    (he : ∀ i, 8 ≤ i.val → e i = i) {A : Finset (Fin 13)} (hA : A ⊆ smallSet) :
    A.map e.toEmbedding ⊆ smallSet := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hj' := (Finset.mem_filter.mp (hA hj)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (e j).val < 8
  by_contra! h
  have h' : e j = j := e.injective (he _ h)
  rw [h'] at h
  exact (not_lt_of_ge h) hj'

private theorem initial : exhaustive 0 [[]] := by
  intro H _ hh
  refine ⟨[], by simp, Equiv.refl _, fun _ _ => rfl, ?_⟩
  simp [Finset.card_eq_zero.mp hh, sys]

private theorem advance {S R Z : List (List ℕ)} {r : ℕ} (prev : exhaustive r S)
    (test : audit S Z (fun L => grows L R)) : exhaustive (r+1) R := by
  intro H reg hc
  obtain ⟨X,hX⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hsub : H.erase X ⊆ H := Finset.erase_subset _ _
  have reg' : regular (H.erase X) :=
    ⟨fun A hA => reg.1 A (hsub hA),
      fun A hA B hB => reg.2 A (hsub hA) B (hsub hB)⟩
  obtain ⟨L, hL, e, he, hform⟩ := prev (H.erase X) reg' (by
    rw [Finset.card_erase_of_mem hX, hc, Nat.add_sub_cancel])
  obtain ⟨a, ha, hA⟩ := scode (X.map e.toEmbedding) (fixed_small e he (reg.1 X hX).2)
  have hsize : (sel a).length = X.card := by rw [← ecard, hA, Finset.card_map]
  have hel : a ∈ choices L := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ha, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by rw [hsize]; exact (reg.1 X hX).1, ?_⟩
    intro b hb
    have hB : edge b ∈ sys L := smem.mpr ⟨b, hb, rfl⟩
    rw [← hform] at hB
    obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
    rw [← ecard, einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
    exact reg.2 X hX Y (hsub hY) (Finset.mem_erase.mp hY).1.symm
  obtain ⟨K, hK, d, hd, hKd⟩ := expands test L hL a hel
  refine ⟨K, hK, e.trans d, ?_, ?_⟩
  · intro i hi
    simp only [Equiv.trans_apply, he i hi, hd i hi]
  rw [maps_twice]
  have ht : H.image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, ← hform, ← Finset.image_insert, Finset.insert_erase hX]
  rw [ht, hKd]

private theorem pullback {F : Finset (Finset (Fin 13))} (e : Equiv.Perm (Fin 13))
    (hp : paintable (F.image (Finset.map e.toEmbedding))) : paintable F := by
  let L := F.image (Finset.map e.toEmbedding)
  obtain ⟨c, hc⟩ := hp
  have hmem (A : Finset (Fin 13))
      (ha : A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)) :
      A.map e.toEmbedding ∈ L ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ L, ¬ z ⊆ a) := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp ha).2⟩, ?_⟩)
    intro B hB hsub
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    exact hn b hb (Finset.map_subset_map.mp hsub)
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B ha hb hne hmeet
  refine hc _ _ (hmem A ha) (hmem B hb) (fun h => hne (Finset.map_injective _ h)) ?_
  rw [← Finset.map_inter]
  exact hmeet.map

-- Normalize the residual support to points 0 through 7, with point
-- 12 absent from the whole family. All extensions fix points 8 through 12.
private theorem place (U X : Finset (Fin 13))
    (hu : U.card = 8) (hun : (U ∪ X).card = 12) :
    ∃ e : Equiv.Perm (Fin 13), U.map e.toEmbedding = smallSet ∧
      (U ∪ X).map e.toEmbedding = univ.erase 12 := by
  have hs : smallSet.card = 8 := by decide
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq U smallSet (hu.trans hs.symm)
  have hh : (U ∪ X).card < (Finset.univ : Finset (Fin 13)).card := by simp [hun]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  let p := e.trans (Equiv.swap (e y) 12)
  have hpy : p y = 12 := Equiv.swap_apply_left _ _
  refine ⟨p, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hu, hs])
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    have hv' : e v ∈ smallSet := he ▸ Finset.mem_map_of_mem e.toEmbedding hv
    have hne : e v ≠ e y := fun h => hy (Finset.mem_union_left _ ((e.injective h) ▸ hv))
    have h12 : e v ≠ 12 := fun h => (show (12 : Fin 13) ∉ smallSet by decide) (h ▸ hv')
    change Equiv.swap (e y) 12 (e v) ∈ smallSet
    rw [Equiv.swap_apply_of_ne_of_ne hne h12]
    exact hv'
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hun]; decide)
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact hy ((p.injective (h.trans hpy.symm)) ▸ hv)

private theorem solve_family {r : ℕ} {S Z : List (List ℕ)} (hrep : exhaustive r S)
    (hcol : audit S Z finishes) (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13))
    (hv : ∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5)
    (hl : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hc : H.card = r) (hu : (H.biUnion id).card = 8)
    (hun : (H.biUnion id ∪ X).card = 12) : paintable (insert X H) := by
  obtain ⟨e, he, he'⟩ := place (H.biUnion id) X hu hun
  let G := H.image (Finset.map e.toEmbedding)
  have hG : regular G := by
    constructor
    · intro A ha
      obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.card_map]
      refine ⟨hv a h, ?_⟩
      rw [← he]
      exact Finset.map_subset_map.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨a, h, hi⟩)
    · intro A ha B hb hne
      obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hmb, rfl⟩ := Finset.mem_image.mp hb
      rw [← Finset.map_inter, Finset.card_map]
      exact hl a hma b hmb (fun h => hne (congrArg (Finset.map e.toEmbedding) h))
  have hcg : G.card = r := (Finset.card_image_of_injective _
    (Finset.map_injective e.toEmbedding)).trans hc
  obtain ⟨L, hL, d, hd, hLd⟩ := hrep G hG hcg
  let p := e.trans d
  have hd' : smallSet.map d.toEmbedding = smallSet :=
    Finset.eq_of_subset_of_card_le (fixed_small d hd (Finset.Subset.refl _))
      (by rw [Finset.card_map])
  have hud : (univ.erase 12).map d.toEmbedding = univ.erase 12 := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1
      (d.injective (h.trans (hd 12 (by decide)).symm)), Finset.mem_univ _⟩
  have hout : smallSet ∪ X.map p.toEmbedding = univ.erase 12 := by
    have hh := congrArg (Finset.map d.toEmbedding) he'
    rw [Finset.map_union, he, Finset.map_union, hd', hud, Finset.map_map] at hh
    exact hh
  have hpriv : edge 3840 ⊆ X.map p.toEmbedding := by
    rw [show edge 3840 = (univ.erase 12) \ smallSet by decide, ← hout]
    intro i hi
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp h).resolve_left hn
  apply pullback p
  rw [Finset.image_insert, maps_twice]
  change paintable (insert (X.map p.toEmbedding) (G.image (Finset.map d.toEmbedding)))
  rw [hLd]
  exact ready hcol L hL _ hpriv

private def eight_case : Prop :=
  ∀ (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13)),
    (∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    5 ≤ H.card → H.card ≤ 10 → (H.biUnion id).card = 8 →
    (H.biUnion id ∪ X).card = 12 → paintable (insert X H)
-- Tables for the ten possible extension steps. No ninth block can
-- be added. The 29 representatives of sizes five through eight each get
-- a certificate, even when their support is smaller than eight.
private def reps0 : List (List ℕ) := [
  []]

private def reps1 : List (List ℕ) := [
  [224],
  [240],
  [248]]

private def reps2 : List (List ℕ) := [
  [196,56],
  [26,228],
  [13,242],
  [168,112],
  [44,216],
  [22,236],
  [225,30],
  [202,60],
  [27,230]]

private def reps3 : List (List ℕ) := [
  [49,138,76],
  [82,164,56],
  [37,82,156],
  [37,14,216],
  [28,168,112],
  [14,84,184],
  [7,42,220],
  [146,84,56],
  [133,70,60],
  [35,86,184]]

private def reps4 : List (List ℕ) := [
  [69,26,52,168],
  [13,22,168,112],
  [134,44,88,176],
  [11,38,148,120],
  [97,26,44,176],
  [67,14,84,184],
  [38,28,168,112],
  [11,22,76,184],
  [28,164,104,208],
  [134,74,60,208],
  [131,69,62,200],
  [7,138,82,60],
  [7,137,178,108]]

private def reps5 : List (List ℕ) := [
  [133,74,84,56,224],
  [67,134,44,88,176],
  [97,14,146,52,168],
  [67,26,44,196,112],
  [7,137,82,60,224],
  [37,98,84,56,200],
  [134,42,100,88,176],
  [11,145,70,140,120],
  [13,38,146,196,120],
  [7,193,138,82,60],
  [98,44,84,200,176],
  [13,22,138,164,120],
  [11,37,162,140,120],
  [7,137,81,178,108]]

private def reps6 : List (List ℕ) := [
  [131,37,98,84,56,200],
  [19,98,44,196,88,176],
  [49,22,194,100,88,168],
  [35,69,82,44,200,176],
  [133,14,146,84,56,200],
  [11,21,70,162,140,120],
  [14,146,52,196,88,168],
  [7,137,74,146,60,196]]

private def reps7 : List (List ℕ) := [
  [69,137,26,162,44,148,112],
  [69,26,162,44,148,200,112],
  [13,97,22,74,164,56,208],
  [11,37,145,70,162,140,120],
  [14,146,98,52,196,88,168],
  [11,37,193,70,162,140,120]]

private def reps8 : List (List ℕ) := [
  [11,21,161,38,82,196,152,104]]

private def reps9 : List (List ℕ) := [
  ]

private def reps10 : List (List ℕ) := [
  ]

private def paths0 : List (List ℕ) := [
  [4935210224210739207,7241052134118326283,7529281410780430349,7565309108290060302,7534430266701119759,9546886348648284179,
    9835115625310388245,9871143322820018198,9840272178047353111,10123337205515878425,10159364903025508378,10128501454863597851,
    10195384903966130204,10164529152389284125,10169031652506861854,10165175508462141983,11852658998513041443,12140888275175145509,
    12176915972684775462,12146106402442314023,12429109855380635689,12465137552890265642,12434335679258558763,12501157553830887468,
    12470363376784245037,12474865876901822766,12471017431317545519,12717269863727693873,12753297561237323826,12722557260491653427,
    12789317562177945652,12758584958017339701,12763087458134917430,12759246709366915639,12825275990540812344,12794604959060721977,
    12799107459178299706,12795274407021052475,12803602262723658044,12799776907151475261,12800338757594645054,14157939117902856259,
    14446168394564960325,14482196092074590278,14451879118073758023,14734389974770450505,14770417672280080458,14740108394890002763,
    14806437673220702284,14776136092415689037,14780638592533266766,14776851734632530511,15022549983117508689,15058577680627138642,
    15028329976123097427,15094597681567760468,15064357673648783701,15068860173766361430,15065081012681900631,15130556109930627160,
    15100377674692165977,15104880174809743706,15101108710336037467,15109374978355102044,15105611210466460253,15106173060909630046,
    15310217414952943713,15346245112462573666,15316489991046824291,15382265113403195492,15352517688572510565,15357020188690088294,
    15353302602135831143,15418223541766062184,15388537689615892841,15393040189733470570,15389330299789967979,15397534993278828908,
    15393832799920390765,15394394650363560558,15453689389301366896,15424496118595322225,15428998618712899954,15425350301655433843,
    15433493422258258292,15429852801785856629,15430414652229026422,15437926653200171384,15434347605408285305,15434909455851455098,
    15435463609719194236,16459278888266432643,16747508164928536709,16783535862438166662,16757159658370367879,17035729745134026889,
    17071757442643656842,17045388935186612619,17107777443584278668,17081416632712298893,17085919132829876622,17082624976397468303,
    17323889753481085073,17359917450990715026,17333610516419707283,17395937451931336852,17369638213945393557,17374140714062971286,
    17370854254446838423,17431895880294203544,17405658214988775833,17410160715106353562,17406881952100975259,17414655518651711900,
    17411384452231398045,17411946302674567838,17611557185316520097,17647584882826150050,17621770531343434147,17683604883766771876,
    17657798228869120421,17662300728986698150,17659075843900768935,17719563312129638568,17693818229912502697,17698320730030080426,
    17695103541554905771,17702815533575438764,17699606041685328557,17700167892128498350,17755029159664943280,17729776658891932081,
    17734279159009509810,17731123543420371635,17738773962554868148,17735626043550794421,17736187893993964214,17743207193496781240,
    17740120847173223097,17740682697616392890,17741236851484132028,17895283991905632449,17931311689415262402,17909438002638881219,
    17967331690355884228,17945465700164567493,17949968200282145222,17947235911437845191,18003290118718750920,17981485701207949769,
    17985988201325527498,17983263609091982027,17990483004870885836,17987766109222404813,17988327959665574606,18038755966254055632,
    18017444130187379153,18021946630304956882,18019283610957447891,18026441433850315220,18023786111087870677,18024347961531040470,
    18030874664792228312,18028280914710299353,18028842765153469146,18029396919021208284,18070281165524697312,18052909981011018209,
    18057412481128595938,18055242044869378787,18061907284673954276,18059744544999801573,18060306395442971366,18066340515615867368,
    18064239348622230249,18064801199065400042,18065355352933139180,18070281165524697584,18068672579975185137,18069234430418354930,
    18069788584286094068,18070281165524697848]]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check0 : audit reps0 paths0 (fun L => grows L reps1) := by
  decide +kernel

private def paths1 : List (List ℕ) := [
  [5181993566807916551,7487835476715503627,7776064753377607693,7776134022611075086,7564970456292917519,9793669691245461523,
    10081898967907565589,10081968237141032982,9870812367639150871,10370120548113055769,10370189817346523162,10159041644455395611,
    10370251390001348636,10195069341981081885,10195138611214549278,10168993167452471839,4530932192078660387,6836774101806416677,
    6837335952249586470,5155394147149153319,9142608315103249193,9143170165546418986,7461236057056740395,9143724319414158124,
    7749465333718844461,7753967833836422190,7561953364174112047,11448380956747170609,11448942807190340402,9767070271586698291,
    11449496961058079540,10055299548248802357,10059802048366380086,9867795275520345399,11449989542296683320,10343521128454292537,
    10348023628571870266,10156024552336590139,10352518432117228604,10192052249862276413,10192614100305446206,4562457404502639427,
    6868299314230395717,6868861164673565510,5155886743390782535,9174133527527228233,9174695377970398026,7461728653298369611,
    9175249531838137164,7749957929960473677,7754460430078051406,7562014951857653071,11479906169171149649,11480468019614319442,
    9767562867828327507,11481022173482058580,10055792144490431573,10060294644608009302,9867856863203886423,11481514754720662360,
    10344013724695921753,10348516224813499482,10156086140020131163,10353011028358857820,10192113837545817437,10192675687988987230,
    4310255705110807427,6616097614838563717,6616659465281733510,5120420655807071367,8921931828135396233,8922493678578566026,
    7426262565714658443,8923047832446305164,7714491842376762509,7718994342494340238,7557581480456291727,11227704469779317649,
    11228266320222487442,9732096780244616339,11228820474090226580,10020326056906720405,10024828557024298134,9863423391802525079,
    11229313055328830360,10308547637112210585,10313050137229788314,10151652668618769819,10317544940775146652,10187680366144456093,
    10188242216587625886],
  [18060283305665298695,18064785805898481931,18065347656351285517,18065355352933138702,7565309108290061839,17931111578261390355,
    17967139275787076629,17967208545020544022,5181747274592618263,18003159276830458905,18003228546063926298,7487589184500205339,
    18003290118718751772,7775818461162309405,7775826157744162590,7564962757832476703,17927170926708392995,17963198624234079269,
    17963267893467546662,5182239857680910119,17999218625277461545,17999287894510928938,7488081767588497195,17999349467165754412,
    7776311044250601261,7776318740832454446,7564970456292919343,17639503455412945987,17675531152938632261,17675600422172099654,
    5178299192974575431,17711551153982014537,17711620423215481930,7484141102882162507,17711681995870307404,7772370379544266573,
    7772378076126119758,7564416272367749199,15334222915116336259,15370250612642022533,15370319881875489926,5142833105390864263,
    15406270613685404809,15406339882918872202,7448675015298451339,15406401455573697676,7736904291960555405,7736911988542408590,
    7559921108056148111],
  [18069665438950752775,18057397087961679115,18061899588092101901,18061907284673955086,18060306395442972687,18056904506517554451,
    18061407006647977237,18061414703229830422,18060244822556936215,18020946072605623587,18025448572736046373,18025456269317899558,
    18024224814114801703,17732786005068547395,17737288505198970181,17737296201780823366,17736003158894184519,15427012763303609731,
    15431515263434032517,15431522960015885702,15430168224219007111]]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check1 : audit reps1 paths1 (fun L => grows L reps2) := by
  decide +kernel

private def paths2 : List (List ℕ) := [
  [4523166307607707655,4028191360169869323,13664257478056149261,13664819328499319054,4012890487411900943,4028683941613994003,
    13700215907035578645,13700777757478748438,4017385291650892311,3741016509778559011,11430401691082752293,11430963541525922086,
    3733658511368454695,4525136649620357187,13682236743720567113,13682798594163736906,4013167598693450315,13718195172699996497,
    13718757023143166290,4017662402932441683,11448380956747170145,11448942807190339938,3733935622650004067,4237468862644813955,
    13398509726678057353,13399071577121227146,3977208809641411211,13434468155657486737,13435030006100656530,3981703613880402579,
    11164653939704660385,11165215790147830178,3697976833597964963],
  [18038117149902439175,18038255688433599245,18002297259454169877,18026295198737302307,18026433737268462377,17990475308289033009,
    17738627727441855299,17738766265973015369,17702807836993586001,15433347187145245571,15433485725676405641,15397527296696976273],
  [],
  [17949968200282144775,14321168083072385291,14609397359734489357,14609405056316342542,5118196068738401039,16630881854721949971,
    16919111131384054037,16919118827965907222,5154778401847116567,18070150323636405273,18070219592869872666,4055344375880549659,
    18070281165524698140,6361186285608305949,6397213983117935902,5118603848737621535,4564612447594940195,6870454357322696485,
    6870462053904549670,17947235911437846567,16638763170981282115,16926992447643386181,16927000144225239366,5155886743390782279,
    17502696736764855369,17502766005998322762,3487890789008999755,17502827578653148236,5793732698736756045,5829760396246385998,
    5047672120783668815,14336930819173581187,14625160095835685253,14625167792417538438,5120412958990795655,14913689539498345617,
    14913758808731813010,4057561266132944275,14913820381386638484,6363403175860700565,6399430873370330518,5118881200478619287,
    10303129353332065473,10303198622565532866,3490107679261394371,10303260195220358340,5795949588989150661,5831977286498780614,
    5047949472524666567],
  [17926201153233093383,4028699334780913675,17635270335213863443,17814131224868881685,17814138921450734870,16558634034539923735,
    17926385873329849123,16949651194073122097,16949658890654975282,16558657126427396403,17634285155883942467,17743199496914928965,
    17743207193496782150,16566515350799255879,16878719466119169377,16878727162701022562,16566538442686728547,15328511914119004803,
    15437918956618319237,15437926653200172422,14265175580435679623,14573438925822559649,14573446622404412834,14265198672323152291],
  [18038263385015453195,17930203381165983257,18029396919021209123,17921336915171739185,17741236851484132931,17633176847634662993,
    15435463609719195267,15327403605869725329],
  [],
  [13635079755409131783,13706011450068699411,11436197234115873059,13634771874974009669,13705703569633577297,11435889353680750945,
    13346549693619898757,13417481388279466385,11147667172326640033],
  []]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check2 : audit reps2 paths2 (fun L => grows L reps3) := by
  decide +kernel

private def paths3 : List (List ℕ) := [
  [15354526220970754055,15354803298437693462,15066643283513966630,6275269337840484419,6275546415307423826,5987386400383696994,
    15381495454492131461,15381772531959070868,15093612517035344036,6302238571361861825,6302515648828801232,6014355633905074400],
  [17205000613043110151,16011214618665484299,18065347656351285261,11372838956783632910,16258952196746248975,8814733293531563029,
    9133918823703512099,17205308493478232389,4484814253646741577,11373146837218755148,16261761500493251405,9136689627364197473,
    5678599767002710403,6538946810310885513,9934501413487903370,4752254736510354315,8817504337703077009,5678907647437832641,
    14554236094058595016,4755064040257356745],
  [15979974190267695883,15980012675322086186,4451110902023390025,4451149387077780328,14971167736331305859,14971206221385696162,
    3442304448087000001,3442342933141390304],
  [16949374112849003795,17818017998704739634,16878442384895051075,17754967587010119010,14573161844598441347,15453627816646542754],
  [14283931743926878215,16562182132528579595,14291813045388706835,14323646245349884963,18070273468942845477,18070281165524698662,
    4047362885095851815,16629419487114821699,16021135516351136325,16021143212932989510,3775458029671875911,16846701672251065929,
    16846709368832919114,4352556215037658955,14319705595441053827,18003282422136898181,18003290118718751366,3779899437937919367,
    14572453628112602769,14572461324694455954,4069383352325310355,14611860128845071041,14611867825426924226,3490107679261394371,
    15548265118646667460,10695654886173116869,10731682583682746822,10704444227471542983],
  [18066340515615868691,15981736713844687651,14391622857865038629,18070281165524698435,16629173179334526793,4484090742791734113,
    14683785087850908002,16035289531104889955,15406401455573697411,14319705595441056645,3908755484520743873,14611867825426926018,
    15530886237547924675],
  [12098534142165125681,12089544484362127969,12053524002399849121],
  [15430391562451354631,13417281414590170123,13706003753486844941,15435094036373833230,15290960018087938831,8814602589075735587,
    9103324927972410405,14867640479097292326,14723506460811397927,6225033872579036227,13707974095499494473,12278633598127441482,
    12134499579841547083,9105295269985059937,7668073471151179362,7523939452865284963,15433347187145245829,13420237039284061321,
    15435463609719195276,15291375908360096653,8817558213769626785,14868010052442654372,14723922351083555749,6227989497272927425,
    12279003171472803528,12134915470113704905,7668443044496541408,7524355343137442785],
  [13417427374770816779,13385902177144342291,11084562761920874275,11976627269015766857,11945102071389292369,9643762656165824353,
    13417481388279465866,13385956190652991378,11084616775429523362,11976681282524415944,11945156084897941456,9643816669674473440],
  [6802485826124516365,16007843515996834889,5651815709115157637,14857173398987476161]]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check3 : audit reps3 paths3 (fun L => grows L reps4) := by
  decide +kernel

private def paths4 : List (List ℕ) := [
  [6203213858268643363,6203629508023550050,16850295943282622851,13364529319973487238,5977981510778224785,16850342139950793154,15264538338364227792],
  [15313680326533579555,6110292944859300163,17228890863692677962,6070401923563192707,15242241337765135249,8348567250109858241,
    10330783065056477634,10912814084828824771,3133124996742251460],
  [14893131832899404555,15200995227050967827,15084738088104166677,10926514051300786211,18070281165524697411,3078756006838666053,
    17743199496914927713,17207278835490883170,17877912805246830435,14976863214879442313,4523497243524203457],
  [3979078804587481157,3691465386260694945,16887593628695266497,18070219592869873858],
  [17699998533246583559,3649672867659515157,17700044729914753862,3650088517414421844,6229259501990118275,10925998397525786757,
    11150499789152977542,11317931523516336263,3384479870732600713,6229305698658288578,10929323355047788740,11321302677706508486,
    3384895520487507400],
  [14391622857865038117,14319705595441056133],
  [15395687539135218955,17736988321345701139,15431153386670522435,17674245806733395269,3874705550503052617,10296486808460986954,
    9446114493125233483,17701522473810395267,15364531915059627397,3906292441039766929,8283369339475724946,7176862731728194451,
    15435463609719193793,17489035270472337090,10123083216179235267,15382265113403198148,9472575889654287301],
  [4491925847585393445,6798052565176552529,15264538338364229473,16052606839548808034,3924472023953771397,15201487808289572801,15548203545991842754],
  [16522283052612715015,14252406546300404235,14285040322230616595,14336823066773946915,15453681692719516209,15453689389301369394,
    14306205791570627635,16670303776572179011,17967323993774033477,17967331690355886662,16646821501847473223,14400427751178764931,
    15985669668815833737,15985677365397686922,14377568899664448651],
  [15395687539135220499,14792768132884727843,17741236851484134213,17414162922410084449,15431522960015887241,15076864483224193185],
  [],
  [15431099373161876297,15084322197832009825,17701476277142227857,17102497522444732577,18070281165524699585,15435094036373834692,
    15119842058464921824,17502819882071297505],
  [18070281165524700497]]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check4 : audit reps4 paths4 (fun L => grows L reps5) := by
  decide +kernel

private def paths5 : List (List ℕ) := [
  [18030813092137402387,6537107052749127715,10890539766006677798,12930626830923727250],
  [15084738088104165397,14976863214879441033],
  [17425630796471927065,17425676993140097368,11337326912991199621,11337373109659369924],
  [8172361043520651797,12629721009453794185,6489242279748042897,8607541720751669409,6277763305559818914],
  [],
  [6284851445075345931,12963198883680748558,6224571802851082515,18070281165524697219,8838446462423532166,17534345094495273617,
    8814617982242652562,7460620311754704275],
  [10785127352968937997,15427028156470526483,8515682713649807893,10887091697567662659,15418161969111237257,8608780870889243329],
  [17755021463083091237,6289215681838187938],
  [17743207193496782147,4195868561437623713],
  [],
  [10891894501803557127,17813153758768005387,18069788584286093587,11307079414634251289,15949718937034819098,15859684321421231899,
    11166262525254173059,17359855878310200453,15122674675291260550,14996612362023536519],
  [6865536237819135779,17502766005998323011,16670303776572180369,3920331057000875457],
  [6866521402351552278,6803470990656931654,16954577008514369425,16891526596819748801],
  []]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check5 : audit reps5 paths5 (fun L => grows L reps6) := by
  decide +kernel

private def paths6 : List (List ℕ) := [
  [13683168029810098190],
  [16669811195128053897,15264476765709402506],
  [6225795696798204427,11436189537534017549,8279243748509483653],
  [18028280914710299161,8751444711683129990],
  [17709403773422534691,17393682347141431619,17741236851484131425,11376841224202223970,17799099801029837667],
  [6289215681838187457],
  [10805385133152010531,17997625428643152195,18029396919021207905,18070281165524698210,18051301395194971491],
  [15120211631810282833,15120211631810282337]]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check6 : audit reps6 paths6 (fun L => grows L reps7) := by
  decide +kernel

private def paths7 : List (List ℕ) := [
  [],
  [],
  [12911477598986961027],
  [],
  [],
  []]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check7 : audit reps7 paths7 (fun L => grows L reps8) := by
  decide +kernel

private def paths8 : List (List ℕ) := [
  []]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check8 : audit reps8 paths8 (fun L => grows L reps9) := by
  decide +kernel

private def paths9 : List (List ℕ) := [
  ]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem check9 : audit reps9 paths9 (fun L => grows L reps10) := by
  decide +kernel

-- Complete colorings for every representative that may be needed.
private def colors5 : List (List ℕ) := [
  [2230525362716674594197102603452062923904102968027130958691712331591168644646048012931799827484920244918114421494957333543875548785855110700379603930281276944268181647566657289998529401525190262961988896339801480660028253857167006971011790585486563318450101164864738749052231854262911109],
  [2230525362716674594262594649691600995167991649320389074611865218155356460644964936886303219881531032132541901904198379258295486409028918964209273214396989124647142694135349817144507122105112304929781523138173011504391420880030698777839536671605120731721532689764630514453483255027490836],
  [2230525362716674594197101627114514369720515962394979151550494432100112374639301510023214185939597675373197907696062364644547691186431953395102286762479414897759824616826094372791253964358120268263986921283740886640954824158538862269229115208223802512608301524568493590362169068784468065],
  [2230525362716674594197103587477484650316310824523841193456107102193748290197345072908946095076406588583313723692133592509797138710425056073856884903966608247865095895382679165684197001995716189363862105074049560590804525283909652043371025323738102315091909739390554405910304102759817236],
  [2230525362716674594197101865433128567186656007146966931943597878013004539219596022777026155606904238840337173984230286441326219724392973316521053307314188016699602761794167492103301954563196209471057803865625957698378439463686199229571538025464202379699930190758831502312778790863896583],
  [2230525362716674594277709039148421718128315368896165474284783021879766402965101919253720482563241219109608937957758767526292474113866883676273958898277100019359168332552189697358274257512887874748602773813926989222308637648149982548683244704137010563854621988491283182454619408926285842],
  [2230525362716674594265613518064438235309039547854513638418948188320332149014791570750832060805199231206996459525832752980833604273185284343526003325343132891121646779680070775321781225268201517586521746395807477406781494658829462256981743378064658952079439992695019846749543903349751841],
  [2230525362716674594277709277466859972475006329330529280911134981076506822758609700744863266138801736070535191455502716877856247224177825976787875777719916711138126324695366085731642584102537606043487551578313903675644574456190990416497675313381303544302653235952275125201209907376029707],
  [2230525362716674594197105555527800261274879353328647715288374506909810839264331522076108950799386788875160335617452422688927557056238200947598445523833733953718145466587826557089072304278182860246048641390002301748883900731115735078487483600758386464435741862968932313456094290079399949],
  [2230525362716674594197101627114514353612873710192188550750813979277516262250223972259368676989267614133119842831200804211729479051747074606811820476493886206365560900788766362555108878297973198703194052136933811928873950081061669533229371260617521512640471761946654435263078633109192711],
  [2230525362723166409735355516955764894794314150851927862401011848158294392425308920915531920011894691408893706462225405903765557694369755874203813491292431923116614310188321500570130594114232042280536307075118571551625246534076591484336222706449693780594791736418709481139853031545520152],
  [2230525362716674594197105555527800261274715473954770756762450433296588928876452700990443676262547588683469712431696131531761165560395793488415393772445280835003402380572162289107857534528723872056094040140845683311861832917629455666014771995404108387667391212329323455351948398106525709],
  [2230525362716674594269648142653388517912065352116985478163758125533514471572408338161785844240403258911182046580356503911721330788797150105037899110823748877701339341777699419187768041462474389738299514015240279597179506217985080687196324278044290114215076581135214875564462848478445579],
  [2230525362716674594197103587477308691093575950331036001179578655146925053939509219420418826321580098884434132118194811309904774566830150066040982691803354299557922675642184126296396863894595570112302544248284099427489961187396645045240717130086568752730725382236567525910857955386916871]]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color5 : audit reps5 colors5 finishes := by
  decide +kernel

private def colors6 : List (List ℕ) := [
  [2230525362716674594293828595018065544234966158674837300290636674653046509996026487274843105930029974542271990239155305410153105105898162872566874435044102353904775300382070025854286229815026174550579273999610992542750936023174155903752581076744375257083372166164711054543163851082326028],
  [2230525362716675155543287258776025355144772852443065509812280365518230409327089941984606980523054258146903214268797092620846611978041272869308917585354689141436867908535918957733428812950790897340708238423086642893851377825585103941408570186352137700129129773848765149746094283328389139],
  [2230525362721273150469699200356831558778533996353781809657001638377339657318411531059860327380991988303810730585415778009468124633833882835050467541147088289798862250968600246852843246705415720748753243639045423086740101838426920984931568055269432224134331872090595590471876255309766666],
  [2230525362716674594261599185152333653832871455493574963789156600931347460959913088275316148657190148808150257304706795286063755145808806955604118866305582616925372603298256114842837976921123275557571873063343502389727539818739704403909496200908909414478913807347971939951440378750599203],
  [2230525362716674594262592681641109441097164017859905114302281541817124093447082078704350114026581019678103211642748297288438537778959620886177257197224110115859595598805910018516341131732360598327912504992584373881438124174211309191113960751544861724222430441262671967322726241393483842],
  [2230525362716674594293827872374525652912365131329767035388024329513506575575866706247434517696592746533882722390592724184163711392406357657765144126410241074074947971353497182467442465401656601218450503697370726294801114642742160123638458718597486841283846056440918677219681191829209099],
  [2230525362716674594277705589294112586564718923560667365365540590533214310905322066677078822962138646484310802253143761232690753439916237018517959108767298017069128336548942421759311991044510249220495370357394582245190802698348595422800546685891058538255706483675725974370238645638799374],
  [2230525362716674594197101865433128567188410645122865011176465343659906157099128021619700439790909154154095181426652500755105510231500953142960779926114239427263293143862441865451664506160101255376164579155748620433469646145006513677973096617923014635554829561084218146553428976098607111]]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color6 : audit reps6 colors6 finishes := by
  decide +kernel

private def colors7 : List (List ℕ) := [
  [2230525362716674594197103587477308691093575945332034656971421841031330100721358418460441345861397715318785606705147188492024095300495782027848243354768773307351215728509368472154092808296827074511240917501000121747665787292012629439014740496485400436554443978841057609972448779638669381],
  [2230525362716674594197105555527800275816597858038725900097454994995907760235881786231969591579291699003246830961606197965351626839963554066830767577602146451606961643942137691436270355207128279252371860245175130239918297253198025879163879381512697083650603350223091669945248060083814469],
  [2230525362716674594293828364387148545456816954583640449125563707803155302775354390446218061458563979908327130954404504384645222092009022443682718197603044243544617259495728337827884290703782213900390031512748200655354685975050495422529437315405825539049964027708714681109637175179493389],
  [2230525362716674594197102603452062906003907187531778795368771072737481773263094125262851716678267179384089166447482312203804939895174978932998816222691398548059667488036638788307293231440986557665160303320296923349049246158360603577887517922522272563243878838216811784359887770788986891],
  [2230525362716674594197101621348741444303534087044340565927023062858607965357055419458304609994783356101535844769376474405693737597152374741439238754989981184855830269813413488006057819676417029642597079318110916780072567660341694046938282687274374258468049599768916926494698361158377486],
  [2230525362716674594197105555527800261272913055894420286592789478505050506347804968220551707373534654523227237597032430525393168418983472148925615225765444270509258838281100683783418568287993194879788820441327128183772617748267684301783789558247755163925757492526549231004342824400453643]]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color7 : audit reps7 colors7 finishes := by
  decide +kernel

private def colors8 : List (List ℕ) := [
  [2230525362716674594197103587477308691093575730314209144277552600500483019784844044980327966566209042130701386838367435270117766720692972779695805668783351630537397490486450086525281481977015272264643817788772844891962252834385753246605310521215657622858572525615932261159176763443904523]]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color8 : audit reps8 colors8 finishes := by
  decide +kernel

private def colors9 : List (List ℕ) := [
  ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color9 : audit reps9 colors9 finishes := by
  decide +kernel

private def colors10 : List (List ℕ) := [
  ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private theorem color10 : audit reps10 colors10 finishes := by
  decide +kernel

private theorem eight : eight_case := by
  intro H X hv hl h5 h10 hu hun
  have g1 := advance initial check0
  have g2 := advance g1 check1
  have g3 := advance g2 check2
  have g4 := advance g3 check3
  have g5 := advance g4 check4
  have g6 := advance g5 check5
  have g7 := advance g6 check6
  have g8 := advance g7 check7
  have g9 := advance g8 check8
  have g10 := advance g9 check9
  have hc : H.card = 5 ∨ H.card = 6 ∨ H.card = 7 ∨ H.card = 8 ∨ H.card = 9 ∨ H.card = 10 := by
    omega
  rcases hc with h | h | h | h | h | h
  · exact solve_family g5 color5 H X hv hl h hu hun
  · exact solve_family g6 color6 H X hv hl h hu hun
  · exact solve_family g7 color7 H X hv hl h hu hun
  · exact solve_family g8 color8 H X hv hl h hu hun
  · exact solve_family g9 color9 H X hv hl h hu hun
  · exact solve_family g10 color10 H X hv hl h hu hun

end E19Eight

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H3 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H3
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ E19Eight.paintable F
  refine ⟨T, ?_, ?_, ?_⟩
  · intro F hf
    exact ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.1⟩
  · intro F hf
    exact (Finset.mem_filter.mp hf).2.2.2
  rintro G hV hD ⟨x, hx, -, hlo, hhi⟩
  have hc := Finset.card_erase_of_mem (show x ∈ G from hx.1)
  have hmin : 6 ≤ G.card := hD.1
  have hmax : G.card ≤ 11 := hD.2.1
  let coarse := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
  have hlow : coarse * 2 ^ 64 ≤ key (G.erase x) := Nat.le_add_right _ _
  have hupp : key (G.erase x) < (coarse + 1) * 2 ^ 64 := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _
  have h8 : ((G.erase x).biUnion id).card = 8 := by
    dsimp only [coarse] at hlow hupp
    omega
  have h12 : ((G.erase x).biUnion id ∪ x).card = 12 := by
    have he : (G.erase x).biUnion id ∪ x = G.biUnion id := by
      have h := congrArg (fun S : Finset (Finset (Fin 13)) => S.biUnion id)
        (Finset.insert_erase (show x ∈ G from hx.1))
      simpa only [Finset.biUnion_insert, id_eq, Finset.union_comm] using h
    rw [he]
    exact hD.2.2
  have hsub : G.erase x ⊆ G := Finset.erase_subset _ _
  have hcolor := E19Eight.eight (G.erase x) x
    (fun a ha => hV.1 a (hsub ha))
    (fun a ha b hb => hV.2.1 a (hsub ha) b (hsub hb))
    (by omega) (by omega) h8 h12
  rw [Finset.insert_erase hx.1] at hcolor
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hcolor⟩,
    Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    ext i
    rw [Finset.mem_map_equiv]
    rfl
  rw [hid, Finset.image_id]
