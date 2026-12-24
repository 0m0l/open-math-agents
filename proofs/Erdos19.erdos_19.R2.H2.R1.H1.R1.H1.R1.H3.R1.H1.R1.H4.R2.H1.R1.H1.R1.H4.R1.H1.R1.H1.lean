import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H1_R1

/-!
# A coloring certificate for the first interval on nine residual points

Proof by @sturdy4days of H1 from @wqty123's PR #284151. The same contributor's
PR #282534 supplies the preceding partition. This proof uses the canonical
extension and coloring checks developed in parallel for the neighboring
eight-point and nine-point intervals, including the common idea of reserving
one color for the designated block.

Here deletion leaves seven to ten blocks supported on nine points. Extend
a representative by every block of size three to five meeting the others
in at most one point. Explicit relabelings verify all 4289 extensions.
Induction proves coverage without requiring uniqueness of representatives.

The original family covers twelve points. After relabeling, points 9, 10, 11
are private to the deleted block and point 12 is absent altogether. On each
of the 152 final representatives we verify a coloring in colors 0 through 11
for the residual blocks and every pair except pairs already covered by a
residual block or contained in the three private points. Give the deleted
block color 12. Additional points in that block can only remove more pairs.

The numerical tables are checked by kernel reduction. All actions on masks
are related below to finite sets and permutations of the thirteen points.
-/

namespace E19NineUpper

open Finset

-- A block is the bit mask of its points. A row is a list of blocks.
private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val

private def candidates : List ℕ :=
  (List.range 512).filter fun a =>
    let r := (sel a).length
    3 ≤ r && r ≤ 5

private def thin (v : ℕ) : Bool := v &&& (v - 1) == 0

private def choices (L : List ℕ) : List ℕ :=
  candidates.filter fun a => L.all fun b => thin (a &&& b)

private def point (p : ℕ) (i : Fin 13) : Fin 13 :=
  if i.val < 9 then ⟨((p >>> (4 * i.val)) % 16) % 13, Nat.mod_lt _ (by decide)⟩ else i

private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0

-- A record stores a nine-bit block mask, an eight-bit index into the
-- next list and two nine-point permutations in fields of four bits
-- per image. The inverse check proves bijectivity on the finite set.
private def related (L : List ℕ) (R : List (List ℕ)) (z : ℕ) : Bool :=
  let a := z % 512
  let j := (z >>> 9) % 256
  let p := z >>> 17
  let q := z >>> 53
  let T := (a :: L).map (move p)
  let K := R[j]?.getD []
  (verts.all fun i => point q (point p i) == i) &&
    j < R.length && (T.all fun x => K.contains x) && (K.all fun x => T.contains x)

private def grows (L : List ℕ) (R : List (List ℕ)) (Z : List ℕ) : Bool :=
  (Z.map (fun z => z % 512) == choices L) && Z.all (related L R)

private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i ≠ j)).map (fun j => one i ||| one j)

-- Each color has six 13-bit slots. Empty slots are zero. Membership
-- in the union of colors is recorded by a bit indexed by the block mask.
private def lines (t : ℕ) (i : Fin 13) : List ℕ :=
  if i.val = 12 then [] else (List.range 6).map (fun j => (t >>> (13 * (6 * i.val + j))) % 8192)

private def seen (L : List ℕ) : ℕ :=
  L.foldr (fun a b => (1 <<< a) ||| b) 0

-- Mask 3584 consists of points 9, 10, 11. Pairs among these three
-- points are covered by the deleted block.
private def paints (L : List ℕ) (t : ℕ) : Bool :=
  let s := seen (verts.flatMap (lines t))
  (L.all fun a => s.testBit a) &&
    (pairs.all fun a => s.testBit a || a &&& 3584 == a || L.any fun b => a &&& b == a) &&
    (verts.all fun i => (lines t i).all fun a =>
      (lines t i).all fun b => a == b || a &&& b == 0)

private def finishes (L : List ℕ) (T : List ℕ) : Bool :=
  paints L (T.headD 0)

private def audit (S : List (List ℕ)) (Z : List (List ℕ))
    (f : List ℕ → List ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2

private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 9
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
    ∃ a < 512, edge a = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by decide, eempty⟩
  | @insert i A _ ih =>
    obtain ⟨a, ha', hA⟩ := ih (Finset.insert_subset_iff.mp ha).2
    have hi := (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ha).1).2
    refine ⟨one i ||| a, ?_, by rw [eadd, hA]⟩
    exact Nat.or_lt_two_pow (n := 9) (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) ha'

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
    (X : Finset (Fin 13)) (hx : edge 3584 ⊆ X) :
    paintable (insert X (sys L)) := by
  simp only [paints, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at ht
  let F := insert X (sys L)
  let D := F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
  have cov (A : Finset (Fin 13)) (ha : A ∈ D) :
      ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
    by_cases heq : A = X
    · exact ⟨12, Or.inl ⟨rfl, heq⟩⟩
    have aux (a : ℕ) (h : (seen (verts.flatMap (lines t))).testBit a) (he : edge a = A) :
        ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ A ∈ sys (lines t i)) := by
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp ((seen_iff _ _).mp h)
      have hn : i ≠ 12 := by
        rintro rfl
        simp [lines] at hm
      exact ⟨i, Or.inr ⟨hn, smem.mpr ⟨a, hm, he⟩⟩⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a, hL, he⟩ := smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
      exact aux a (ht.1.1 a hL) he
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨a, hp, he⟩ := pair_mem (Finset.mem_powersetCard.mp ha).2
    rcases ht.1.2 a hp with (h | h) | h
    · exact aux a h he
    · have hc := einter a 3584
      rw [eq_of_beq h, he] at hc
      have hsub : A ⊆ edge 3584 :=
        fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge 3584 from hc ▸ hh)).2
      exact (hnot X (Finset.mem_insert_self _ _) (hsub.trans hx)).elim
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    have hand : a &&& b = a := eq_of_beq h
    have hc := einter a b
    rw [hand, he] at hc
    have hsub : A ⊆ edge b :=
      fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hh)).2
    exact (hnot (edge b) (Finset.mem_insert_of_mem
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
  ∃ L ∈ S, ∃ e : Equiv.Perm (Fin 13), (∀ i, 9 ≤ i.val → e i = i) ∧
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
  let p := z >>> 17
  let q := z >>> 53
  let j := (z >>> 9) % 256
  let K := R[j]?.getD []
  let M := (z % 512 :: L).map (move p)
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
    (X : Finset (Fin 13)) (hx : edge 3584 ⊆ X) : paintable (insert X (sys L)) := by
  obtain ⟨ts, hts⟩ := audit_sound h L hl
  exact cover_of_paints L (ts.headD 0) hts X hx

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
    (he : ∀ i, 9 ≤ i.val → e i = i) {A : Finset (Fin 13)} (hA : A ⊆ smallSet) :
    A.map e.toEmbedding ⊆ smallSet := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hj' := (Finset.mem_filter.mp (hA hj)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (e j).val < 9
  by_contra! h
  have h' : e j = j := e.injective (he _ h)
  rw [h'] at h
  exact (not_lt_of_ge h) hj'

private theorem initial : exhaustive 0 [[]] := by
  intro H _ hh
  refine ⟨[], by simp, Equiv.refl _, fun _ _ => rfl, ?_⟩
  simp [Finset.card_eq_zero.mp hh, sys]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem thin_ok : ∀ v : Fin 512, (sel v.val).length ≤ 1 → thin v.val = true := by
  decide +kernel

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
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr ha, ?_⟩,
      List.all_eq_true.mpr ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, hsize]
      exact (reg.1 X hX).1
    intro b hb
    apply thin_ok ⟨a &&& b, Nat.lt_of_le_of_lt Nat.and_le_left ha⟩
    change (sel (a &&& b)).length ≤ 1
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

-- Normalize the residual support to points 0 through 8, with point
-- 12 absent from the whole family. All extensions fix points 9 through 12.
private theorem place (U X : Finset (Fin 13))
    (hu : U.card = 9) (hun : (U ∪ X).card = 12) :
    ∃ e : Equiv.Perm (Fin 13), U.map e.toEmbedding = smallSet ∧
      (U ∪ X).map e.toEmbedding = univ.erase 12 := by
  have hs : smallSet.card = 9 := by decide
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
    (hc : H.card = r) (hu : (H.biUnion id).card = 9)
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
  have hpriv : edge 3584 ⊆ X.map p.toEmbedding := by
    rw [show edge 3584 = (univ.erase 12) \ smallSet by decide, ← hout]
    intro i hi
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp h).resolve_left hn
  apply pullback p
  rw [Finset.image_insert, maps_twice]
  change paintable (insert (X.map p.toEmbedding) (G.image (Finset.map d.toEmbedding)))
  rw [hLd]
  exact ready hcol L hL _ hpriv

private def nine_case : Prop :=
  ∀ (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13)),
    (∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    7 ≤ H.card → H.card ≤ 10 → (H.biUnion id).card = 9 →
    (H.biUnion id ∪ X).card = 12 → paintable (insert X H)
-- Representatives and relabeling certificates for ten extension steps.
private def reps0 : List (List ℕ) := [
  []]

private def reps1 : List (List ℕ) := [
  [448],
  [480],
  [496]]

private def reps2 : List (List ℕ) := [
  [56,448],
  [28,480],
  [14,496],
  [176,448],
  [56,480],
  [28,496],
  [30,480],
  [15,496],
  [156,480],
  [30,496],
  [143,496]]

private def reps3 : List (List ℕ) := [
  [7,280,224],
  [14,176,448],
  [7,56,480],
  [140,304,448],
  [38,280,480],
  [19,268,496],
  [11,268,240],
  [22,56,480],
  [7,284,480],
  [11,28,496],
  [56,336,224],
  [28,296,240],
  [14,276,248],
  [76,336,224],
  [22,280,240],
  [11,268,248],
  [259,30,480],
  [7,60,452],
  [262,156,480],
  [7,58,484],
  [323,204,432]]

private def reps4 : List (List ℕ) := [
  [67,268,176,448],
  [35,76,176,448],
  [7,56,336,224],
  [22,104,208,416],
  [19,44,328,240],
  [67,140,400,224],
  [11,52,88,480],
  [26,44,336,224],
  [13,22,296,240],
  [268,88,176,352],
  [22,76,296,240],
  [11,38,276,248],
  [134,104,176,448],
  [35,52,88,480],
  [259,86,140,360],
  [7,266,28,240],
  [13,22,280,240],
  [262,28,296,240],
  [7,26,300,464],
  [11,28,296,240],
  [259,14,276,248],
  [76,56,336,224],
  [22,44,280,240],
  [11,22,268,248],
  [56,328,208,416],
  [268,148,120,416],
  [262,138,124,400],
  [11,262,60,456],
  [14,276,164,120],
  [7,266,178,204],
  [7,265,58,452],
  [14,274,356,216],
  [7,265,306,236],
  [7,266,146,124],
  [35,292,168,112],
  [51,385,340,232]]

private def reps5 : List (List ℕ) := [
  [259,22,140,296,112],
  [67,268,88,176,352],
  [13,98,276,168,208],
  [259,52,328,208,416],
  [41,138,148,336,224],
  [11,276,104,176,448],
  [19,74,140,292,240],
  [11,148,200,112,416],
  [7,56,328,208,416],
  [11,276,164,120,448],
  [25,138,164,112,448],
  [67,148,200,112,416],
  [266,148,168,112,448],
  [37,74,148,56,480],
  [134,268,88,176,352],
  [19,262,44,328,240],
  [134,56,328,208,416],
  [19,44,276,328,240],
  [21,42,140,328,240],
  [133,26,290,332,240],
  [259,22,44,280,240],
  [259,22,76,296,240],
  [11,44,276,328,240],
  [261,26,44,328,240],
  [49,162,196,104,336],
  [134,52,88,392,224],
  [19,42,76,276,240],
  [14,274,164,120,448],
  [7,265,146,124,416],
  [35,14,52,88,480],
  [21,50,76,152,480],
  [7,265,274,140,240],
  [259,21,142,296,240],
  [74,196,168,112,400],
  [19,42,28,292,240],
  [268,84,200,176,352],
  [22,290,140,280,240],
  [11,273,134,268,248],
  [41,50,84,152,480],
  [26,76,292,392,240],
  [13,22,98,420,344],
  [259,145,54,140,344],
  [13,38,274,324,248],
  [67,76,56,336,224],
  [259,177,86,140,360],
  [11,262,28,296,240],
  [7,265,26,276,240],
  [21,50,44,88,480],
  [11,261,274,226,156],
  [14,386,276,164,120],
  [11,261,166,274,216],
  [7,26,290,396,240],
  [7,385,266,146,124],
  [196,88,168,400,352],
  [26,44,276,328,240],
  [13,22,266,292,248],
  [261,14,274,180,456],
  [22,138,388,280,240],
  [7,273,266,114,156],
  [11,133,386,268,248],
  [35,14,274,356,184],
  [7,266,146,98,60],
  [7,265,145,418,92],
  [14,274,162,356,216],
  [7,265,145,418,124],
  [7,265,177,354,204]]

private def reps6 : List (List ℕ) := [
  [67,138,84,388,56,224],
  [67,134,268,88,176,352],
  [7,265,146,100,88,416],
  [19,98,84,292,56,200],
  [67,268,84,200,176,352],
  [259,22,44,200,336,416],
  [67,386,28,100,168,208],
  [133,266,52,200,336,416],
  [7,266,148,168,112,448],
  [67,138,148,324,56,224],
  [7,265,146,76,112,416],
  [259,138,44,84,400,224],
  [19,289,74,140,276,240],
  [67,138,84,388,104,176],
  [133,386,268,56,208,352],
  [137,82,324,296,400,224],
  [13,146,292,392,336,224],
  [67,268,148,200,112,416],
  [81,38,138,276,56,480],
  [35,146,76,52,280,480],
  [19,265,74,140,292,240],
  [67,266,52,196,88,352],
  [261,194,76,168,112,400],
  [35,196,88,392,176,352],
  [7,196,88,168,400,352],
  [35,26,76,276,392,240],
  [69,194,268,152,112,416],
  [49,38,74,148,280,480],
  [73,194,388,280,176,352],
  [259,21,42,140,328,240],
  [35,194,44,84,328,304],
  [19,42,76,276,392,240],
  [41,82,140,52,280,480],
  [21,262,42,140,328,240],
  [131,196,88,168,400,352],
  [262,74,196,168,112,400],
  [19,37,74,148,56,480],
  [38,196,88,392,176,352],
  [35,82,76,52,152,480],
  [19,289,38,76,280,240],
  [73,22,290,44,280,240],
  [261,97,14,274,180,456],
  [67,133,26,290,332,240],
  [7,41,50,84,152,480],
  [11,50,44,84,152,480],
  [11,50,76,148,280,480],
  [13,22,386,292,196,120],
  [49,22,42,76,336,224],
  [21,38,74,140,280,240],
  [133,194,84,104,392,176],
  [25,42,76,52,336,224],
  [261,14,274,164,120,448],
  [7,265,146,322,124,416],
  [98,44,388,200,176,336],
  [49,38,74,84,152,480],
  [70,138,164,88,400,352],
  [19,265,42,76,276,240],
  [7,265,90,162,356,400],
  [19,265,42,28,292,240],
  [41,14,50,84,152,480],
  [7,265,26,76,292,240],
  [13,22,42,324,280,240],
  [11,21,38,194,332,432],
  [266,28,292,168,112,400],
  [21,38,26,76,296,240],
  [22,42,140,324,280,240],
  [11,21,70,290,268,248],
  [7,25,266,178,204,292],
  [131,13,22,98,420,216],
  [261,14,274,98,180,456],
  [25,42,76,276,392,240],
  [7,265,26,44,276,240],
  [261,14,274,148,120,392],
  [19,13,70,42,308,456],
  [28,292,104,392,176,336],
  [14,274,148,292,120,392],
  [7,265,138,274,124,388],
  [35,261,14,274,116,424],
  [7,265,74,306,172,324],
  [259,53,137,226,388,344],
  [67,14,274,162,356,216],
  [7,265,145,97,418,92]]

private def reps7 : List (List ℕ) := [
  [145,38,82,196,168,328,304],
  [49,70,274,164,104,392,208],
  [13,22,322,100,88,296,176],
  [131,98,44,388,200,176,336],
  [35,385,74,52,324,168,208],
  [19,289,70,164,152,328,112],
  [19,385,98,84,292,56,200],
  [131,14,274,148,324,56,392],
  [67,133,266,84,168,400,352],
  [7,73,194,388,280,176,352],
  [35,321,386,44,84,200,176],
  [7,73,146,388,296,336,224],
  [97,134,42,276,328,208,416],
  [35,70,388,152,296,336,224],
  [25,70,146,164,296,200,112],
  [259,74,148,292,392,336,224],
  [19,289,322,76,148,168,112],
  [49,385,22,42,76,336,224],
  [37,273,70,138,28,296,240],
  [49,70,386,148,88,168,352],
  [19,289,70,148,168,328,112],
  [97,38,194,388,152,296,336],
  [35,322,140,84,296,400,224],
  [35,73,146,268,84,56,480],
  [259,133,194,84,104,392,176],
  [35,194,76,292,392,176,336],
  [97,38,138,388,328,304,208],
  [41,74,146,140,52,336,224],
  [37,25,22,74,388,296,240],
  [49,262,82,196,152,104,416],
  [35,73,82,44,148,280,480],
  [321,134,266,292,88,400,224],
  [13,81,38,138,276,56,480],
  [21,290,196,104,392,176,336],
  [37,74,146,268,84,56,480],
  [19,41,74,140,292,280,240],
  [67,266,28,292,168,112,400],
  [21,321,38,26,140,296,240],
  [19,38,196,88,168,400,352],
  [67,28,100,296,200,176,336],
  [11,52,324,88,296,400,224],
  [69,26,290,44,276,392,240],
  [35,73,146,44,84,280,480],
  [13,49,38,74,148,280,480],
  [13,273,38,322,148,120,392],
  [7,41,82,140,52,280,480],
  [13,42,82,148,100,328,304],
  [37,42,82,76,148,280,480],
  [133,146,100,56,200,336,416],
  [73,22,42,140,292,280,240],
  [131,261,97,14,274,180,456],
  [138,274,52,324,88,296,224],
  [37,273,70,42,28,328,240],
  [261,73,22,290,44,280,240],
  [138,52,324,88,296,400,224],
  [21,42,322,76,292,280,240],
  [13,273,22,266,162,356,216],
  [259,21,38,26,76,296,240],
  [259,21,38,74,140,280,240],
  [11,49,82,44,148,280,480],
  [131,14,274,148,292,120,392],
  [259,22,42,140,324,280,240],
  [145,134,82,100,56,200,416],
  [49,42,82,76,148,280,480],
  [7,265,193,90,162,356,400],
  [193,70,138,164,88,400,352],
  [259,133,14,162,276,120,448],
  [11,261,161,134,274,124,448],
  [26,194,44,148,328,112,416],
  [13,49,38,74,84,152,480],
  [13,161,22,138,292,120,400],
  [13,273,262,42,82,180,456],
  [7,265,26,290,140,276,240],
  [7,41,273,266,226,156,324],
  [22,74,290,140,324,280,240],
  [11,69,273,134,322,268,248],
  [7,25,321,266,114,204,292],
  [131,261,14,274,98,180,456],
  [7,265,26,386,140,276,240],
  [7,265,145,138,338,108,388],
  [28,292,196,104,392,176,336],
  [22,74,386,140,324,280,240],
  [11,69,385,134,322,268,248],
  [7,265,81,74,306,156,324],
  [7,265,209,74,306,172,324]]

private def reps8 : List (List ℕ) := [
  [7,265,26,162,84,292,104,400],
  [13,49,134,98,276,168,328,208],
  [133,42,146,76,52,392,336,224],
  [35,81,194,164,324,152,104,304],
  [261,41,134,26,100,200,176,336],
  [69,266,194,28,292,104,176,336],
  [41,385,74,146,140,52,336,224],
  [21,321,14,194,100,88,296,176],
  [131,97,14,274,148,324,56,392],
  [41,81,26,194,268,164,400,352],
  [11,49,194,84,292,168,328,400],
  [11,49,82,140,292,328,400,224],
  [261,25,82,162,148,100,296,200],
  [19,261,322,164,104,392,304,208],
  [41,385,74,146,140,84,304,224],
  [7,137,274,52,324,88,296,224],
  [131,266,52,196,88,168,400,352],
  [265,42,274,84,388,200,176,352],
  [131,25,42,84,388,200,176,352],
  [265,161,134,50,84,152,104,448],
  [37,145,74,274,140,84,56,480],
  [67,385,146,52,196,88,168,352],
  [7,265,26,162,76,292,112,400],
  [261,74,50,44,148,392,336,224],
  [19,289,38,74,140,324,280,240],
  [19,289,322,276,164,104,392,208],
  [13,22,290,196,104,392,176,336],
  [35,69,74,146,140,276,56,480],
  [25,161,42,194,140,84,400,352],
  [259,37,25,22,74,388,296,240],
  [37,145,74,50,140,84,280,480],
  [7,138,52,324,88,296,400,224],
  [19,133,42,322,76,292,280,240],
  [67,28,292,196,104,392,176,336],
  [69,22,266,162,140,292,120,400],
  [131,13,273,38,322,148,120,392],
  [259,73,22,42,140,292,280,240],
  [67,26,290,44,276,196,328,112],
  [25,38,74,274,140,324,296,240],
  [67,13,273,22,266,162,356,216],
  [7,49,42,82,76,148,280,480],
  [193,74,162,140,84,56,400,352],
  [13,161,22,138,292,196,120,400],
  [131,13,273,262,42,82,180,456],
  [22,42,322,76,164,392,304,208],
  [259,13,161,22,138,292,120,400],
  [11,21,289,102,146,388,344,168]]

private def reps9 : List (List ℕ) := [
  [35,321,22,74,292,196,280,168,112],
  [11,21,289,146,98,76,164,392,336],
  [67,133,50,386,28,100,168,328,208],
  [7,25,289,74,162,148,100,392,336],
  [259,133,42,146,76,52,392,336,224],
  [19,97,70,42,28,292,200,176,336],
  [193,14,82,162,100,388,152,328,304],
  [7,25,161,42,82,276,196,392,352],
  [7,265,26,290,100,388,200,176,336],
  [131,321,26,98,44,84,388,200,176],
  [35,321,70,274,28,164,296,200,112],
  [261,193,138,82,76,164,56,400,352],
  [37,25,22,138,322,76,388,296,240],
  [19,37,73,138,322,28,388,296,240],
  [259,13,161,22,138,292,196,120,400],
  [11,21,289,193,102,146,388,344,168]]

private def reps10 : List (List ℕ) := [
  [41,81,14,274,98,52,196,152,328,416],
  [37,137,81,70,42,146,388,328,304,224],
  [35,69,145,138,82,44,388,328,304,224],
  [19,97,385,70,42,28,292,200,176,336]]

private def paths0 : List (List ℕ) := [
  [79869027525552599521296391,118554653744213537883684875,120972505374435597198557197,121123621092880226602450958,121048692903839333335302671,157240279827766539769872403,
    159658131457988599084744725,159809247176433228488638486,159734319122500332095668759,162075982953102672378200089,162227098671547301782093850,162152170752722394713555483,
    162378214254883942510362652,162303286471167024294396445,162312731195125564339913246,162308048216524564889863199,195925903749592437240889379,198343755379814496555761701,
    198494871098259125959655462,198419945206054179553542695,200761606874928569849217065,200912722593373199253110826,200837796836276242171429419,201063838176709839981379628,
    200988912554720871752270381,200998357278679411797787182,200993674435186530017870895,203179456208314859250253873,203330571926759488654147634,203255648331390360763367987,
    203481687510096129382416436,203406764049834990344208949,203416208773793530389725750,203411526065408645483988023,203632800931704950828826680,203557879633171633431773753,
    203567324357130173477290554,203562641783853277895984187,203576768945980724817691196,203572086507811818088956989,203572676794614977547732030,234611493083782731333894211,
    237029344714004790648766533,237180460432449420052660294,237105569127891673436258887,239447196209118863942221897,239598311927563493346115658,239523420758113736054145611,
    239749427510900134074384460,239674536476558365634986573,239683981200516905680503374,239679300518753906622727247,241865045542505153343258705,242016161260949782747152466,
    241941272253227854646084179,242167276844286423475421268,242092387971672484226925141,242101832695631024272441942,242097152148976022088844375,242318390265895244921831512,
    242243503555009127314489945,242252948278967667360006746,242248267867420654500840539,242262392867818218700407388,242257712591379194693813341,242258302878182354152588382,
    244282860288246779669643361,244433976006691409073537122,244359121586614748026896995,244585091590028049801805924,244510237305059377607737957,244519682029017917653254758,
    244515003644090865456514151,244736205011636871248216168,244661352888396020695302761,244670797612354560740819562,244666119362535497868510315,244680242201205112081220204,
    244675564086494038061483117,244676154373297197520258158,244887283845600576635142256,244812466310004872340701809,244821911033963412386218610,244817234945872178704811123,
    244831355622813963726619252,244826679669830718897783925,244827269956633878356558966,244840798049936695313302136,244836124258681272125621369,244836714545484431584396410,
    244837304697179602308564092,273296529015772447614173315,275714380645994506929045637,275865496364439136332939398,275791158462236586351919751,278132232141108580222501001,
    278283347859553209626394762,278209010092458648969806475,278434463442889850354663564,278360125810903278550647437,278369570534861818596164238,278364924440776943092630671,
    280550081474494869623537809,280701197192939499027431570,280626861587572767561745043,280852312776276139755700372,280777977306017397142586005,280787422029975937188102806,
    280782776070999058558747799,281003426197884961202110616,280929092889354040230150809,280938537613312580275667610,280933891789443690970743963,280947982202163131616068252,
    280943336513402231163716765,280943926800205390622491806,282967896220236495949922465,283119011938681125353816226,283044710920959660942557859,283270127522017766082085028,
    283195826639404290523398821,283205271363362830568915622,283200627566113901926417575,283421240943626587528495272,283346942222740933610963625,283356386946699473656480426,
    283351743284558534338413739,283365831535550024996881068,283361188008517074531386541,283361778295320233990161582,283572319777590292915421360,283498055644349785256362673,
    283507500368308325301879474,283502858867895215174714547,283516944957158876642280116,283512303591853755367687349,283512893878656914826462390,283526387384281608228963000,
    283521748180704308595524793,283522338467507468054299834,283522928619202638778467516,285385157563661580346589377,285536273282106209750483138,285462525666709018210075331,
    285687388865442850478751940,285613641385153647790916293,285623086109112187836433094,285618476899510458983646407,285838502287051671925162184,285764756968490290878481097,
    285774201692448830923997898,285769592617955091395642571,285783646281299382264398540,285779037341913631588615373,285779627628716791047390414,285989581121015377312088272,
    285915870390099142523880145,285925315114057682569396946,285920708201291772231943379,285934759702908233909797588,285930152925250312424916181,285930743212053471883691222,
    285944202130030965496480472,285939597514100865652753625,285940187800904025111528666,285940777952599195835696348,286140106552657104951312608,286066949224063210298671841,
    286076393948021750344188642,286071821622901107061163235,286085838536872301684589284,286081266346859647254136037,286081856633662806712911078,286095280963995033271272168,
    286090710935710200481973481,286091301222513359940748522,286091891374208530664916204,286104688803472641248723696,286100153362832954717897969,286100743649636114176673010,
    286101333801331284900840692,286101921791298635399431416,311972710512058138658341123,314390562142280197973213445,314541677860724827377107206,314476194396205423562195719,
    316808413637394271266668809,316959529355838900670562570,316894046026427486180082443,317110644939175541398831372,317045161744872115760923405,317054606468830655806440206,
    317050513777595757170787599,319226262970780560667705617,319377378689225190071599378,319311897521541604772021011,319528494272561830799868180,319463013239986234352861973,
    319472457963944774398378774,319468365407817872636904727,319679607694170652246278424,319614128823322877440426777,319623573547281417485943578,319619481126262505048900891,
    319633018136131968826344220,319628925850221045241873693,319629516137024204700648734,321644077716522186994090273,321795193434966816397984034,321729746854928498152833827,
    321946309018303457126252836,321880862573373127733674789,321890307297331667779191590,321886216902932716004574503,322097422439912278572663080,322031978156709770821239593,
    322041422880668310866756394,322037332621377348416570667,322050867469518862207157036,322046777345335888609543469,322047367632139048068318510,322248501273875983959589168,
    322183091578318622466638641,322192536302277162512155442,322188448204714029252871475,322201980891127713852556084,322197892928672569445844277,322198483215475728904619318,
    322211423318250445439238968,322207337517523122673681721,322207927804326282132456762,322208517956021452856624444,324061339059947271390757185,324212454778391900794650946,
    324147561600677855420351299,324363570361728541522919748,324298677319122485001192261,324308122043081025046709062,324304066236329273061803335,324514683783337362969329992,
    324449792902459128088757065,324459237626417668134273866,324455181954773905473799499,324468682215268219474674508,324464626678732445666772301,324465216965535605125547342,
    324665762617301068356256080,324600906324067979734156113,324610351048026519779672914,324606297538110586310100307,324619795636877071120073556,324615742262069126503073109,
    324616332548872285961848150,324629238063999802706756440,324625186850919679730910553,324625777137722839189685594,324626367289418009913853276,324816288048942795995480416,
    324751985158032047508947809,324761429881990587554464610,324757410959719921139320163,324770874470841138894865252,324766855683678461332292965,324767445970481620791068006,
    324780316897963870481548136,324776300272529014560130409,324776890559332174018905450,324777480711027344743073132,324789724737441478458999664,324785742699651768796054897,
    324786332986454928254829938,324786923138150098978997620,324787511128117449477588344,326469745966276761147408769,326620861684721390551302530,326564822944195711110611843,
    326771977268058031279571332,326715938662640340691452805,326725383386598880736969606,326721880982202325387445639,326923090689666852725981576,326867054245976983779017609,
    326876498969935523824534410,326872996700646957799441803,326885943558786075164935052,326882441424605497992414605,326883031711408657451189646,327074169523630558112907664,
    327018167667585835424416657,327027612391544375469933458,327024112283983638635742611,327037056980394926810334100,327033557007942178828715413,327034147294745338287490454,
    327046499407517658397016984,327043001596792732056552857,327043591883595891515327898,327044182035291062239495580,327224694955272285752132000,327169246501549903199208353,
    327178691225508443244725154,327175225705592973464962467,327188135814358994585125796,327184670429551513657935269,327185260716354673116710310,327197578241481726171808680,
    327194115018402066885772713,327194705305205226344547754,327195295456900397068715436,327206986080959334149260208,327203557445524821121697201,327204147732327980580472242,
    327204737884023151304639924,327205325873990501803230648,327366365949760436692844992,327319771933195496308999105,327329216657154036354515906,327326304539562839445603779,
    327338661246004587694916548,327335749263521379638576581,327336339550324539097351622,327348103673127319281599432,327345193852371932866414025,327345784139175092325189066,
    327346374290870263049356748,327357511512604927259050960,327354636279494687102338513,327355226566297846561113554,327355816717993017285281236,327356404707960367783871960,
    327366365949760436692845536,327364044118972536671700449,327364634405775696130475490,327365224557470866854643172,327365812547438217353233896,327366365949760436692846064]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check0 : audit reps0 paths0 (fun L => grows L reps1) := by
  decide +kernel

private def paths1 : List (List ℕ) := [
  [327336157559863450490241031,327345602283821993042509835,327346192570625152619249677,327346229455106100789510158,121048692903839333335302671,327355046872672576469336083,
    327355637159475736046075925,327355674043956684216336406,159734319122500332095668759,327356227311170908185821209,327356264195651856356081690,162152170752722394713555483,
    327356300945024815762243612,162303286471167024294396445,162312731195125564339913246,162308048216524564889863199,327364489299795693093126179,327365079586598852669866021,
    327365116471079800840126502,198419945206054179553542695,327365669738294024809611305,327365706622774972979871786,200837796836276242171429419,327365743372147932386033708,
    200988912554720871752270381,200998357278679411797787182,200993674435186530017870895,327366257728261390407696433,327366294612742338577956914,203255648331390360763367987,
    327366331362115297984118836,203406764049834990344208949,203416208773793530389725750,203411526065408645483988023,327366365949760436692844600,203557879633171633431773753,
    203567324357130173477290554,203562641783853277895984187,203576768945980724817691196,203572086507811818088956989,203572676794614977547732030,325059568627752424394196547,
    325069013351710964587169349,325069603638514124045944390,79850765248325890786199623,325078457940561517815006793,325079048227364677273781834,118536391466986829148588107,
    325079638379059847997949516,120954243097208888463460429,121105358815653517867354190,121047551510956036277799503,325087900367684272050931281,325088490654487431509706322,
    157222017550539831034775635,325089080806182602233874004,159639869180761890349647957,159790984899206519753541718,159733177729617035038165591,325089668796149952732464728,
    162057720675875963643103321,162208836394320593046997082,162151029359839097656052315,162359951977657233775265884,162302145078283727236893277,162311589802242267282410078,
    325097308207162121620293217,325097898493965281079068258,195907641472365728505792611,325098488645660451803235940,198325493102587787820664933,198476608821032417224558694,
    198418803813170882496039527,325099076635627802301826664,200743344597701861114120297,200894460316146490518014058,200836655443392945113926251,201045575899483131246282860,
    200987771161837574694767213,200997215885796114740284014,325099630037950021641438832,203161193931088150515157105,203312309649532779919050866,203254506938507063705864819,
    203463425232869420647319668,203405622656951693286705781,203415067380910233332222582,203614538654478242093729912,203556738240288336374270585,203566182964246876419787386,
    203575627553097427760188028,327326304539562839445603971,327335749263521379638576773,327336339550324539097351814,79860173087869453355190407,327345193852371932866414217,
    327345784139175092325189258,118545799306530391717578891,327346374290870263049356940,120963650936752451032451213,121114766655197080436344974,121048139500989356467423887,
    327354636279494687102338705,327355226566297846561113746,157231425390083393603766419,327355816717993017285281428,159649277020305452918638741,159800392738750082322532502,
    159733765719650355227789975,327356404707960367783872152,162067128515419526212094105,162218244233864155615987866,162151617349872417845676699,162369359817200796344256668,
    162302733068317047426517661,162312177792275587472034462,327364044118972536671700641,327364634405775696130475682,195917049311909291074783395,327365224557470866854643364,
    198334900942131350389655717,198486016660575979793549478,198419391803204202685663911,327365812547438217353234088,200752752437245423683111081,200903868155690053087004842,
    200837243433426265303550635,201054983739026693815273644,200988359151870894884391597,200997803875829434929908398,327366365949760436692846256,203170601770631713084147889,
    203321717489076342488041650,203255094928540383895489203,203472833072412983216310452,203406210646985013476330165,203415655370943553521846966,203623946494021804662720696,
    203557326230321656563894969,203566770954280196609411770,203576215543130747949812412,291058529950596198623086339,291067974674554738816059141,291068564961357898274834182,
    79869027525552599521298695,291077419263405292043896585,291078009550208451502671626,118554653744213537883687179,291078599701903622226839308,120972505374435597198559501,
    121123621092880226602453262,121048692903839333335304975,291086861690528046279821073,291087451977331205738596114,157240279827766539769874707,291088042129026376462763796,
    159658131457988599084747029,159809247176433228488640790,159734319122500332095671063,291088630118993726961354520,162075982953102672378202393,162227098671547301782096154,
    162152170752722394713557787,162378214254883942510364956,162303286471167024294398749,162312731195125564339915550,291096269530005895849183009,291096859816809055307958050,
    195925903749592437240891683,291097449968504226032125732,198343755379814496555764005,198494871098259125959657766,198419945206054179553544999,291098037958471576530716456,
    200761606874928569849219369,200912722593373199253113130,200837796836276242171431723,201063838176709839981381932,200988912554720871752272685,200998357278679411797789486,
    291098591360793795870328624,203179456208314859250256177,203330571926759488654149938,203255648331390360763370291,203481687510096129382418740,203406764049834990344211253,
    203416208773793530389728054,203632800931704950828828984,203557879633171633431776057,203567324357130173477292858,203576768945980724817693500],
  [327365107418844540698886663,327365697705647702163063307,327365734590128650421797389,327365736886964460384682510,327365736346532496510422031,327366287857342896952050195,
    327366324741823845210784277,327366327038659655173669398,327366326633335688173587479,327366361491196805560664601,327366363788032615523549722,327366363517816637847899163,
    327366365949760436692845084,327366365814652447869766685,327366365949760436692847646,162308048216524564889865759,327364489299795693093128227,327365079586598852669868069,
    327365116471079800840128550,322689964600766483419893799,327365669738294024809613353,327365706622774972979873834,322690554887569644884070443,327365743372147932386035756,
    322690591772050593142804525,322690594068886403105689646,121046961359254680895099439,327366257728261390407698481,327366294612742338577958962,322691145039264839673057331,
    327366331362115297984120884,322691181923745787931791413,322691184220581597894676534,159732587577915679655465527,327366365949760436692846648,322691218673118748281671737,
    322691220969954558244556858,162150439208137742273352251,322691223131682379413852220,162301554926582371854193213,162310999650540911899710014,327222818305307542152415299,
    327223408592110701729155141,327223445476591649899415622,325098371507034125647482951,327223998743805873868900425,327224035628286822039160906,325098961793837287111659595,
    327224072377659781445322828,325098998678318235370393677,325099000975154045333278798,121047551510956036277801551,327224586733773239466985553,327224623618254187637246034,
    325099551945532481900646483,327224660367627147043407956,325099588830013430159380565,325099591126849240122265686,159733177729617035038167639,327224694955272285752133720,
    325099625579386390509260889,325099627876222200472146010,162151029359839097656054363,325099630037950021641441372,162302145078283727236895325,162311589802242267282412126,
    324814411398978052395763843,324815001685781211972503685,324815038570262160142764166,327365107418844540698890375,324815591837476384112248969,324815628721957332282509450,
    327365697705647702163067019,324815665471330291688671372,327365734590128650421801101,327365736886964460384686222,121048139500989356467425935,324816179827443749710334097,
    324816216711924697880594578,327366287857342896952053907,324816253461297657286756500,327366324741823845210787989,327366327038659655173673110,159733765719650355227792023,
    324816288048942795995482264,327366361491196805560668313,327366363788032615523553434,162151617349872417845678747,327366365949760436692848796,162302733068317047426519709,
    162312177792275587472036510,286138229902692361351596291,286138820189495520928336133,286138857073976469098596614,291097332829877899876372743,286139410341190693068081417,
    286139447225671641238341898,291097923116681061340549387,286139483975044600644503820,291097960001162009599283469,291097962297997819562168590,121048692903839333335307023,
    286139998331158058666166545,286140035215639006836427026,291098513268376256129536275,286140071965011966242588948,291098550152857204388270357,291098552449693014351155478,
    159734319122500332095673111,286140106552657104951314712,291098586902230164738150681,291098589199065974701035802,162152170752722394713559835,291098591360793795870331164,
    162303286471167024294400797,162312731195125564339917598],
  [327366326633335688173585415,327366363517816637847897099,327366365814652447869764621,327366365949760436692845582,327366365949760436692848143,327366287857342896952052243,
    327366324741823845210786325,327366327038659655173671446,327366326633335688173589015,327366361491196805560666649,327366363788032615523551770,327366363517816637847900699,
    327366365949760436692847132,327366365814652447869768221,327366365949760436692849182,320273961788263093223035935,327357433420187387518257699,327357470304668335776991781,
    327357472601504145739876902,327357472196180178739794471,327357507054041296126872105,327357509350877106089757226,327357509080661128414106155,327357511512604927259052588,
    327357511377496938435973677,327357511512604927259054638,322691223131682379413853231,327206907988541794408467011,327206944873022742667201093,327206947169858552630086214,
    327206946764534585630003783,327206981622395703017081417,327206983919231512979966538,327206983649015535304315467,327206986080959334149261900,327206985945851345326182989,
    327206986080959334149263950,325099630037950021641442383,324789646645023938718206595,324789683529504886976940677,324789685826340696939825798,324789685421016729939743367,
    324789720278877847326821001,324789722575713657289706122,324789722305497679614055051,324789724737441478459001484,324789724602333489635922573,324789724737441478459003534,
    327366365949760436692849807,286104610711055101507930883,286104647595536049766664965,286104649892371859729550086,286104649487047892729467655,286104684344909010116545289,
    286104686641744820079430410,286104686371528842403779339,286104688803472641248725772,286104688668364652425646861,286104688803472641248727822,291098591360793795870332175]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check1 : audit reps1 paths1 (fun L => grows L reps2) := by
  decide +kernel

private def paths2 : List (List ℕ) := [
  [213887899365802941175824391,201295905872075840140345867,201305350596034380333318669,201305940882837539792093710,79820556857222375148356623,203562641783853277895983635,
    203572086507811818088956437,203572676794614977547731478,79829964696699983125808151,167294867195414273805779491,167304311919372813998752293,167304902206175973457527334,
    79838819133855492559602727,325059568627752424394195523,325069013351710964587168325,325069603638514124045943366,79850765248325890786198599,239447196209118863942223433,
    239598311927563493346117194,234564935951100607508252747,239749427510900134074385996,236982787581322666823125069,237133903299767296227018830,237102659306538154878175823,
    241865045542505153343260241,242016161260949782747154002,234574380539951190935078995,242167276844286423475422804,236992232170173250249951317,237143347888617879653845078,
    237103249593341346541341271,244282860288246779669644897,244433976006691409073538658,234583822967074307558869091,244585091590028049801807460,237001674597296366873741413,
    237152790315740996277635174,237103839745036903718193767,327326304539562839445602947,327335749263521379638575749,327336339550324539097350790,79860173087869453355189383,
    278132232141108580222502537,278283347859553209626396298,273250525285445520423913611,278434463442889850354665100,275668376915667579738785933,275819492634112209142679694,
    275788283228561191348079247,280550081474494869623539345,280701197192939499027433106,273259969874296103850739859,280852312776276139755701908,275677821504518163165612181,
    275828937222962792569505942,275788873515364383011244695,282967896220236495949924001,283119011938681125353817762,273269412301419220474529955,283270127522017766082086564,
    275687263931641279789402277,275838379650085909193296038,275789463667059940188097191,291058529950596198623085315,291067974674554738816058117,291068564961357898274833158,
    79869027525552599521297671,316808413637394271266670345,316959529355838900670564106,311935561219414357634189579,317110644939175541398832908,314353412849636416949061901,
    314504528568081046352955662,314473872565380005426236175,319226262970780560667707153,319377378689225190071600914,311945005808264941061015827,319528494272561830799869716,
    314362857438487000375888149,314513973156931629779781910,314474462852183197089401623,321644077716522186994091809,321795193434966816397985570,311954448235388057684805923,
    321946309018303457126254372,314372299865610116999678245,314523415584054746403572006,314475053003878754266254119],
  [175202828846299512186080263,175202863433944650894806027,136517274099764624457993235,327364489299795693093127203,327365079586598852669869605,327365116471079800840130086,
    213886018257274557419622439,327365669738294024809614889,327365706622774972979875370,213886020554110368385208363,327366257728261390407700017,327366294612742338577960498,
    213886022715838197576110131,327222818305307542152414275,327223408592110701729156677,327223445476591649899417158,252562199751983136472698951,327223998743805873868901961,
    327224035628286822039162442,252562202048818947438284875,327224586733773239466987089,327224623618254187637247570,252562204210546776629186643,324814411398978052395762819,
    324815001685781211972505221,324815038570262160142765702,291096710252265412114124935,324815591837476384112250505,324815628721957332282510986,291096712549101223079710859,
    324816179827443749710335633,324816216711924697880596114,291096714710829052270612627,286138229902692361351595267,286138820189495520928337669,286138857073976469098598150,
    327364484841232052936642823,286139410341190693068082953,286139447225671641238343434,327364487138067863902228747,286139998331158058666168081,286140035215639006836428562,
    327364489299795693093130515],
  [327366287857342896952054291,327366324741823845210788373,327366361491196805560668697,327357433420187387518259747,327357470304668335776993829,327357507054041296126874153,
    327206907988541794408469059,327206944873022742667203141,327206981622395703017083465,324789646645023938718208643,324789683529504886976942725,324789720278877847326823049,
    286104610711055101507932931,286104647595536049766667013,286104684344909010116547337],
  [327366326633335688173584903,327366363517816637847896587,327366365814652447869764109,327366365949760436692845070,317050513777595757170789391,281305505773395194623034899,
    281305542657876142881768981,281305544954711952844654102,79831218904267822625197591,281305579407249103231649305,281305581704084913194534426,118516845122928760987586075,
    281305583865812734363829788,120934696753150820302458397,121085812471595449706352158,121046329863421775927972383,283572241685172753174627875,283572278569653701433361957,
    283572280866489511396247078,79840626743745672194559527,283572315319026661783242281,283572317615862471746127402,118526252962406610556948011,283572319777590292915422764,
    120944104592628669871820333,121095220311073299275714094,121046917853389383117967919,286565041444260645794219587,286565078328741594052953669,286565080625577404015838790,
    79850211845475913918320199,286565115078114554402833993,286565117374950364365719114,118535838064136852280708683,286565119536678185535014476,120953689694358911595581005,
    121104805412803540999474766,121047516922783132491059791,213887791144303894890681425,213887828028784843060941906,311962161280222696028509779,213887864778157802467103828,
    314380012910444755343382101,314531128628889384747275862,314475535069151686541580375,213887899365802941175829592,316797864405558828636837465,316948980124003458040731226,
    316893386699373749159467099,317100095707340098769000028,317044502417818378740308061,317053947141776918785824862,320264999129606604768810081,320265036014087552939070562,
    311962749270190303218505315,320265072763460512345232484,314380600900412362533377637,314531716618856991937271398,314475571818524903582865511,320265107351105651053958248,
    316798452395526435826833001,316949568113971065230726762,316893423448746966200752235,317100683697307705958995564,317044539167191595781593197,317053983891150135827109998,
    213887821273385401435036291,213887858157866349693770373,213887860454702159656655494,314476194396205423562202247,213887894907239310043650697,213887897204075120006535818,
    316894046026427486180088971,213887899365802941175831180,317045161744872115760929933,317054606468830655806446734,317050513777595757170794127,291098513268376256129533699,
    291098550152857204388267781,291098552449693014351152902,79869027525552599521300231,291098586902230164738148105,291098589199065974701033226,118554653744213537883688715,
    291098591360793795870328588,120972505374435597198561037,121123621092880226602454798,121048692903839333335307023,209070977330655354912380177,209071014215136303082640658,
    234609798289135654637672211,209071050964509262488802580,237027649919357713952544533,237178765637802343356438294,237105463203193133051025687,209071085552154401197528344,
    239445501414471787245999897,239596617132916416649893658,239523314833415195668912411,239747732716253057378162460,239674430551859825249753373,239683875275818365295270174,
    242894927263648051278255393,242894964148128999448515874,234610386279103261827667747,242895000897501958854677796,237028237909325321142540069,237179353627769950546433830,
    237105499952566350092310823,242895035485147097563403560,239446089404439394435995433,239597205122884023839889194,239523351582788412710197547,239748320706220664568157996,
    239674467301233042291038509,239683912025191582336555310],
  [327366365949760436692845575,327365810115494418508287499,327365812412330228530155021,327365812547438217353235982,213886640699779048307695631,327366363517816637847899667,
    327366365814652447869767189,327366365949760436692848150,213886640834887045181874199,175202861002000852049861667,175202863298836662071729189,175202863433944650894810150,
    327336157559863450490249767,213887896933859142330878019,213887899230694952352745541,213887899365802941175826502,237105569127891673436262471,175194004538223577593550409,
    175194006835059387556435530,209210877735475683344655435,175194008996787208725730892,209211468022278842921395277,209211504906759791091655758,79850760789762114734270031,
    136508415204043551156737617,136508417500879361119622738,209210879897203512535557203,136508419662607182288918100,209211470184006672112297045,209211507068487620282557526,
    79850763086597940799350359,213746225939340067625633923,213746228236175877647501445,213746228371283866470582406,275791158462236586351923335,175043479106516136954697353,
    175043481403351946917582474,211619284641805173101307019,175043483565079768086877836,211619874928608332678046861,211619911813089280848307342,79860168629305677303260815,
    136357889772336110517884561,136357892069171920480769682,211619286803533002292208787,136357894230899741650065044,211619877090336161868948629,211619913974817110039209110,
    79860170926141503368341143,211337819032021017403984131,211337821328856827425851653,211337821463964816248932614,314476194396205423562199303,172626217761513940566939401,
    172626220058349750529824522,213886020554110368385213707,172626222220077571699119884,213886610840913527961953549,213886647725394476132214030,79869023066988823469369103,
    133940628427333914130126609,133940630724169724093011730,213886022715838197576115475,133940632885897545262307092,213886613002641357152855317,213886649887122305323115798,
    79869025363824649534449431],
  [327366331362115297984123399,327366365949760436692849163,136517274099764624457997843,175202863433944650894805539,136516720562334295499348005,136516720697442284322428966,
    327364489164687703768704551,97831096640509168102545449,97831096775617156925626410,327364489299795693093135915,175194008996787208725727811,136507312722852580459419717,
    136507312857960569282500678,327222818170199552827991623,97821688801027453062617161,97821688936135441885698122,327222818305307542152422987,175043483565079768086874755,
    136356233888789943185184901,136356234023897932008265862,324814411263870063071340167,97670609966964815788382345,97670610102072804611463306,324814411398978052395771531,
    172626222220077571699116803,133938419140937769929545989,133938419276045758752626950,286138229767584372027172615,95252795219112642532743433,95252795354220631355824394,
    286138229902692361351603979],
  [213887899365802941175832611,213887897204075120006537253,213887860454702159656656937,213887270303006964867670065,252564080860511520228909123,252564078698783699059613765,
    252564041949410738709733449,252563451797715543920746577,291098591360793795870335107,291098589199065974701039749,291098552449693014351159433,291097962297997819562172561,
    327366365949760436692852995,327366363788032615523557637,327366327038659655173677321,327365736886964460384690449],
  [],
  [291098591360793795870330887,291098556773148657161605131,291097968783181291563520019,280947982202163131616071715,211621163318389757068846117,211621163453497745891927078,
    210734578345104968666589223,211621128730744618360120361,211621128865852607183201322,210885691766713790112999467,211620540740777252762035249,211620540875885241585116210,
    211036770600677495499925555,280947947614515931826360387,250297344813098336121922629,250297344948206324945003590,249419614276970989888743495,250297310225453197413196873,
    250297310360561186236277834,249570727698579811335153739,250296722235485831815111761,250296722370593820638192722,249721806532543516722079827,324787338189856574112014979,
    280946771633459730982113539,327366365814652447869773061,327366365949760436692854022,326771977268058031279581447,327366331227007309161047305,327366331362115297984128266,
    326923090689666852725991691,327365743237039943562962193,327365743372147932386043154,327074169523630558112917779],
  [327356300945024815762253347,327356264195651856356091429,327355674043956684216346153,327205187523407749991900739,327205150774034790585738821,327204560622339618445993545,
    324787338189856574112016003,324787301440483614705854085,324786711288788442566108809,286101714264864856247117571,286101677515491896840955653,286101087363796724701210377],
  []]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check2 : audit reps2 paths2 (fun L => grows L reps3) := by
  decide +kernel

private def paths3 : List (List ℕ) := [
  [200759877492634293363277865,200910993211078922767171626,201062108794415563495440428,166901720376987535490678833,167052836095432164894572594,167203951678768805622841396,
    239445501414471787245994057,239596617132916416649887818,239747732716253057378156620,169318981720412619887345745,169470097438857249291239506,169621213022193890019508308,
    278131090748816700161654921,278282206467261329565548682,278433322050597970293817484,171727388626742109643997329,171878504345186739047891090,172029619928523379776159892,
    321644077716522186994090273,321795193434966816397984034,321946309018303457126252836,324061339059947271390757185,324212454778391900794650946,324363570361728541522919748,
    326469745966276761147408769,326620861684721390551302530,326771977268058031279571332],
  [204167101955614952869331475,204176546679573493062304277,204185991268424046290141721,167899327367175948779127331,167908772091134488972100133,167918216679985042199937577,
    325059568627752424394195523,325069013351710964587168325,325078457940561517815005769,213887791144303894890677329,324663477670993987658319442,310430343652344062469343315,
    324664067822689158382487124,310430933939147222046083157,324664655812656508881077848,310431524090842394185828441,320264999129606604768805985,324814556504958055433111138,
    310439786079467179093133411,324815146656653226157278820,310440376366270338669873253,324815734646620576655869544,310440966517965510809618537,326564822944195711110613635,
    326715938662640340691454597,326867054245976983779019401,252524019450313922981659395,252533464174272463174632197,252542908763123016402469641,209070977330655354912376081,
    252127928493555486245783314,233361322650789950721493267,252128518645250656969950996,233361912937593110298233109,252129106635218007468541720,233362503089288282437978393,
    242894927263648051278251297,252279007327519554020575010,233370765077913067345283363,252279597479214724744742692,233371355364716226922023205,252280185469182075243333416,
    233371945516411399061768489],
  [327365669738294024809614409,327365706622774972979874890,327365743372147932386036812,327366257728261390407699537,327366294612742338577960018,327366331362115297984121940,
    325098933826483609758207113,325098970710964557928467594,325099007460337517334629516,325099521816450975356292241,325099558700931923526552722,325099595450304882932714644,
    286564423325211773651782921,286564460209692721822043402,286564496959065681228205324,286565011315179139249868049,286565048199660087420128530,286565084949033046826290452],
  [250268498852160770213413383,250277353289316151301505547,252555226423356010795106835,209212721824415128603463189,209212721959523117426544150,195885254078008966232412183,
    209212756412060267312188953,209212756547168256135269914,195885844229704138372157467,252564080860511520228901411,170527685892556838322441765,170527686027664827145522726,
    157209072583306185385185319,170527720480201977031167529,170527720615309965854248490,157209662735001357524930603,291098591360793795870326851,133912158471929099440227909,
    133912195356410047610488390,39615644952864959570512967,95235976977226703630108233,95236013861707651800368714,39625087379987691157195851,213719556838283502648952401,
    213719593722764450819212882,39635092127087838469426259,283873336053232474955715156,194374096758467877615309909,196791948388689936723743830,195905105629327293093254743,
    283873370640877613664440920,194374686910163049755055193,196792538540385108863489114,195905142513808242767566427,175043375343580721801725537,175043412228061669971986018,
    39644534554210955093216355,281456074709813188764897892,155697915263765096768083045,158115766893987155876516966,157220069697469002812233319,281456109297458327473623656,
    155698505415460268907828329,158116357045682328016262250,157220106581949952486545003,134248652620367003679722115,250285615277940575354493073,250286205564743734813268114,
    39361123390009832102566547,250295023117418424923855009,250295613404221584382630050,39512202223973899877358243,213887821273385401435032323,252533392837254220670834949,
    252533983124057380129609990,39067672892057475655539463,252542800676731813548792073,252543390963534973007567114,39218751726021158393223947],
  [172652783370378704798617611,172652785532106525967912973,133967194036198678361804819,133967196197926499531100181,286564561675792335063226921,286565115078114554402839089,
    95113220830957940769032259,56427631496777954440251461,172936123063075824478718025,172652783370378704798618698,204072647420171768421686347,172652785532106525967914060,
    204072647555279757274258509,134250533728895798041905233,133967194036198678361805906,201654798086785479020649555,133967196197926499531101268,201654798221893467873221717,
    92704813924628451012380803,54019224590448464683600005,170527716156746334722066569,170386047458568289747211402,204214318414690843126930571,170386049620296110916506764,
    204214318549798831979502733,131842126822566308285253777,131700458124388263310398610,201796469081304553725893779,131700460286116084479693972,201796469216412542578465941,
    286138294619418997639355139,286138848021741208957360901],
  [133940632750789556439225893,133940632885897545262306854,95255008828964429042423337,95255008964072417865504298,133798961756301405498512965,133798961891409394321593926,
    95113337834476278101710409,95113337969584266924791370,131390554849971915741861509,131390554985079904564942470,92704930928146788345058953,92704931063254777168139914],
  [327366324741823845210791445,327366327038659655173676566,327357470304668335776996901,327357472601504145739882022,327206944873022742667206213,327206947169858552630091334,
    324789683529504886976945797,324789685826340696939830918,95252788733929178582490897,95252791030764988545376018,95243934296773669148696353,95243936593609479111581474,
    95093408865128076038905665,95093411161963886001790786,92676147521610220348645249,92676149818446030311530370],
  [97831650177939497061195275,59146024094386551326252557,136517271667820825613049891,136517273964656635634917413,136508417230663383443968067,136508419527499193465835589,
    327224137094386435280342089,175194006835059387556438602,252517445636009972732666955,175194008996787208725733964,252517447932845782754534477,136508415204043551156741713,
    136357891798955942805115011,136357894095791752826982533,324815730188056945523690633,175043481403351946917585546,291051956136292248374092939,175043483565079768086880908,
    291051958433128058395960461,136357889772336110517888657,133940630453953746417357059,133940632750789556439224581,286139548691771254479523081,172626220058349750529827594,
    327319730725258889196610827,172626222220077571699122956,327319733022094699218478349,133940628427333914130130705],
  [327357511377496938435978281,327357511512604927259059242,327348103538019330458526769,327348103673127319281607730,327206985945851345326187593,327206986080959334149268554,
    327197578106373737348736081,327197578241481726171817042,324789724602333489635927177,324789724737441478459008138,324780316762855881658475665,324780316897963870481556626],
  [136516720562334295499352101,136516720697442284322433062,136507312722852580459423813,136507312857960569282504774,136356233888789943185188997,136356234023897932008269958,
    133938419140937769929550085,133938419276045758752631046],
  [327366365949760436692845575,283551841458600976121464331,283551843755436786143331853,283551843890544774966412814,275788168114863958932463119,320112365878130382588745747,
    320112368174966192610613269,320112368310074181433694230,314474423400547245206675479,283835183447575345267611683,283835185744411155289479205,283835185879519144112560166,
    275789385167631793410154535,286104686371528842403780675,286104688668364652425648197,286104688803472641248729158,275789939246058959803129927,327366361491196805560674889,
    327366363788032615523560010,273249306069267893875125323,327366365949760436692855372,275667157699489953189997645,275818273417934582593891406,275788207025968991431175759,
    324789722305497679614051971,324789724602333489635919493,324789724737441478459000454,314476194396205423562202759,290956915907742013797438089,290956918204577823760323210,
    234599687885934883769164427,290956920366305644929618572,237017539516156943084036749,237168655234601572487930510,237104831300948107496925327,317394051644804305749551761,
    317394053941640115712436882,311971569119766258597506195,317394056103367936881732244,314389420749988317912378517,314540536468432947316272278,314476123059185006731210391,
    285963015377042624198346499,285963017673878434220214021,285963017808986423043294982,275791156300508636365070087,327074165065066926980731657,327074167361902736943616778,
    234609097889251230254637835,327074169523630558112912140,237026949519473289569510157,237178065237917918973403918,237105419428134379286309135,278850133302471709876824865,
    278850135599307519839709986,273295975613448174743334179,278850137761035341009005348,275713827243670234058206501,275864942962114863462100262,275791123874589386562219815,
    279009513171272812420404097,279009515468108622383289218,195917049311909291074790275,279009517629836443552584580,198334900942131350389662597,198486016660575979793556358,
    198419391803204202685671815,286565119536678185535025544,208006196674477550419587977,208157312392922179823481738,208090791433596005142640011,208308427976258820551750540,
    208241907152040634723480973,208251351875999174768997774],
  [285960043270378638041680903,327366365949760436692854283,286101921791298635399436819,285960043270378638041684515,327357511377496938435980325,327357511512604927259061286,
    172583795066743934163629607,327206986080959334149261379,327065314951365127120753733,327065315086473115943834694,234599062335383561728435271,315419481895068144995809353,
    315419482030176133818890314,325059568627752424394209867,324789724737441478459000963,324648053607847271430493317,324648053742955260253574278,273275243830184912075105415,
    315268403061005507721574537,315268403196113496544655498,327326304539562839445617291,286101921791298635399433475,327366365814652447869772549,327366365949760436692853510,
    211269536399100829034364167,95252622280324002089151761,95252622415431990912232722,211269398183065324173670163,95093242411522899545560385,95093242546630888368641346,
    234602638646099585167795523,317846185800717894904984388,327319769771467674667859781,327329214495426214713376582,195907083610952111481438535,92675981068005043855299969,
    92675981203113032678380930,273278820140900935514465667,317695106966655257630749572,325053033859657259616452485,325062478583615799661969286,195915938048140477415047559],
  [327365812547438217353244179,327347550270804979146036771,313019270234086655177802277,327196471436835113165395523,313009827806957740348162629,324778656690962060839753347,
    312858714385216979519685253,327366365949760436692855043,56566983360949168430395145,56557022119149099521414945,315437675131522944979711266,327364043983864547819143459,
    56405943285179233540773697,315428232704394030150071618,327222372989376396878430531,53988128539306181215131521,315277119282653269321594242,324813966083046907121779075],
  [285640315079283846030559751,285781986073769935890287115,285989581121015377312090643,324617259794964245064849429,324617296679445193235109910,311942050320903651849938455,
    324626114232119626152941593,324626151116600574323202074,311942638310871002348529179,324816288048942795995482659,286082751453309812016027685,286082788337790760186288166,
    273265868957615531546650151,286091605890465193104119849,286091642774946141274380330,273266456947582882045240875,286104580581973594963580977,286104617466454543133841458,
    273267060340423939779733043,327366331362115297984129588,326459644212162132519434293,326610759930606761923328054,326564191584557498530153015,327366365949760436692855352,
    326459680961535092869314617,326610796679979722273208378,326564193881393309495738939,136517274099764624458007619,325099630037950021641439875,209013730452807108262238341,
    209013767337288056432498822,195913505968105602146903687,209022584889962489350330505,209022621774443437520590986,195914093958072952645494411,209035559581470891209791633,
    209035596465951839380052114,195914697350914010379986579,322549517549518165999889044,321642830399565000535193749,321793946118009629939087510,321729668897614558443225751,
    322549552137163304708614808,321642867148937960885074073,321793982867382590288967834,321729671194450369408811675,286556265099522676101221123,170479217792973142562838789,
    170479254677454090733099270,157237324340405250558797575,170488072230128523650930953,170488109114609471821191434,157237912330372601057388299,286139998331158058666170657,
    286140035215639006836431138,273269412301419220474537763,281456074709813188764904228,280549387559860023300208933,280700503278304652704102694,280626818217904094906565415,
    281456109297458327473629992,280549424309232983650089257,280700540027677613053983018,280626820514739905872151339,209070977330655354912381313,209071014215136303082641794,
    195917049311909291074791299,204086002845957451262471044,203179315696004285797775749,203330431414448915201669510,203255639549368887897899911,204086037433602589971196808,
    203179352445377246147656073,203330468163821875551549834,203255641846204698863485835],
  [327366363788032615523557387,327366365949760436692852749,286100447086474750882880035,286101035076442100437752357,286101640631010948670691881,327366363788032615523560490,
    321644036508585579881708075,327366365949760436692855852,321644038805421389903575597,283833711174695259596003907,283834299164662609150876229,283834904719231457383815753,
    327224692793544464582847562,324061297852010664278374987,327224694955272285752142924,324061300148846474300242509,245299200674412983954578051,245299788664380333509450373,
    245300394218949181742389897,324816285887214974826196106,326469704758340154035026571,324816288048942795995491468,326469707055175964056894093,133938417114317937583333635,
    133938419276045758752628997,286104580581973594963581729,133938417114317937583336738,128216089834870901941484323,133938419276045758752632100,128216092131706711963351845,
    283837844670194103676705601,133796746119829786642623810,130633351178295986338151235,133796748281557607811919172,130633353475131796360018757,245303334169911828035279745,
    131388339213500296885972354,133041758084625476094802819,131388341375228118055267716,133041760381461286116670341],
  [327366365814652447869775381,327366365949760436692856342,327357511377496938435980837,327357511512604927259061798,327206985945851345326190149,327206986080959334149271110,
    324789724602333489635929733,324789724737441478459010694,95252622280324002089152273,95252622415431990912233234,95243767843168492655357729,95243767978276481478438690,
    95093242411522899545567041,95093242546630888368648002,92675981068005043855306625,92675981203113032678387586],
  [211299429176172567544740901,211298875773850355754875945,211289467934372747777424433,249833939676392995657104453,249833386274070783867239497,249823978434593175889787985,
    286101714264864856247123077,286101160862542644457258121,286091753023065036479806609],
  [252564046137758392697108041,252564046272866381520189002,252563458147791027099022929,252563458282899015922103890,252554015720667910475232865,252554015855775899298313826,
    291098556638040668338534025,291098556773148657161614986,291097968648073302740448913,291097968783181291563529874,291088526220950186116658849,291088526356058174939739810,
    327366331227007309161051913,327366331362115297984132874,327365743237039943562966801,327365743372147932386047762,327356300809916826939176737,327356300945024815762257698],
  [286104654215827502540006411,286095211788704748304081939,280982293145581679441617955,56557138853577203399014949,196963122644617445102328873,131662828927079834267434538,
    315409970292652923915748907,196962532492922250313342001,170339010421782252726795826,315419378132130531893200435,280972850718452764611978307,56406025431960137628662341,
    235639304139326024155405385,129245567583654749870767690,315410558282624396576310859,235638713987630829366418513,167921749078357168330128978,315419966122102004553762387,
    324787511128117449477600899,56274752347174151141735177,56123638925565299496336145],
  [136507312857960569282510921,175192348789818376379711569,136356234023897932008276105,175041269955755739105476753,133938419276045758752637193,172623455207903565849837841],
  [160697531401840079985985045,160697531266732091162904086,126865384196949373756655129,126865384061841384933574170,199383155323665977457002021,199383155188557988633921062,
    129283198942691000083039785,129283198807583011259958826]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check3 : audit reps3 paths3 (fun L => grows L reps4) := by
  decide +kernel

private def paths4 : List (List ℕ) := [
  [240191665005438953442115605,240191665140546942265196566,244582843257950885738840089,244582843393058874561921050,240041139573797225802891301,240041139708905214625972262,
    242164993924563992358027305,242164994059671981181108266,322549517549518165999878740,322549552137163304708604504,320132256206098879809061476,320132290793744018517787240,
    240501863896697344987890309,240501898484342483195265670,238084602553278443834180233,238084637140923582041555594,245480418455546515012584209,245480453043191653219959570,
    243063157112127228821766945,243063191699772367029142306],
  [319916214884014512285549589,319925659472865063507985430,319916251768495461959861273,319925696357346013182297114,242846223400166739006850641,242855665827289469089482322,
    133287816888409193116731525,133297261612367733162248326,94753306388192887166339209,94762751112151427211856010,175015045900484297714173189,175015082784965245884433670,
    175024490489334850942010633,175024527373815799112271114,204233129771311885919456017,204233717761279235415345938,252553531628744100821338900,136023316995686281863761173,
    136023907282489441322536214,252554119618711451319929624,97347135500983886053641497,97347725787787045512416538,213851340224889650008819492,213860782652012381595502376],
  [285809444204883244417945161,285809481089364192588205642,285809517838737151994367564,245291539781793793104546441,245291576666274741274806922,245291613415647700680968844,
    320273853566764046937886353,320273890451244995108146834,320273927200617954514308756,243025391862094388672203529,243025428746575336842464010,243025465495948296248625932,
    284156604408911497022279457,284156641293392445192539938,284156678042765404598701860,209070977330655354912377729,209071014215136303082638210,209071050964509262488800132,
    286565119536678185535017352,209070389340687989314294665,209070426225168937484555146,209070462974541896890717068],
  [92985871370963877944624139,54300247449138753378976781,169772045283515024737175065,322691151524448303623312419,322691188408929251882046501,322248393052376937674446385,
    325090703993560436417103939,325090740878041384675838021,133929320292867533084690563,133929357177348481343424645,327365808088874586221055625,172605502057785929219709066,
    7474485014402559302965899,172605538807158888625870988,7625600597739200031234701,95252791030764988545369347,56567167108939863979721989,322690665270796528942058249,
    319981763200370604238707978,272037432808637080420622091,319981765362098425408003340,272038023095440239997361933,172936019300140409325750033,281738344482346697641435416,
    272039203398830606926095129,131673892515523499078717249,170385978283278012801620290,19554888732265134758566723,170386015032650972207782212,19706004315601775486835525],
  [283550960823040989293058629,283550997572413948640238150,322691188408929251882044549,322691188544037240705125510,327366361491196805560673417,327366363788032615523558538,
    327366365814652447869771525,327366365949760436692852486,327366365949760436692853524,285962909452379387905579809,285962946201752347252759330,92986059307302227481333121,
    92986059442410216304414082,317696767173657067272541060,320273920580326501740980101,320273922877162311703865222],
  [327033552684486399650960405,327034142971289559109735446,327042995111609131237643289,327043585398412290696418330,283247655818635456950044197,283248243808602806445934118,
    283398734652599139687728681,283399322642566489183618602,283550071003515462621857329,283550658993482812117747250,327204737884023151304642100,322197892928672569445852213,
    322198483215475728904627254,327205325873990501803232824,322207337517523122673689657,322207927804326282132464698,327355816717993017285285460,327356404707960367783876184,
    172895510682495297148949765,172896100969298456607724806,172904953109618028735632649,172905543396421188194407690,284154386341059011623257889,284154974331026361119147810,
    172500011903524750013501220,168059850926681466943841573,168060441213484626402616614,172500599893492100512091944,168069295515532020171679017,168069885802335179630454058,
    172651090737494615994144580,172651678727461966492735304],
  [136508419527499193465841733,136508419662607182288922694,136216223101303601886276229,136216223236411590709357190,175061192439425576189570188,136375598646681918620577425,
    136375600943517728583462546,133798961756301405498518277,133798961891409394321599238,172652785532106525967920396,133967191739362868398927633,133967194036198678361812754],
  [278367727659640591810167815,48832443489394869257114645,89925886191880795440026659,92673508050744344008077361,324607983685740844128932931,286082881156416147512628293,
    285620135348947486437814854,271114724414896874980258887,322511674207067786610880585,290493653447319969683472515,322654629268015953165288581,130917622979286293916163206,
    232482884281165039891524231,85450188706216456906609801,320132286200072398533039249,320236295842703189049619092,310564269311251889804686485,281692824709398683485078787,
    326600870025826853153931525,130757691871477963344059654,232341766826747720788486919,46622928515296811339224329,283873366182313982532261153,284109602096000087793611554,
    272020867488343853640856867,93014836229182968259806593,168101533497678417409088898,194703991422748050861206403,204218819402793379801603460,155877286792711458029185925,
    209069836073473765344819078,208006153169705139891353991,85761910941737956958811016,78506624777300679244789129],
  [285958844591175915599575587,94960334114743812998045251,285959993550075801888635978,92551927208414323241393795,249692218961603941298617482,90577479597353933633240835,
    286104684344909010116557585,133796743822993976679735105,133938417114317937583336258,131671680932291544856281411,286101333801331284900855108,131388336916664486923083649,
    131671681202507522531928962,133938416844101959907688835,249833559212859424310836612],
  [209174952250926645613955591,131813734824365936873571851,170038512961279195846018579,281410730171365926834942485,281410730306473915658023446,39027717270148824622316055,
    208617295647835610828244515,283872817103447405501755941,283872817238555394324836902,39039928871173897082255911,283401314000339657786933801,283401316297175467749818922,
    273266461541254519075914795,327366365949760436692845123,209173830179044293324576837,209173832475880103287461958,195868716725007666509523015,324787511128117449477589635,
    327366365814652447869770885,327366365949760436692851846,326562461796974277348179591,85572543448236217379992201,85572543583344206203073162,39774331176183185917491851,
    324789720278877847326824641,324789722575713657289709762,311972710512058138658351299,320114581919398210415118020,326432596673668161945225413,326583712392112791349119174,
    326562501113405474796620487,324495141763728869859264259,281739446828427625984443153,281739449125263435947328274,273259969874296103850755347,97670471616349079131534209,
    97670471751457067954615170,39822107525010079792118659],
  [285960028137720940125502475,286101714129756867424046105,327357476924959788550337571,285959473653971867813432357,281284331917353527556446787,324648019155310121544846467,
    53866344359417800862868613,324816287913834807172408457,92977016933808368510848650,271417024756860612217032843,327366365949760436692855555,286101160862542644457258245,
    56566983360949168430396689,283551636364110995814095681,90559770723040982030371138,163057614773045946592416579,53990342148630210196540801,317555096179168916331837314,
    133058182893727456357532035,327366331362115297984139140,271634214499621388357095813],
  [56424757882711937627870277,54016350976382447871218821,49473472394807265485409057,315419482030176133818890561,327366363788032615523571010,315268403196113496544655745,
    325099627876222200472163714],
  [327365706622774972979876875,327365743372147932386038797,133778795131437917650552851,133778831880810877056714773,283835181420955512980375065,327205323712262680633946650,
    10138529205843143383071771,327205325873990501803242012,10147973794693694723472413,92984152797909013657301027,54299116866051238646525989,90575884242784865614835779,
    51890848310927090604060741,131671678905671712569038417,131662584651273095708951122,9883513012620821705804883,131662621400646055115113044,10034626434229641264778325,
    320265102892542019921794697,133967090273263255157737731,133967127022636214563899653,286139548691771254479521545,172651676565734145323447050,19809970318319169095875851,
    172651678727461966492742412,19819414907169720436276493,317856142583958318948287249,250286203403015913172113682,233361322515681961397071635,250286791392983262726986004,
    233361912667377132121239317,249872331964185244361302296,233362503089288282437987609,252090227960284337777168154,233362286781362857994769691,252090818111979508501335836,
    233362323665843806253503773,129265485609255856851130145,129283093018027755709678370,19545511156973035941023011,129283129767400715115840292,19696624578581855499996453],
  [327366365814652447869778445,327366365949760436692859406,136517204789366350667727941,136517204924474339490808902,327365217937179414081313413,327365220234015224044198534,
    97689944460667287274402953,97689944595775276097483914,175061192439425576189567628,290653404998198045241135245,290653441882678993411395726,327366257728261390407715985,
    327366294612742338577976466,291097443348212773258795781,291097445645048583221680902,95281537553348237052753161,95281537688456225875834122,172652785532106525967917836,
    326921179587164686063653133,326921216471645634233913614,291098483139294749585198353,291098520023775697755458834],
  [244432131106963327918690329,243006601313154755882799141,162954741794873161717786161,286095205303521276302737553,285930565949809052262351009,242260650514561337785340066,
    175041084047092752542869168,327366365949760436692867249,327206986080959334149280449,244535998749415616727241104],
  [95243749602464101900245545,95093224170818508790454857,92675962827300653100194441,133938419140937769929563409,320273961653155104399965985,327366331362115297984142116,
    320265107215997662230888257,327224660367627147043429188,320114581784290221592035201,324816253461297657286777732],
  [286100446410371857360763427,286101664544562020094074410,283833710498592366073887299,283834928632782528807198282,245299199998310090432461443,245300418132500253165772426,
    133938211749611979600321795,286104580581973594963589921,133938417114317937583335714,129265375226028972793159971,286101333801331284900863780,283837844670194103676713793,
    133796746119829786642622786,131673782132296615020749123,283834597889551793613987652,245303334169911828035287937,131388339213500296885971330,133940518044107030072156547,
    245300087389269517972561796],
  [327366365949760436692867595,286101921791298635399445011,285960043270378638041692707,285959489732948437428756005,327206986080959334149267011,281284346914903236649565253,
    327206985945851345326190153,315419482030176133818901066,325053031562821449594594379,324789724737441478459006595,242608165420101886302895237,324789724602333489635929737,
    315268403196113496544666250,327319767474631864646001803,286104688668364652425666321,283554610767610791992638785,244878429272809441645968769],
  [59144878378641194760560689,59136060690854674509620297,59127692642460846274920545,213887899365802941175850594,58984981856792037235385481,58977167210753405636067489,
    213746228371283866470606498],
  [285960025840885130162626085,285960028137720940125511206,281426554017328080324148293,281426556314163890287033414,242892043517045804682722437,242892045813881614645607558,
    327366365814652447869786885,327366365949760436692867846,286101917332735004267274001,286101919629570814230159122,283835181420955512980389185,283835183717791322943274306,
    327206986080959334149270852,325099588830013430159402821,325099591126849240122287942,245300670920673237338963329,245300673217509047301848450,324789724737441478459010436,
    327366324741823845210810245,327366327038659655173695366],
  [313019270234086655177812005,313009827806957740348172357,312858714385216979519694981],
  [285809517838737151994367495,285809517838737151994369547,285960250796812417194006035,285942334260959751146979861,285942334396067739970060822,39029301815520353699388951,
    324787511128117449477592611,324778483617593196651102757,324778483752701185474183718,39038744107007715920731687,327366365949760436692866627,324787511128117449477590659,
    286092859692601478786193541,286092859827709467609274502,195913505427110705498970759,324495314566881756401779337,324495314701989745224860298,39775506344911382921502347,
    92532096464194796668469905,92532096599302785491550866,39784949583245020003982995,204074208457311658803489428,194507421320844786271153301,196925272951066845379587222,
    195913438413546067845738135,285960250796812417194004227,324627958185951469011867909,324627958321059457834948870,157237324070154225983445767,285800870792907432889828105,
    285800870928015421712909066,39926587478877338747166475,92673802046853918660641569,92673802181961907483722530,39945473008698338050989859,167815876297578681534016292,
    155973500974961964467776805,158391352605184023576210726,157237293805962805371498279,286101921656190646576355713,286101921791298635399436674,195917049311909291074804611,
    322520775216337958190729092,203179315696004285797786501,203330431414448915201680262,203255639549368887897909639,285838502287051671925189512,194563500866232527639965065,
    196981352496454586748398986,195916943387243848781295499],
  [286101699132207158330940939,327357476924959788550341667,283834339561388317786380867,283834406574950773592181829,283834960923591857081175113,95110936288286142055345226,
    170308206879505960166649931,245299829061106042144955011,245299896074668497950755973,245300450423309581439749257,92702529381956652298693770,172574942791316375218057355,
    327366365949760436692855043,286101160862542644457266949,56558128923793658996606241,129263276457967701473653538,117174606702148283804841251,283835185744411155289480001,
    322691223131682379413866818,130634873035244742453781827,327366331362115297984146756,170312336727652054487167301,245300675244128879648054145,322549552137163304708622722,
    133043279941574232210433411,325099595450304882932739460,172579072639462469538574725],
  [56558127842366798474407461,56407602410721205364616773,53990341067203349674356357,88160218253934647442437905,320273961788263093223050017,327366363788032615523577634,
    320265107351105651053972289,327224692793544464582864706,320114581919398210415119233,324816285887214974826213250],
  [327366365949760436692848647,317553433540223307845083147,317553435837059117866950669,317553435972167106690031630,314473798661204850627992591,281285105546823417569878035,
    281285107843659227591745557,281285107978767216414826518,275788762590016986430462999,283570657138677661724450851,283570659435513471746318373,283570659570621460569399334,
    275789320587132448344267815,286555155862934317781098563,286555158159770127802966085,286555158294878116626047046,275790049225087348317510727,286140102094093473819159137,
    286140104390929283782044258,285460865459179571835990627,286140106552657104951339620,285611981177624201416831589,285621425901582741462348390,285618373136012231852979815,
    327366363517816637847904387,327366365814652447869771909,327366365949760436692852870,314476194396205423562218631,326923086231103221593827977,326923088527939031556713098,
    326563091400208636260807307,326923090689666852726008460,326714207118653265841648269,326723651842611805887165070,326721772760700936232924815,291098035526527777685774595,
    291098037823363587707642117,291098037958471576530723078,275791158327128589477764359,290806390476100286158236433,290806392772936096121121554,290295906962937190227276563,
    290806394934663917290416916,290447022681381819808117525,290456467405340359853634326,290454035056215267733960471],
  [285942334396067739970055175,324787511128117449477595659,286093067354143246761599507,285942334396067739970052643,285942334260959751146990629,285942334396067739970071590,
    285460715487623139698570279,327205325873990501803233859,280974995016784792583818821,280974995151892781406899782,285460092910010386250096711,324787511128117449477598339,
    324787510993009460654533769,324787511128117449477614730,324145200993791621395543179,322210869780787259980795585,322210869915895248803876546,324146342386081327129190595,
    286093067354143246761602307,286093067219035257938537745,286093067354143246761618706,285460162896511682409559315,283383609449482348493164353,283383609584590337316245314,
    285460681711188876286648643],
  [286091737890407338563628563,285781279187646403653424163,283363464441897046385906755,324787338189856574112034437,324626298114092686569919649,322208483368343329302402241,
    286101160862542644457271049,285931819751945587616929057,283514005006196230349411649],
  [56406025431960137628677189,235638713987630829366432337,172455220901947074668427346,235629269398779762755785313,210989731402163637310224482,53988176098408961748792453,
    274173224487913105007858321,170037959558429218978166930,274163779899062038397211297,208572470058645781619964066,51891217965258606844605713,49473368631871713463792929],
  [240161904632401893286497299,240020235800171261800238115,278849915101943863940490307,326592534403346604861979205,286092844695051769693089411,244837270109006698521840777,
    244695583981862903196175505,286092844695051769693105298,285347337186860120075434131,322210696977634373438284993,283401095799811811850604226,208002064664603634457929411,
    324627945350657346637934339,242570568785402043756989705,242287213826027616945065249,324627945350657346637950242,324041817846898688495745315,281258337140865097021793601,
    319669460543639830243856194,169325885469375104929261379,286101714264864856247119745,327366365949760436692870018,327319771798087507456458115,286101714264864856247135624,
    285337945426359081713301897,283551636364110995814109120,208006231262122696678074305,322549549975435483539341250,203161189472524518852166083],
  [133938195535527421161926681,133929341098371911728132137,283834408736678594731987025,281426001830414817974964321,327365743372147932386059537,95252607282774292996059412,
    327356300945024815762269473,95243752845618783562264868,327205187523407749991915841,283834963220427667044061520,327357511377496938436002641,281426556314163890287038816,
    327366365814652447869797217,324789724737441478459028865],
  [163106042071035029911272529,201782223565737810758499425,162954963236972392637037713,201631144731675173484264609],
  [170359486308267156647735317,325089565033214400710862371,250286795716438905537450025,249374200698341431814672433,327224694955272285752162371,170082058807035961031026307,
    244885070236276547653750917,327356300945024815762253473,327366365949760436692876962,327364044118972536671732387,324816253461297657286783241,244677890240209831386435969],
  [320265107351105651053985873,320114581919398210415132817],
  [286101144648458086018870921,285932910342505588653708449,283515648999080504257041601,324777363031863537027936017,324467457731424942253298977,322050196387999857856632129,
    327366365949760436692871553,286101699132207158330945412,285942319263410042053875104,327366365814652447869796769,283525057919984957657208256,327224694820164296929083841],
  [327195067935042807087388173,327195102522687945294763534,324786661163689405021836821,324786695751334543229212182,286101625363245261901944345,286101659950890400109319706,
    286101714264864856247129628,327356290001277583811181085,327356292298113393774066206,319969847351157986037225029,319969881938803124244600390,281284811550713842917332553,
    281284846138358981124707914,281284900452333437262517836,327072948012303214665038413,327072950309139024627923534,317561440309918363181012613,317561474897563501388387974,
    240191368712493568767710865,240191403300138706975086226,240191457614113163112896148,324514015674332238861073045,324514017971168048823958166,162821296848769257264535233,
    162821331436414395471910594,162821385750388851609720516,319679492987487868273588933,319679495284323678236474054,276467997470213770983134985,276468032057858909190510346,
    237782961673233119689725713,237782996260878257897101074,286101921791298635399452440,285686755344082865079221017,285686757640918675042106138,160412889809508808186550081,
    160412924397153946393925442,281285107978767216414840648,280852232657238494491736905,280852234954074304454622026,121727853742641936102479745,121727888330287074309855106,
    240191665140546942265218960,239749381979507635068894097,239749384276343445031779218,162821593276822630762043328,162378203311136710559300545,162378205607972520522185666],
  [322519597074675436967985677,274173630891617604247509006,53846285823023568243556998,53987401117296233537504010]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check4 : audit reps4 paths4 (fun L => grows L reps5) := by
  decide +kernel

private def paths5 : List (List ℕ) := [
  [242243282248017885218340889,276395432319932696934088741,51118455528718926524842565,319660531661945363201655369,278263274052756540084977738,46566684814397252680680081,
    315108760947624587777409697,244421546069503243110580386,242287192208256824355325121,283098868956594170845201090,276903787207863862321742148,243062059224609795273130384,
    281739451286991257116607424],
  [281410626408430374813302805,281410626543538363636383766,283872747928157120534544421,283872748063265109357625382,276139503876446030682785321,276139504011554019505866282,
    327366365814652447869764229,327366365949760436692845190,85572508860063313593237641,85572508995171302416318602,320114581919398210415102148,276885455620830168447321873,
    276885455755938157270402834,97670609966964815788376449,97670610102072804611457410],
  [169467035349709620244908563,319676700170248885364591642,204159344863858128212069937,133750414886612183871262851,326725383386598880736973446,128820347073727526867047683,
    128368318978812165702552330,193961252142100044852366113,252065246898510325481081665,240503230649112568554065736,250250121868845030293772161,172586859317619384851108226,
    251470230775310007940159875],
  [327365812412330228530153997,327365812547438217353234958,88312507522551333227993625,88312507657659322051074586,322097279495660097176473129,322097316245033056523652650,
    252555185215419419313052741,252555187512255229275937862,245478209169713304087043681,245478799321408474722737762,134240438459964633364173445,134240438595072622187254406,
    290652406144836836635713673,290652996296532007271407754,172935020716994896135725708,120963616349105251242747021,121114732067549880646640782],
  [249504536670745714397287943,280650438740016125817920531,283060648527285179260215334,283506207653384634608131634,95215415835912413905161283,249388329614583831898623557,
    285620723338914852035895366,43582252832943449574221383,285781831508541883266768460,278821522699087977432615683,281399621051530284923882245,210980042537506345523877638,
    237176402193753603536595207,278397904301413506591235340,210565719029035691904470818,56388764034749781428407588,81049547494561120323118886,199383044940439109530692481],
  [129245359922112981895353893,129245360057220970718434854,131700390975717810689414725,131700391110825799512495686,242894927263648051278258257,242894964148128999448518738,
    250286789096147452764098693,250286791392983262726983814,326923021514376567758791308,213887791144303894890684705,213887828028784843060945186],
  [249692213556721438467302953,281284224911263430741468229,327366365949760436692855049,286101714264864856247117592,56407568904502927178078529,92534224819251979088959873,
    244874484254080903396992386],
  [133778814451317369177648165,133778816748153179140533286,245290506611003269551500844,249665134538624778623000645,249665136835460588585885766,327206951358206206617456901,
    327206951493314195440537862,210883408982132461009904396,133637363954194806871436561,133637366251030616834321682,327046499407517658397028120,249872327505621613229121857,
    249872329802457423192006978,209071050964509262488809796,213076985405138492860281669,213086430129097032905798470],
  [286140102094093473819144289,286140104390929283782029410,286140106552657104951324772,326923086231103221593813129,326923088527939031556698250,326923090689666852725993612,
    290806390476100286158221585,290806392772936096121106706,290806394934663917290402068],
  [283525072917534666750308933,283525073052642655573389894,324778656555854072016679569,324778656690962060839760530,285942541787393530299298593,285942541922501519122379554],
  [273550762526163865361058311,327036326316387121080834582,210506140997378812437732387,249191765730427189167004739,170355837174908236824196165,170329310747922905834728518,
    43582252832943449574225479,249514073134154581115156556,274458046991910696615545603,320273920580326501740970757,250267316387042598158602502,235759690222835948340132615,
    249568998316322755102913804,94979825336455378180774674,235630449702170514721619220,251770878070995446937960214,167950971180500468134982945,167968716939852928404958498,
    58079920191087538751682339,210885691766713790113003816],
  [285940656759607460825927181,285940659056443270788812302,170338716290564689251147289,170338753175045637421407770,211298765390623487828572197,211298802275104435998832678,
    209023765193352856279064105,209023802077833804449324586,172481576686981635756797484,120943615095230675175620653,121094730678567315756433454,327366324741823845210797317,
    327366327038659655173682438,286095276505431402139094793,286095278802267212101979914,327366365949760436692853516,201909774020006352442114829,201910364306809511900889870,
    172626111836850703772825873,172626148721331651943086354,211016294713631977550917400,135441282453380562558927129,135592398036717203139739930,209071050964509262488814916],
  [327366365949760436692848647,56114866634628019041341965,327074167361902736943625235,280975202543218571736135705,283828542890487720815103523,283551082826680795201151013,
    327206951493314195440551462,5038295852917125660297255,286139550988607064442408515,285959662671737077872336965,133929357312456470166521414,5047924324876669166831687,
    249544159792879237081603657,209022732022562332726020684,5775024178552742146493517,315438263121490552169704067,56879288182081356042343173,281739451151883268293540113,
    211620605457503906567560993,245337718748305768184826660,5671133703440230115200293],
  [327366365949760436692862995,327224653747335694270090321,175061190007481777344630403,175061187980861945057398921,170527649008075890063710467,327365116471079800840140550,
    327365808088874586221061385,327365743372147932386050316,95564907645342849003959057,327366294612742338577966866,174297246068985122393576211],
  [131812074617399165608528395,170037959558429218978138643,160093146755446491402345493,208619509257159639809657379,199531363248960370357967909,283401318323795300096027689,
    283401316297175467749819946,154925170389810249215135275,327366365949760436692845123,208314964906539358514984005,133646222714807891349609609,325099629902842032818369729,
    324494034959084438729788163,281739451151883268293537041,281739449125263435947329298,193657429268173093235216147,327224694820164296929058177],
  [283550960823040989293070405,322691188408929251882051717,327366361491196805560679049,327366363788032615523566218,285962909452379387905591585,92986059307302227481340289],
  [315410593005377652453817355,312992741510263581991517197,94951744490933310606806035,56266118407380364871863317,95094522290624702315498531,56408896207071756580555813,
    95281018873779031998729283,56595392790226086263786565,324816283590379164863311457,324816285887214974826203746,309696013358412873513980003,324816288048942795995499108,
    309847129076857503094820965,326923086231103221593818249,95564914265634301777284355,56879288182081356042341637,252130208981298935811550993,252130211278134745774443282,
    232343062377358224933146899,252130213439862566943738644,232494178095802854513987861],
  [283834424815655164347305029,283834424950763153170385990,211298875638742366931789445,211298875773850355754870406,324816287913834807172415113,324816288048942795995496074,
    286104688668364652425661729,286104688803472641248742690,249836914079892791835633537,249836914215000780658714498],
  [283551620150026437375702595,283551066747704225585840198,204074192243227100365071491,327366365949760436692859651,327366365949760436692861702,324816285887214974826200850,
    285960043135270649218610977,285959489732948437428748580,242608718822424098092754305,324789722575713657289716610,320273883695845553482257795],
  [209016817536369597930820137,327366365949760436692866115,170328288251226321221341969],
  [283834406574950773592184389,283834960923591857081177673,286101664544562020094072906,245299896074668497950758533,245300450423309581439751817,249833889956090159504054410,
    286101333801331284900862276,249833559212859424310843780],
  [286101714129756867424048665,285959473653971867813434917,53866344359417800862874245,324816287913834807172414089,285959993550075801888643722,286101333801331284900862852],
  [283551082826680795201165381,283551082961788784024246342,204073654919881458190539397,204073655054989447013620358,285963017673878434220235041,285963017808986423043316002,
    242611693361031883094383489,242611693496139871917464450],
  [281426534697448628797068835,281284850732030601109460547,283551621231453297897920582,320114579757670389245819523,204215864319173035592538758,315137246710674675856465033,
    285960248635084596024727842,242892266311245270544833410],
  [209003686118468287168125959,90396146300405054731325963,51711110368547279720546317,324815658986146819687320590,118780151406614933966313999,317695106966655257630760470,
    204035415980712044402063386,242570534062121151147161628,317052836013639616570613790,92643653643250715765269059,211288271416897847979161737,315296073312294283587380376,
    208544479737094290249751811,244883126707822169965468933,245280610221601039784615174,249355129530179238639331079,92673786914723986323803401,92663177289720981192966410,
    117278432329178251579513611,53978141357863206182195980,135422317750243452217219853,121122998515199706623138574,249511841691173723455121679,51705458533445905504297764,
    121868645318148810701168513,249827506375523172681267592,85838098742448386258657673],
  [279009294970744966484073483,312981530789778754124144141,327065280498827977235110419,210714397532218194229595683,201798600678918301826693161,167354807853641011763898922,
    3205984816756798415465515,327366331362115297984118851,238056966481566896237066309,327074169388522569289851537,327365743372147932386039555,276449824363173400515976453,
    56274786934819289850452753,242892268472973091714133778,233334754610543917332853011,56425312366461017489670433,133751674095315389905913634,3678214803091667486267171,
    249541950641591081733590849,170384802303343040013551426,19554845362600561616115523,131645604280363794818952004,20272651814391334629829957],
  [286101142486730264879066149,249833367898258404289033861,327366327038659655173693574,51891835137988608320093833,327366365949760436692873481,327366331362115297984139041,
    95093226332546329930256193,283833834799067982446226754,324816288048942795995486593,211298285622155185030707074,327366365949760436692860808,122029676748157550739092361],
  [201627601658087478776575509,162950868923845838880388643,126541215814485025493104195,128808502966329208643532357,291089734761910465267263107,244840244647086718445434505,
    208430591537725905058150033,327366365949760436692870917,242574059976431315592427273,169754961284673045459384097],
  [291098037823363587707660481,327366365949760436692871490],
  [136517204789366350667740229,327365217937179414081325189,97689944460667287274418313,327366257728261390407718545,327366294612742338577987218,291097443348212773258807557,
    95281537553348237052768521,291098483139294749585200913,291098520023775697755469586],
  [97831650177939497061218315,327365812412330228530181673,97822795740782054892138563,322549549975435483539327107,136357894230899741650090630,95113337969584266924796163,
    163113789702987298577082118,95281537553348237052756745,290956364802255604420729610,321795046167258984169766155],
  [324789722575713657289734186,322522986663934166002858058,131388341375228118055287076,129121605463448626768410948],
  [280832685365711705454312521,283401061212166673613749572],
  [249825070106579909103067143,249540620231536301836475917,249692218961603941298616339,285959489732948437428739605,131662606267988357198932502,5028405677329579653494295,
    315437675131522944979723289,245480531135609192960785948,309827063919214719675564061,245291563695344864527916579,312878740631857407002150437,131386908148556786653219366,
    5037850266180646264133671,327365810385710396183962243,327366363788032615523560707,286101714264864856247116037,327366365949760436692862726,155121122507215759244949767,
    285809725365170931146701065,172605538807158888625892108,6077326685052127505577741,283835185879519144112561953,322691220969954558244580130,155964064897949892661377827,
    172481196223448064410536740,6096215862753777543043365,160799768158394011084686118,155121083866293984790742311,54300260420068630125896513],
  [285959367729308631520668741,327366327038659655173701702,285959953557548160849955913,249691593140836770930650245,325099591126849240122294406,249692178969076300259937417,
    327366365949760436692874505,95243934026557690971705153,286100743649636114176699714,286101921791298635399449928,93011889794162481972152137,92977198114747275920297857,
    249832969061164253586681218,249834147202826774809431432,95278625705972897023559561],
  [208314965041647347338060295,208465594236259408684261899,324648019155310121544851987,208572262397104013644556825,208572262532212002467637786,195885770459059989252961307,
    131388341375228118055264803,286083624791912526351854117,286083624927020515174935078,273265871254451357611750439,170037959423321230155082281,170037959558429218978163242,
    157209589775568091252290603,327366365949760436692846659,325099630037950021641446019,209014430852621182154467973,209014430987729170977548934,195913507588838534689879175,
    286545127877788011891532547,285989546398262249780308753,285989546533370238603389714,273259969739188114526336275,170386049485188122093448065,170386049620296110916529026,
    157231425390083393603794307],
  [324816285887214974826215947,249691700146926867745631269,249692268681906777451686953,211298248872782224680821827,283834340642815178308592709,283835185879519144112563273,
    324816285887214974826218058,324043588977664856175707723,244874482092353081755856003,131671683364235343701244677,211302401553052531377055041,131671683364235343701246788,
    130633353475131796360038213,244878358070899332354174337],
  [324789724602333489635951653,322522988690553998349075525,92702544514614350214890786,90435808602834858928014658],
  [327366365949760436692866567,327366365949760436692874766,327224692523328486907210819,97831650177939497061220426,136357891798955942805131395,325099595315196894109658245,
    325099591126849240122281094,326769473581916894074931335,291098519753559720079795459,250297310225453197413201669,250297306037105543425828614,315237122589217355261836551,
    291098589199065974701048074,56595946192548426399375628,135762772723465687582935822,134250533728895798041939217],
  [249833939676392995657112071,54300247449138753379000341,327357511512604927259065891,327357511512604927259085865,281285107978767216414828099,242608718957532086915835523,
    244875454869309645467435141,324789724737441478459032198,17542600476025479515637895,286101921791298635399453443,56566996331879045177303313,283551843890544774966427969,
    95093242546630888368669506,15125352914648383418829123],
  [59144774615705642738943537,324787511128117449477618819,136357894230899741650094730,175043483429971779263812241,235781530699445314334520001,291098591360793795870361859],
  [242014869763544041727887401,204321565381288734660659269,201347581300601573418882145,203575614582695316563200194,213433923552821164243965152,242118737405996330536438176],
  [327205325873990501803263043,97528800756968917013915779,56557022119149099521443105,312850551700999426082367873],
  [285940656759607460825948693,285940659056443270788833814,324777361680818833184809509,324777363977654643147694630,291097968648073302740445829,291097968783181291563526790,
    324496970450427923734487689,324496972747263733697372810,92534292779133306593895057,92534295075969116556780178,208572262532212002467628180,210657913745975285608254613,
    210667358334825836830690454,327356300809916826939173637,327356300945024815762254598,285802526676981236954850057,285802528973817046917735178,92676553926897992173118241,
    92676556223733802136003362,170038340023018320480453924,174390729448033413491232037,174400174036883964713667878,276591668161342203077208961,276591668296450191900289922,
    322520775216337958190713220,204375771517223221674270085,204375808401704169844530566,285838502287051671925179784,211564020070053395881954697,211573464658903947104390538],
  [],
  [327357476789851799727279653,327065280363719988412053573,324648019020202132721793157,95252795219112642532773649,95093415350311539989182785,92676154006793684298922369],
  [327366365949760436692880940,327224694955272285752168012,324816288048942795995516556,133938417114317937583361826,133796746119829786642648898,131388339213500296885997442],
  [97831650177939497061223947,97822795740782054892139587,163274276378077839117815878,325099558430715945850914947,136375533929955264785578630,325099072177064171169674889,
    325099074473899981132552330,291058527788868369432220299,286565047929444109744490755,133967127022636214563928838,286564561675792335063250697,286564563972628145026128138,
    327326302377835010254738187],
  [286091633046045054837363249,283824897134265563550487121,286101076554594669595497256,283834340642815178308621128],
  [240161904632401893286508051,240020235800171261800248867,278849915101943863940497987,327205325873990501803252805,244837270109006698521851529,244695583981862903196186257,
    322210696977634373438292673,242570568785402043757000457,242287213826027616945076001,281258337140865097021801281],
  [285808394820008162426524209,286092843613624909170900065,285959474735398728335659816,286101699132207158330948960],
  [285987886326403467338355241,284138969168452452995857481,286091753023065036479828753,280974995151892781406911809],
  [],
  [327366365949760436692856839,209024046353640543007813131,209024046218532554184739341,209024046353640543007820302,195866881281358852598304271,325089668796149952732474899,
    325089668661041963909401109,325089668796149952732482070,311924350093539350510603799,327365812547438217353244195,327365812412330228530170405,327365812547438217353251366,
    311924974968021148911832615,213142985117316030065180209,213142985252424018888261170,290296425777612330573140019,290655316100700211903501364,290164199507084781407737397,
    290315315225529410811631158,290294687613333801475414071,325090775600794512207660099,327366365949760436692862083,211337821463964816248942339,211337821328856827425868549,
    211337821463964816248949510,195869867305304571073302279,321946274295550322044731145,321946274430658310867812106,283044604996294218649080075,283554610902718780815742220,
    282912378725766669483677453,283063494444211298887571214,283041241077023392561535247],
  [283834978353085364960253959,285960250796812417194019875,283551636364110995814108227,56407603492148065886830661,136507312857960569282532934,171724914662669818415323719,
    324816288048942795995492995,209032139726931951880388741,322549517549518165999911558,271001348275862078520988295,324816287913834807172435081,286101921791298635399452931,
    56558141894723535743516961,315438297709135698428204834,171715520605328862968847139,245303442256302885497356673,92702717453402990658487170,271010424021594059435840387],
  [97831027600326743612758051,327065312924745294774568003,324648051581227439084307587,313020446214021627965905169,56407616463077942633727297,53990355119560086943466881],
  [169469924500068608847682585,285800870928015421712929315,56558141894723535743518249,283525073052642655573414467,56398195652670457909380689,327366365949760436692865633,
    327366365949760436692879970,312861031487295621223849571,324816288048942795995519619],
  [136357894230899741650096141,131361520816990185213415459,324789685826340696939843621,324816285887214974826205225,136357894230899741650097708,131820405781349275393367085,
    129094784905210693926539331,322522949914561205652967493,322549549975435483539329097,136216223236411590709384780,129411998875081633165777997,317696765011929246103277827,
    131388341375228118055276833,317696765011929246103279394,324492958148448710092692771,129121605463448626768400705,317555094017441095162566466,322084551242181067865103683],
  [133929341098371911728142889,133778815666726318618352201,242891491330132542333552801,204215309835423963280476353,95243752845618783562275620,95093227413973190452484932,
    242892045813881614645627296,204215864319173035592550848],
  [97670610102072804611495958,97661755664917295177701414,97511230233271702067910726,315277257498161017155393809,315268403061005507721599265,315117877629359914611808577],
  [172626222220077571699153429,284136755559161408859965513,283224160541063935137187921,244885070236276547653765253,327205187523407749991912641,327224694955272285752172738,
    325099595450304882932751113,244677890240209831386450305],
  [244544834810758625786891337,244535980509238991551499345,280822053988278691986443401,280804345384744522487205025,286101144648458086018866369,244837047450442987003219140,
    244828191931860745392917704,283401092556657130188611785,317090418867742827170008337,317081564565728291906161953,324777363031863537027931457,244695378618212476312915268,
    244677668798110600467221840,322237244211181675222442321,327044135828352425789644161,280972597795732542512467332,280946033673616131402927520,319979953023527583450702241,
    286101699132207158330940864,327224694820164296929092545,210696946986068718454350276],
  [327366365949760436692886113],
  [170359486308267156647741973,209186158648021799890094633,169726843690938277784750641,327366365949760436692885571,285989581121015377312123525,324816253461297657286789897,
    285781847722626441705196417],
  [],
  [119432864586433265060060698,97672235721429467994824468]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check5 : audit reps5 paths5 (fun L => grows L reps6) := by
  decide +kernel

private def paths6 : List (List ℕ) := [
  [172178849402647092366802957,129076000570745949645963813,174864142301576070162285606,133645925610651623828620945,95234240161778891858512137,54291358424338105236457745,
    131235345087560792527601938,320265072763460512345230113,167902689123595244959433506,169772326443802711465920328],
  [204026911068381140503365653,167762076430904782706051109,276139503876446030682786857,283399413976129907913130538,317713745113783086789036169,276885455620830168447323409,
    281737166340684176418669330,136375460160993368356555137],
  [319941191892548723580865066,278846605362663214878820913,325079638379059847997950604,175058248031024922719947457,128827575893142509551880980,133964842076329005520259906],
  [56273679048747869853058061,204378233860323885547785742,285959473653971867813413509,136354941310590514316182662,283834923227900025975867041,322237246372909496362205961,
    95110382885963922715706634,324786695210867404109514561,327366365949760436692848001,286100557739917596986180482,281426571446821588203210640],
  [208572262397104013644531225,208572262532212002467612186,286083624791912526351828517,286083624927020515174909478,170037959423321230155056681,170037959558429218978137642,
    209014430852621182154442373,209014430987729170977523334,285989546398262249780283153,285989546533370238603364114,170386049485188122093422465,170386049620296110916503426],
  [174542260353399710164848665,174841575619419493068575281,130944142382801645488968773,252278382317963259450758753,245425672968656984519743586,276891350247268217170432133,
    327018024858441513502906001],
  [204073636679177067435399729,322248429936857885844708402,276591373218913756725517957,54272541663956043858842885,326922537287344512590419209,315419966257209993376833809,
    163104932833886057563038497,204215879451830733508713264,135449548900564599332152625,240475007129554167911161672],
  [327074169523630558112911379,204234898199777567131837977,126864830659517112062715939,283417773397091277410408489,252543315032845126591713859,252535087766973853250628166,
    245336536148079616360721505,252278972739874407762106978,39643978719417162835832419,290804109988356836592459410],
  [280975202543218571736125977,240477216145734334436087369,285781847722626441705167436,281739451151883268293530385,213887341369809101851465505,284120153489497252140423972],
  [278414386392938499121752589,210714360782845234882418725,327185260716354673116716070,279007594771250682968412425,281426018044499376413348113,280680535396175463887940370,
    121717981535359723406240033,210562952287077663730833698,172649795457205511983214977],
  [285506755966757871919704106,175058317206315336032856257,286554570169802777304377620,133964876663974272574693698],
  [312991565530324502140953113,204215308620015013839770161,283506207653384634608135218,240473674422663578051154505,326771977132950042456502405,285838502287051671925173576],
  [327357472601504145739883558,211015423401649118682426949,208606702910240524945600386],
  [130932382175456926018054669,126704046880765084233511449,208305953876515745125774373,321890305135603838588302886,131634205217658244776202505,172596303771361947368427793,
    171880058628052811759233810,163113789702987298577068824,96753853083463161471580441,322691223131682379413850401,210562952287077663730840866],
  [252543933016785977323295755,281692714326171815057428499,252128371647758544723256854,136224971478720734593943587,321943327995633693364335654,286524947743253446122803779,
    170525883146661722811546182,240645450587885132495202889,251976815071946634600395338,39625087244879573487074379,320270980630489479403552529],
  [325099630037950021641442823,325081367761316904230204430,327357476789851799727249429,58702679658967402423531036,284156154634416703983065123,322690591772050593142811685,
    324815142333197583346838566,77573410793255348533608487,90596468081111270856727601,252254140972357838337753652,78169051521281730418721845,286536857107144353591074438,
    327366294342526360902319875],
  [290956849029287546814730787,211593940815043941938244650,136223970733845354813471281,284137343549128759358538296,291089665586620188321650243,252536371833300028420534854,
    250278388756942355970398794,97831092452161514115182851],
  [172178865481623661982133273,172178865616731650805214234,283250204902186478649618981,283250205037294467472699942,210867982756734289190202409,210867982891842278013283370,
    281739416564238129584812817,281739416699346118407893778],
  [327366365949760436692860941,327224072377659781445338188,324816246841006204513434757,133940630453953746417367299,250296786952212485620641545],
  [97831650177939497061205585,59004350938139654979855493,325099076500519813478759561,250297310360561186236280581,286563973820932972886377734],
  [281284224911263430741475397,244874484254080903396999554],
  [239672092911678307187703309,240127763520785205495995945,208398344774094561043034249,324619789016585618346750097,242004464150618616599953042,131342737428844312631980193,
    244425082657907465816915618,244725136964101938572435112,171716687126578446239286953,251761903792948695190355717,252062991405604484189658897,170468112862047967973486977,
    243063269792189906769944464,210395820057548822007269265],
  [240473088594424049636087307,281425427622588228013528595,242862646315513864167371286,319679603235607021114112537,245480528973881371791476762,311942684112547519799249435,
    315296592126971477464452131,131386908148556786653219878,279035975017764957374657290,172484479888571322643533090],
  [325081367626208915407129613,325081367761316904230210574,249692476073232567780907541,249692476208340556603988502,319944134004117690252283436,286564565999247977372326661,
    286564566134355966195407622,290806390476100286158226193,290806392772936096121111314,240503230649112568554082580,275713239253702626868220693,275864354972147256272114454],
  [213142985117316030065166385,213142985252424018888247346,290956885778660506220908596,321946274295550322044717321,321946274430658310867798282,284156090052798039000633612],
  [53990342148630210196556421,131388118716136640986763910,56407616463077942633712449,327206983919231512979985218],
  [285798395478318203839713291,172586565051293832522896915,172593833050444338303087638,211271611792354177909659171,211279433193827023825417254,201798821176281957725910057,
    167921504802550429771648042,39473348676878879666623531,286563381237294003346739459,175202858975381019762636049,204236491528291932495170834,39369458877876992098587923],
  [327366365949760436692866573,290956879158369053447574597,160847014881692382086060163,325099072041956182317094025,131700458124388263310407939,133967196062818510708034309],
  [327366365949760436692849159,327348103673127319281609230,131248328156855184111314451,320273927065509965691237397,290806356023563135771226646,43563480794989915320112663,
    209069347252770219009251363,136225077538491967819874853,284155463151729907454712358,43572372116593902965512743,90730350505862743430542890,158420762912294095797902380,
    80577458562653206100336174,208619474669514501100953684,325062473989944179677216515],
  [283551066747704225585846854,285959489732948437428755236],
  [317393867087186023059573785,327046497245789837227744282,276590941820231343293994117,279008341514793738632828041,281429511262676245673022609,319669473514041941440875672,
    252516864131225837544036505,135752836476501309312486661,172899010654948181497896198,291098591225685807047251329,174447296325759816374963588,242847781871380465204222341],
  [249833939676392995657104421,245300467852803089318827141,245300452720145391402638982,286101921791298635399445793,283835185879519144112575809,283835183717791322943283010],
  [327366365949760436692867591,290956297653585151799746117,324816288048942795995501699,97689979048312433532887697,286140106552657104951324419,133940563575499271472042757,
    286565084949033046826304774,96925993766771174595257607],
  [283551620150026437375710787,204074192243227100365078659,285960043135270649218619169,242608718822424098092761473],
  [285800663266473653737496077,285800663401581642560577038,285944098231987424651779605,285944098367095413474860566,286139483839936611821428261,286139483975044600644509222,
    327206981622395703017103409,327206983919231512979988530,317855593640199609944919604,314370570483315840513761845,314521686201760469917655606,286565084813925058003214085,
    286565084949033046826295046,211594042281143555179438345,211594044577979365142323466,167951079401999514420137740,198341435845825025280860941,198492551564269654684754702],
  [249513954238561459994892301,249655694408337858414782995,285933099495378787535689749,327356404707960367783885337,252129002872282455446939164,310119260345342288032851997,
    249805666437657366714397731,327365224557470866854642213,285487431202589231183576707,285838502287051671925173001,286140106552657104951325985,250286653042402572468502337],
  [175061187980861945057405577,327365116471079800840148742,327365808088874586221068553,327365743372147932386056972],
  [327365812547438217353251851,313020407302920830875360269,249836914215000780658711059,54300223670695669775997973,322690669594252171251179561,249836879627355641949986371,
    286140071965011966242594435,286140106552657104951319299,56569311543501365522210053,327357511377496938435986193,315437744306813358292625170,271028617124055938059102995,
    284156678042765404598725908,272047502271938023213920021],
  [59004350938139654979872901,175202824522843869375655558,291097449833396237209054981,327366327038659655173686534,291098037823363587707655433,291098035796743755361443594,
    95564914130526312954218257],
  [286101034400339206915642501,285959969636524730465277065,285959993550075801888636042,133637365980814639158683970,133929562406946450473896834,286101333801331284900855172],
  [136375600673301750907820163,325090775465686523384571013,327366363788032615523574410,327366365949760436692871941,327206951493314195440561988,92985886368513587037742465,
    327366331362115297984140164,325053033859657259616465285],
  [170359486173159167824654361,327366365949760436692870275],
  [209016817536369597930824745,170328288251226321221346577],
  [97831650177939497061216842,291098589199065974701054730,56595946192548426399380748,327366257728261390407726865],
  [58986642063793846877188741,163264868538534276548819078,250296203420808766283733765,131700391110825799512521478,286565119401570196711962385],
  [56879286020353534401213477,327224694955272285752161873,286140071965011966242609925,133940632885897545262332678],
  [162951196423921891467884067,162809525565069494929618499,240162109861472096926070417,240020437920667007021512353,201627636111680159319619345,201344293312022672876795713],
  [285507201282689033797270595,196507379617523406803053187,53969692242985463811539077,201630294089560940272298633,319669646452302816806468760,157972903841643267428461315,
    160536851388658307907857157,53828576948712670171889929,283250205037294467472719140,327366365949760436692853633,126647469060351516657844610,117191031511250264067569027,
    237606134904023131738876804,136458913798664558534620549,240165101829045624728726408,95507144116229536339359113],
  [286101698050780297808739881,209031501070342894001479299,327366365949760436692874499,285960028137720940125502753,283551066747704225585839425,283834409818105455254208324,
    324789724737441478459008385,245299311327855830057901954,47076275941057740407079299],
  [285807664156004609151090187,327346229455106100789541902,281397149249185815336328723,56273679048747869853088793,211299379455869731391692826,39322782172441140653882907,
    95252530540873691577976355,172622608889772739523665958,327366365949760436692857091,285647401223081284614504198,281399437303539589374557969,133929320563083510760343314,
    39936689503339772159883027,283826123780821987499327265,283824426959590374468755234,58080023683809165655701283,56424170974171447651499300,58807268374372816313679654,
    209032900655687942822593345],
  [278404978553456784081820679,285809501624652593555995715,283401094718384951328389763,290503649141661061498406021,321935102621175325554384006,235590722547448396145916551,
    319970524377325155127426194,319669457436120902984284931,280831663815333992540019973,326771977268058031279572230,233333429201068149976234759,283551636229003006991039777,
    285960043135270649218612097,324787338189856574112021378,209069206740461828406936963,53544680340953918859124100,213830096790478941034544005,172887216267951655379565446,
    209069204308518020567172999,46895551439583114002726280],
  [162950868923845838880396835,126541215814485025493112387,291089736923638286436566147,244840244647086718445442697,208430591537725905058158225],
  [290928558497285720531568321],
  [283816162674130164104835591,211290574739017178906897419,249834147202826774809422867,56407579713704982283826709,131388133848794338902968342,3044394176433413673749015,
    313020446214021627965867033,213717449288730698783417882,309675909289601277331665435,54299071469204037282331717,327366365949760436692846211,286140106552657104951325443,
    56548868082933771119113993,167806641395306433865615626,2950499395668115801017099,51894240062441414851591457],
  [327366365949760436692879885,88302611267657180878244995,136508419527499193465858181,134250431992580207125084419,327224653747335694270082821,291098033364799956545977609,
    327365743372147932386057996,252516341128201223279382285,327366294612742338577989394],
  [172603725116953729186145805,325088414994013417377900051,204073827993778087457194005,327364560907029760331228707,167948312389825508570824745,133929564838890249318835761,
    327204147732327980580505650,326459607327681184260721715,327366365949760436692878017,136373248983648055741907203,170384350502228558132291333,211337265899914775740032777,
    172197785060306563538913548,171700611304777617488252173],
  [286101142486730264879073829,249833367898258404289042053,327366327038659655173698694,283833834799067982446234434,211298285622155185030715266],
  [169726622248839046865522225,131220439975782434381794956,327366365949760436692877505],
  [285959367729308631520676421,327366327038659655173698118,249691593140836770930657925,325099591126849240122290822,286100743649636114176707394,249832969061164253586688898],
  [327224692523328486907218499,136357891798955942805138051,325099595315196894109665925,291098519753559720079802627,250297310225453197413209861,291098586902230164738176785],
  [129245567583654749870788930,97539453751774829246186882],
  [283550479839163736553196099,209031502151769754523680899,131671475837801564548927747,285962983221341284334603041,245303442391410874320437633,133796746119829786642643842,
    133794385242833100678402947],
  [59125887599725661298659937],
  [174587330892311831651566087,281002723636336631809597459,284128339952749314199019555,327366365949760436692863043,319941782044243894305047109,324645667195370355906602566,
    324002904584389964398891079,278709435221171544495513673,213266279398660853270069891,211274074271684315383336581,322095059671397177915108486,321587926160784189977032839,
    322211284967667693627916993,324787511128117449477613250,324005890606191766062010563,213442825548122749774359748,212831828176436276214134981,325060749201358743429747910,
    325050605969097851629377223,290937412934441109169398081],
  [94960340599927276948319811,249691076487887518959813763,249692250306094397873487497,327366365949760436692873987,327206986080959334149286209,133796491034820992506556226,
    133964251654417857208949059,325099630037950021641456513,249832783151445736396178818,134194467021016304320156547,249833386274070783867256708],
  [285959489868056426251845157,283551621231453297897922115,283551621231453297897930313,208607111745888798935893123,327366365949760436692876035,285959489868056426251837217,
    244875454869309645467436417,131671683364235343701251458,117165752264990841635772803],
  [90435808602834858928019265,58853827668221883511244673],
  [95243751764191923040063073,327206986080959334149296961,133938196616954281684143952,325099630037950021641476481],
  [59144774615705642738948145,133940632885897545262340874,172626222084969582876058897,235630451863898336362791233],
  [170356719296093150798442521,133929564838890249318862377,172455013375513295516110417,327366365949760436692884099],
  [249833939676392995657119239,249692268546798788628610597,95093242546630888368653891,324789724737441478459016835,324789724602333489635943045,245300452720145391402647174,
    94498104825114739970841223,286101921791298635399460611,285960250661704428370951969,95093242411522899545580353,283835183717791322943291202,324194600798066089654655811],
  [322691223131682379413888290,322691223131682379413885250,322549552137163304708641154],
  [324778436194653936040307235,322511700282874444753431107,320112195371813306068147331,324787511128117449477614241,291098589199065974701062306,290954598400409756055936675,
    322520775216337958190738113,290956918204577823760349378,291096269394897906996649667],
  [197123611481435807284239969,59003797535817314844316321],
  [327063516528921531786481671,285802531135544868087025163,249676427541559104906481171,286140106552657104951332387,327205325873990501803249731,208617122574466746639608901,
    208617122709574735462689862,208087703810023805539753031,209183979626342909617393795,327063516393813542963408005,327063516528921531786488966,326562427209329010293775495,
    327205325738882512980176065,327205325873990501803257026,326564822944195711110651075,327366365949760436692885700,327318040389210618435642053,327327485113169158481158854,
    327326196318063647267529927,250297344948206324945014531],
  [324486274356171249228475939,322511734870519582990291523,283826123915929976322417221,327366365949760436692875395,324627958321059457834970785,283551843890544774966452898,
    286518525385005256298636963,322520602278077082825151169,283551843890544774966449346,174995224882949386398244547,283835185879519144112579393],
  [280983849589050223575999633,280983849589050223575996065,280974995151892781406918337],
  [171878331406398098604336665,56407616463077942633732169,53980934309152602219124881,322691223131682379413873857,322691223131682379413887682],
  [324816288048942795995520593,327357511512604927259092577,327204622501794101541892241,131361775901998979349520065,327205176714766445281571024,327366365949760436692887761],
  [280832770755086540838316046],
  [170359486308267156647746069,209186158648021799890098729,169726843690938277784754737,285989581121015377312127621,324816253461297657286793993,285781847722626441705200513],
  []]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check6 : audit reps6 paths6 (fun L => grows L reps7) := by
  decide +kernel

private def paths7 : List (List ℕ) := [
  [276894932770706420152664075,326885390021353813471003149,319632395558451448847008796,327366257728261390407698017,126949844794853223408206595,278263827455078880220545285,
    134203946467728100272637314],
  [325099627876222200472142347,322690600418961886283958285,252093585123625749272594972,327071882010271688773733507,56566959582506084827398917,53868225875521785982750017],
  [322500562115348818341004323,285932911423932449175898243,278717063956969949667263626,291098037958471576530718401,49296869096183293838230801,286092859827709467609270657,
    276449997301962040959567236],
  [56407579713704982283815957,327065276175372334424654870,59145470692064211190681113,213887897204075120006531610,322548376157228588611929669,56548868082933771119103241,
    172607404379394292983006474,92704931063254777168135969],
  [162755858374645128568111629,85298348944055088005384217,326725381224871051546070150,126714718252933421689996050,48880341839787487861410072],
  [252563458147791027099009037,327196469275107291996098090,85600161681858581579960001,46605121146736495646740244,198778286584855724172509570],
  [280946753257647351403907085,204378233860323885547786254,324306911475430965142096006,283355141790350805968095498],
  [283221624022549327733983781,285783498608267188473301577,285987738653371273547221585,327366365949760436692848737,321756169924227496226589282,322671704891176538943261408,
    284137158991609432650156833],
  [172125762638818637905531417,196829680808536984269230630,167946541799632006248141873,322191982899921965876778546],
  [208459469790633566207611946,52051920814257152452466732,252553531628744100821342804],
  [319669399880188033864439833,126834136419041102354454042,326715938662640340691459205,163115449910516744951174936],
  [320246187909214641485517852,208619400900552604671940145,279311675299446058798554676],
  [324815665336222302865592845,291089663424892366680494611,252110286497629098727445529,279011581810252576664722057,97536575951610714712579331],
  [59144774615705642738915341,291088042129026376462767637,245453933236462736715554868,251979134470790872733719113],
  [211298271569798447761596963,285959992468648941366417155,286101699132207158330922757,172622679146489876991451924,92985871370963877944632641,95091582204554067199534977],
  [59118211304237302498204685,213887899365802941175833625,175041267523811940260521513,322673473049432836328921649,322239573337941698269946418,252280738871504294582951992,
    12585344343136913964673081,131840401763764894362118725],
  [128507452103046251648394278,131671389233017780225582273,87555937506147274812564760],
  [286100448572099679001912899,320112368310074181433697944,283834597889551793613973284],
  [283834959977272985382037577,245299914450480877528951172],
  [317536278068265552877584907,319658405332485466312808461,327366361491196805560675009,278093969557542106754198789,89956631233028917634930953,201913310741834129404342028,
    271329629211343744035336461],
  [252563458147791027099020301,131385846605651577590523073,278131598619742546944601474],
  [242158418083147634498874379,317110091401743279704904205,242857326034818915463598611,59125442283796841789129237,251933133037829718062146124,312860916780613101964112643],
  [291079775681838338323518489,213870188329762168403668506,54434322134805454377723465,327338661246004587694928645],
  [175061192304317587366490245,286139998196050069813602577],
  [326885798723021912905098766,280980995972655245381087769,280981586259458404839856666,283248286502164349197621798,283252418512038265159299876],
  [319528494137453841976792085,204366573500388497323732502,59127692642460846274906137,249676287029250593478685722,290504167956338255375512197],
  [326921361307409796493742605,170509933648546618010767891,175014112034030656673813525,170491191603445069072569881,281709463798651761243206684,10005821682246970223113757,
    136470682380033295556557059],
  [172001034318985118259228167,237773071090237451251491397,285942284675764903816992003,283383385844071999725507845,210968410279535654348009222,251467316495850537550101255,
    196821280873037551594644258,327366365949760436692848001],
  [242607453264766909670635139,327366365949760436692859651,283554500519491912889415489],
  [162954147182503297632441867,317856146907413961257388045,281425409516991826110984835,201781112301969006123030281,245303437932847243188253505],
  [325099074473899981132545162,291097415245751090950584069,134250469012169144206897414],
  [213886716900684753077811213,213445105900762469931031571,136073894941592348023458837,322645139012665170156859939,324780174088819677937938985,324789616515942432173857329,
    322670673747010252601041458,12708126159921906805914675,213887203019228540440029833],
  [133940630453953746417367811],
  [315438297709135698428173835,325099076635627802301838350,281002870633832867161972762,245338857978867516853721667,291098589199065974701038211],
  [324815665336222302865603721,286565117374950364365731587,291098591360793795870337297],
  [286101696835371348368047173,286101917332735004267260225,249692194912944881022675329,249692231662317840369859970],
  [211274074271684315383337093,322095059671397177915096710,213442825548122749774347972],
  [92976940191907767092789379,131671439088428605142745474],
  [249540636310512871451792909,286563978009280626873734917,315437156181738003871440649,290655313938972390734181642,284156090052798039000629004,233352466187014576884564237],
  [285960043135270649218605189,285960043270378638041686150,324495141628620881036189957,324495141763728869859270918,286101921656190646576357761,286101921791298635399438722,
    322549552137163304708621188,166911541107565281707574661,167062656826009911111468422],
  [327224660232519158220340869,327224660367627147043421830,326923090689666852725998220],
  [324789724737441478459015299,317687359334179217703191686],
  [325099007325229528511559301,133967126887528225740833029,290956881455204863410452230],
  [160847014881692382086055555,131700458124388263310408451],
  [327366365949760436692862595,285942260762213832393638049,283383315453372773840601281],
  [97689979048312433532881041],
  [283834963220427667044046979,283816700943794685528251553,286083451988231874731318465,322492330255805934481847555,326771869181666965265074950,286101714264864856247114113,
    324759620515698751228097922,170312191351455671160293251],
  [97672270309074614253269123,327365812547438217353247881,286140106552657104951326467,134250469012169144206904582],
  [283551843890544774966417931,283826123915929976322400782,95110951420943839971519011,95252795354220631355828803,285963017808986423043300099,286140071965011966242595590,
    315438262986382563346615049,249720697566171136077603082,234609205975712509861841163,235641485323260486047779596,235770317817236635993001230],
  [242892010144809615886526595,327366365949760436692863235,327206986080959334149279042,245300675244128879648057729,315268403196113496544658818,325053031562821449594589059],
  [170359486173159167824645657],
  [252110105047529743297033223,326923090689666852725983757,204340382006035025592590883,252092361585573706988528195,324787338189856574112019589,167771777049499704559149713,
    324778656690962060839756673],
  [283550437684908273371985539,283551549759327211490786441,285958899716361255527659394,285959662671737077872344452],
  [136375600673301750907815555,327366363788032615523567754],
  [327366365949760436692860423,235063629536358573501598221,281287874990941222264119315,283572319777590292915429411,286556265099522676101226563,313020446214021627965885061,
    291098591360793795870335235],
  [327224692793544464582852739,327366327038659655173688454,283551636229003006991018121,285962983086233295511497089],
  [327366365949760436692864579],
  [249692250306094397873475721,249833386274070783867244932],
  [286101698050780297808728105,283834409818105455254196548],
  [290956885643552517397827653,133940632750789556439238917,286565080625577404015857926],
  [283826123915929976322410565,283835185879519144112572737],
  [285959489868056426251833381,283551621231453297897918537],
  [280981580854575902008549899,56548062837631298339734541,133778781079081180381467171,285958885664004518258553603,286101145729884946541064965,327206986080959334149269257,
    95234241243205752380720394,19809897089784855741354251,283400004127825078637306636,309961573109462614871527693,126845807588114636130505492,51891840542871111151388481],
  [327366365949760436692865031,322549549975435483539324035,85903581936751811896562825,283873368479149792495151363,286565084813925058003221765,133967196197926499531115782,
    252515748544562251793323783],
  [169726622248839046865507889,131220439975782434381780620],
  [172603713226887625535924749,325088409995017693524404755,204073544671762579087296021,327364553881414332506712611,167948031229537821842081321,133929560380326618186656305,
    327366294612742338577977906,326459607327681184260707379,136373099554212273526802179,170384347935176769992403717,211337263467970976924576521,172607302778186562130694924,
    171700611304777617488237837],
  [],
  [],
  [87856938648599886796172807,322520773054610137021416483,324789724737441478458999877,326923090689666852726002313,324789722575713657289715459,322520775216337958190722821,
    245294034551933266342992134,200758478179154464995040007,87856953781257584712353041],
  [88302611267657180878232195,134250431992580207125084931,327366294612742338577977618],
  [92381332295540795066560579,327366365949760436692866244,327366365949760436692867843,286093062895579615629422913,92514409342762680009634114,160562418144161581804707139],
  [235641485323260486047784033,327366365949760436692866691],
  [],
  [],
  [327074134935985419404200997,327357511512604927259069481,128811455887166201527291011,129095039990219488062623105],
  [],
  [92977015852381507988641441,131671460705143866632722320],
  [170356719296093150798433817,133929564838890249318848041,172455013375513295516096081],
  [],
  [],
  [280852312776276139755717127,280985717323013449102410251,240042799916434661000102419,290956920366305644929630755,327366365949760436692861507,209071085552154401197539971,
    245480531135609192960770819],
  [317562841649982848089736227,317553435972167106690040869,315117877764467903434867753,121690311554319781686428961],
  [],
  [327062951507307883336453793,327063505720280227076132576],
  []]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check7 : audit reps7 paths7 (fun L => grows L reps8) := by
  decide +kernel

private def paths8 : List (List ℕ) := [
  [324643921735192406609362993,324468647627622952420245644,242608718957532086915826369,134203946467728100272636226],
  [319676700170248885364589594,278680035586574304403392259,250249568466522810954156417],
  [312398318240843643343604249,97831650177939497061187651,327366365949760436692846851,249383573950173772737678598,312728249787856960150831393],
  [291098037823363587707633677,322548923074367328400442382,317402910540525379050801686,90407051002944495036925193,160534173952623494691815690,121868645318148810701147009],
  [92965290640679494224054339,322248429936857885844703522],
  [285944202130030965496480787,286139553150334885611701283,53687114426451458034500745,54451363035114221856621953],
  [172001021348615992409065479,56539234341210019510617157,210968421088737709453740294,95064945529452175822947618],
  [133795313973459415887642659,196358622479239612614181001,327356402546232546614575378,312831524172682552770822532],
  [],
  [286554427630874433058508295,319364328068049374833807619],
  [276291717618076591881195653],
  [252536376021647682407895109],
  [317110500103411379138990606],
  [322690600554069875107041294,58665567115694664113459740],
  [273577915989333560984473607,322651788892764766778429990,275845534968614791491358982],
  [],
  [47056224022318218429338125,59146024094386551326249733],
  [327357511512604927259054087,52053617770598960247866405,122161395283322852201206851,250296685351004883556374147],
  [136223970733845354813461541,121566349434179371583673618],
  [133938156624426640615937603,133796540755123828659590948],
  [95113337834476278101711113],
  [327346374155762274226275341,325089565033214400710840846,317854417660264893848229126,209026153768613107468474122,56566360783336664123577100,201060303751651902288304398],
  [175023560946336852210747073,134203911880082833218213186],
  [319679607694170652246283801,327366363788032615523551363],
  [131662826765352013098129794],
  [322050858687499580242923533,175175089554896199157286926,170481747014594515844732485],
  [245480459798591094845870147,290956849029287546814730371],
  [172927270922754192272530185],
  [271263516140819214028902407,274048496846990357033390339,276244501159006750003302661,291068564961357898274836742,251768517058890771649272583],
  [],
  [131700458124388263310400259,136375533929955264785553670],
  [],
  [],
  [],
  [],
  [],
  [],
  [285800870928015421712896649,285944202130030965496484497,286139553150334885611704993,286565119536678185535017857],
  [90435793470177161011796099,92702544514614350214863233],
  [],
  [85903581936751811896548489],
  [92967055692008420397815303,315437675131522944979700243,312878740631857407002151461,327366363788032615523555075,325090775600794512207648517,170339010421782252726783238,
    169326406716066069681544455,80905548316473599704697609],
  [46886695921000744046696515,327366365949760436692851971,322520775081229969367636289,320112195371813306068113730,160562418144161581804691267],
  [235641485323260486047768161],
  [278706045630824299515350041,283828545052215541984398433,326610900442917335375809667,290503649276769050321489157],
  [327366365949760436692851908],
  [327366365949760436692852417]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check8 : audit reps8 paths8 (fun L => grows L reps9) := by
  decide +kernel

private def paths9 : List (List ℕ) := [
  [319490710647772141670498317,131220104907512761144050321,279312676179429427431604610],
  [281259502313279993155682872,327319771933195496308998849,290456426332507498163995398],
  [126847675322077861656921361,162954407402178616924178209],
  [327319771933195496308999361],
  [312398318240843643343603225],
  [278866516090185523891667077,315276551964137832665186569,327366365949760436692846465,121689537655656460251562370],
  [213719630472137410225373205,175194008996787208725725225,204236491528291932495151363],
  [],
  [],
  [],
  [131220487533829683815646353],
  [315296592126971477464450595],
  [],
  [],
  [],
  []]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem check9 : audit reps9 paths9 (fun L => grows L reps10) := by
  decide +kernel

-- Colorings for all representatives of sizes seven through ten.
private def colors7 : List (List ℕ) := [
  [64994898234894124870919407519595636608314658795985596255519109778702700439268683056213476355370026746693668506979084478790067816963900005840183156361939638776300197443521579189282803818631766989784716533300034146889012512286297520876413316570928714686634308842692704],
  [9840252457865440759670271605405134801060236633615445682678336142549503089363189448273893989159651900935386520700437294722229462063115913400309408937520376052622826482060938427631735394378711520384012819439467155383797323256738626242554500287690900646298379108401],
  [11808302949421078207515049716204305016990200243564508345013418301734972012142484998177027489105315949815115799520249380432331677537510425520207083899108198391253883700794321061505348177963768164802447499873299724204777824197125136889234518250137791642960025370637],
  [96735708815304762415800447266840107886764012277673636715114768491223494718812755051434658349542551558698187510129821291590887434542708452707591279200246225795602644158189506181961565015341536464540441186329078757424141646584334851536326957374838279164596039742685208],
  [8118208277726989765744655482020592273489231033777007888188819701797679872461250266055231548479415557355749019821212270614358713425163376868283998126094357569996971636151145204061920211434815389221041497954227324472699386400942403044755777019502823410343878885411],
  [80615776248320578550533185884151073121210203026234552646734941432848334146617949401041260218291229246329515046113827533632790240088302476749964880335677338106193700474789761218628246572290557481730000918350145722728925213887620899400244197070336073489462073072353299],
  [11808302949421076022513387539434228283305856085554367395759279073684187175758054647425292040652663778636574471699524952082430333295116729811377776757242516986601761693616652690638749246615837214844311449381102296197483728088449652859377854985018850064442164772883],
  [561330070288649774751292281180389401886186232995094146075276159308305743058854304186617185380900899851155620016741443576237354295576059711844825199843018633620446439732918645007567639167248021802521501123408014033895437606688970705426462734006888774494358588781224812580],
  [11808302949421076022780080438704687650885922264691075705578194679949035193870027197668838805009366624110396343485653026339379253565759460864825938898871438220000679213959868653879648209409805386559813252236510508690426631308343778423177543925647268772310339846211],
  [8856227212065807016885055303589559729478744206224711626473437936227566899607211634218825323584594306110391204189766271091467654789831898583647736049477224566943164570781292217298567733245284559691083502768175104508873138118141544327566552448760716000973950681095],
  [8856227212065808771806396582101801756142513871073372690047022837905975493630036895680172048140406074524610806597747854458432439297636454788567853989676072874270549192287716690757472040077115815297333235032106019163568178804428954633388683771364129292813942784035],
  [11808302949435507783923035697579746989879252621091987349598505920836008009363947237758072081276872873534701773628643374684866792828788744368751610421730473374881922169263310232218801721298175741601540044684209754193769644205374271410805202361921580953385933406215],
  [8856227212083707209264798600530382831136411151880968263277297328983878586418027268904130976045931882109113807303996644557432254619556006116371681332616419082826261441685267734080530124951664242310721600635324488558167139393178334615868770387705949157244188770401],
  [9840252457850898651908654577310109355825684499472431512188994232968529560471270533901685923780432269050079125200235149888728052263511145978485124607097190898239199559788259169356587588341145773864693463465968317588175480896690944496072302272278883309624880136227],
  [96736077824771917502376113103368671572454103216098085122731988563812436955040484698491993779429706607535333990569540867439078464812954678380066476190941105955544465712797556256101921514250189268820356961232424000148606027339010653749760155875825618189826377971417113],
  [792458423901079055911777001752620386683241417805972316274473289155885645581669756668593508630360550514596105011349677980673383263785827650986877324461227771479981638297852955821398483761400854315519423056555592622656773025190885801015612924435920751468556081150033985795],
  [96734724790058963004068260702057338683179357565388500172166340368599313975936630318058543153041885839864533929630879327591844617263699388361579415537798661740361336972712603344684536461283672266514370320961054275769983682794965630276188605774952255988377581386203155],
  [4336390098492093171470393324994289674584820560526665575643531238723878169519285447886782082260136059297987205028866734077693455486786592668289811452091850782118197885865882992560842207790953906324384612445377849332538002900822342632129113947089711354210516457327446613622833],
  [11808302949421076022753411636839590547475367385042373532660151066654653653640275763279298653915306091875665261282633368301073625098458004089460959972481820368431327891567182465624046784697111063626742776353817159541108891861173367108995888367017079699176413241362],
  [96735093799526132412680684889994458400714280606043831852923588807177201317925197987013596383543545350686929374977842876184639875902952919041741561525258450053441985440919994144511744638426449523772601527263328154765911728281767360162320966256529581197688684932497457],
  [9840252457865440766536661900022927704060763178276261554905105620500075427233880405451805952798336908738940798481888441518237512249274027065583993196954294528597715271688033742840481184791887556690181915370946852280438217706596376102151055335292187508431560933395],
  [72554641434849123987579010578964386756594378426488019336467219746174306965950864583997635793563898291542897418364496436424129732608458412103802421896034202892478331814801295772524548789858452842271195536022621696823305948668415329722615964604767963334198071453040737],
  [72552673384357553808241925022240174079480477458841095686794223815805895690986559145084411348868495215670191424805787485746360686419814800648696861731376285295115556599078254099192116464387620170888352755724679182400305868407299363272690773048914272317018949609390115],
  [792461950770563105396283519419132850010433129341651375561521090148221237446365411656082745003755540189407921596900666277097162887111097169841233860864128110930500350689766910168954173463526873194769399684166854050562550208811834150796056929432077807885355604009248948259],
  [9840252457850896685647853343025602892579665433408902900536138690577706593811868364333346382341869513675596449990810501628266692821614818356613234299585107084903605284863808738897049793644380016501473622850579051010426005158873259122480363048020814971687028154392],
  [7933703544142287201139684568392983802747132851297589423040685549893916580028650657928741268164719001899847679069209207266653178421878826534361374392680649932747205058866305485760252537341121935127252806703818286245551560510060483251595388136582096837825297408020],
  [11808302949421077770986766997837610192651743934424221630685382843397209385404118313811919132276543556696371344834434218282268096031150367531707719107133751417295103817027086923295551479307231161035994217175697092035090431585017121676102154135490236699285423661074],
  [792459934810342381069717032062368709261407559465956988045990124007237182228970089354191920573430095066312997947048627734564818348706281639434439608790879432358153119173690023303047382112133184027727843222146925639478501102300406324734842866152333281821361628524671696937],
  [11808302949421078207521666450741033573557188919581693483156934798833898265767164278920322880010380399502878170062578055943822253056772486096772149130877733692687757306330363058692435685029271879670914099287774636708377740643896904883176394385805337159909696880677],
  [11808302949421076022753410015265493595849554219359656471082329884037458939858722527071308873026902905399637369319938802802683503946340532312666484288795828101696057286828764290544692264364649961337815663591621799833642438857379287176354709407182268012506303045642],
  [68520752942908872028033033440740211177403141397709848653031362327908971519142741666257933579722570637377736334256466975404557526549073203006831385323251864674086425882981304088086180545966534252143327098218069077381346597359442782033240899407045936343531319722541091],
  [8856227212065809201980010679380697770311804970514786466667869229413913744503583256970271284738969807817154304690023603451035692609706103868926626150911578849407600639239727047783962014079343733774768228734720779773204621801431493041019406778131993730001930821650],
  [11808302949421076022780089392337348997557752831832829534297006399177482372857301602746752722797146301469022885881543700507927756088452059194128721029573667767413567793274541952382789050970091609480433720232284407974741749750941374186867056611640816932491179868173],
  [68521644715905205624857022386821699649001413162652123381684675837303788931476234565186693319274275338707914831774226401959457749560207581352904045996010970209752599368179025971647168022665479957459105933209356327063724766922348541731239404403384672011012039901200405],
  [8856227212065808874223768950587019742765311599622406256170352553250341114516873612059531512722468818581022182622299526007939441093639294208275835016706740887004843366327130385206093811306505438142300351430417468832754317129446673660584699148827120829626411139109],
  [11808302949436291368888587857934955746434008993298016679875613549175035449608632674919059453181297644596593616321477654021009076584067213103888229239575106401304182132322738565841780380923173548788571997546914974536118493295036372578680693927997192687919682846739],
  [80612347535354796130467643827327281747576002280179346031968182557279602222883590981653968173447912502673837245295160080428450880248878974033704527361023078778318608483261958816373876231728015894955805178696188980925861502887467567866712792622862044965287486287904835],
  [528568626693758883023478642440062944100924902589070135328831897412483007414565659089693442940986112030404949363564100861875857040878973491846051801296097535425878665613371450141871868987228230066359787975576724382313906986452709840907717560136262638076737771090883919893],
  [68523828021801964754890925304423575117947924631227137878308334247761706356717618039462153946207833234099066458988133760235672583120693068935362966908480795449441906048040410454602355400659779009696409229370342745365729560985454447856885674599234076747491192757968908],
  [660402425218576680314283068648642532586151921458536473501435034108314504228159686057566676317842083897490447510571792706859234834577813028586361162029940095294296544877712672537904054470144236321167159603960370771691274731390719341692054776053928289717513716615840038979],
  [7995205122003855318599549779831725555293358721731102070691825806384530130047881184948514490994946666143061373866358497688664849529012617699462009073606935413197083034655766011310661210538663919503775258954185363595198950927604387201997997841349834255696942628875],
  [64996837456521050960591202511434226636902176603380694365801963050501585800643951953831803557443677658050680225665056755349546409126192574532752911821771009936338905952980289961230118631892606319446323844986729733755462283179165731738597951211101960145803878098550853],
  [36009502111099046949790878649720390347877820413272292756471446470369672195165876194914180766382344537022200184282792439249571495516834748221678033277899940554723788998402883506768173466644777474298430615195035457886430993658768629640282046230567582431835258431280018659444031523],
  [11808302949435508220954707249432911725949929886575967543414281503371972836520271708034146949349098122113484133079134391773444483863529104565502498535564391971772136751718687760727991971291847823151582412701122008898070529506977551316563473426248230164066233106445],
  [11808302949421076022780079624737693883049014271517306888592321239746408796295884482293751768126742974188167218642475440029883504959259014846560080946557444509890100468073573734746698731343120604201141838223528388370455354691522770592545798416110727070751421251597],
  [11808302949421076022780077195556105366701500288634364490189263865425172415226951697543600297344401120537179353600881518327024313666399373493733791454237067671181741921113273893439648631624016613970801018919116842568472659470499045893440192127159546506004730019847],
  [8856227212065808765411770130495079359300315244252270984659716902156642723843796432917458370572222080520962895289055500292519690310279334728966373321284352420010287145398433041125824675209091184745233795972242097423084982115978126151677446606214615059852466061325],
  [36563391424728193879211779184364658776511212614297168235670036965019426025872532202087073175958118544829068151624594898570597515116460737118445793934669151857337736833822997853150097559220634671838981842935419896698419351123407925224212492285811634675326393727065735692650823717],
  [9840252457865220562028029674467009096693197029728180369269223691877462125635005918866681862358355675639116701752685753253168457029566617140395782910609593659296842346390025867413589254995235614014810533260113012260591990422242200048686846723562775339827303850050],
  [9840252457850896685641229254172438871158317001119039217412130444297435938189467247550189458429836718261541319575375492010455709167651838481634082449115724313685103318306838514574912044625699070755187056250958177211381322758051919938239481233641203338585370017865],
  [11808302949421076022513384280387272573580006260061015680455939917254573812635769643558023747105023137166070906193301162688729711327321949990139954887481666363348865778541612586645289208184406232768572323502844344861977157698528026192212771833978003991283486449704],
  [660378240370771110519068334197624896571589031968206933538535505530901884442878533503619708029817755939399335300169613847355973967729984948303893812639967157612523300065592978807330246529065033517045816764544267879390402918544939115639878551176593720521957326808767610913],
  [8856227212065807017099234336514813166185878646170532807355746336894444943369894061694590937867225732778558248321074677145080503507017834717877008772457813393981774038327340183677829277312358993972005586598962834520323624678876729498388898476037773835604941119506],
  [8856227212065807016885043094090087898411135381627815812048264323747624211965884064846772827158041728831465805822447709504255210069857814156958085644453841438926526808328656839687140643676766232766824030474929327708620303007207142767334200856531816887479628242954],
  [80615286157622008506610147965757644669799001122717604780463602321572974901207144455649085869005830209061320374135148975212848576490224042469236874296666396171106226158786224485485270065068148237178507802651288994721838390776087514265099123018231813944789898695360517],
  [8856227212065807017111741753735210553472302341467450053748661476994605823643419074586151943372930974402946026681386647344022257621351833705840594047941850555967780200844696240537772095905656927767209907149743620102885091543638701182437852529684216125522378244117],
  [11808302949421076022780080438704299459191883457400192397562533555695978386486749982132342072512364465176406095280290633648432884217634436781807027473266998621034255938153368304180347471317066357124345294778388512274596097916095577473447310357995548885454523072525],
  [72550828337021706763365212292380575435681566868709839073603571591627463650848766388653283872393979992521564969046356559309110815858841594799302294852375979082310238070440998427010490587104518058166899559884849633618179692497660822937150564960076593222294471649001731],
  [8856227212065809638909993033448345848896620585201356399259812043988649210127486461830396316547044461585614420101873953374097221627562521612195175510148191469492980548170820872277092842696033846531566866184399116141824665508867636982487290257128148001896007762179],
  [8856227212065807017111736049609857411553701438065849749593932711547067953107586472650855790009590831262996407029387569391304284409453755094556644269739747615053820019741114462677899527010460977786522536902816261278402932608169073746271576360770739256906477502475],
  [11808302949421076022726790146783054360021128758967422682075393245072847958897168770330710531964328125919627877562597776357041589259263427176531595869351268816448407097231017117397722596716747181295365875321764090045979160452127431156001935178167955822640374481027],
  [11808302949421077770980100407845853427237780302069265612814744956911461297378039650406079857825228724101901758636171628623721491472334262223733162586123609755387002020769685488895874064871050145299009221303568546661769350298150244601869649412095964103367716790308],
  [11808302949435410335770586788666050693262116300665670306245483626786110892079287744729858095013115909826557045918157900445020050814454082562414137288374239445221498993195956347179671761485655889322776117521545888843271923721302248918257048227497849781768080728098],
  [96734724790058977546428591749395473234797519921251899671351065660398622728504141925089093696724667279313959834271850101476655533370449056499046308256339742468785798863648628721467006888583435069052793739765436363062956944760262205338550495907210555076659325212573745],
  [11808302949421076022513381838487455850298389826782122944343777549439357003347857083386326428039093887511612982919572969611735790098764375257653031545991939709938852083764528044919011090763109875977884472940971969581043415018162999602895338663909061471487086624775],
  [9840252457850898488139043782335996955854630320015875445498702122507069533047487000940825943751905908331783957453774844005065817403568997836249938693246268153765333228162326939263582733155299983277870976615380909623999350746224886981237469783461207649719233814546],
  [9840252457850896685427825117455693942199248953023886698228529097714696036998498019156097960179493114877636039253842871189575557238991849921166722676470391798456285779634577306540333269417227320761349085117777634650971906169727899878989583220414059655689876299812],
  [9840252457850896685427834885054960808654687432620052827522505002909456280677203104275379172543429263663199208224565954755511345205524431284503247616054394020649451252037042753705353286164720896206414226205394396935011861944951994990345484547964235690472590540811],
  [64508882015843079347394826511524814409732238291531950762983919375550004114946168543431524494707054249446981683596155262272793417814447898382359321756784709595041068371678332862361962321430763997065314646458687098996074872315380365736100875551832635333074631260667930],
  [660404440133270581008735843563582637775613700961391377315115235606852265739783246896335794485743792036647379263420781584263008267451878178146368496682661815515952923738820473758304897716098000574058157569019452015929336180620315556819212531225625253045140936370411421709],
  [8856227212065807017205087641195221095812948241722693486956189564037631955426829388480190028588295852976554989331292969170282266706094287453267218714761624627721121775961298060699072406803575521732226787585820265181171477558646848830606342300296610086911515574285],
  [11808302949421076022753418148572046955944248147790161644848750698308752624204862841143717614790790895174581665025328393515633324246239233694135233836665574074721424729609596157831105459709282021558911119205287808249393774885003114563627754689327561160652207947789],
  [11808302949421076022780079217754391094960754060683088866494806745178744195829133975097032021171847696870736218984020602350858487903072223014627181062903600315784758786617020147915986616361044114991617429766191474503077234668477171888297488199708357340924444934151],
  [9840252457850896685647845174742561801227702850896635637659407162191093621920844379310947072623848078695416175561841136254595007226095576008455767904392195936200227704831242973600021973035624004826210667877756249982577972100178005841451361381562517793987191504903],
  [7874123890604106643778721448468959202673545514804310100654926664517171867703856131308361645968931181435498771180872029779633030345163268283111195475267372284509819066979090059647925929917521183328305782929001250801418257623121349128332101481417154976192565411862],
  [8856227212065807017111736049609469068638186323417556564704494470730365873819481598228986374271252790572864118214129703120825027034099903621284907553382735539771694472017311743987381592036041868628782845859363802384299339562941679482150169019569390211285236482059],
  [8364214589173262182613655745257009921822699123130376010446521682304968573806911581617434969627180887181728680405855849682824204971795612617281409334560648438733321903039585006827243543180545206394943409756925730928944422638129652180277325433685564552845416464391],
  [4330042309957179729066907371436577129890705584622555959793272160286391659375595246635524472560713721280930077624063114322983471070232310277734199361784865610074831059948855766290107180322615716894987716139288434770875946734991196204498513159633716614805187373499471907815464],
  [9840252457850898488047149031996373547006629155472903909560304945491154291593517044677923310955759048015298894601524989404190309620742424401429431965921837272792354507136256577742067676544463742225128604808375561563615714584078540911302297317115451265070873772039],
  [11808302949421077989110858382069388890414762520664190609439683557664065995043446361217315753234974841630830374472412157213810537844030262678834705669712409642526230520215539128073653906789196901751933093246707718833217807493288333479544562202628063853380841242631],
  [64508762856535969035258771195496715196202644003494089135459647948116795823910518623919740538282956691120591097646669515438534710320785921302584138842037873334452998257923754813213241880946424882163711419656677852275452665179956364935056764871229689283226177479393308],
  [96735587734073333131572459503127851235830081502953150340282597350109917841951830842601693722017754679357193523402090586603853068649395981164338652390477304506534363656367509106221691282075242761316074581269744082497974277910431537626299277726748892564180274286436374],
  [11808302949421076022513387536253694830080213989095813206799601310236638969816943225869905494786422108445709116395874079796889637129957347281669147144106155646424756689237102455032690196506976740841194730472953716125797122719799763314912852604792293491522331246603],
  [11808302949421076022513384280387272525463191471224395572690157932818397859416009224187239350705449762189212446127279387023877853583245729895307927648538799551037179863143732199580440001254980788186784387167366000468271457201483918563769838874749758597424053223431],
  [96735831818460471228183891964885998368768254365199998619376568048122116470598815887450170697011631987710513211832403190066033887800172038501333860853514198746930478541471700753438658029174786624538968756191866891529323915058578203197725221366193664969221427385532423]]

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color7 : audit reps7 colors7 finishes := by
  decide +kernel

private def colors8 : List (List ℕ) := [
  [9840252457866111980595178966372992122240554795235290547625102772717806800584424071629625418692928410387624083078846811402750026921921534546041082829439819160653576749192490894403860296501785792996581248484832766322218269779298449490324311212167113122350711046151],
  [11808302949435452297544573748728310992729129782255033774135604670423067470009005135192450119245246103454099895011488160258865266566322285247788904475086257510127508297249200299607314607317890331806220325450251083730109951976228160070783073791327872472983437197325],
  [792459935363856581809507992280770968145058086263285507342963117586569373423991876992905920237127694544257194976487423042508801297829431588623218986885850678960174808222809205966346955857133574413198482803174927977900299115911801377812980644536922554587098045311057674264],
  [11808302949421076022780080438704687659816493722695079109538535796753234699863404928186781739142455790317321523139230266488603488881863904444859063828903558585618688697269610049826895811709940750385759280055921018379907673155422294446820181210062793391799915315235],
  [536583394022393304224370602865945102997593374877927585689185885484323167271513649318401959462859145883807504060993455692788938470110047245363032115731819062217465085777494996571239995248041875580684771927348528566375448023299538989652686090971958669400421498408327487522],
  [96736077824771917502785849252612339646735500112953275653556936529191947992626127338893132682340971672237094386575389269267429618963284481907052767357210436630862640592452770234148841951545625867853165285335333062757179520750537496435233680116802486382997203673718802],
  [11808302949421077989100857784862017069344157664646779933489965530507058564064507150244182807842712841856881501886969764281760800224820330536856860477440563673479161617359961843700262204981560454396530086999723473403477700768884274518916915264653146235623596130345],
  [9840252457850899307437767255004404709855556785972086513906480072661343252600224028826871664414881340261131848744602289221681255307871181701276476632221420080993529573013740361994075044959600200203471739348341866778489267435938741704690589081638136125632722042901],
  [11808302949421076022513381838487844045152475155594043376257375611777716284457480582502437296431254849864034043952022077028435714433300558757975217502274088332864090406893716257048161681958372238140922811222059811955518892379038003950009007744510995456215844151332],
  [9840252457866112004491675690206558077737817792841502439611226754565771550544337034310583461730156767883396737319047887216287189851517669540454443208569707155638790797307479725919740992366695293750069452774633840262759540803108230304139872098729334597635170181140],
  [11808302949421076022780077195556493568021764136557585777335675004300723204798056357172852380744278805083532760300498785708237325053398474316804764071734174321991418348116459744830492617261813251568035255585806816398505864009411462616952243490693720045963914772491],
  [35471706634127642546248691662247181425301537784362834600315737708982190321487599479143592386382791782634619133229291486939243570786954294969055622516912691435604514485224479692275543291323741697226275287999630986353114776279213222432311316467421961022204968762330775478083813387],
  [96734724790058963004491516350783308973568153175787531901265791212531638136834624797152144655851745933913902285659756841502158996175013557042609761181372543059360179586037063792685594998331283052223664656180246984834131930066934927964166648564232619647952248383774768],
  [11808302949435452285588824684541726058997935254006336569712226185044549330335637678872386044848308455851769096636683394401358716824853570443167843356628254498760202495102259803852391222707059576698239438521695495306572406806460958603584238165854547238385338089491],
  [561346192742781451230805126784036003562615976239264928223251286021920237963005845049585894403986717379836794999083773706544703187545073130567592695755663757310434556493935872396741724876583751151767594098721418479810900805640228492291959773623397529664795408105956777990],
  [9840252457865273056040000063321868997612815023655399680645260020459556410447402289293392410241926376273524068526780857758852619954773594705522983373332030185663302774086737443986023336872622730126570212067369108695213873344844786271561038551149299651458068643847],
  [66506453264786807798169672546990219238796207615633200515606625116967065291188940773497236724665693356531328336531647421473141011079682077080751811773806744373018738317472303676012785369432829588990232236672011480771904648923390637080521344610746986463328418528264323],
  [11808302949421076022726790859003834227403629511150901167215414386044895087827000032759700058540472312440871570175280745046364251785202611228425253189718688894840934702381342710740264109395020460518056452071217691732336670356925763800441239789912198106439493951618],
  [8856227212065807016885055303589559741486169234479899969579773624931922940028912962079127809019076000450198620678707930508387713742817978028871344049645004714238082855957175349577243363393529792972503559534802840908871223798288073046622622081349416360003010322444],
  [11808302949435508328483524744955496740642193989534622468503594337360005977260375606178083865091577839667486944754509892130012587488159484207392806269262708008972709344919221059060896551158554000541344037928779301829389550098514444434521679154387229420383667036196],
  [9840252457850896685647854942341828715082521435523738157957633741073663852827937887054027030212978237516435131128218770922039027894109625862611957507952775747370942160162311839100886694554880839551383212887450610326086065572017055940473805228721402996001241841701],
  [660400913386789687247196082577949024762582227377570505878195095042986756579284306801219462519876361802281165695911083952240415380721936046109035025745400631311546202940669944264551105000851602035149617592369845189709567016348763871137907130204926832874727952655136718915],
  [561345437872414778358322747913713468355710901084637241355249317785919410816906505172858000551560171130689048598650697091545292834596929798766378089695561330911677763982993845151164568811275777167698162749309895314292489065926773341272331941860892008257658279146524311559],
  [72552427378046107535824800995657844397702981824914605504066364114750908965693479318868795408785148615053554889464402899243839172682256468328707755127356500644046046652414534734522585486893202325040549369441421494713544570356256788552292280003031807753052566701752344],
  [9840252457850896685427834885054960856048328433906458664075557430668307047052445257240646481191745848756394635308722439900988600941676859185817523202013464089145581989299085463773148857041500030987087389626449306846115882591932120546439431760601511998905441910803],
  [8856227212081022310342886777694715582859978116303964679370887785976843245022205266058246531321665198806148412836717012255808006840206578161390112136975178996706330309957890678209710949346450585511225672671211553152295849832425057899662833962262991108047104114707],
  [4463329381837808929001204631757150406532787774477463457894995366034967639396499260596633771351091639217892000143791139088241454431414702355620038129227208307140908175495936596694640376075367110252529800523141887104222613117605921606763482880986877237665546679761013710012429],
  [11808302949421077989098357279449298873063695450680886690566965682458334437987846823086180848867642217187859652273059866146512084831006574723089724709733031716975138964687070213362816711095143287765927178503465721686613571890613892221692796868924283978324715896867],
  [532455086555325003856000346231431912023778213220627995949879191036680975864706546792313084581974156574601263424430173680180847415239985431213478540201789452385040739316032427132620980425764547209389739614481661686856616640777881233803539749301461480197002589486635581465],
  [64743449033926227200904569630653036604165794587840361518836765464014290641084837651859526858371365755775735880376328736574619294247012437858424556647110926635060542575922375114565478554717277952048136086251821059669156266579947725042353827393613773944642935080378380],
  [9840252457850898447170974731680119694558410634920543349651877726162242582234488031748594117965025482682802937777280361464879051370451221904370888975362119029854794516508845991585996769889244023967386895639018868003591498706687499397726972136034015215459117318181],
  [536569287251725251694370684323551497733060596761295285868920367796950845820297660199243214677652332117025067767659680587664160306690134379012714405099371850825230793749173506210867497824630129141666920440968299119917346512161173850071168972821893578959625461200530243591],
  [9840252457850896685647853721391920398239163751110908592713856582356808863789994275422856404360238111943585694031581443533611913359609405623854597912337100922571054807264369947268137337861614618428077129775111629798112146921066478449462021261206311366490137296915],
  [4344827333564074368990922019379228479759535578993414807901849252273274910484079721434495908328549334210960579865826912836189171426714944677820017354478512642557779741541031246001606904108578382817455675123613149592255556053919846137151766857408554603853603183589715513245763],
  [72554641434849123987579015581803454975337803880649954336740471181935399822063096659120556645627723408837354388924444756155141416567628535512701285059259063356673769672080898883553670833129037801111180316548696623936157345761998514802818995110967154308181874062671941],
  [9840252457865273056041667473913003454233716428622193903533510041117729598293131364260021993157386125694985357520410078712746321273464714667450199874660196279538060929927791463906811898469709983148052834820298471924868200299956245509670934214067687879386240942211],
  [11808302949421076022753405532089660525555991255735281886828826385999331846291749158412230318969060142274159692861032261028403824765744103372846411921158972454828637061389166722718086084129452588442508052876305369814553803546931154585785249834951644715826664202308],
  [9840252457850898433947885360377313630778167175334326198159941176052016162375853446219894514408883544040620422771282295148570029404354227241008002021903497074847607625707153138723817462589238395859295713444544829652216275296668399088000972068317852000459395498051],
  [9840252457850896685427821867948385696259156864808860172674709322925549331210962096603520712583246836926289085805674663075655971711038515131807718767050381174700834750714584757635861511247815126949057858421845637939885529007344697566520516010110304390210414198809],
  [11808302949421076022740071538140414710006635209984725611803618079798630912005054551840543950203604122708773630375142390583939374344805141681320302867934058410315275024366635068212813162168290282911435640854432102760461450380161279747472521911707486328631866187816],
  [9840252457850896685654511968225533338664384399240862662514338786463945188385399102267273668725886132835210946409090209874488040888828366110033487000803291469532786534520929853136453101029574728294638071957469864821410727265268756796423204446152167842099749781511],
  [11808302949435619653364544091715054396858187953439168156487283233609459197650702328608929384741474487756581215664069763188197604302502675675627538416917142368543636388612728239290631449934615843350144631636561812541254785879566073869230132346202285968349264879634],
  [9840252457850896685667851659941018142855380156296513438196053539955197538856706417061509603042683617129207918462353229731767727010502725301610511689774311811931025433202000160537813458581510838774163107545715559927305482521571296536001473699882626793418373742605],
  [11808302949421076022740071538140414757474017200213351931974033419719181943134270896816352773591537608982894893315775077724356164142876246794091090289649402230496987955954362574824935949223852918334479196364251354465228438990267668696456419119026655557105385766936],
  [528443663236742869770014842439987699662687570817912023500494141771704355225419252128360813907484068693147099062531278826451767106671870865813449265766555656194860490902757151177074944351722009866816318397723962435676153878137830590020846425359366872170911974939896758281],
  [11808302949421077989104191792078068793670374069596222445303144897187526914509987580540553412394836531757979723358686729992203864642472993480899733358355260301872351656097700856375829335008722706366388094424746765787796202625240195726986402705718444605202847785092],
  [8118208277726989765797999902720719949293398282800175610451875614100820033004430379494508214602077896044180787427162985078316793669278525451075541518916924791430881944877631152609567396174288479650074429455486742734825205048698897291719205787311582972283411890187]]

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color8 : audit reps8 colors8 finishes := by
  decide +kernel

private def colors9 : List (List ℕ) := [
  [4395542836683693516774747335748214561113696203010298851477086144839469632858657864142083501910732720171786475431375908075171475010102698732673491228571775932173632688532608743948168044053651261695090409863461414436249203182681188770892126692806891260297701033117020175228940],
  [8118208277726991540890125742516451392345406312719955449728586290929761061614013884026778025568161015211944999263482300749618851364002746322490695193550469189251465839991316123592564840978545876826366846544259081739582629328107754387378920981497884121496140775435],
  [11808302949421076022513381126266675965253840980117437865119298533324667064588812111843399660286379517618354667083144326714743131828766728820426288031536843957933335458400631747741546194610058780637488249303407316653094986459657949575829244112270031766521716441155],
  [66508790324745533064488740237883101608586694480533031883197370900405404481933211130616616429877015895007512779328616634039828644386971018170617293144660877314273437245151727540700432697248465267339986916630945011209766646349549261305855865078341478424004352033488903],
  [11808302949421076022780080438704299459191544559176928189542447328895294987923199992373862687816032146934513851779359495719445188333359782767867128479321160197225601056453409368341587311278774048687224945264813775199385617000460195241062927419767844999752123965464],
  [9840252457850896685747865391235759662732456539075050872060291179614892828269415949551154626194126821070084826027824860660621348867845093412820723400589321828484823181912185125171545397612479413512342921126724309157122169732030338297568237521086482803267971612691],
  [8364214589173263931077037051532545369162237329864500400241695353699781999840885024875979524737714788074440564442321779389032527725279738932975424180690526609351237661107769133527610776422063770485110356537311446352747231512388623060202154994590713324858364985364],
  [7995205122003855414252171224644694405379165196095750096099359555518050534159052601017846885558510513442105454401874146615407132896544736874430005475675900374615522466559313440051883499950167388111277060464550431707961844894808194500309949984023354190398711267335],
  [8856227212065807017151749884845900123264630144466057047883110663044338587596782677322657324212635067493635654772404942487507944073145827868737559168170567014446390418610635800113629487836375063839919346746365256557625370600380250507851740891644835968156531228679],
  [11808302949421076022780088985353658008809788446291482607413985990946395791967681868261814793166528723087532445925764761145821694911225761581352858270919295750837689572165461260740099108546358902182465424146534182786431151099224232932283762000616046016449352958083],
  [9840252457850896685747864577269154086578375995719523323274664382035026199225636790661509328939034504766428598236107099162720185647171729485158469234591297424112881215343357951378959554702750694890322194461998526666256477630605272247597492870290873051697182179363],
  [11808302949421076022513387536253694877467269698689574562667925117967327642940487973107983883075480288419454190104315720286467406662864130903479745624789255659974177683207623875281999174597878056578152029904486018406739817571389981020007896526920742542027903770658],
  [9840252457850896685427825117455693894805653130650513110963633552182344956440711803889266305888116001910355923922309257883154586826836601493541057865465736453530014634508645681138815551243674586080760089196711300308740442043984883681398850409592977307648502399013],
  [11808302949421076022513382652454061373149190831063847975194233593049883505176812268642087549842924760550884387307520986237894529630459889387866316650628383982260097713619700708330501694214782325927868580806113895806881898191464894827818523107821808823766975283219],
  [11808302949421078207608352266301682784029426305072594693345874018469977906508892222084731289368478256790623909267318999355575720724873278466117364241601938048795520832027425978994776077506751705336084377182173006132083699912078121240715321608028404532525261783299],
  [80615776248320578550532945860864453831068400271544843804083675432443398511789586723084950624857460936331878152203851695038524461145254883112487146575521948460277973233894989681659806347510403299657163323839888144844216990395357407662464837292837544519570673109434379]]

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color9 : audit reps9 colors9 finishes := by
  decide +kernel

private def colors10 : List (List ℕ) := [
  [9840252457850896685647853721392308599003023341376057762010389525307358227169319609406787202636378666310244811594891901928070666593198228191295610763809342966608342074145816054280840753924733684249111287030717866583187982344253995848480332809381154533428448739369],
  [9840252457850896685747865391235759615344694842515719220727860189677872193828551315286514056218844508447917067833960224818581921919140134742839244536506448862717983932352130676274369088129594449661156855256629400047761106785034952826981476938263269874658571493400],
  [11808302949421076022513381838487455797002333365272522316947434500512557783790271001852011900818875066742040589231313740795113507401358171831457723440556897703400844615353069035967744857330831844759911347490320879459888321927459485594049224100674872695021407330324],
  [11808302949421076022513381431504153008924567371648240898555725043305651362776881802413672130704999831710575618022199778981121649153252304349531789430840794780298555267948406973460617932873283276735294925941574325925486363762825538852348343498461437390353469571091]]

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private theorem color10 : audit reps10 colors10 finishes := by
  decide +kernel

private theorem nine : nine_case := by
  intro H X hv hl h7 h10 hu hun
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
  have hc : H.card = 7 ∨ H.card = 8 ∨ H.card = 9 ∨ H.card = 10 := by
    omega
  rcases hc with h | h | h | h
  · exact solve_family g7 color7 H X hv hl h hu hun
  · exact solve_family g8 color8 H X hv hl h hu hun
  · exact solve_family g9 color9 H X hv hl h hu hun
  · exact solve_family g10 color10 H X hv hl h hu hun

end E19NineUpper

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H1_R1.H1
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ E19NineUpper.paintable F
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
  have h9 : ((G.erase x).biUnion id).card = 9 := by
    dsimp only [coarse] at hlow hupp
    omega
  have h7 : 7 ≤ (G.erase x).card := by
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
  have hcolor := E19NineUpper.nine (G.erase x) x
    (fun a ha => hV.1 a (hsub ha))
    (fun a ha b hb => hV.2.1 a (hsub ha) b (hsub hb))
    h7 (by omega) h9 h12
  rw [Finset.insert_erase hx.1] at hcolor
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hcolor⟩,
    Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    ext i
    rw [Finset.mem_map_equiv]
    rfl
  rw [hid, Finset.image_id]
