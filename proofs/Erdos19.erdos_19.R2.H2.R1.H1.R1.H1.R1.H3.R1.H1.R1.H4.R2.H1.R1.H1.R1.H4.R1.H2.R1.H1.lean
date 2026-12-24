import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-!
# A coloring certificate for the low interval on ten residual points

This proves H1 of the reduction in PR #284153. The proof also
covers the finer subdivision proposed in PR #318691.

Deletion leaves five to seven blocks on ten points. No remaining block
can have size five. Otherwise the deleted block, which has maximal size,
would also have size five and the family would exceed its cost budget.

We adjoin triples first and then four-point blocks. Explicit relabelings
certify coverage of every allowable extension. The original family covers
twelve points, so the deleted block has two private points. Reserving
color 12 for that block reduces the problem to checking a twelve-color
assignment on each residual representative and every pair except pairs
already covered by a residual block or consisting of the two private
points. Any further points of the deleted block can only remove pairs.

The proof uses the canonical extension and spare-color arguments developed
in parallel for the adjoining intervals of the same reduction tree. All
tables are checked by kernel reduction, with the finite-set interpretation
justified below.
-/

namespace E19Ten

open Finset

private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val

-- A block is a thirteen-bit mask. A row stores the blocks of a family.
-- We use only points 0 through 9 for the residual family.
private def candidates (m : ℕ) : List ℕ :=
  (List.range 1024).filter fun a => (sel a).length == m

private def thin (v : ℕ) : Bool := v &&& (v - 1) == 0

private def choices (m : ℕ) (L : List ℕ) : List ℕ :=
  (candidates m).filter fun a => L.all fun b => thin (a &&& b)

private def point (p : ℕ) (i : Fin 13) : Fin 13 :=
  if i.val < 10 then ⟨(p / 10 ^ i.val) % 10, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  else i

private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0

-- Each thirteen-digit transition stores a three-digit child index
-- and a permutation of the ten labels in its ten low digits. The image
-- of all thirteen points must be the whole set, proving bijectivity.
private def related (L : List ℕ) (R : List (List ℕ)) (a z : ℕ) : Bool :=
  let j := z / 10000000000
  let T := (a :: L).map (move z)
  let K := R[j]?.getD []
  (move z 8191 == 8191) && j < R.length &&
    (T.all fun x => K.contains x) && (K.all fun x => T.contains x)

private def grows (L : List ℕ) (R : List (List ℕ)) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: A, z => related L R a (z % 10000000000000) &&
      grows L R A (z / 10000000000000)

private def steps (m : ℕ) (R : List (List ℕ)) (L : List ℕ) (z : ℕ) : Bool :=
  grows L R (choices m L) z

private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i < j)).map (fun j => one i ||| one j)

-- The mask 3072 represents exactly the points 10 and 11. They lie
-- together in the deleted block, so this pair needs no separate color.
private def required (L : List ℕ) : List ℕ :=
  L ++ (pairs.filter fun a => !(a &&& 3072 == a || L.any fun b => a &&& b == a))

-- The coloring integer stores one base-twelve digit per required
-- block, with the first color in the least significant position.
private def hue (t : ℕ) : Fin 13 :=
  ⟨t % 12, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private def assign : List ℕ → ℕ → List (ℕ × Fin 13)
  | [], _ => []
  | a :: A, t => (a, hue t) :: assign A (t / 12)

private def stamp (u : ℕ × Fin 13) : ℕ := u.1 <<< (13 * u.2.val)

private def clean : List (ℕ × Fin 13) → ℕ → Bool
  | [], _ => true
  | u :: U, w => (w &&& stamp u == 0) && clean U (w ||| stamp u)

private def paints (L : List ℕ) (t : ℕ) := clean (assign (required L) t) 0

private def audit (S : List (List ℕ)) (Z : List ℕ)
    (f : List ℕ → ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2

private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 10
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
    ∃ a < 1024, edge a = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by decide, eempty⟩
  | @insert i A _ ih =>
    obtain ⟨a, ha', hA⟩ := ih (Finset.insert_subset_iff.mp ha).2
    have hi := (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ha).1).2
    refine ⟨one i ||| a, ?_, by rw [eadd, hA]⟩
    exact Nat.or_lt_two_pow (n := 10) (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) ha'

private theorem pair_mem {A : Finset (Fin 13)} (h : A.card = 2) :
    ∃ a ∈ pairs, edge a = A := by
  have aux (i j : Fin 13) (hij : i < j) : ∃ a ∈ pairs, edge a = {i, j} := by
    refine ⟨one i ||| one j, List.mem_flatMap.mpr ⟨i, vmem i,
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨vmem j, by simpa using hij⟩, rfl⟩⟩, ?_⟩
    rw [eadd]
    have h1 : edge (one j) = {j} := by simpa [eempty] using eadd 0 j
    rw [h1]
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux i j hlt
  · rw [Finset.pair_comm]
    exact aux j i hgt

private theorem smem {A : Finset (Fin 13)} {L : List ℕ} :
    A ∈ sys L ↔ ∃ a ∈ L, edge a = A := by simp [sys]

-- The accumulator records each point already used within each color.
private theorem clean_excludes {U : List (ℕ × Fin 13)} {w : ℕ} (h : clean U w)
    {u : ℕ × Fin 13} (hu : u ∈ U) {i : ℕ} (hw : w.testBit i)
    (hi : (stamp u).testBit i) : False := by
  induction U generalizing w with
  | nil => simp at hu
  | cons a U ih =>
    simp only [clean, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | huTail
    · have h0 := congrArg (fun x : ℕ => x.testBit i) (eq_of_beq h.1)
      simp [hw, hi] at h0
    · exact ih h.2 huTail (by simp [hw])

private theorem clean_unique {U : List (ℕ × Fin 13)} {w : ℕ} (h : clean U w)
    {u v : ℕ × Fin 13} (hu : u ∈ U) (hv : v ∈ U) {i : ℕ}
    (hi : (stamp u).testBit i) (hj : (stamp v).testBit i) : u = v := by
  induction U generalizing w with
  | nil => simp at hu
  | cons a U ih =>
    simp only [clean, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | huTail
    · rcases List.mem_cons.mp hv with he | hv
      · exact he.symm
      · exact (clean_excludes h.2 hv (by simp [hi]) hj).elim
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (clean_excludes h.2 huTail (by simp [hj]) hi).elim
    exact ih h.2 huTail hv

private theorem stamped {a : ℕ} {v : Fin 13} (c : Fin 13) (hv : v ∈ edge a) :
    (stamp (a, c)).testBit (13 * c.val + v.val) := by
  rw [emem] at hv
  simp [stamp, Nat.testBit_shiftLeft, hv]

private theorem assigned (L : List ℕ) (t : ℕ) {a : ℕ} (ha : a ∈ L) :
    ∃ c : Fin 13, c ≠ 12 ∧ (a,c) ∈ assign L t := by
  induction L generalizing t with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨hue t, ?_, by simp [assign]⟩
      intro h
      have he : t % 12 = 12 := congrArg Fin.val h
      exact (Nat.mod_lt t (by decide : 0 < 12)).ne he
    obtain ⟨c, hn, hc⟩ := ih (t / 12) ha
    exact ⟨c, hn, List.mem_cons.mpr (Or.inr hc)⟩

private theorem cover_of_paints (L : List ℕ) (t : ℕ) (ht : paints L t)
    (X : Finset (Fin 13)) (hx : edge 3072 ⊆ X) :
    paintable (insert X (sys L)) := by
  let F := insert X (sys L)
  let D := F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
  let U := assign (required L) t
  have cov (A : Finset (Fin 13)) (ha : A ∈ D) :
      ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ ∃ a, (a,i) ∈ U ∧ edge a = A) := by
    by_cases heq : A = X
    · exact ⟨12, Or.inl ⟨rfl, heq⟩⟩
    have aux (a : ℕ) (h : a ∈ required L) (he : edge a = A) :
        ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ ∃ a, (a,i) ∈ U ∧ edge a = A) := by
      obtain ⟨i, hn, hm⟩ := assigned _ t h
      exact ⟨i, Or.inr ⟨hn, a, hm, he⟩⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a, hL, he⟩ := smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
      exact aux a (List.mem_append_left _ hL) he
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨a, hp, he⟩ := pair_mem (Finset.mem_powersetCard.mp ha).2
    refine aux a (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, ?_⟩)) he
    have hsub (b : ℕ) (h : a &&& b == a) : A ⊆ edge b := by
      have hc := einter a b
      rw [eq_of_beq h, he] at hc
      exact fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hh)).2
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hor
    simp only [Bool.or_eq_true] at hor
    rcases hor with h | h
    · exact hnot X (Finset.mem_insert_self _ _) ((hsub 3072 h).trans hx)
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    exact hnot (edge b) (Finset.mem_insert_of_mem
      (smem.mpr ⟨b, hb, rfl⟩)) (hsub b h)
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
  obtain ⟨a, ha', rfl⟩ := hA
  obtain ⟨b, hb'', rfl⟩ := hB
  obtain ⟨v, hv⟩ := meet
  obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
  have hu := clean_unique (show clean U 0 from ht) ha' hb''
    (stamped (c _ ha) hva) (stamped (c _ ha) hvb)
  exact hne (congrArg edge (congrArg Prod.fst hu))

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
  ∃ L ∈ S, ∃ e : Equiv.Perm (Fin 13), (∀ i, 10 ≤ i.val → e i = i) ∧
    G.image (Finset.map e.toEmbedding) = sys L

private theorem cons_sys (a : ℕ) (L : List ℕ) : sys (a :: L) = insert (edge a) (sys L) := by
  simp [sys]

private theorem audit_sound {S : List (List ℕ)} {Z : List ℕ} {f : List ℕ → ℕ → Bool}
    (h : audit S Z f) (L : List ℕ) (hl : L ∈ S) : ∃ z, f L z := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at h
  have he : S.length = Z.length := eq_of_beq h.1
  have hm : L ∈ (S.zip Z).map Prod.fst := by rw [List.map_fst_zip he.le]; exact hl
  obtain ⟨⟨_, z⟩, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, h.2 _ hz⟩

private theorem lookup {L : List ℕ} {R : List (List ℕ)} {C : List ℕ} {z a : ℕ}
    (h : grows L R C z) (ha : a ∈ C) : ∃ p, related L R a p := by
  induction C generalizing z with
  | nil => simp at ha
  | cons b C ih =>
    simp only [grows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨_, h.1⟩
    exact ih h.2 ht

private theorem expands {S R : List (List ℕ)} {Z : List ℕ} {m : ℕ}
    (h : audit S Z (steps m R)) (L : List ℕ) (hl : L ∈ S)
    (a : ℕ) (ha : a ∈ choices m L) : represented (sys (a :: L)) R := by
  obtain ⟨z, hz⟩ := audit_sound h L hl
  obtain ⟨p, hr⟩ := lookup (L := L) (R := R) (z := z) hz ha
  let j := p / 10000000000
  let K := R[j]?.getD []
  let M := (a :: L).map (move p)
  simp only [related, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hinv, hj⟩, hmk⟩, hkm⟩ := hr
  have hi : Function.Surjective (point p) := by
    intro i
    have he : i ∈ edge (move p 8191) := by
      rw [eq_of_beq hinv, show edge 8191 = univ by decide]
      exact Finset.mem_univ _
    obtain ⟨a, _, ha⟩ := (testmove p 8191 i).mp (emem.mp he)
    exact ⟨a, ha⟩
  let e := Equiv.ofBijective (point p) (Finite.surjective_iff_bijective.mp hi)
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

private theorem ready {S : List (List ℕ)} {Z : List ℕ}
    (h : audit S Z paints) (L : List ℕ) (hl : L ∈ S)
    (X : Finset (Fin 13)) (hx : edge 3072 ⊆ X) : paintable (insert X (sys L)) := by
  obtain ⟨t, ht⟩ := audit_sound h L hl
  exact cover_of_paints L t ht X hx

private def regular (H : Finset (Finset (Fin 13))) : Prop :=
  (∀ A ∈ H, (3 ≤ A.card ∧ A.card ≤ 4) ∧ A ⊆ smallSet) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1

private def exhaustive (r : ℕ) (S : List (List ℕ)) : Prop :=
  ∀ H : Finset (Finset (Fin 13)), regular H → H.card = r → represented H S

private theorem maps_twice {F : Finset (Finset (Fin 13))} (e d : Equiv.Perm (Fin 13)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)

private theorem fixed_small (e : Equiv.Perm (Fin 13))
    (he : ∀ i, 10 ≤ i.val → e i = i) {A : Finset (Fin 13)} (hA : A ⊆ smallSet) :
    A.map e.toEmbedding ⊆ smallSet := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hj' := (Finset.mem_filter.mp (hA hj)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (e j).val < 10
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
private theorem thin_ok : ∀ v : Fin 1024, (sel v.val).length ≤ 1 → thin v.val = true := by
  decide +kernel

private theorem extend {S R : List (List ℕ)} {Z : List ℕ} {m : ℕ}
    (test : audit S Z (steps m R)) (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13))
    (hX : X ∈ H) (hx : X.card = m) (hsmall : X ⊆ smallSet)
    (hl : ∀ Y ∈ H, X ≠ Y → (X ∩ Y).card ≤ 1) (prev : represented (H.erase X) S) :
    represented H R := by
  obtain ⟨L, hL, e, he, hform⟩ := prev
  obtain ⟨a, ha, hA⟩ := scode (X.map e.toEmbedding) (fixed_small e he hsmall)
  have hsize : (sel a).length = X.card := by rw [← ecard, hA, Finset.card_map]
  have hel : a ∈ choices m L := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr ha, ?_⟩,
      List.all_eq_true.mpr ?_⟩
    · exact beq_iff_eq.mpr (hsize.trans hx)
    intro b hb
    apply thin_ok ⟨a &&& b, Nat.lt_of_le_of_lt Nat.and_le_left ha⟩
    change (sel (a &&& b)).length ≤ 1
    have hB : edge b ∈ sys L := smem.mpr ⟨b, hb, rfl⟩
    rw [← hform] at hB
    obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
    rw [← ecard, einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
    exact hl Y (Finset.mem_of_mem_erase hY) (Finset.mem_erase.mp hY).1.symm
  obtain ⟨K, hK, d, hd, hKd⟩ := expands test L hL a hel
  refine ⟨K, hK, e.trans d, ?_, ?_⟩
  · intro i hi
    simp only [Equiv.trans_apply, he i hi, hd i hi]
  rw [maps_twice]
  have ht : H.image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, ← hform, ← Finset.image_insert, Finset.insert_erase hX]
  rw [ht, hKd]

-- All triples are adjoined before any quadruple. To prove completeness
-- we can therefore remove a quadruple whenever one is present.
private def onlyTriples (L : List ℕ) := L.all fun b => (sel b).length == 3

private theorem restrict_three {S : List (List ℕ)} {H : Finset (Finset (Fin 13))}
    (h : represented H S) (h3 : ∀ A ∈ H, A.card = 3) :
    represented H (S.filter onlyTriples) := by
  obtain ⟨L, hL, e, he, hform⟩ := h
  refine ⟨L, List.mem_filter.mpr ⟨hL, List.all_eq_true.mpr ?_⟩, e, he, hform⟩
  intro b hb
  have hB : edge b ∈ sys L := smem.mpr ⟨b, hb, rfl⟩
  rw [← hform] at hB
  obtain ⟨A, hA, hAe⟩ := Finset.mem_image.mp hB
  apply beq_iff_eq.mpr
  rw [← ecard, ← hAe, Finset.card_map]
  exact h3 A hA

private theorem advance {S R : List (List ℕ)} {Z W : List ℕ} {r : ℕ}
    (prev : exhaustive r S) (t3 : audit (S.filter onlyTriples) Z (steps 3 R))
    (t4 : audit S W (steps 4 R)) : exhaustive (r + 1) R := by
  intro H reg hc
  have recErase (X : Finset (Fin 13)) (hX : X ∈ H) : represented (H.erase X) S := by
    have hsub : H.erase X ⊆ H := Finset.erase_subset _ _
    have reg' : regular (H.erase X) :=
      ⟨fun A hA => reg.1 A (hsub hA),
        fun A hA B hB => reg.2 A (hsub hA) B (hsub hB)⟩
    exact prev (H.erase X) reg' (by rw [Finset.card_erase_of_mem hX, hc, Nat.add_sub_cancel])
  by_cases h4 : ∃ A ∈ H, A.card = 4
  · obtain ⟨X, hX, hx⟩ := h4
    exact extend t4 H X hX hx (reg.1 X hX).2 (reg.2 X hX) (recErase X hX)
  have h3 (A : Finset (Fin 13)) (ha : A ∈ H) : A.card = 3 := by
    have hlim := (reg.1 A ha).1
    have hne : A.card ≠ 4 := fun h => h4 ⟨A, ha, h⟩
    omega
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  exact extend t3 H X hX (h3 X hX) (reg.1 X hX).2 (reg.2 X hX)
    (restrict_three (recErase X hX) (fun a h => h3 a (Finset.mem_of_mem_erase h)))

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

private theorem place (U X : Finset (Fin 13))
    (hu : U.card = 10) (hun : (U ∪ X).card = 12) :
    ∃ e : Equiv.Perm (Fin 13), U.map e.toEmbedding = smallSet ∧
      (U ∪ X).map e.toEmbedding = univ.erase 12 := by
  have hs : smallSet.card = 10 := by decide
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

private theorem solve_family {r : ℕ} {S : List (List ℕ)} {Z : List ℕ} (hrep : exhaustive r S)
    (hcol : audit S Z paints) (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13))
    (hv : ∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 4)
    (hl : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hc : H.card = r) (hu : (H.biUnion id).card = 10)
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
  have hpriv : edge 3072 ⊆ X.map p.toEmbedding := by
    rw [show edge 3072 = (univ.erase 12) \ smallSet by decide, ← hout]
    intro i hi
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp h).resolve_left hn
  apply pullback p
  rw [Finset.image_insert, maps_twice]
  change paintable (insert (X.map p.toEmbedding) (G.image (Finset.map d.toEmbedding)))
  rw [hLd]
  exact ready hcol L hL _ hpriv

private def ten_case : Prop :=
  ∀ (H : Finset (Finset (Fin 13))) (X : Finset (Fin 13)),
    (∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 4) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    5 ≤ H.card → H.card ≤ 7 → (H.biUnion id).card = 10 →
    (H.biUnion id ∪ X).card = 12 → paintable (insert X H)

private theorem audit_append {S R : List (List ℕ)} {Z W : List ℕ} {f : List ℕ → ℕ → Bool}
    (h : audit S Z f) (g : audit R W f) : audit (S ++ R) (Z ++ W) f := by
  simp only [audit, Bool.and_eq_true, beq_iff_eq] at h g ⊢
  rw [List.length_append, List.length_append, List.zip_append h.1, List.all_append,
    Bool.and_eq_true]
  exact ⟨congrArg₂ Nat.add h.1 g.1, h.2, g.2⟩

private theorem audit_three {S R : List (List ℕ)} {Z W : List ℕ} {f : List ℕ → ℕ → Bool}
    (h : audit (S.filter onlyTriples) Z f) (g : audit (R.filter onlyTriples) W f) :
    audit ((S ++ R).filter onlyTriples) (Z ++ W) f := by
  rw [List.filter_append]
  exact audit_append h g
-- The finite tables are divided into short lists. The append lemmas
-- assemble the checked pieces without changing their order.
private def reps0p0 : List (List ℕ) := [
  []]

private def reps0 := reps0p0

private def reps1p0 : List (List ℕ) := [
  [896],
  [960]]

private def reps1 := reps1p0

private def reps2p0 : List (List ℕ) := [
  [112,896],
  [352,896],
  [56,960],
  [112,960],
  [60,960],
  [312,960]]

private def reps2 := reps2p0

private def reps3p0 : List (List ℕ) := [
  [14,560,448],
  [28,352,896],
  [280,608,896],
  [112,672,448],
  [152,672,448],
  [7,536,480],
  [14,112,960],
  [76,560,960],
  [22,536,480],
  [44,112,960],
  [56,592,480],
  [44,560,480]]

private def reps3p1 : List (List ℕ) := [
  [7,60,960],
  [7,312,960],
  [14,568,960],
  [518,60,960],
  [14,120,904],
  [524,312,960],
  [263,568,960],
  [646,408,864],
  [135,664,480]]

private def reps3 := reps3p0 ++ (reps3p1)

private def reps4p0 : List (List ℕ) := [
  [7,280,608,896],
  [134,536,352,896],
  [67,324,152,672],
  [70,152,352,896],
  [14,112,672,448],
  [44,208,416,832],
  [7,152,672,448],
  [134,280,800,448],
  [52,88,672,448],
  [536,176,352,704],
  [268,208,352,896],
  [152,112,672,448],
  [112,656,416,832],
  [70,584,336,224]]

private def reps4p1 : List (List ℕ) := [
  [67,524,304,960],
  [35,76,176,960],
  [7,56,592,480],
  [38,88,656,480],
  [35,548,88,480],
  [19,52,104,960],
  [26,44,592,480],
  [19,524,560,480],
  [22,104,176,960],
  [44,152,592,480],
  [35,76,112,960],
  [70,104,176,960],
  [7,522,268,240],
  [14,532,56,480]]

private def reps4p2 : List (List ℕ) := [
  [26,44,560,480],
  [44,88,560,480],
  [524,56,592,480],
  [536,296,240,832],
  [19,532,56,480],
  [22,56,592,480],
  [28,552,328,240],
  [19,532,280,240],
  [11,52,600,928],
  [515,54,268,712],
  [19,524,120,912],
  [518,172,280,720],
  [7,522,284,480],
  [7,26,108,912]]

private def reps4p3 : List (List ℕ) := [
  [13,22,120,912],
  [7,522,308,456],
  [7,524,312,960],
  [14,52,600,928],
  [11,28,616,912],
  [7,522,114,396],
  [22,524,120,912],
  [14,532,356,408],
  [14,530,116,904],
  [28,548,712,432],
  [515,198,840,432],
  [515,141,450,816],
  [7,778,308,708],
  [102,770,680,464]]

private def reps4p4 : List (List ℕ) := [
  [135,769,664,480],
  [23,554,332,240]]

private def reps4 := reps4p0 ++ (reps4p1 ++ (reps4p2 ++ (reps4p3 ++ (reps4p4))))

private def reps5p0 : List (List ℕ) := [
  [19,100,168,400,832],
  [35,524,208,352,896],
  [7,536,176,352,704],
  [67,524,400,672,832],
  [518,44,280,592,224],
  [134,536,176,352,704],
  [19,84,168,800,448],
  [131,644,56,336,224],
  [25,82,164,552,448],
  [26,196,552,336,416],
  [259,100,328,400,672],
  [35,268,336,224,896],
  [518,104,656,416,832],
  [131,268,208,416,832],
  [35,196,296,336,896],
  [82,276,296,672,448],
  [22,552,208,352,896],
  [7,152,112,672,448]]

private def reps5p1 : List (List ℕ) := [
  [22,296,400,224,832],
  [14,112,656,416,832],
  [50,276,328,224,896],
  [134,296,400,224,832],
  [532,296,336,224,896],
  [268,536,176,352,704],
  [268,112,656,416,832],
  [131,644,104,176,448],
  [98,324,392,208,672],
  [268,104,176,784,448],
  [148,392,336,224,800],
  [536,168,400,352,704],
  [134,152,112,672,448],
  [392,176,336,800,704],
  [35,76,280,656,480],
  [19,14,548,328,240],
  [35,76,56,656,480],
  [13,162,276,120,704]]

private def reps5p2 : List (List ℕ) := [
  [25,74,164,304,960],
  [67,84,168,304,960],
  [41,74,148,560,480],
  [11,84,168,304,960],
  [38,148,280,584,480],
  [67,44,152,560,480],
  [35,524,88,656,480],
  [7,536,296,240,832],
  [22,552,328,240,896],
  [13,82,52,168,960],
  [67,28,104,176,960],
  [37,82,28,552,480],
  [35,76,56,592,480],
  [25,74,164,112,960],
  [11,84,104,176,960],
  [74,148,296,112,960],
  [7,524,56,592,480],
  [38,524,88,656,480]]

private def reps5p3 : List (List ℕ) := [
  [38,88,552,656,480],
  [19,44,584,392,240],
  [25,42,84,656,480],
  [35,84,168,304,960],
  [11,52,152,592,480],
  [42,84,280,656,480],
  [35,52,88,656,480],
  [7,522,52,88,480],
  [25,74,100,176,960],
  [25,274,292,552,240],
  [38,84,152,552,480],
  [515,22,268,552,240],
  [518,44,152,592,480],
  [28,548,328,240,896],
  [515,14,532,56,480],
  [13,82,52,104,960],
  [70,28,104,176,960],
  [38,84,56,584,480]]

private def reps5p4 : List (List ℕ) := [
  [515,22,268,536,240],
  [518,44,88,560,480],
  [14,530,548,280,480],
  [44,580,280,560,480],
  [21,50,76,536,480],
  [25,42,100,176,960],
  [35,44,88,176,960],
  [42,100,152,304,960],
  [49,82,100,168,960],
  [35,84,104,176,960],
  [82,100,168,304,960],
  [35,44,88,560,480],
  [19,524,56,592,480],
  [522,52,88,656,480],
  [22,88,552,656,480],
  [52,152,584,784,480],
  [19,14,532,56,480],
  [21,50,44,536,480]]

private def reps5p5 : List (List ℕ) := [
  [42,100,88,176,960],
  [19,14,532,280,240],
  [22,524,56,592,480],
  [52,88,552,656,480],
  [28,772,552,328,240],
  [7,521,266,772,240],
  [14,530,52,552,480],
  [44,276,776,560,480],
  [11,28,552,328,240],
  [14,532,292,196,120],
  [515,86,268,616,176],
  [13,50,196,600,928],
  [11,52,580,792,480],
  [69,522,52,216,864],
  [13,98,532,420,344],
  [261,26,546,588,432],
  [67,28,548,712,368],
  [266,52,580,664,480]]

private def reps5p6 : List (List ℕ) := [
  [11,22,100,568,960],
  [67,14,52,216,864],
  [11,22,100,680,848],
  [13,26,100,680,848],
  [515,21,78,552,432],
  [259,518,172,280,720],
  [518,42,284,592,480],
  [11,70,52,216,864],
  [11,28,100,680,848],
  [21,42,76,664,864],
  [13,22,98,420,600],
  [69,26,44,456,624],
  [21,42,76,904,624],
  [26,44,196,840,688],
  [518,290,108,280,688],
  [13,22,356,408,552],
  [515,261,142,776,240],
  [11,22,44,600,928]]

private def reps5p7 : List (List ℕ) := [
  [7,521,530,60,464],
  [7,521,530,300,464],
  [11,22,44,712,816],
  [13,26,52,616,912],
  [11,517,530,226,284],
  [515,14,532,356,408],
  [22,522,548,452,312],
  [517,14,530,116,904],
  [11,38,28,232,816],
  [522,28,548,360,912],
  [11,517,102,530,408],
  [14,546,532,228,312],
  [22,522,332,548,432],
  [7,521,530,116,408],
  [7,522,50,284,480],
  [13,70,52,216,864],
  [7,522,50,340,424],
  [7,26,546,588,432]]

private def reps5p8 : List (List ℕ) := [
  [7,28,548,712,432],
  [14,52,580,792,480],
  [7,522,274,226,156],
  [70,28,548,712,368],
  [14,530,290,836,184],
  [28,548,324,712,432],
  [515,198,28,840,432],
  [83,521,262,676,456],
  [19,390,524,184,848],
  [518,354,172,280,720],
  [83,521,262,612,456],
  [7,521,706,332,432],
  [7,25,778,308,720],
  [7,521,706,340,424],
  [515,13,154,452,808],
  [7,26,418,652,848],
  [7,521,177,834,396],
  [7,521,282,204,804]]

private def reps5p9 : List (List ℕ) := [
  [11,518,402,172,840],
  [7,521,209,610,396],
  [14,530,354,708,408],
  [7,521,177,706,396],
  [45,769,226,596,408],
  [259,57,86,674,456],
  [771,141,86,616,432]]

private def reps5 := reps5p0 ++ (reps5p1 ++ (reps5p2 ++ (reps5p3 ++ (reps5p4 ++ (reps5p5 ++ (reps5p6 ++ (reps5p7 ++ (reps5p8 ++ (reps5p9)))))))))

private def reps6p0 : List (List ℕ) := [
  [11,38,532,200,336,416],
  [515,28,104,656,416,832],
  [25,546,580,168,784,448],
  [259,532,552,208,352,896],
  [25,98,644,392,560,832],
  [49,322,580,392,656,800],
  [25,546,268,208,352,896],
  [11,532,584,176,352,896],
  [259,26,44,644,592,352],
  [7,268,536,176,352,704],
  [131,268,536,176,352,704],
  [259,52,584,656,800,448],
  [11,134,532,168,208,352],
  [11,532,296,336,224,896],
  [131,268,560,208,416,832],
  [11,148,392,336,224,800],
  [7,536,168,400,352,704],
  [25,162,388,296,208,832],
  [67,148,392,336,224,800],
  [259,532,296,336,224,896],
  [134,276,168,776,112,448],
  [134,268,536,176,352,704],
  [14,530,292,200,176,832],
  [38,196,168,584,112,400]]

private def reps6p1 : List (List ℕ) := [
  [134,536,168,400,352,704],
  [515,50,268,164,200,592],
  [13,274,196,392,112,800],
  [41,82,524,400,672,832],
  [25,266,164,400,352,704],
  [13,290,532,328,400,224],
  [11,276,552,208,352,896],
  [259,532,296,208,608,896],
  [7,266,532,104,176,704],
  [259,268,536,112,672,448],
  [11,268,112,656,416,832],
  [69,146,140,328,112,672],
  [131,388,56,584,208,672],
  [13,274,84,168,800,448],
  [25,522,548,208,352,896],
  [137,146,292,776,112,448],
  [131,50,84,644,104,392],
  [518,44,88,400,672,832],
  [25,162,388,200,336,800],
  [134,772,56,200,336,416],
  [273,546,324,776,176,704],
  [49,274,580,776,672,448],
  [266,532,104,400,672,832],
  [14,532,296,336,224,896]]

private def reps6p2 : List (List ℕ) := [
  [25,162,388,296,336,704],
  [134,276,296,648,112,448],
  [14,530,292,152,224,832],
  [518,276,88,168,800,448],
  [137,146,292,776,336,224],
  [131,268,168,208,784,352],
  [259,532,776,112,416,704],
  [145,98,196,328,784,416],
  [259,268,104,176,784,448],
  [131,532,392,304,224,832],
  [19,292,776,592,672,448],
  [131,268,176,336,800,704],
  [134,276,168,776,208,352],
  [266,772,536,112,416,704],
  [131,292,648,784,608,448],
  [274,164,648,592,800,448],
  [26,292,584,784,672,448],
  [134,536,296,400,224,832],
  [515,292,584,784,672,448],
  [81,194,324,392,304,672],
  [25,266,292,400,224,832],
  [134,532,104,392,176,704],
  [7,392,176,336,800,704],
  [522,388,152,336,224,800]]

private def reps6p3 : List (List ℕ) := [
  [70,392,176,784,352,704],
  [14,392,176,336,800,704],
  [138,388,536,304,224,832],
  [146,388,776,560,352,704],
  [133,146,76,648,112,416],
  [145,274,292,392,224,832],
  [70,388,88,168,656,608],
  [262,392,176,336,800,704],
  [524,148,392,336,224,800],
  [76,392,176,784,352,704],
  [98,44,84,152,672,448],
  [266,388,168,208,784,352],
  [49,146,164,200,592,352],
  [50,84,152,104,672,448],
  [196,88,776,400,352,672],
  [140,276,328,176,800,704],
  [532,56,584,336,224,800],
  [56,584,208,784,352,672],
  [69,138,292,88,560,960],
  [35,518,76,280,656,480],
  [35,76,548,280,656,480],
  [67,42,52,644,280,480],
  [67,44,644,280,560,480],
  [69,162,44,280,560,960]]

private def reps6p4 : List (List ℕ) := [
  [67,164,280,104,560,960],
  [73,146,292,552,112,960],
  [35,74,52,580,152,480],
  [35,518,76,56,656,480],
  [19,521,262,548,392,240],
  [69,162,44,280,112,960],
  [37,146,84,56,584,480],
  [49,22,578,268,536,480],
  [35,44,580,280,560,480],
  [69,138,276,552,112,960],
  [35,70,524,152,784,480],
  [37,70,152,552,784,480],
  [37,82,268,56,656,480],
  [25,70,522,644,296,240],
  [515,38,148,280,584,480],
  [35,74,148,548,280,480],
  [67,138,28,100,304,960],
  [35,578,44,84,152,480],
  [69,138,148,296,112,960],
  [7,74,148,296,112,960],
  [35,74,84,548,152,480],
  [7,521,546,84,152,480],
  [67,14,84,168,304,960],
  [515,38,84,152,552,480]]

private def reps6p5 : List (List ℕ) := [
  [38,578,148,280,552,480],
  [13,98,148,296,560,960],
  [37,82,148,280,552,480],
  [73,98,164,280,560,960],
  [37,98,140,280,560,960],
  [19,44,580,152,784,480],
  [137,98,292,88,560,960],
  [37,82,524,152,784,480],
  [35,84,152,552,784,480],
  [97,14,50,148,296,960],
  [69,162,44,88,304,960],
  [69,162,28,104,304,960],
  [97,162,44,84,280,960],
  [73,162,292,152,112,960],
  [37,162,76,280,112,960],
  [13,162,84,104,304,960],
  [35,76,148,296,112,960],
  [162,76,276,552,112,960],
  [25,82,164,296,560,960],
  [41,74,148,280,560,480],
  [25,42,140,276,592,480],
  [19,100,152,296,560,960],
  [37,74,148,296,560,960],
  [73,146,100,296,560,960]]

private def reps6p6 : List (List ℕ) := [
  [21,38,152,584,784,480],
  [517,42,84,280,656,480],
  [7,84,152,552,784,480],
  [35,52,152,584,784,480],
  [7,42,164,88,304,960],
  [69,98,44,152,304,960],
  [13,82,100,168,304,960],
  [73,146,100,168,304,960],
  [37,70,152,104,304,960],
  [37,74,148,296,112,960],
  [70,292,152,104,560,960],
  [35,70,44,152,304,960],
  [38,530,148,280,584,480],
  [35,74,148,548,56,480],
  [131,70,28,104,304,960],
  [69,266,148,168,112,960],
  [67,518,44,152,560,480],
  [35,76,548,152,592,480],
  [67,52,152,552,784,480],
  [19,44,772,584,392,240],
  [133,98,44,88,304,960],
  [67,164,152,104,304,960],
  [37,138,84,104,304,960],
  [35,22,524,88,656,480]]

private def reps6p7 : List (List ℕ) := [
  [35,524,52,88,656,480],
  [7,52,88,552,656,480],
  [70,52,152,552,784,480],
  [67,44,276,776,560,480],
  [35,14,84,168,304,960],
  [37,74,84,168,304,960],
  [37,98,76,152,304,960],
  [37,98,140,88,304,960],
  [13,98,84,168,304,960],
  [98,76,148,296,560,960],
  [73,98,164,152,304,960],
  [19,38,524,88,656,480],
  [7,522,52,88,656,480],
  [518,42,84,280,656,480],
  [37,50,524,88,656,480],
  [21,38,88,552,656,480],
  [38,84,152,552,784,480],
  [21,98,44,152,304,960],
  [25,82,164,104,304,960],
  [49,82,164,280,104,960],
  [19,100,88,168,304,960],
  [82,164,280,104,560,960],
  [25,42,524,84,656,480],
  [11,524,52,152,592,480]]

private def reps6p8 : List (List ℕ) := [
  [42,524,84,280,656,480],
  [35,52,88,552,656,480],
  [515,21,82,44,536,480],
  [67,38,28,104,176,960],
  [49,22,546,76,536,480],
  [69,162,44,152,112,960],
  [35,70,44,152,112,960],
  [7,42,100,88,176,960],
  [38,74,148,296,112,960],
  [37,74,148,168,112,960],
  [70,164,152,104,304,960],
  [35,518,44,88,560,480],
  [7,25,74,100,176,960],
  [67,134,28,104,176,960],
  [515,38,84,56,584,480],
  [38,578,76,152,560,480],
  [19,521,262,532,296,240],
  [35,518,76,56,592,480],
  [81,22,42,548,536,480],
  [161,14,50,84,104,960],
  [19,44,580,88,560,480],
  [146,44,580,88,560,480],
  [35,44,84,584,560,480],
  [21,50,140,280,592,480]]

private def reps6p9 : List (List ℕ) := [
  [41,50,84,280,656,480],
  [517,26,76,296,648,240],
  [19,52,152,584,784,480],
  [21,50,100,152,296,960],
  [11,50,524,84,152,480],
  [11,50,76,532,152,480],
  [11,530,44,84,152,480],
  [22,100,152,296,560,960],
  [25,42,76,148,560,480],
  [25,82,100,168,304,960],
  [42,76,148,280,560,480],
  [37,50,84,152,552,480],
  [25,274,292,552,328,240],
  [522,28,548,328,240,896],
  [97,14,50,84,168,960],
  [49,22,42,76,592,480],
  [35,70,44,88,176,960],
  [35,14,84,104,176,960],
  [37,98,140,88,176,960],
  [98,76,148,168,304,960],
  [35,70,28,104,176,960],
  [35,74,84,548,56,480],
  [7,521,530,52,88,480],
  [38,530,84,152,552,480]]

private def reps6p10 : List (List ℕ) := [
  [14,82,100,168,304,960],
  [19,38,28,104,176,960],
  [21,98,44,88,176,960],
  [49,82,28,100,168,960],
  [82,28,100,168,304,960],
  [25,42,76,52,592,480],
  [42,76,52,152,592,480],
  [21,50,100,88,168,960],
  [11,50,44,532,88,480],
  [22,100,88,168,304,960],
  [69,98,44,88,176,960],
  [25,14,530,52,584,480],
  [14,530,52,152,584,480],
  [26,44,84,648,560,480],
  [44,84,280,648,560,480],
  [515,21,50,44,536,480],
  [38,530,84,56,584,480],
  [515,21,274,268,536,240],
  [41,98,164,88,304,960],
  [21,50,524,88,656,480],
  [19,52,88,552,656,480],
  [50,84,152,552,784,480],
  [11,28,772,552,328,240],
  [26,44,772,584,392,240]]

private def reps6p11 : List (List ℕ) := [
  [11,261,770,524,280,240],
  [25,14,530,52,552,480],
  [14,530,52,88,552,480],
  [522,28,548,296,240,784],
  [28,548,296,584,240,784],
  [49,22,42,548,536,480],
  [517,26,386,172,720,352],
  [13,518,82,308,456,672],
  [515,385,86,268,616,176],
  [21,14,194,356,408,552],
  [131,266,52,580,664,480],
  [7,265,538,356,176,704],
  [11,261,82,164,312,960],
  [7,521,50,340,424,704],
  [11,162,28,324,616,912],
  [25,38,74,388,680,848],
  [25,262,42,196,840,432],
  [25,42,84,388,712,816],
  [21,70,138,420,344,552],
  [7,81,522,306,204,672],
  [259,26,44,196,840,432],
  [19,42,76,388,664,864],
  [521,50,76,644,408,864],
  [25,38,642,396,580,240]]

private def reps6p12 : List (List ℕ) := [
  [25,70,546,300,644,464],
  [11,21,194,44,600,928],
  [41,70,26,148,904,624],
  [25,14,50,196,616,912],
  [515,13,98,532,420,344],
  [21,518,42,356,408,584],
  [25,98,44,148,712,816],
  [21,518,42,396,584,368],
  [11,21,194,44,840,688],
  [11,50,28,196,616,912],
  [41,70,26,148,712,816],
  [35,26,140,84,616,912],
  [517,97,14,530,180,840],
  [67,522,28,548,232,848],
  [11,133,98,28,424,720],
  [41,134,26,84,456,688],
  [522,194,28,548,360,912],
  [133,266,52,580,664,480],
  [133,26,546,322,780,240],
  [131,28,548,324,712,432],
  [261,14,50,196,344,928],
  [13,22,98,388,680,848],
  [7,25,98,642,556,464],
  [131,14,52,580,664,480]]

private def reps6p13 : List (List ℕ) := [
  [11,22,100,644,808,464],
  [7,266,52,580,664,480],
  [13,26,100,644,808,464],
  [13,262,50,196,344,928],
  [21,42,76,388,664,864],
  [11,134,52,580,664,480],
  [11,28,100,644,808,464],
  [261,26,44,196,840,432],
  [13,22,98,642,804,216],
  [134,266,52,580,664,480],
  [11,529,38,284,580,480],
  [19,133,42,76,904,240],
  [19,37,74,140,792,736],
  [11,50,140,84,616,912],
  [25,38,138,84,616,912],
  [11,50,76,148,792,736],
  [13,42,82,532,356,408],
  [7,521,274,706,60,800],
  [13,22,578,228,344,552],
  [7,521,90,290,676,784],
  [19,133,42,76,408,736],
  [14,530,180,324,712,800],
  [11,37,82,28,616,912],
  [11,69,50,28,232,848]]

private def reps6p14 : List (List ℕ) := [
  [11,37,82,28,712,816],
  [7,521,26,340,548,424],
  [515,13,22,356,408,552],
  [25,14,50,100,680,848],
  [517,14,530,180,280,712],
  [11,50,28,100,680,848],
  [7,25,522,306,204,548],
  [7,521,26,332,548,432],
  [14,50,532,356,408,584],
  [13,22,42,196,600,928],
  [7,577,522,50,92,480],
  [11,517,530,98,452,312],
  [11,21,134,100,184,960],
  [11,21,38,196,600,928],
  [11,22,44,196,600,928],
  [21,38,74,140,568,960],
  [11,21,38,194,332,688],
  [133,22,42,76,408,736],
  [7,577,522,50,212,360],
  [11,21,134,100,424,720],
  [13,134,26,100,424,720],
  [13,22,42,196,840,688],
  [21,38,74,140,808,720],
  [7,26,44,196,840,688]]

private def reps6p15 : List (List ℕ) := [
  [22,42,76,388,664,864],
  [11,21,38,194,836,184],
  [133,22,42,76,904,240],
  [21,38,74,140,792,736],
  [11,22,44,196,840,688],
  [13,26,52,196,616,912],
  [21,134,42,76,904,240],
  [37,26,140,84,616,912],
  [517,14,530,98,180,840],
  [69,522,28,548,232,848],
  [21,134,42,76,408,736],
  [11,134,28,100,424,720],
  [262,26,44,196,840,432],
  [522,28,548,196,360,912],
  [25,42,76,148,904,624],
  [13,22,578,548,452,120],
  [13,38,530,404,580,360],
  [11,517,38,530,284,480],
  [13,38,26,84,616,912],
  [11,517,38,530,452,312],
  [19,13,70,42,180,840],
  [11,21,70,44,456,624],
  [13,70,26,52,232,848],
  [11,21,38,76,664,864]]

private def reps6p16 : List (List ℕ) := [
  [13,38,26,84,712,816],
  [7,522,28,548,360,912],
  [38,26,140,84,616,912],
  [13,22,522,548,452,312],
  [7,769,522,274,226,156],
  [11,21,70,44,216,864],
  [70,522,28,548,232,848],
  [7,521,26,300,532,464],
  [7,521,58,770,268,708],
  [14,530,148,612,344,648],
  [13,134,52,580,664,480],
  [7,266,50,578,660,232],
  [7,26,546,322,780,240],
  [7,28,548,324,712,432],
  [134,28,548,324,712,432],
  [14,530,290,194,836,184],
  [83,521,262,612,456,176],
  [515,69,202,420,56,848],
  [35,577,326,28,808,240],
  [67,518,394,212,56,864],
  [7,521,209,610,396,304],
  [69,390,26,546,712,368],
  [7,521,209,674,396,304],
  [7,73,778,50,340,736]]

private def reps6p17 : List (List ℕ) := [
  [7,25,394,98,676,848],
  [7,73,50,450,596,808],
  [515,22,202,836,552,432],
  [67,13,774,50,344,736],
  [11,22,418,652,100,848],
  [7,393,49,74,786,612],
  [35,69,26,706,556,368],
  [67,14,786,52,452,616],
  [35,517,26,450,172,816],
  [515,21,329,306,900,552],
  [7,521,202,530,836,432],
  [19,13,38,394,708,816],
  [11,37,22,354,900,568],
  [515,14,210,532,420,840],
  [7,169,529,522,402,836],
  [11,37,22,354,780,688],
  [11,529,518,306,156,840],
  [518,106,274,452,776,688],
  [515,149,265,450,772,680],
  [7,521,49,674,300,464],
  [515,37,25,278,808,240],
  [7,73,49,554,228,848],
  [11,21,97,326,808,720],
  [7,521,49,706,340,424]]

private def reps6p18 : List (List ℕ) := [
  [35,14,530,450,676,312],
  [7,521,273,225,834,156],
  [7,521,273,225,658,396],
  [7,521,273,58,396,596],
  [261,153,46,642,596,480],
  [515,13,113,154,452,808],
  [7,521,225,298,156,836]]

private def reps6 := reps6p0 ++ (reps6p1 ++ (reps6p2 ++ (reps6p3 ++ (reps6p4 ++ (reps6p5 ++ (reps6p6 ++ (reps6p7 ++ (reps6p8 ++ (reps6p9 ++ (reps6p10 ++ (reps6p11 ++ (reps6p12 ++ (reps6p13 ++ (reps6p14 ++ (reps6p15 ++ (reps6p16 ++ (reps6p17 ++ (reps6p18))))))))))))))))))

private def reps7p0 : List (List ℕ) := [
  [259,522,76,52,400,672,832],
  [67,262,644,88,168,304,448],
  [259,518,28,296,592,224,896],
  [7,266,580,56,656,800,448],
  [259,14,532,648,112,416,832],
  [259,14,52,584,656,800,448],
  [261,138,148,552,592,352,896],
  [259,522,28,100,656,416,832],
  [7,265,530,140,176,352,704],
  [11,769,134,532,168,208,352],
  [7,521,82,292,280,672,448],
  [259,518,28,296,592,672,448],
  [261,138,532,776,176,608,448],
  [133,266,532,648,112,416,832],
  [67,386,324,644,88,168,304],
  [13,146,292,648,784,608,448],
  [131,28,292,648,784,608,448],
  [259,522,28,100,400,672,832],
  [133,266,276,648,560,224,832],
  [133,266,52,648,592,800,448],
  [515,28,292,584,784,672,448],
  [385,38,138,276,536,224,832],
  [133,770,268,56,592,672,448],
  [193,14,530,100,392,336,672],
  [133,770,268,536,176,352,704],
  [69,386,524,152,336,224,800],
  [385,642,28,164,328,784,608],
  [73,386,644,280,560,224,832],
  [131,274,524,148,296,224,832],
  [515,134,276,168,776,208,352],
  [133,266,548,536,208,416,832],
  [133,266,524,176,592,800,448],
  [7,522,388,152,336,224,800],
  [133,266,532,648,304,224,832],
  [133,386,580,56,328,656,800],
  [13,386,148,776,560,352,704],
  [517,522,276,392,112,672,832],
  [133,770,324,56,584,400,672],
  [73,386,644,776,304,208,608],
  [67,140,772,280,208,352,672],
  [67,266,276,644,168,112,448],
  [67,140,580,296,176,784,448],
  [73,146,324,552,784,416,704],
  [67,388,152,552,784,352,704],
  [259,196,88,776,400,352,672],
  [137,530,548,776,336,416,704],
  [73,146,772,296,592,672,448],
  [7,138,388,536,304,224,832]]

private def reps7p1 : List (List ℕ) := [
  [67,262,644,56,200,336,416],
  [13,146,388,776,560,352,704],
  [259,14,532,296,336,224,896],
  [261,522,532,392,112,672,832],
  [7,322,772,56,584,400,672],
  [517,194,324,88,168,304,896],
  [97,162,28,292,200,400,832],
  [25,98,164,392,304,208,832],
  [133,262,536,296,400,224,832],
  [13,530,548,776,336,416,704],
  [515,162,28,292,200,400,832],
  [517,74,148,392,336,224,800],
  [7,196,88,776,400,352,672],
  [67,524,148,392,336,224,800],
  [37,386,196,296,584,176,336],
  [69,42,292,392,336,656,224],
  [67,140,776,304,592,672,448],
  [515,140,776,304,592,672,448],
  [259,134,532,104,392,176,704],
  [517,50,84,152,104,672,448],
  [19,548,104,648,176,592,448],
  [261,386,140,536,304,224,832],
  [137,530,772,552,400,352,704],
  [290,76,164,392,336,656,608],
  [98,140,548,328,208,784,416],
  [26,44,644,200,176,592,352],
  [262,196,88,776,400,352,672],
  [70,770,148,104,648,336,416],
  [38,578,140,328,304,656,224],
  [38,770,196,168,584,112,400],
  [262,28,548,296,648,112,784],
  [259,14,532,392,112,672,832],
  [259,642,28,100,552,400,832],
  [67,266,276,644,104,176,448],
  [515,162,28,196,328,400,800],
  [515,162,28,292,328,400,704],
  [515,261,146,164,200,776,112],
  [7,521,82,276,296,672,448],
  [385,14,530,644,296,336,224],
  [133,770,268,152,560,352,704],
  [133,770,28,296,656,608,448],
  [259,546,28,324,584,656,416],
  [133,266,532,552,208,416,832],
  [133,386,324,56,584,656,800],
  [13,386,532,648,304,224,832],
  [259,134,772,56,200,336,416],
  [131,22,524,296,400,224,832],
  [259,70,388,88,168,656,608]]

private def reps7p2 : List (List ℕ) := [
  [259,70,524,56,400,672,832],
  [133,266,52,584,656,800,448],
  [133,386,772,56,328,592,672],
  [13,146,292,776,592,672,448],
  [137,82,324,552,784,416,704],
  [67,642,28,292,328,400,224],
  [259,522,84,164,280,800,448],
  [261,522,580,56,656,800,448],
  [73,322,644,392,176,592,800],
  [37,386,580,152,296,336,224],
  [69,194,388,280,584,176,800],
  [35,322,140,548,88,656,224],
  [13,262,392,176,336,800,704],
  [7,26,292,584,784,672,448],
  [133,138,276,776,560,352,704],
  [13,70,392,176,784,352,704],
  [131,268,532,168,336,800,704],
  [7,84,168,776,400,352,704],
  [67,138,276,580,296,176,448],
  [35,100,152,776,336,416,704],
  [259,268,200,112,656,416,832],
  [131,70,388,88,168,656,608],
  [193,14,530,100,328,400,672],
  [133,770,524,280,176,352,704],
  [193,14,146,292,392,112,832],
  [133,266,532,168,336,800,704],
  [133,386,524,56,336,800,704],
  [13,386,532,168,336,800,704],
  [67,262,644,88,168,400,352],
  [131,518,268,168,208,784,352],
  [193,518,26,100,328,400,672],
  [133,770,324,152,296,560,704],
  [133,386,524,280,560,352,704],
  [133,386,28,552,784,352,704],
  [73,194,388,536,304,672,832],
  [67,642,268,84,168,400,352],
  [517,522,52,328,400,800,704],
  [97,162,140,276,296,208,832],
  [261,194,84,168,776,400,352],
  [193,14,146,276,104,416,832],
  [49,38,74,140,592,400,224],
  [133,386,524,280,560,224,832],
  [193,70,138,276,296,176,832],
  [134,266,532,168,336,800,704],
  [14,146,388,776,560,352,704],
  [70,642,772,88,168,400,352],
  [14,146,292,776,592,672,448],
  [194,268,84,552,656,416,832]]

private def reps7p3 : List (List ℕ) := [
  [517,770,324,56,392,592,672],
  [517,770,28,296,592,672,448],
  [73,386,644,280,592,224,800],
  [49,14,146,164,200,592,352],
  [13,98,324,392,304,208,672],
  [137,530,772,584,304,672,448],
  [97,290,76,148,392,336,672],
  [49,14,98,164,200,592,400],
  [70,140,776,304,592,672,448],
  [50,140,292,328,592,400,224],
  [137,522,772,304,592,672,448],
  [518,148,296,584,784,672,448],
  [38,578,644,152,296,336,224],
  [98,770,44,84,152,672,448],
  [193,578,388,88,296,784,672],
  [73,322,644,152,784,608,416],
  [521,530,644,296,400,224,832],
  [521,386,644,280,560,224,832],
  [21,194,292,88,168,656,608],
  [73,194,388,776,304,592,672],
  [73,146,324,648,784,608,416],
  [98,140,772,296,176,336,704],
  [38,578,140,296,336,656,224],
  [37,194,388,88,168,304,832],
  [194,76,388,776,304,592,672],
  [70,644,280,168,592,800,448],
  [133,386,268,536,304,224,832],
  [517,386,268,168,208,784,352],
  [518,266,388,168,208,784,352],
  [81,146,292,280,168,608,448],
  [259,138,148,772,296,336,224],
  [67,388,152,584,784,352,672],
  [259,140,276,328,176,800,704],
  [515,644,280,168,592,800,448],
  [137,530,644,776,304,608,448],
  [261,322,196,88,168,304,896],
  [35,76,392,176,336,800,704],
  [11,548,200,112,656,416,832],
  [70,388,152,584,784,352,672],
  [194,76,276,776,656,608,416],
  [82,148,292,280,104,672,448],
  [133,386,276,168,776,208,352],
  [98,524,164,392,304,208,832],
  [521,642,772,152,304,608,448],
  [137,642,772,536,304,608,448],
  [642,268,532,584,176,800,448],
  [259,100,392,176,336,800,704],
  [42,580,392,208,784,352,672]]

private def reps7p4 : List (List ℕ) := [
  [529,194,580,776,400,352,672],
  [97,162,140,548,88,656,448],
  [7,56,584,208,784,352,672],
  [134,532,56,584,336,224,800],
  [38,76,392,176,336,800,704],
  [134,56,200,592,400,352,672],
  [22,104,648,176,592,800,448],
  [26,84,164,296,200,656,608],
  [266,292,200,112,400,672,832],
  [97,290,388,280,168,208,832],
  [69,194,388,88,168,656,608],
  [276,548,104,648,176,592,448],
  [276,104,648,176,592,800,448],
  [290,268,164,200,112,400,832],
  [386,140,276,328,176,800,704],
  [52,388,88,296,656,224,832],
  [56,584,392,208,784,352,672],
  [67,545,138,276,580,56,480],
  [289,70,138,532,104,176,960],
  [35,73,134,84,296,560,960],
  [67,138,148,100,296,560,960],
  [7,73,146,292,552,112,960],
  [67,162,76,148,296,560,960],
  [97,70,138,276,552,176,960],
  [145,70,50,292,88,552,960],
  [145,22,74,292,552,112,960],
  [81,290,140,100,536,176,960],
  [35,133,274,76,552,112,960],
  [67,134,548,280,104,176,960],
  [67,162,140,276,552,112,960],
  [19,69,162,52,280,552,960],
  [67,50,84,164,280,552,960],
  [67,22,164,280,552,112,960],
  [81,134,50,100,280,552,960],
  [69,146,164,280,552,112,960],
  [67,290,76,148,552,112,960],
  [35,69,138,276,104,560,960],
  [67,162,140,276,104,560,960],
  [259,98,76,148,168,560,960],
  [19,545,70,292,280,648,240],
  [145,38,770,84,56,584,480],
  [145,262,50,100,88,552,960],
  [69,274,164,152,552,112,960],
  [67,545,42,52,644,280,480],
  [137,38,74,84,56,784,480],
  [67,26,44,148,776,560,480],
  [35,76,148,56,776,592,480],
  [81,22,138,292,104,560,960]]

private def reps7p5 : List (List ℕ) := [
  [69,146,164,88,296,560,960],
  [41,134,74,52,280,592,480],
  [11,545,82,140,532,280,480],
  [67,22,164,280,104,560,960],
  [73,146,28,292,552,112,960],
  [37,146,268,84,56,584,480],
  [37,14,82,532,280,648,480],
  [35,44,84,280,648,560,480],
  [161,38,74,276,552,112,960],
  [69,290,164,152,104,560,960],
  [81,134,50,100,152,296,960],
  [81,22,138,292,104,176,960],
  [41,134,74,52,152,592,480],
  [67,162,76,148,296,112,960],
  [19,69,162,52,280,104,960],
  [11,545,82,140,532,56,480],
  [35,133,74,84,168,304,960],
  [515,37,146,84,56,584,480],
  [49,70,546,148,88,648,480],
  [19,545,134,292,280,648,240],
  [37,14,146,84,56,584,480],
  [19,70,42,28,548,328,240],
  [37,14,82,532,56,648,480],
  [35,26,44,84,648,560,480],
  [7,25,522,322,268,548,240],
  [145,38,530,84,56,584,480],
  [19,545,578,140,276,296,240],
  [19,545,70,276,296,648,240],
  [97,134,74,276,552,176,960],
  [19,37,70,152,552,784,480],
  [35,70,52,152,584,784,480],
  [515,37,146,76,56,784,480],
  [35,69,134,280,104,560,960],
  [67,134,100,280,168,560,960],
  [35,69,146,268,104,560,960],
  [67,546,140,276,104,176,960],
  [81,134,50,292,536,104,960],
  [69,146,292,536,168,112,960],
  [521,81,38,26,268,656,480],
  [35,74,524,148,56,784,480],
  [35,74,148,548,56,784,480],
  [67,274,140,100,552,176,960],
  [35,69,138,548,280,112,960],
  [259,70,164,152,104,560,960],
  [145,70,50,292,536,104,960],
  [145,38,74,276,552,112,960],
  [81,274,140,100,552,176,960],
  [35,577,70,148,280,552,480]]

private def reps7p6 : List (List ℕ) := [
  [289,134,74,84,168,560,960],
  [131,274,44,580,88,560,480],
  [41,74,274,140,52,592,480],
  [41,522,82,268,52,656,480],
  [261,161,14,642,532,120,448],
  [73,22,546,44,536,392,240],
  [97,262,74,148,168,560,960],
  [7,137,98,292,88,560,960],
  [67,138,84,164,296,560,960],
  [35,69,74,148,296,560,960],
  [7,73,98,292,152,560,960],
  [97,134,74,276,168,560,960],
  [7,73,146,100,296,560,960],
  [67,290,76,148,168,560,960],
  [19,162,76,276,552,112,960],
  [41,70,138,276,88,560,480],
  [515,25,42,140,276,592,480],
  [81,70,50,164,280,552,960],
  [19,70,164,280,552,112,960],
  [49,70,546,148,280,584,480],
  [515,37,82,148,280,552,480],
  [35,69,74,148,168,304,960],
  [7,73,98,164,152,304,960],
  [35,69,134,88,168,304,960],
  [7,73,162,292,152,112,960],
  [97,134,74,276,296,176,960],
  [35,133,82,76,168,304,960],
  [7,73,146,100,168,304,960],
  [19,290,140,84,104,560,960],
  [41,134,74,84,280,560,480],
  [11,529,546,76,148,280,480],
  [67,22,100,152,296,560,960],
  [25,42,578,140,276,560,480],
  [515,42,76,148,280,560,480],
  [19,290,76,148,168,112,960],
  [41,70,138,148,88,560,480],
  [67,290,76,148,168,112,960],
  [19,69,98,52,152,296,960],
  [11,529,546,76,148,56,480],
  [515,25,42,76,148,560,480],
  [74,546,140,276,56,592,480],
  [7,25,82,164,296,560,960],
  [81,38,74,148,296,560,960],
  [81,22,74,164,296,560,960],
  [81,14,98,148,296,560,960],
  [81,146,76,164,296,560,960],
  [81,162,76,148,296,560,960],
  [49,70,146,292,88,552,960]]

private def reps7p7 : List (List ℕ) := [
  [19,98,76,148,296,560,960],
  [19,70,164,88,296,560,960],
  [19,70,164,280,104,560,960],
  [19,37,74,148,296,560,960],
  [67,146,28,100,296,560,960],
  [81,22,138,100,296,560,960],
  [69,146,292,88,168,560,960],
  [49,134,82,292,536,104,960],
  [19,98,140,84,296,560,960],
  [19,134,100,88,296,560,960],
  [7,82,164,280,104,560,960],
  [69,82,164,152,296,560,960],
  [19,97,162,76,52,280,960],
  [81,134,50,292,152,104,960],
  [19,37,74,148,296,112,960],
  [81,22,138,100,296,176,960],
  [7,49,82,164,280,104,960],
  [81,70,50,164,152,296,960],
  [19,162,76,148,296,112,960],
  [19,70,164,152,296,112,960],
  [70,146,292,536,168,112,960],
  [67,146,76,164,296,112,960],
  [35,69,138,276,104,176,960],
  [35,73,262,148,168,112,960],
  [67,134,292,280,104,176,960],
  [81,38,138,276,104,560,960],
  [69,146,164,280,104,560,960],
  [41,134,50,84,280,584,480],
  [11,545,82,524,148,280,480],
  [67,22,164,88,296,560,960],
  [49,38,578,148,280,552,480],
  [81,134,50,100,280,168,960],
  [81,38,138,276,104,176,960],
  [41,134,50,84,152,584,480],
  [19,69,162,52,88,296,960],
  [11,545,82,524,148,56,480],
  [515,37,50,84,152,552,480],
  [19,545,134,276,296,648,240],
  [19,545,642,140,276,296,240],
  [35,529,578,140,52,88,480],
  [35,69,274,140,104,176,960],
  [67,162,268,148,104,304,960],
  [67,545,42,52,580,152,480],
  [19,162,84,548,280,104,960],
  [41,74,274,140,84,560,480],
  [11,529,50,140,276,584,480],
  [81,22,98,164,280,552,960],
  [41,74,50,140,276,592,480]]

private def reps7p8 : List (List ℕ) := [
  [19,98,84,164,280,552,960],
  [81,290,148,100,536,168,960],
  [145,22,98,292,88,552,960],
  [145,38,74,84,296,560,960],
  [145,22,74,100,296,560,960],
  [145,14,82,100,296,560,960],
  [81,290,76,148,168,560,960],
  [11,82,28,164,296,560,960],
  [37,14,82,148,280,552,480],
  [13,82,164,280,104,560,960],
  [37,82,76,148,280,552,480],
  [69,82,164,280,104,560,960],
  [25,42,82,140,292,560,960],
  [11,530,52,580,152,776,480],
  [25,74,148,292,552,112,960],
  [97,290,76,148,168,560,960],
  [81,38,530,148,280,552,480],
  [161,14,82,100,296,560,960],
  [145,38,266,84,104,560,960],
  [69,274,164,152,104,560,960],
  [131,82,28,100,296,560,960],
  [261,82,164,152,104,560,960],
  [131,22,100,88,296,560,960],
  [67,84,164,152,296,560,960],
  [69,22,42,548,536,392,240],
  [81,22,98,164,152,296,960],
  [19,98,84,164,152,296,960],
  [81,22,162,292,152,104,960],
  [41,74,146,140,52,592,480],
  [19,37,98,148,88,296,960],
  [74,50,44,148,776,592,480],
  [11,49,82,140,532,552,480],
  [19,37,70,88,168,304,960],
  [67,21,26,100,168,304,960],
  [81,38,138,148,104,304,960],
  [67,37,26,84,168,304,960],
  [81,22,138,164,104,304,960],
  [7,25,82,100,168,304,960],
  [81,14,146,100,168,304,960],
  [49,70,146,164,88,296,960],
  [19,98,76,148,168,304,960],
  [70,146,164,88,296,560,960],
  [97,134,74,84,168,304,960],
  [73,22,42,164,280,560,960],
  [73,146,28,100,296,560,960],
  [25,162,76,276,552,112,960],
  [25,138,84,292,104,560,960],
  [13,146,100,88,296,560,960]]

private def reps7p9 : List (List ℕ) := [
  [11,84,164,280,104,560,960],
  [11,49,82,28,164,296,960],
  [73,42,82,28,164,304,960],
  [73,22,42,164,280,112,960],
  [73,146,28,100,168,304,960],
  [25,42,146,76,292,112,960],
  [11,50,84,164,280,104,960],
  [11,82,28,164,104,304,960],
  [26,162,76,276,552,112,960],
  [25,74,148,292,168,112,960],
  [13,82,164,152,104,304,960],
  [74,148,292,536,168,112,960],
  [67,22,100,88,168,304,960],
  [81,70,50,164,280,104,960],
  [19,97,290,140,52,88,960],
  [67,146,28,164,296,112,960],
  [81,262,50,164,152,104,960],
  [69,146,292,280,168,112,960],
  [19,133,98,52,88,296,960],
  [67,50,84,164,152,296,960],
  [67,22,164,152,296,112,960],
  [35,69,74,148,296,112,960],
  [273,38,74,148,168,112,960],
  [273,70,50,164,152,104,960],
  [97,22,42,292,152,560,960],
  [81,162,28,100,296,560,960],
  [97,162,44,84,280,560,960],
  [81,162,292,152,104,560,960],
  [49,162,84,548,280,104,960],
  [37,162,84,280,104,560,960],
  [21,162,100,88,296,560,960],
  [35,84,292,152,104,560,960],
  [11,22,100,152,296,560,960],
  [13,82,100,152,296,560,960],
  [25,74,84,164,296,560,960],
  [25,98,76,148,296,560,960],
  [25,74,148,100,296,560,960],
  [25,14,82,164,296,560,960],
  [13,38,530,148,280,584,480],
  [41,38,74,148,280,560,480],
  [97,38,74,148,296,560,960],
  [69,162,292,152,104,560,960],
  [35,70,292,152,104,560,960],
  [515,21,82,44,280,656,480],
  [35,82,524,52,152,784,480],
  [19,74,148,548,56,784,480],
  [7,50,84,152,552,784,480],
  [37,50,84,152,584,784,480]]

private def reps7p10 : List (List ℕ) := [
  [97,38,74,148,168,304,960],
  [35,70,164,152,104,304,960],
  [7,41,98,164,88,304,960],
  [38,82,148,280,584,560,480],
  [67,28,548,296,648,240,784],
  [19,37,138,84,104,304,960],
  [67,146,28,100,168,304,960],
  [25,42,642,76,52,592,480],
  [515,42,76,52,152,592,480],
  [42,642,76,52,280,592,480],
  [11,577,50,44,532,152,480],
  [67,22,164,152,104,304,960],
  [69,14,50,532,152,552,480],
  [137,22,42,100,88,304,960],
  [35,44,84,152,584,560,480],
  [521,146,44,580,88,560,480],
  [11,52,580,88,552,656,480],
  [138,52,580,88,552,784,480],
  [67,522,28,548,296,240,784],
  [19,44,580,536,328,240,800],
  [19,37,74,84,168,304,960],
  [7,25,82,164,104,304,960],
  [81,38,74,148,168,304,960],
  [49,70,146,292,88,168,960],
  [19,70,164,152,104,304,960],
  [70,146,292,88,168,560,960],
  [19,13,42,100,152,304,960],
  [73,22,42,100,152,304,960],
  [25,42,82,76,164,304,960],
  [25,42,82,140,100,304,960],
  [11,82,28,100,168,304,960],
  [26,98,76,148,296,560,960],
  [25,14,82,164,104,304,960],
  [25,38,74,148,296,112,960],
  [11,22,100,88,168,304,960],
  [14,82,164,280,104,560,960],
  [25,98,76,148,168,304,960],
  [25,74,148,100,168,304,960],
  [74,84,164,152,296,560,960],
  [69,82,164,152,104,304,960],
  [81,22,74,100,168,304,960],
  [49,38,74,148,280,592,480],
  [49,518,42,84,280,656,480],
  [19,38,84,152,552,784,480],
  [515,261,26,76,552,392,240],
  [35,22,164,88,296,560,960],
  [37,98,84,152,296,560,960],
  [49,98,84,292,152,552,960]]

private def reps7p11 : List (List ℕ) := [
  [37,98,148,88,296,560,960],
  [21,98,164,88,296,560,960],
  [81,98,164,152,296,560,960],
  [25,522,82,44,276,656,480],
  [19,42,524,84,280,656,480],
  [11,50,524,84,280,656,480],
  [41,50,524,84,280,656,480],
  [37,50,84,152,552,784,480],
  [11,146,44,84,584,560,480],
  [21,38,74,580,280,552,240],
  [11,529,50,76,148,552,480],
  [26,546,76,644,296,240,784],
  [161,22,42,100,88,304,960],
  [25,146,44,84,584,560,480],
  [19,44,84,152,584,560,480],
  [146,44,84,280,584,560,480],
  [19,37,74,148,168,112,960],
  [19,97,162,76,52,152,960],
  [515,25,42,76,52,592,480],
  [74,546,140,84,56,656,480],
  [19,69,162,52,152,104,960],
  [11,545,82,76,532,56,480],
  [35,69,74,148,168,112,960],
  [21,41,14,82,548,536,480],
  [37,14,82,532,56,584,480],
  [11,49,82,28,164,104,960],
  [73,22,42,164,152,112,960],
  [35,26,44,84,584,560,480],
  [19,69,98,52,88,168,960],
  [11,530,52,580,88,552,480],
  [522,146,44,580,88,560,480],
  [42,84,644,152,584,560,480],
  [41,38,74,84,152,560,480],
  [25,14,82,100,168,304,960],
  [13,38,530,84,152,552,480],
  [515,261,22,42,76,776,240],
  [518,42,76,148,280,560,480],
  [97,22,42,164,88,304,960],
  [49,22,42,76,152,592,480],
  [35,22,100,88,168,304,960],
  [49,98,84,164,152,296,960],
  [37,98,148,88,168,304,960],
  [98,84,164,152,296,560,960],
  [35,82,28,100,168,304,960],
  [11,529,50,524,84,152,480],
  [49,22,98,164,88,296,960],
  [22,98,164,88,296,560,960],
  [49,38,530,84,152,552,480]]

private def reps7p12 : List (List ℕ) := [
  [7,522,50,76,148,280,480],
  [19,38,74,140,532,280,240],
  [259,14,530,292,644,120,832],
  [7,522,50,44,84,152,480],
  [37,14,50,84,152,552,480],
  [517,14,530,52,152,584,480],
  [515,22,42,268,580,536,240],
  [518,44,84,280,648,560,480],
  [518,266,28,324,552,240,896],
  [11,49,82,28,100,168,960],
  [19,13,42,100,88,176,960],
  [25,42,82,140,100,176,960],
  [26,98,76,148,168,304,960],
  [13,38,530,84,56,584,480],
  [518,42,76,52,152,592,480],
  [81,70,50,164,152,104,960],
  [11,545,50,44,532,88,480],
  [11,529,50,44,84,584,480],
  [521,273,262,26,44,240,800],
  [26,322,44,276,584,240,800],
  [35,261,274,44,776,560,480],
  [517,14,530,52,88,552,480],
  [37,14,50,532,88,552,480],
  [7,521,138,530,268,644,368],
  [14,530,52,580,280,552,480],
  [259,14,530,276,644,120,776],
  [262,28,548,296,584,240,784],
  [44,148,580,280,648,560,480],
  [7,521,26,770,268,532,240],
  [7,25,522,274,268,532,240],
  [14,530,52,772,280,552,480],
  [44,148,772,280,648,560,480],
  [21,769,14,194,356,408,552],
  [13,97,518,26,388,680,848],
  [41,518,82,28,388,712,816],
  [13,22,98,420,344,552,656],
  [11,145,98,268,52,600,928],
  [7,25,522,194,340,548,424],
  [515,21,14,194,356,408,552],
  [25,14,98,52,388,680,848],
  [517,14,530,98,180,280,712],
  [7,25,522,194,332,548,432],
  [37,14,82,532,452,312,648],
  [515,25,42,84,388,712,816],
  [259,521,194,28,548,360,912],
  [261,26,546,524,196,360,912],
  [13,273,262,98,642,564,456],
  [259,13,26,100,644,808,464]]

private def reps7p13 : List (List ℕ) := [
  [21,769,70,138,420,344,552],
  [11,49,146,268,100,600,928],
  [13,641,42,82,532,228,408],
  [13,545,74,146,532,452,312],
  [11,49,98,140,276,600,928],
  [259,25,98,44,148,456,816],
  [67,25,162,44,276,904,624],
  [25,42,322,148,100,712,816],
  [521,26,546,84,164,360,912],
  [11,81,162,28,292,616,912],
  [19,517,42,76,388,664,864],
  [25,518,42,84,388,712,816],
  [21,41,518,74,388,664,864],
  [13,529,38,578,386,212,808],
  [261,26,546,76,644,424,848],
  [515,21,42,76,388,664,864],
  [517,25,38,578,386,204,816],
  [259,522,28,548,196,360,912],
  [261,522,50,76,644,408,864],
  [11,517,50,76,388,664,864],
  [41,518,26,84,388,712,816],
  [11,21,50,76,388,664,864],
  [13,49,262,26,196,360,912],
  [13,81,38,26,388,712,816],
  [7,25,42,84,388,712,816],
  [25,14,50,100,388,680,848],
  [11,261,50,28,196,360,912],
  [11,37,82,28,388,712,816],
  [11,21,50,76,388,680,848],
  [259,13,26,52,196,360,912],
  [35,13,26,84,388,712,816],
  [13,49,22,74,386,356,664],
  [261,26,98,44,148,456,816],
  [69,26,162,44,276,904,624],
  [13,26,98,52,388,680,848],
  [11,50,28,100,388,680,848],
  [11,517,22,98,388,680,848],
  [7,521,50,770,340,424,704],
  [11,518,162,28,324,616,912],
  [11,517,161,102,530,408,832],
  [515,22,42,76,388,664,864],
  [19,518,42,76,388,664,864],
  [21,41,518,194,268,600,928],
  [21,193,518,42,268,600,928],
  [41,518,82,140,276,840,688],
  [521,262,50,76,644,408,864],
  [13,49,262,74,148,424,848],
  [13,81,38,138,276,840,688]]

private def reps7p14 : List (List ℕ) := [
  [515,21,70,138,420,344,552],
  [25,14,98,148,292,680,848],
  [35,25,74,140,276,808,720],
  [13,49,262,74,148,792,480],
  [25,262,98,44,148,456,816],
  [13,81,38,138,276,568,960],
  [25,70,162,44,276,904,624],
  [21,14,82,162,356,408,552],
  [25,42,146,76,292,904,624],
  [37,81,262,138,28,360,912],
  [19,69,14,546,420,344,648],
  [37,137,262,82,28,360,912],
  [19,69,14,546,404,360,648],
  [259,25,42,76,148,904,368],
  [11,49,98,28,388,680,848],
  [11,49,386,28,100,680,848],
  [137,26,98,52,324,808,720],
  [521,26,546,52,196,360,912],
  [49,262,522,76,644,408,864],
  [13,97,262,26,148,424,848],
  [13,193,38,26,276,840,688],
  [7,521,50,76,644,408,864],
  [73,14,50,276,164,664,864],
  [73,262,50,28,164,808,464],
  [73,134,50,28,292,680,848],
  [289,14,530,148,612,344,648],
  [11,37,82,140,276,568,960],
  [37,25,262,74,148,904,368],
  [37,25,70,138,276,840,688],
  [25,70,42,148,292,904,624],
  [37,25,262,74,148,424,848],
  [37,25,70,138,276,808,720],
  [11,37,82,140,276,840,688],
  [13,26,98,148,292,680,848],
  [259,37,26,140,84,360,912],
  [37,73,262,26,148,424,848],
  [35,69,26,268,148,680,848],
  [13,74,50,276,164,664,864],
  [35,261,26,140,84,360,912],
  [11,50,140,276,100,600,928],
  [13,49,134,74,274,596,424],
  [37,73,262,26,148,904,368],
  [11,261,50,140,84,360,912],
  [11,261,50,76,148,792,480],
  [25,262,42,84,164,456,816],
  [11,21,262,194,44,344,928],
  [11,21,38,386,76,664,864],
  [11,21,262,194,44,840,432]]

private def reps7p15 : List (List ℕ) := [
  [11,262,50,28,196,360,912],
  [11,21,38,386,76,680,848],
  [11,38,82,28,388,712,816],
  [41,70,26,140,276,840,688],
  [19,13,385,70,42,180,840],
  [259,38,26,140,84,360,912],
  [11,261,22,194,44,840,432],
  [35,70,26,268,148,680,848],
  [7,522,194,28,548,360,912],
  [35,262,26,140,84,360,912],
  [11,261,22,194,44,344,928],
  [41,262,26,76,148,904,368],
  [262,522,194,28,548,360,912],
  [21,41,14,82,164,664,864],
  [21,41,14,82,164,712,816],
  [7,25,98,44,148,712,816],
  [25,14,98,52,196,680,848],
  [13,161,70,26,52,616,912],
  [13,97,134,26,52,424,720],
  [13,161,70,26,52,808,720],
  [25,134,98,76,52,680,848],
  [521,70,50,28,548,232,848],
  [19,41,74,28,164,904,624],
  [11,49,82,44,196,664,864],
  [21,577,38,26,332,552,432],
  [11,49,194,44,84,664,864],
  [517,289,14,530,116,280,680],
  [7,25,522,98,300,532,464],
  [11,21,50,44,196,600,928],
  [69,26,546,44,532,840,432],
  [69,14,50,532,420,344,552],
  [13,529,22,522,290,612,408],
  [69,26,546,44,532,712,368],
  [26,546,44,532,324,712,432],
  [517,22,42,76,388,664,864],
  [11,21,38,194,770,588,432],
  [7,385,266,50,578,660,232],
  [11,21,262,100,644,808,464],
  [13,262,26,100,644,808,464],
  [261,522,28,548,196,360,912],
  [21,518,42,76,388,664,864],
  [261,14,274,98,642,564,456],
  [11,262,28,100,644,808,464],
  [19,261,38,74,140,312,960],
  [19,37,70,138,268,600,928],
  [11,38,82,140,276,568,960],
  [11,37,134,530,284,580,480],
  [11,529,38,642,156,580,480]]

private def reps7p16 : List (List ℕ) := [
  [11,529,70,546,284,644,480],
  [19,261,38,74,140,792,480],
  [21,41,262,74,140,792,480],
  [19,37,262,74,140,792,480],
  [11,262,50,76,148,792,480],
  [11,38,82,140,276,840,688],
  [67,21,521,58,642,548,452],
  [259,14,530,180,324,712,800],
  [19,261,38,74,140,808,464],
  [11,262,50,140,84,360,912],
  [25,38,74,140,276,808,720],
  [25,262,42,76,148,904,368],
  [14,530,386,180,324,712,800],
  [13,38,74,146,532,452,312],
  [517,14,530,180,324,712,800],
  [11,261,529,646,290,120,832],
  [11,21,50,140,100,600,928],
  [11,21,50,76,164,808,720],
  [515,13,42,82,532,356,408],
  [13,49,70,26,164,616,912],
  [11,69,50,28,164,616,912],
  [13,49,70,26,164,808,720],
  [11,69,50,28,164,808,720],
  [13,42,82,52,196,664,864],
  [13,529,518,42,82,180,840],
  [13,49,134,26,100,424,720],
  [11,133,50,28,100,424,720],
  [26,546,524,84,164,360,912],
  [25,42,82,140,100,840,688],
  [19,41,74,140,52,792,736],
  [11,37,134,82,28,232,912],
  [11,37,70,146,28,680,848],
  [11,133,38,82,28,232,912],
  [11,37,70,146,28,712,816],
  [11,21,38,82,140,616,912],
  [11,133,38,82,28,456,688],
  [11,37,134,82,28,456,688],
  [7,521,26,578,212,548,360],
  [11,37,70,146,28,904,624],
  [7,25,42,76,148,904,624],
  [11,70,50,28,164,808,720],
  [7,41,529,522,114,396,580],
  [7,521,42,530,396,580,368],
  [515,14,50,532,356,408,584],
  [11,134,50,28,100,424,720],
  [11,70,50,28,164,616,912],
  [25,22,42,76,164,904,624],
  [7,41,529,522,354,156,580]]

private def reps7p17 : List (List ℕ) := [
  [7,521,26,578,204,548,368],
  [14,50,642,532,228,408,584],
  [7,521,42,530,284,580,480],
  [14,82,546,532,452,312,648],
  [21,73,38,26,140,808,720],
  [21,41,134,26,76,904,240],
  [7,25,522,50,340,548,424],
  [259,517,14,530,180,280,712],
  [19,13,70,42,386,180,840],
  [261,38,26,140,84,360,912],
  [11,21,262,44,196,840,432],
  [13,262,26,52,196,360,912],
  [11,21,38,76,388,664,864],
  [13,38,26,84,388,712,816],
  [37,70,26,268,148,680,848],
  [7,522,28,548,196,360,912],
  [11,21,262,44,196,344,928],
  [37,262,26,140,84,360,912],
  [262,522,28,548,196,360,912],
  [7,521,26,546,300,532,464],
  [7,521,26,546,108,532,432],
  [7,521,26,546,332,532,432],
  [7,521,273,266,562,204,772],
  [131,14,530,148,612,344,648],
  [14,530,290,276,676,216,776],
  [11,21,38,530,524,452,312],
  [14,530,162,148,612,312,648],
  [11,165,769,706,532,408,352],
  [67,641,22,394,836,552,240],
  [131,265,22,802,652,100,464],
  [7,521,305,330,146,900,608],
  [67,641,518,394,228,56,848],
  [515,149,265,450,772,680,112],
  [7,137,26,418,660,100,840],
  [515,73,22,226,396,548,848],
  [515,13,177,390,98,532,840],
  [67,518,394,28,228,552,848],
  [7,137,26,418,780,100,720],
  [515,13,305,390,98,532,840],
  [19,133,14,418,836,664,104],
  [35,577,518,330,28,228,816],
  [35,577,385,198,28,680,368],
  [7,265,145,650,98,420,848],
  [131,13,273,774,98,424,720],
  [35,69,641,26,450,172,624],
  [19,133,74,418,44,836,664],
  [19,133,774,42,76,408,736],
  [7,521,449,90,290,676,784]]

private def reps7p18 : List (List ℕ) := [
  [7,521,449,154,290,676,784],
  [35,577,14,338,532,228,808],
  [7,73,26,354,780,52,720],
  [7,41,26,706,396,84,816],
  [7,521,26,706,340,548,424],
  [515,14,210,532,420,56,840],
  [7,521,305,26,706,396,548],
  [7,521,106,530,268,676,464],
  [7,521,401,170,530,268,708],
  [7,521,81,202,546,836,432],
  [11,69,145,38,594,652,480],
  [19,13,161,70,394,804,720],
  [11,69,145,38,450,652,624],
  [11,133,49,70,402,780,736],
  [11,69,145,38,594,900,232],
  [11,133,49,70,402,804,712],
  [131,69,25,38,586,900,240],
  [7,521,49,449,154,578,804],
  [19,69,545,522,226,60,848],
  [67,14,530,418,212,548,840],
  [35,13,577,326,530,808,240],
  [131,13,22,778,98,420,720],
  [67,133,14,50,898,596,232],
  [7,521,49,449,282,578,804],
  [11,37,529,518,178,452,808],
  [19,69,41,14,226,564,840],
  [35,21,73,14,338,708,808],
  [11,21,545,518,354,204,912],
  [35,517,14,530,450,180,808],
  [7,521,273,58,770,396,596],
  [7,521,26,706,332,532,432],
  [11,133,561,326,642,524,232],
  [11,133,561,294,642,524,232],
  [14,530,418,148,612,344,648],
  [515,133,73,49,102,680,464],
  [7,521,145,97,706,340,424],
  [19,521,225,298,156,548,848],
  [11,517,113,530,450,284,680],
  [515,101,265,30,450,772,680],
  [7,521,273,225,58,396,596]]

private def reps7 := reps7p0 ++ (reps7p1 ++ (reps7p2 ++ (reps7p3 ++ (reps7p4 ++ (reps7p5 ++ (reps7p6 ++ (reps7p7 ++ (reps7p8 ++ (reps7p9 ++ (reps7p10 ++ (reps7p11 ++ (reps7p12 ++ (reps7p13 ++ (reps7p14 ++ (reps7p15 ++ (reps7p16 ++ (reps7p17 ++ (reps7p18))))))))))))))))))

private def paths3_0p0 : List ℕ := [
  987654321000098675432100009865743210000986547321000098654372100009865432710000986543217000098654321070009687543210000968574321000096854732100009685437210000968543271000096854321700009685432107000965874321000096584732100009658437210000965843271000096584321700009658432107000965487321000096548372100009654832710000965483217000096548321070009654387210000965438271000096543821700009654382107000965432871000096543281700009654328107000965432187000096543218070009654321087000698754321000069857432100006985473210000698543721000069854327100006985432170000698543210700069587432100006958473210000695843721000069584327100006958432170000695843210700069548732100006954837210000695483271000069548321700006954832107000695438721000069543827100006954382170000695438210700069543287100006954328170000695432810700069543218700006954321807000695432108700065987432100006598473210000659843721000065984327100006598432170000659843210700065948732100006594837210000659483271000065948321700006594832107000659438721000065943827100006594382170000659438210700065943287100006594328170000659432810700065943218700006594321807000659432108700065498732100006549837210000654983271000065498321700006549832107000654938721000065493827100006549382170000654938210700065493287100006549328170000654932810700065493218700006549321807000654932108700065439872100006543982710000654398217000065439821070006543928710000654392817000065439281070006543921870000654392180700065439210870006543298710000654329817000065432981070006543291870000654329180700065432910870006543219870000654321980700065432190870006543210987]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_0p0 : audit (reps0p0.filter onlyTriples) paths3_0p0 (steps 3 reps1) := by
  decide +kernel

private def paths3_0 := paths3_0p0
private theorem step3_0 : audit (reps0.filter onlyTriples) paths3_0 (steps 3 reps1) :=
  step3_0p0

private def paths3_1p0 : List ℕ := [
  189765432100018976453210001897643521000189764325100018976432150001897643210500189746532100018974635210001897463251000189746321500018974632105001897436521000189743625100018974362150001897436210500189743265100018974326150001897432610500189743216500018974321605001897432106500198765432100019876453210001987643521000198764325100019876432150001987643210500198746532100019874635210001987463251000198746321500019874632105001987436521000198743625100019874362150001987436210500198743265100019874326150001987432610500198743216500019874321605001987432106500197865432100019786453210001978643521000197864325100019786432150001978643210500197846532100019784635210001978463251000197846321500019784632105001978436521000197843625100019784362150001978436210500197843265100019784326150001978432610500197843216500019784321605001978432106500098765432100009876534210000987653241000098765321400009876532104000987635421000098763524100009876352140000987635210400098763254100009876325140000987632510400098763215400009876321504000987632105400098736542100009873652410000987365214000098736521040009873625410000987362514000098736251040009873621540000987362150400098736210540009873265410000987326514000098732651040009873261540000987326150400098732610540009873216540000987321650400098732160540009873210654]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_1p0 : audit (reps1p0.filter onlyTriples) paths3_1p0 (steps 3 reps2) := by
  decide +kernel

private def paths3_1 := paths3_1p0
private theorem step3_1 : audit (reps1.filter onlyTriples) paths3_1 (steps 3 reps2) :=
  step3_1p0

private def paths3_2p0 : List ℕ := [
  29658437210002965843271000296584321700029658432107002965483721000296548327100029654832170002965483210700296543872100029654382710002965438217000296543821070018974326510001897432615000189743261050018974321650001897432160500189743210650026958437210002695843271000269584321700026958432107002695483721000269548327100026954832170002695483210700269543872100026954382710002695438217000269543821070019874326510001987432615000198743261050019874321650001987432160500198743210650026598437210002659843271000265984321700026598432107002659483721000265948327100026594832170002659483210700265943872100026594382710002659438217000265943821070019784326510001978432615000197843261050019784321650001978432160500197843210650014328976510001432897615000143289761050014328971650001432897160500143289710650014329876510001432987615000143298761050014329871650001432987160500143298710650014329786510001432978615000143297861050014329781650001432978160500143297810650008769543210000876954320100087695430210008769540321,
  357968432100035796834210003579683241000357968321400035796832104003678954321000367895342100036789532410003678953214000367895321040028976543210002897654231000289765421300028976542103002897652431000289765241300028976524103002897652143000289765214030028976521043004876954321000487695423100048769542130004876954210300487695243100048769524130004876952410300487695214300048769521403004876952104300397568432100039756834210003975683241000397568321400039756832104003876954321000387695342100038769532410003876953214000387695321040027986543210002798654231000279865421300027986542103002798652431000279865241300027986524103002798652143000279865214030027986521043002695874321000269587423100026958742130002695874210300269587243100026958724130002695872410300269587214300026958721403002695872104300269578432100026957842310002695784213000269578421030026957824310002695782413000269578241030026957821430002695782140300269578210430019876543210001987654312000198765431020019876541320001987654130200198765410320019876514320001987651430200198765140320019876510432]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_2p0 : audit (reps2p0.filter onlyTriples) paths3_2p0 (steps 3 reps3) := by
  decide +kernel

private def paths3_2 := paths3_2p0
private theorem step3_2 : audit (reps2.filter onlyTriples) paths3_2 (steps 3 reps3) :=
  step3_2p0

private def paths3_3p0 : List ℕ := [
  1986543721000198654327100019865432170000896543210700196854372100019685432710001968543217000086954321070019658437210001965843271000196584321700008659432107000921065843700092106548370009210654387001486593721000148659327100014865932170000496583210700169435872100016943582710001694358217000049653821070002965108437000296510483700029651043870014685937210001468593271000146859321700004695832107001649358721000164935827100016493582170000469538210700026951084370002695104837000269510438700146589372100014658932710001465893217000046598321070016439587210001643958271000164395821700004659382107000265910843700026591048370002659104387000621095843700062109548370006210954387000621059843700062105948370006210594387,
  58697453210005869743521000586974325100045796832140004579683210400586947532100058694735210005869473251000467895321400046789532104003879436215000387943621050038794326150003879432610500387943216500038794321605000897652104300798543721600079854372106007985432716000798543271060079854321760007985432170600687695210430059687453210005968743521000596874325100049756832140004975683210400596847532100059684735210005968473251000487695321400048769532104003978436215000397843621050039784326150003978432610500397843216500039784321605000798652104300347389621500034738962105003473892615000347389261050034738921650003473892160500069587210430034739862150003473986210500347398261500034739826105003473982165000347398216050006957821043002975436821000297543862100029754382610,
  1087932645100108793264150010879326410501087932465100108793246150010879324610500787695214300078769521403007876952104301078964325100107896432150010789643210501078946325100107894632150010789463210500778621954300077862195403007786219504300969758432100096975834210005857693241000585769321400058576932104009697854321000969785342100058579632410005857963214000585796321040055873269410005587326914000558732691040055873296410005587329614000558732961040018976543210001897654320100189765430210087685943210008768594312000876859431020087685934210008768593412000876859341020038796543210003879654320100387965430210087689543210008768954312000876895431020087689534210008768953412000876895341020038795643210003879564320100387956430210037894365210003789436520100378943650210037894356210003789435620100378943560210009876543210,
  1279865432100094976583210009497658231000949765821300094976582103011495768321001149576823100114957682130011495768210300998657432100099865742310009986574213000998657421030055986743210005598674312000559867431020055986741320005598674130200559867410320119456783210011945678231001194567821300119456782103009896754321000989675423100098967542130009896754210300595876432100059587643120005958764310200595876413200059587641302005958764103201198765432100119876542310011987654213001198765421030105987643210010598764312001059876431020105987641320010598764130201059876410320104978653210010497865312001049786531020104978651320010497865130201049786510320109476853210010947685312001094768531020109476851320010947685130201094768510320054968753210005496875312000549687531020054968751320005496875130200549687510320049876543210004987654320100498765430210049876540321,
  11657984321001165798342100106789532410010678953214001067895321040116975843210011697583421001069875324100106987532140010698753210401073829654100107382965140010738296510401073829564100107382956140010738295610400779856432100077985643201007798564302101196785432100119678534210010578963241001057896321400105789632104010378926541001037892651400103789265104010378925641001037892561400103789256104007978654321000797865432010079786543021013876549321001387654932010138765493021011987654321001198765342100105987632410010598763214001059876321040103987265410010398726514001039872651040103987256410010398725614001039872561040079687543210007968754320100796875430210109382765410010938276514001093827651040109382756410010938275614001093827561040076985743210007698574320100769857430210074985376210007498537620100749853760210074985367210007498536720100749853670210069876543210]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_3p0 : audit (reps3p0.filter onlyTriples) paths3_3p0 (steps 3 reps4) := by
  decide +kernel

private def paths3_3p1 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_3p1 : audit (reps3p1.filter onlyTriples) paths3_3p1 (steps 3 reps4) := by
  decide +kernel

private def paths3_3 := paths3_3p0 ++ (paths3_3p1)
private theorem step3_3 : audit (reps3.filter onlyTriples) paths3_3 (steps 3 reps4) :=
  audit_three step3_3p0 (step3_3p1)

private def paths3_4p0 : List ℕ := [
  39753284610003975328416000397532841060039753248610003975324816000397532481060037958432610003795843216000379584321060037954832610003795483216000379548321060026975843210002697583421000179864325100017986432150001798643210500269785432100026978534210001798463251000179846321500017984632105001978326451000197832641500019783264105001978324651000197832461500019783246105000652897341000065289731400006528973104000652893741000065289371400006528937104000652987341000065298731400006529873104000652983741000065298371400006529837104,
  576958214300057695821340003986743210500576985214300057698521340003986473210500396810327450039681032475005679215843000567921583400038963274105005679218543000567921853400038963247105003698321074500369832104750059675843210005967583421000368974103250059678543210005967853421000368947103250038691074325003869104732500464938572100046493857120000784695310200446957832100044695783120000784693510200048769105320004876910352004649835721000464983571200007849653102004469758321000446975831200007849635102000487961053200048796103520008471069532000847106935200084710965320008471096352,
  68654973210006865493721000668452109730066845210937007694785321000769478352100068254973610006815497306200681549730260068254937610006815493706200681549370260066945210873006694521083700796742108530079674210835006965487321000696548372100062845610973006284561093700618450629730061845062937006184502697300618450269370079874210653007987421063500789476532100078947635210006925487361000691548730620069154873026006925483761000691548370620069154837026006294561087300629456108370061945062873006194506283700619450268730061945026837,
  1287594632100128759436210011675891032401687946532100168794635210016674982153001667498213500017895632104009857396241000985739621400067684259103009857392641000985739261400067684295103000784691052300078469102530153854279610015385427916001498753621040153854297610015385429716001498753261040143857910624014385791026401396874321050124795821630012479582136001197856321040104785910623010478591026301097584621030109758426103009953784162000995378412600009864752103009953781462000995378142600009864725103006264871059300626487109530082756839410008876524193000827568934100088765214930,
  197986543210016678953421001667895324100166789532140002497658210301879685342100187968532410018796853214001749576821030167395864210016739586241001673958621400029865742103006698573410200669857314020066985731042018976583421001897658324100189765832140017945678210301637985642100163798562410016379856214000289675421030069687534102006968753140200696875310420183986574210018398657241001839865721400179876542103014498762510301449876215030144987621053014297864510301429786415030142978641053014927684510301492768415030149276841053006395876410200639587614020063958761042,
  2267859342100226785932410018578649213001857864921030247964853210012786593214001278659321040239657843210023965784231001697684521300169768452103009487652391000948765239010094876529310009487652930100158769432100223875964210022387596241001898764521300189876452103015387569412001538756941020153875691420015387569140200359876410320159785634120015978563410201597856314200159785631402003489765103202196587321400219658732104020976853412002097685341020209768531420020976853140201197685410320123685972140012368597210400786547392100092786543910009278654390100927865493100092786549301001478695321000698756342100069875632410,
  1765798432100176579834210011678943251001167894321500116789432105017697584321001769758342100116987432510011698743215001169874321050117382964510011738296415001173829641050117382946510011738294615001173829461050179678543210017967853421001147896325100114789632150011478963210501137892645100113789264150011378926410501137892465100113789246150011378924610501798765432100179876534210011498763251001149876321500114987632105011398726451001139872641500113987264105011398724651001139872461500113987246105011938276451001193827641500119382764105011938274651001193827461500119382746105,
  21687495321002168749352100136875932104018684795321001868479352100127968421530012796842135000379685321040207842963510020784296315001478539641020207842936510020784293615001478539461020106874310592010687431095202597682105340259768210354021987465321002198746352100139875632104013387526910401338752961040189847653210018984763521001249687215300124968721350003596873210401229681745300122968174350003396827510401229681475300122968147350003396825710400797652104830079765210843020984276351002098427631500149853764102020984273651002098427361500149853746102010387461059201038746109520101874063592010187406395201018740365920101874036952,
  27675438921002357698342100237568932410009678543912000967854391020277948532610020697854213002069785421030206154782930020615478290302352836947100049843652710004984365270100979538416200097953841602000498675231002797458362100209675841230020967584120302016574892300201657489203023258639741000997583461200099758346102004894635721000489463572010009487653210026937856214002693785621040272984357610020298745613002029874561030209284751630020928475160301034876592100262387659140026238765910402012485796300201248579603010947856321002021458769300202145876903010497586231001029576843100091935487620009193548760200029685743100009265873410,
  2783765492100278376549120027837654910202879658423100287965842130028796584210301293865742100129386574201012938657402102995768432100229587642310022958764213002295876421030274375689210027437568912002743756891020239876543210023987654312002398765431020169487653210016948765320101694876530210227289465310022728946513002272894651030059876543210005987654320100598765430210284968572310028496857213002849685721030276978453210027697845312002769784531020126489753210012648975320101264897530210275974863210027597486312002759748631020125487963210012548796320101254879630210127385694210012738569420101273856940210167389564210016738956420101673895640210029876543210,
  28675839421002867583924100215768492130021576849210302468975432100227894625310022789462351000597654821300059765482103027687495321002768749523100126987452130012698745210301568753942100156875394201015687539241001568753924010036987543210030975684213003097568421030258765439210028378569421002837856924100214786592130021478659210302647683259100264768325901026476832951002647683295010135876943210026378642591002637864259010263786429510026378642950101398675432100279847653210027984765231001249786521300124978652103015385769421001538576942010153857692410015385769240100359786432100209876354210020987635420102098763524100209876352401011987645321001498764253100149876423510,
  3169854732100299478653210022498765321002249876531200224987653102031637895421002843876592100284387659120028438765910202849856732100284985673120028498567310202293857642100229385764120022938576410201849867532100184986753201018498675302103136798542100283486759210028348675912002834867591020289486573210028948657312002894865731020223987564210022398756412002239875641020189487653210018948765320101894876530210309876543210030987654320103098765430210289387564210028938756412002893875641020219487653210021948765320102194876530210283985764210028398576412002839857641020214986753210021498675320102149867530210213986574210021398657420102139865740210183986574210018398657420101839865740210179876543210,
  318965743210031896574231003189657421300318965742103024897645321002489764531200248976453102024897645132002489764513020248976451032031986547321003198654723100319865472130031986547210302498765432100249876543120024987654310202498765413200249876541302024987654103203169875432100316987542310031698754213003169875421030247984653210024798465312002479846531020247984651320024798465130202479846510320246948753210024694875312002469487531020246948751320024694875130202469487510320244967853210024496785312002449678531020244967851320024496785130202449678510320249467583210024946758312002494675831020249467581320024946758130202494675810320199876543210019987654320101998765430210199876540321,
  3046579832100304697583210030652719843003065271983400255697284103030496785321003062579184300306257918340025596782410303049876532100306297518430030629751834002559876241030306927158430030692715834002558972641030256197208543025619720845303036579842100302657981430030265798134002595678421030303697584210030269758143003026975813400259587642103030962718543003096271853400254697285103025169728054302516972804530303967854210030296785143003029678513400259467852103030926781543003092678153400254967825103025196782054302519678204530303987654210030298765143003029876513400259487652103030928761543003092876153400254987625103025198762054302519876204530309827165430030982716534002548972651030251897260543025189726045302581972065430258197206453]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_4p0 : audit (reps4p0.filter onlyTriples) paths3_4p0 (steps 3 reps5) := by
  decide +kernel

private def paths3_4p1 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_4p1 : audit (reps4p1.filter onlyTriples) paths3_4p1 (steps 3 reps5) := by
  decide +kernel

private def paths3_4p2 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_4p2 : audit (reps4p2.filter onlyTriples) paths3_4p2 (steps 3 reps5) := by
  decide +kernel

private def paths3_4p3 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_4p3 : audit (reps4p3.filter onlyTriples) paths3_4p3 (steps 3 reps5) := by
  decide +kernel

private def paths3_4p4 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_4p4 : audit (reps4p4.filter onlyTriples) paths3_4p4 (steps 3 reps5) := by
  decide +kernel

private def paths3_4 := paths3_4p0 ++ (paths3_4p1 ++ (paths3_4p2 ++ (paths3_4p3 ++ (paths3_4p4))))
private theorem step3_4 : audit (reps4.filter onlyTriples) paths3_4 (steps 3 reps5) :=
  audit_three step3_4p0 (audit_three step3_4p1 (audit_three step3_4p2 (audit_three step3_4p3 (step3_4p4))))

private def paths3_5p0 : List ℕ := [
  7869543271000667843920510066784392015003765498321000287569312400028756931204010569837421000187453926100095836924710008465928371000846592837010007528419630000752841960300529768431500052976843105007296453871000628734960510062873496015004294735086100429473508160053798642150005379864210500404937528610040493752816003356948721000215796382400021579638204001247359861000092548176300009254817603,
  1187694310520118769431025014869475321000196853710420019685371024013987536421001398753624100133857961042013385796102401247653829100124765382901012476538921001247653892010114796835210011479683251000468973251400046897325104004689732154000468973215040043879624051004387962401500438796204510043879620415001365897421000136589724100004687352910000468735290100046873592100004687359201,
  79678542310007967854213000796785421030157965842310015796584213001579658421030169576843210013958764231001395876421300139587642103007467589231000746758921300074675892103009987654321000998765431200099876543102013728946531001372894651300137289465103015496857231001549685721300154968572103007827945631000782794561300078279456103007527498631000752749861300075274986103,
  19875936104201987593610240157853694210015785369241001189657310420118965731024005896512734000589651273040058965123740005896512370401875863942100187586392410017768429513001776842951030177684291530017768429150301485976432100119548726310011954872361000397482653100039748263510007968375421000796837524100019784651032001978465102300495648172300049564817203004956481273000495648127030029864275130002986427510300298642715300029864271503,
  217965843210020769385421000296043875120207965438210002906874351201770968435120177904368512021296853471002234968752100089186543270020269834571002195172683400024619587302021351278694000236159784020025603478912008487926531002029645837100219156872340002416879530202131586279400023167859402002506783491200847865923100205917238460017491756830201750986347120028019543762020519387246001741968753020027015934862017590348671200281043957620027103459862,
  20847653921002084765391200039487653102023795364821002379536481200187965842103005809547362100580954732610249576843210019958764210302034756892100203475689120003548679310202198765432100219876543120010987654310200694876513200069487651230019728946510302349563782100234956378120018496857210302069783542100206978354120003738956410200553987406210055398740261020597386421002059738641200036385974102005439785062100543978502610057094583621005709458326100671895643200067189564230,
  3176954823100306789432510029678452193002967845219030347968435210027786943125002778694312050337943586210009965872431003296537148200329653714802025573629841002557362984010312965487310030287943651002918745269300291874526903027295734086102729573408160270597342861027059734281602896587321400289658732104027168943725002716894372050269546821730026954682170302583762954100258376295401,
  31568794231003339876542100265687320941026568732091403152897463100286178430952028617843092502860748319520286074831925035396547182003539654718020265083726941026508372691403686795342100313687942510031168794205303116879420350332987654310033198765403203319876540230269687320541026968732051403132897465100311289746053031128974603502891784306520289178430625028907483165202890748316250358965471320035896547130202690837265410269083726514,
  37673528409103296534127800005846231970000852143690703969835742010377184523960038819354620703872596348100387139456028038804369571200079426138500327831629504032501239684703996548732100381856943270037175382490603808654937210382764539801038174635908203287693215400009763412805032053619287403902853479610380295364187039203784591603912584376900370958342716038203496517803790325487610000924163587,
  47487593261005178925431600047965843102046679458321004185927341600374785632901041652937418000258697432010415648392710026472368509105036587942100001876542390025973265481004998543276100489843657012047185739264002998764325010040956483172045079658421304427956481030020896473251046174985326004517698542030440759468123037075836294104396438725100429643875012041168493275003817869435020269732865041038076849351204096452371800009867452310,
  567843592610054685947321004478495031620447849503126001596438721003358739624100386973481052038697348102503348379265100027954318062002795431802604057326894100405732689401055968743205105596874320150542895437610045198543706204519854370260441894530762044189453072604509584731620450958473126053974386521005227538609410522753860914052973580624105297358062140012946378510029984327605102998432760150020945381762002094538172603809374186520380937418625,
  58786943521005878694325100575768931042057576893102405958967432100535864793210053586479231003078953642100307895362410010976584103201097658410230376875394120037687539410203768753914200376875391402058389647521005838964725100573786951042057378695102404827864951300482786495103048278649153004827864915030489768425130048976842510304897684215300489768421503053984675321005398467523100379857364120037985736410203798573614200379857361402,
  66976583210405687465931020657864953210064896437152006489643712500118975462103049783659421004978365941200318957634102005897543061200589754301620637698431520063769843125006276985321040618795624310061879562413005487956341020428674320591042867432095104696583714200469658371240003876945210303986574213900398657421930060756384921006075638491200537654839102052865472139005286547219300419876453210041987645312000198765431020279876451320027987645123003898576243100389857624130,
  667896435210066789643251001498765432100316985734210031698573241000368957310420036895731024054698735421005469873524100545897361042054589736102404479863251400447986325104044798632154004479863215040663986471052066398647102506248796352100624879632510062378964105206237896410250673768125940067376812590406737681295400673768129504003398576421000339857624100313895761042031389576102403998736052410399873605214039987360254103998736025140442896374051044289637401504428963704510442896370415,
  62695874321005879584362100457869431250045786943120505768947532100547964823510013789436521003468973524100067895362140006789536210400789743265100277953628041027795362801403879853216400387985321604068986532174006898653217040624985763210058398547621004538964712500453896471205042287549613004228754961030429857426130042985742610305429468735100072947386510027293567804102729356780140382958371640038295837160402698543176200269854317602,
  69576932814006858746391020433857426910046586934172003948675329010615943687210044497658132005138597264100414975826130027497583620104139572816400043986752410037387654912006808473619520631985476320055087546931206429845376100462896437150028987463510204318752496300051985642703039087635924106329587436100551857643902064194835672000509584672130280847361592067985476320106119348627500489864732501044296785314004808463752910511895274630012974625138000419685742300270957382641,
  6487695324100648769532140058876954210305496754821030389876542301038987654203106598653742100579865472103047789462531004778946251300307895634102006987654130200698765410320645796832410064579683214005857968421030516785394210051678539412000778965341020276897451302027689745103205137586942100513758694120007586973410202748796513020274879651032054465798210303858679423010385867942031033957648310203297654321800329765432810,
  706985473210016947865321003059876423100305987642130030598764210307063789542100586389752410058638975214005863897521040586285793410058628579314005862857931040309284765310030928476513003092847651030703679854210058368795241005836879521400583687952104058268759341005826875931400582687593104030298746531003029874651300302987465103058238957641005823895761400582389576104058328597641005832859761400583285976104]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p0 : audit (reps5p0.filter onlyTriples) paths3_5p0 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p1 : List ℕ := [
  7367895342100646897542310064689754213001548765391020729854763210071485679231007148567921300585967843102065684937521003159764821030479857634210047985763412001398576341020293876541290029387654192006898765423010689876542031064289574631006428957461300159875634102028978654230102897865420310723798465210062486957210307128576943100712857694130058396874510204539786524010453978652041062286597410304529768534010452976853041031297468510302918756432900291875643920,
  73896574321007389657423100738965742130070896574210303489764531020348976451302034897645103207398654732100739865472310073986547213007098654721030349876543102034987654130203498765410320736987543210073698754231007369875421300706987542103034798465310203479846513020347984651032034694875310203469487513020346948751032034496785310203449678513020344967851032034946758310203494675813020349467581032,
  756859473210071675893241007457689321400456879543102078479562381006068537294100524865732901074689437521004469754813020477894236510021976582413000698764352010417952361840004698734250100249867521300779865742103076875463192007538954762100673785469102071278593641007427869351400453897546102061289345176001728764395010443896742051067975846310206118394527600179867432501044286974305106098357264100522856734901035975463128004419574863020411925367840004297834650100229687541300269854671320,
  79678953421006668975421030724869753210075587692341007558769231400625976834102065987654321004659874623100465987462130011498765310207498765243100749876524130057987653410204559876324100455987632140077987653240107798765320410662895746103072386795421006337895624100633789562140018386754910207538796254100753879625140062497863510205526875314900552687531940063278596341006327859631400189865743102055168573249005516857329400462984765310046298476513001139867541020289786542310028978654213004529867354100452986735140,
  8167984352100637869451230063786945120307579658431200757965843102049786543291004978654329010318976452310069976534821006997653482010199876543210081378946521006358964712300635896471203080387569421006449867351200644986735102046698745231004669874523010115987643210080985763421006439687451200643968745102046597846231004659784623010114978653210075495687312007549568731020749865742310074986574230105798657432100493856472910049385647290103159674823100479876543210047987654320101398765432100309876452310,
  61986754312006198675431020807965842310071796584312007179658431020419386475210041938647520100193865742100749786543120074978654310206148657931200614865793102033985764321007463894571200746389457102021987654321002198765432010109876543210080496857231007149685731200714968573102061736945812006173694581020416589743210041658974320100164897532100615364978120061536497810204145879632100414587963201001548796321004173846952100417384695201001738569421003373594682100099876543210,
  8186957432100818695742310072869574213007286957421030437865432910043786543290104378654392100437865439201014786594321007998654721300799865472103036976543821008196875432100819687542310072968754213007296875421030436874532910043687453290104368745392100436874539201014687954321004358476329100435847632901043584763921004358476392010145897643210043485673291004348567329010434856739210043485673920101498567432100789754362810078975436280107897543682100789754368201059986547321003498765432100349876542310,
  6667958423100195789462310056368749521006867843109520686784310925066649857231007763874109520776387410925077618473095207761847309250563984765210068618347095206861834709250763875416920076387541690206637958426100661795842063066179584203603685796432100193789462510019178946205301917894620350562687495310056168749503205616874950230689784310652068978431062506634985726100661498572063066149857203607793874106520779387410625077918473065207791847306250562984765310056198476503205619847650230689183470652068918347062507698754163200769875416302,
  755897463210082467539812006746875321900835478326910077547863019204943872659100204387269510043428765913000546987521300614798326510061639872415004836875249100615389721460017368752941004245876291300859674538210084956743821007518794623500559687453201067967853124008314873296500771687439502077948763105207706784359120753497865120075247986153005534876590210829476583210067258763491006715786394200439687254310020137826594000527986543100491378269540005178965342000536897512400611789325640042968752431001716785249300481678529430,
  86578439621008067839524100464896573120046489657310208058372946100202867543910020286754390108747968532100602865743910060286574390106139675482100613967548201051987635421005198763542010073987564210083986574312008398657431020569876543210075179654823007517965482030209876534210020987653420100339876542100862658973410075276958413007527695841030461869537420046186953740200329786453100609856734210060985673420105398657432100829734256810082973425680106129765843100612976584301054397658421005429675483100072978546310,
  8337865429100833786542901081486793521008697685423100634978653210063497865320108638759642100754986573210075498657320108098765432100643987654210064398765420107198765423100719876542301058498765321008398764523100839876452301066398765421006628975643100812687395410023967534281002396753428010632798563410063279856340101898765432100887698543210085976354821008597635482010862785694310063398674512006339867451020752896753410075289675340106239867542100631896475320063189647530206228965743100642897564310064289756430101598765432100582897563410,
  866785943210086678594312008667859431020866985734210086698573412008669857341020657984365210065798436520106579843650210863789546210086378954612008637895461020659786543210065978654320106597865430210249876543210024987654320102498765430210864587963210086458796312008645879631020864987536210086498753612008649875361020654687593210065468759320106546875930210863589764210086358976412008635897641020659586734210065958673420106595867340210656489375210065648937520106564893750210656389457210065638945720106563894570210169876543210,
  796985473210024947865321006949765382100694976538120019498765310207953879642100835287649310083528764913006654987631020835984672310083598467213006653967841020699873654210069987365412001993857641020684986752310068498675213007935897642100832586749310083258674913006645978631020839586472310083958647213006635976841020698976354210069897635412001939875641020689487652310068948765213008392874653100839287465130066349867510207793876524100779387652140083298476531008329847651300664396875102077398675241007739867521400772986573410077298657314006829865743100682986574130,
  89596874321008896583472100889658347120088965834710208168795432100816879543120081687954310207268795432100726879543201072687954302107998765432100799876543201079987654302107997856432100799785643201079978564302108989654732100888659437210088865943712008886594371020819876453210081987645312008198764531020729876453210072987645320107298764530210819784653210081978465312008197846531020729784653210072978465320107297846530210814789563210081478956312008147895631020724789563210072478956320107247895630210739876543210073987654320107398765430210709876543210]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p1 : audit (reps5p1.filter onlyTriples) paths3_5p1 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p2 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p2 : audit (reps5p2.filter onlyTriples) paths3_5p2 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p3 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p3 : audit (reps5p3.filter onlyTriples) paths3_5p3 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p4 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p4 : audit (reps5p4.filter onlyTriples) paths3_5p4 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p5 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p5 : audit (reps5p5.filter onlyTriples) paths3_5p5 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p6 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p6 : audit (reps5p6.filter onlyTriples) paths3_5p6 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p7 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p7 : audit (reps5p7.filter onlyTriples) paths3_5p7 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p8 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p8 : audit (reps5p8.filter onlyTriples) paths3_5p8 (steps 3 reps6) := by
  decide +kernel

private def paths3_5p9 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_5p9 : audit (reps5p9.filter onlyTriples) paths3_5p9 (steps 3 reps6) := by
  decide +kernel

private def paths3_5 := paths3_5p0 ++ (paths3_5p1 ++ (paths3_5p2 ++ (paths3_5p3 ++ (paths3_5p4 ++ (paths3_5p5 ++ (paths3_5p6 ++ (paths3_5p7 ++ (paths3_5p8 ++ (paths3_5p9)))))))))
private theorem step3_5 : audit (reps5.filter onlyTriples) paths3_5 (steps 3 reps6) :=
  audit_three step3_5p0 (audit_three step3_5p1 (audit_three step3_5p2 (audit_three step3_5p3 (audit_three step3_5p4 (audit_three step3_5p5 (audit_three step3_5p6 (audit_three step3_5p7 (audit_three step3_5p8 (step3_5p9)))))))))

private def paths3_6p0 : List ℕ := [
  55967348210004693274158001058463719020076493721580010358729601400357698423100027429361580009265784390100065749283100085320781694006196543872000709437128560060695483271005069738412500403927148560030679824135002024931685700195438762100000754982136,
  209765832410019896547203101989654720130188946527031018894652701301789765423100178976542301016769853241001576985320410157698532014014648352791001464835279010008794562310000879456230101386594720310138659472013002875963421000287596342010127564982031012756498201301187569342100118756934201,
  3697832541060358945732610034796284301501879452386010337942538061032789532164000589361527040178931462075031769428350103075924830610298375291640011859713260402874816290530277549863210026756982310402575983621400248349527160023784693105202295348726100218439721605005952438176001192345186700108597320641,
  459768542130045976854210304468593742100208943627510043769583241004267958320410426795832014041768924351004076845239100407684523901006879426053100687942605130398657493210030785962403103078596240130127869351420012786935140203876459821300387645982103037975483162003797548316020249765483120024976548310200498657432100049865743201,
  519735428160050831579206401598547326100137923854016049895327460104878253619400038965312740047786213950400289175320640469587463210022869723410503786927431050379683572140021867942503101995483726100319548327610017965813270401294528376010079341862705004923468175001196742185300108756439210,
  579854327160056876249510305198236401750458954372610036892364071505576854392100547685349102042968374250104668937420510538765921430034978245160303778924510630278947635120038985736421002689674350120408732615490006794382615000187256194300339762385401012896237504101487251694300528967213450017987165430200789716540320009817630542,
  427859436210059675839241001987693420150308964372510000896312570405698653721400507894621053042489573621005937856924100193796842015034589632714005847863915200522896134705004689753104203438695271400583768491520052186923470500458796310420303946872510000193682570402898653714200089765483210,
  57976584213005797658421030438945376210035796458213003579645821030617835926410058874632951005887463295010606587932410049769854213004976985421030169483257610003859347162000385934716020537538469120053753846910205297584326100529758432601039892573641002985637492100298563749201,
  4076954382100407193854260017850794312601782043791560175867493210017286473951004026945837100582948657310017516937428001054783209160583946875210017216394758001094738025160105172083946010917023854605813076589240402198345760017150973482605893067851240171203497856,
  52985743612005298574361020417954832610032796584312003279658431020479786543120047978654310205238547961200523854796102047638945712004763894571020413958472610032496857312003249685731020527659348120052765934810205246539781200524653978102,
  339786542031033978654201306179658423100597965842031059796584201300792865743100079286574301033478569203103347856920130614968572310059496857203105949685720130336289457031033628945701300764897523100076489752301033528496703103352849670130075487962310007548796230100772856943100077285694301,
  51987365142005198736514020658964375210020895742631006486947352100637684539120063768453910201697863452100498796235041049879623501401387935614200138793561402046875963204104687596320140628547361920062854736190202297685413200229768541302006985673412000698567341020189765384120018976538410200598765432100059876543201,
  66967534821000235967482100025394261780009987654321006650781326940135198367420048398725146000250981726430135092743681002309182746506605736891240489385476210013159648237000205976841230130594628731002039241687506319874365200131097234865063918357246001301938762450480982715643,
  6479584362100157869542130015786954210304979658431200497965843102066976534821006697653482010643985476210015489657213001548965721030164895627310003598764231000359876423010162859647310003497865231000349786523010494956873120049495687310204798657423100479865742301,
  65879654321006587965423100319875643120031987564310203198756413200319875641302065497658103206549765810230645769843210064576984231006446798510320644679851023048576834291004857683429010485768349210048576834920100157638429100015763842901001576384921000157638492010314785692031031478569201303147856902310314785690213,
  5758967431200575896743102064487953621006097685423100155978643120015597864310204359743862100354986573120035498657310204198754362100329876542310032987654230105719864735200571986473502064278935641001517984635200151798463502068869375421006787536491200678753649102043279483651003518967534200351896753402,
  60678594321006067859431200606785943102060698573421006069857341200606985734102060378954621006037895461200603789546102060458796321006045879631200604587963102060498753621006049875361200604987536102060358976421006035897641200603589764102,
  7068954372100695786293104038587496312003559748236100266975824103031498637251002458963721400185984327610024498362715005837865914200175987143602023376854902107019845732600690872639154067865749231005496587230140621867325490038278943615003517984326500221879253604026079854216306296837524100220782935614018189347265003118936275400170891734652,
  70589764213007058976421030654879536210044976854231004339865742100274976582130027497658210306198765432100194987635120019498763510202598765413200259876541302070198746253007019874625030652789356410068879465321005596548712300559654871203043289675431004629768451300462976845103027179685243002717968524030461796485230046179648520301918973654200191897365402,
  657958436210045796843105204579684310250707965832041070796583201405189645270310518964527013065398547621004539864710520453986471025020498673521005739857260410573985726014036698735142003669873514020203968745210057295873604105729587360140365978361420036597836140207039568720410703956872014069986574132006998657413020512946587031051294658701305098765432100509876543201,
  744685973210036389654720107237589426100769756834210040187654329007126847935100752785634910030298674531007518753694200332986574310034298534671005898743265100741865792340070197685430203609864527310700796583412073854792631007215784962300271869547302027068945371204097864523100380695843721033189675342007118649753200382965487301030189647352005498743265100341895437620,
  7586753912400249876543201072796483251007779536481200257965843201026928436570101782965743100699786543201075967358124002448756932010289786532410069638945720107239684725100774956378120025496857320107551789362400246379458201026458963270101764987523100753179856240024537496820102635869427010175497862310026628349570101772956843100286289357410,
  76687349251002364789531200766348795210023689475132002373481962500237813492650076867394215002346785932100769784365210023574986132002337489165200238713942560023147983562002341793852600764937682150023958764321007694378625100235987463120023389741562002383971452600231984736520023493178256002391843762500239431872650,
  7439768542100722987643510077987654321005929876543100749187625430045429875630104540789365210732867459310072916875432004232897654100423179845620059916873542007419786524300452489765301045048796352107382764953100721986745320042239875641004213978546200591986753420045029785364104520798356410787659843210073186475392005529874653010550984763521042128796453005590487365210422178946530]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p0 : audit (reps6p0.filter onlyTriples) paths3_6p0 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p1 : List ℕ := [
  74678594321007467859431200446785943102074698573421007469857341200446985734102056798436521005679843651200743789546210074378954612004437895461020569786543210056978654312007445879632100744587963120044458796310207449875362100744987536120044498753610205646875932100564687593120074358976421007435897641200443589764102056958673421005695867341200566489375210056648937512005663894572100566389457120,
  79869723541008086349725100816945837210083948657321007916927345800849473286501082946875321008016394752800854738025916085173082954608461832790540833076589124082305876912408119485327600805079431826080207493815607950372981460794032791856,
  926794583210047687394215007978923164050906759428301095472695813008978695123040886943587210087683459271008657946821030946842937150028684293175000897386520410939867214305092179485326009117968243050910796284315079089213647509007592483610890869152374088194385726008718349527600860794862153,
  103967248310510287569210430999853724601101785462193009189652371400837864931520052986231570407989763510421008597436201099869734251009776984320150988693247150052879425163008285794136020968794651032097945782360109696283157040909462873501080956382174008995714836020858573694201,
  108687953241010379862530141053674852190104487593621009259768321400885796842103107967435128008158742619301069785426310047978652143009497865413020804987165032103098265371409397821530641051678452390100296847315010428795364100921978632540088179864250309819782540631001964873250098097285416308198724615300800981765432,
  102789315420609748963572101093895742160080589716420303238576921400803879146205088485693721008698657431020793946528170084976543281011107894362511101894532760032087562914311117984632500970869375214110084952376110908597241631059843765210088086597321410198432761500790964582173,
  11367984325100998769542130099876954210309298654721300929865472103083784362951008378436295011134789632510099579684213009957968421031125892347610109498637152010949863715021123829547610109396847152010939684715020924856972130092485697210308368347295100836834729501,
  103985473612010398547361021166897342510115758963241010076958320411007695832014041867495231008176845239100817684523901114867425931011486742593011129768543210090875963412009087596341021109768351420110976835140210496458712301049645871203091974583162009197458316020879765483120087976548310207998657432100799865743201,
  109847695321008582539706141147954832160109907586231409690574382160946489352710008937654810210954796832100967659342810085345879601209646539728100859457836012085725938061410798743265100949086537214114395847216010960785923140963054798216,
  1128769423510110876954203111087695420130899862347510089986234750111227964835101104796582031110479658201309867954381200986795438102080389652471008038965247010983759468120098375946810208028695347100802869534701106569384712010656938471020289765832410028976583240108948263975100894826397501,
  11586947352101138695732410111869574213011186957421030827864329510082786432950110898654721301089865472103115968743521011396875324101119687542130111968754210308268734295100826873429501082483762951008248376295010823846729510082384672950109597543682100959754368201,
  8754876932100874578326901028928765413002829784165031175867942130104517649832010450764938210875087692314106518693724008741783296051065086932741028908765143211785762194031041567834902087148796325010615687293041040567384912106056827931408705782369410280978146523104217694835010412678394051042076943851087108796235410402673894150870178239645,
  1167389564210093728654391009372865439011167289564310116718956403211671895640230937986543210093798654320111693876542100936287453910093628745390109352847639100935284763901093428567391009342856739011179275436810117927543680111692876543101169187654032116918765402309369874532100936987453201093598476321009359847632010934985673210093498567320111798754362101179875436201,
  1236895472310121689543271010979845321600945784619203124574832619010969483512700077869512304119684359721011857489613021255849627130125389426175000937645289101220796283415124978423165000708961532741231859743260122176982430512118593472600940748162953120965487210311918349527601180784693152,
  1329678342105131784236159012179642830511298943527610109894361275000589547216030008963124075130759483621012376948231501297695832104122859342761000395834127600048694521703096869213407512884395276100297538691420125764859130208985791420631278534972160126784361905208993624817500858539702641,
  1344685732190132689542370111437684215900064789352160001576821390411939768521401275976824103128397658241012737962840150022987651430096598621730409648961270351340865372914132198524307613028694375011301689347052107865749132000608795326141140678241953133067482593112807968521431339853276410119079658241312098732165400020897561342,
  12556789243100115784926310011758429361008656819243700845678903214137607934258101170892416350115082941367137617439852012560792814351355962418370086608921743513706794352810110789426135137167493582012506798241350110582493167135956214387008606891247351371073942856137017349825613698432176501350964218735,
  1459765483201144954763820114298537214600227965843201139792614835008779463582010269864532710007987645231014375984326101428697341250088769845320114162815973401277493658201135847251369000097856423101408237914560037754983620112083275146900029768453210139835197246011975649832010809563824710138854327169001197654832100899346728510,
  1495896473210144689723510404959784326100535768392140091687925410312149752836011274986572130030498532761012738965271400823875691420000398715460212697685430211491986437250144098725316414897685324101479657432801049179842365010197681435020910789245163146298476351014618947365201359874621503030189537264012107952386410000897145632,
  155479658321009317865342901523769854210157475698132004818765432901569753648210001187564329014198645732101241875463290141178543692003129865473100829876432510155197653824015419765483020939876543210154079658431215396587324101521679845230105965874320115196753124800489786534210136967351248000197856342101501874362590031189657432015097843265101249785436210,
  16197453826011459846231705160798453216003187953264101109783426150012879324610513787963215401287896231504106768259104315996487351201587659830124146674938520115075382691401299748326150088784923610502687493201650249734826510119973284601513868127394050877934286501128973248605113886425791300049837216540079893712650400298214370650218796430521,
  1449862431075154896473251014589573216041647894365120163879536241011186793254100157894326150019879352610403587963215401298796421503098789253106416275964231801467859631240159784936521012379583261400258657924103135685732904113187536142900908953726140087986572143013798342765100039867215430005986731540208089714360520868765490321,
  161984653701203698765341201558964732510149796583401213289754623011528697342510169679842315004676985431021688792356410167587432609114087923615400979784562301013897653412014369482731500279658473201166674589312000698674523010817846523910165674985213014696548732011399865743210121986574321009089567341201588954376210122896547312013798465372100039875463210,
  152795843621014287694512301237968452301140796584312003579658432010918953467201079896547231017068943527010509876543210152398547621014257964812301235986472301129498563720113769843527010055987643210129395864720113759483627010054978653210140495687312003549568732011069854732601094986573421009169354872010797956482310]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p1 : audit (reps6p1.filter onlyTriples) paths3_6p1 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p2 : List ℕ := [
  1716874392150170587629310416738647529100925984723610120486572390112438752614901195986372140033598432761011949836271500833786591420007598714360211837685490211700872639154148985763241015197465328011642968347501167186742593009219874326501221978253604120086753294116409638745211220972835614033198347265012498725164300070981734652,
  172687291435005139865472011434869352710166365749812000629786543101682964853710139397684521012139768452011391976482530018298657431009129853467100839874326510051098645273116018967543021600896573412153984732651014318695372401301968547302130096845371200619785634201630964853712018198675342016819645873201631964587302121097648253114797631245800911985437620,
  1566874392510126637845912016679846351200867546891320086724916835012678143926501668674932150086487659231002168394712500212834917650118871493256012613748956200864179265380166198645372011859874631200212468957310086354861972002169284513700213469875210118198473652002139248156700863241986750,
  169698547321012279856342010347958463201098794658320112879546382011729865437120171986543720110298765423101401796485230092298647530103429856437010043986745210169295874361014027698451300923968745201122295836470100429684753101579734562810053985476320109829648537010966975834210096295738461012829453687011259865437210,
  17437846215901104879632510018487936215001457682139041594765983210024387695214012758769231041373976582410127478629301501129876514300893985716402089289517604317408742619531632869437501163168934705213197685413200180789632514110078936215417395438762101590675893124158068493715213707968521431582864397510024078659241313898754362100110897561342,
  1764789653210175476953821011248795632101214879563120121487956310211228759364100334876953120033487695310211938756491201193875649102125987654321012598765432011640679538241164067953821403318796354200331879635402175276598341016426759830411642675983014121187593642012118759364021679654387120167965438710211918765943201191876594302,
  1789765842130178976584210317779684325101758694375210163769548123016376954812030168794326510097789452603109778945260130348795431620034879543160211297583264100308769435120030876943510213787695413201378769541302039765982431009078649250310907864925013128876594132012887659413021279745386120127974538610209698754362100969875436201,
  1785897346201161489763125017957682391041304967835120027486793152013627645389010134978326510122397862514009849872651030223879621540098389726150413528765490311541978532640178198734260516109876321541540798536241173176584392017306758493211059658724310027068793512413006978315241679875264301158197856423015807985624311019768514320013079832561402207896251431220798621543,
  17769853472100207984253610132698547203113269854720130206948235710036796845203103679684520131763895764210174386475291017438647529011446957348120144695734810210298762543101029876254301160098653724116009865372140360986425731036098642571317729583746101602968573041160296857301413209584276311320958427613174984672531017498467253011799854376120179985437610214419753846201441975384602,
  180675983421016478659421301647865942103121798642503112179864250131709876541320170987654130218037589642101644869572130164486957210306138675942100993879526041099387952601412258796413201225879641302061986573421009928759360410992875936014122487695132012248769513021212984675031121298467501309498765342100949876534201,
  17187645913201718764591302180867935421017587954623101136874925310059867539412005986753941021237895631420123789563140218179865342101487548639120148754863910206078569243100999768435120099976843510209278695314200927869531402175974386521012398647251301239864725103112984627531010989756243101098975624301,
  180865947321018086594723101808564971032180856497102312487654329101248765432901124876543921012487654392011809658743210180965874231018095678410321809567841023124576834291012457683429011245768349210124576834920112447638529101244763852901124476385921012447638592011243764582910124376458290112437645892101243764589201,
  1741786543290183486935271007597685432100303978654201182476598321016858639247101394875936120090397684520113927853916400122976584310128298546371002998765432101859876543201174987645231018495482376101831689537240146186954730214606894537120300798562431182167589234006296548732010380685943712012179685342016816832974500381865497302090079648253113398724365101281895647320,
  1899763824150188976584310214498753461201877968543102179785346290118286943725101687695482130104869547310218676839254100548674325901140798231465001397865423010379875436120183963824751015896483571020758657391420033976854230102498675431201658692735410133864273590113979538126400129865742301119896574312014187921654300148754362190127985437612009898643572100529875436210,
  188987652143018898765214031498975426130149897542610319075896432101777895362410064976835421011568579423100428769452130042876945210304387694253101008679425130100867942510313078695214301307869521403175986574321015989657412301598965741203146976582413014697658241030169876543210097987635412009798763541021298976541320129897654130208898765143200889876514302,
  18998765314201499786532401178987635204115579845263100458976345012134786543129019287954630121607896452130191859763421015367485391200558467539102169968742531016997682541300638756342190143796845123004697865423101008967452130184865374291017387536429101439875634120100978563420113089756421301839785463210164987546312015998754623101429786543210099978654321001598764531201238976541320,
  17287645293100579875632401103986725403117889564371021328967354120152789356241004297854631021828795426310164978543610214289756324100998975632401019987635412019179486532101868647593120148874653290116978593624101009758364012140896753241004989675324010979867354120130985476320116398547362011299865743120114875436219011098564372101099876543210,
  17778964531021827965834210182796583412017579658341021316875342190131687534291005698765432010569876543021177389465710216958694732101695869473120043496857310218249685372101824968537120175496853710210138765421901013876542910169386497521016938649751200433965874102101287564319010128756439101079764352180107976435281013128735461901312873546910,
  1857856314920185785631490206597863542101168763952410045978536204104597853620141779786524310178978632504117897863250141609784621530160978462150319086975432101929658723140192965872310417798674523101499768352041149976835201418798675214301879867521403044875964321013487536491201348753649102161976582413016197658241030209876543210103986725403110398672540131329863751420132986375140214598765143201459876514302,
  18859874321601933765498102187578943612015028754631901583967481502133268547903103439876254100913897625140026398765410203738976214500262978561403120268754903118809783412651920896473521187079834162519218697453201632976835410104289673514015829768451030381976832540150985673140213316587409321630967384512038096738524110408693715420489876215430034097826451303708792641530910879261543,
  1786985437120108587963241005779864321501327986352104154695487321018869458372101715846792130145596784210305668493725101037954382160170683942751006697365814200509857631402102489315706217819845376200571984632750132198365270409398721540631542958473610149295847316018829485376101711847692530145196874250314419682450731491954873260144096284517310319534827601020891357462,
  155769584321017273829416500518296574310155819475236013469857432011898195427360161829654730110381954736201554698573210189569824371017225874961301035298746310189469285371017295847261301034297856310172438927165005172956843101706289453710066987654321015551974823601344987563201161609845372105161987534201615094863721051519786342018921945873601614295687301103719458362019398743265101709186547320,
  19459687432101817958462310181795846213018179584621031136879534210113687953412011368795341021948965473210181895764231018189576421301818957642103113987635421011398763541201139876354102113978365421011397836541201139783654102113378956421011337895641201133789564102,
  188789564320119658679324101596978543201182697438251010469754832011107985642301188398546720114549876531201453897564120196268739541015937984562010779675348210059987654230102598765431201957698542310186965487213006797635428011822794836510104379584620114239768415200153986752401088498675312014217964835200152896573401088389657412011028954673010329876543210]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p2 : audit (reps6p2.filter onlyTriples) paths3_6p2 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p3 : List ℕ := [
  1986794583210191896574231019189657421300689764538102152798645321015279864531200647986453102105587643129010558764319201546987542301154698754203115458976423011545897642031197945786321019096584721031169768543102152489675321015248967531200644896753102105478653129010547865319201969785463210196978546312018097854631021629765341280162976534182011198765432101119876543120,
  198796835421019596583472101959658347120181976845310211568794351021116879543201111687954302110898765432011089876543021108978564320110897856430211988967534210195865943721019586594371201818769543102115987634510211198764532011119876453021115978364510211197846532011119784653021115378946510211147895632011114789563021,
  1877896543201196675983241018387659421301597865943102139798642153001889765423010877986543120193976432580106998765431201874895673201196375896241018347695821301594869573102183387942651015848795362011423879521640019597864230102259876431201832874936510158387594620114228759316400194976852301022498675312013929846715300184975682301087498567312010698754362100479876543210,
  189978542163007098765324011619786542130201786435290118789765421302006589734210192769584120316087965342011997536942810184756824931017385673429011527968325410072865749312004298675342011436789421530046896753240102797865421301828965724310183976583412016498657342011656584791320062876453129014697856421301689875463210163987546321010497854623101409876543210049987654321003598765431200928796541320,
  174568742319014567935842101457693425801050578294316005075823194061745987243160117487621950318761947358021456193854270069618372940518760943758120696083279415145709324586105070821394561178476952130174068742139518716945873201870694583721145079358241606916839472501451693428507069068394275105007829413651740987241365187129485736018721947385061870294853761145019385247618720943785161451093248567,
  20247695213801856875321940201386475921015449768352101885976831240187597683120416159843760211939764358210056987652431005159873261400365987326104170987652143006998765214031444986271053185987352164019239784650212012867459310154297863541007029784361501602987436105188297863154018729786315041791876259043192097486532107019748362501601984736205179087265914316109834765210511983726540036198372650409398721650431440982671453,
  1968365947210141897654312003183976542011997854926310196815649723016278549362011508976432501031807956423111791674532801969365874210141597683412003163978452011414976385120031539748620114139764581200314397568201095987654321020298765432011179876543210199985476231019691567842301629854763201150497682350103150798462311503976284501031607948523115029763485010314079658231,
  19757689432102007859462310200785946213019068794531021557986534210155798653412006579865431021547986542310154798654213020297654312802029765431820197976458321020098576423102009857642130190987654310215569873542101556987354120065698745310215469874523101546987452130155598376421015559837641200655984763102154598476231015459847621301553985674210155398567412006549856731021544985672310154498567213010898765432101089876543120,
  18978936254101897893625401183698754321018369875432011686985473210168698547320111279846253101894983265710189498326570102039876542100202897564310072987643521007298764352011832897453610183289745360106198765432102038693754210186987465321018698746532011434985736210143498573620116828957436101682895743601016398675421014328953764101432895376401016289657431004198754362101123894265710,
  204796853421020397645382101919875643120191987564310215358763249101535876324901152698754321015269875432010646987543210155698753421015569875342010656987543210155589763421015558976342010655897643210200976845312020097684531021169768543210153378652491015337865249011525897643210152589764320106458976432101999765243810199976524380119698764532101969876453201180987645321011598764352101139876534210,
  1684597683210168549673821007132758946101579876543210053298765431020549685372101792978653410071318576492003832978654101685176928340167298674531016841679238500383187945620053917683542020594658732101799276835410168157968234016792876543100711387546920038239875641016814697328500381389754620053197865342020519865327402011986543702179198765432020109685473122019065874312038127986453003821789465301671968743520,
  206478965312018528765431902052867435910155397846251018939785641201493987564210074387569241018929758461300703986754210189498362751018839856472101729876543210057298765431017198765431201859875634120200187693542019209875463210741876529430045298765431007019876452302002879653410205186475392019229857643011551974826530045198674532014919857462302059873265410201987436521018919863725401782986574310188198657423017819856473200571986745320,
  20134876529101472167453980054246875930105442685790311512347658901201408657912320132678549012014956870132054297865431015128674539100544167583092054308657924105439568702141473956478021201048675921320123675840912019456780312151917654328005413876549200541467853902054038675942114793567482010549356780124201197865243020112687594032012168579043201097685423120190765843211479876543210054097685341205490765831421510974658321,
  20523765849101532386547910186938765421018639867541201482387654910205396875412019243897652101924176895230073986543721015339648571200553986754120186916587423006798765432101483975864120205936785421019234879651201921478695320153936845721007389645371200559387654210186196857432014893785642100678975643120205198657432019223986754101923296875140192126978534019221679854301531946587320055196857432005591658742301481957684320,
  2055768432910205576843290120746789532101844875263910184487526390118269875432101826987543201175698754321007498765432100749876543201044987654321020527863459102052786345901177489765321017738795642102038479652310073976543281007397654328012073687594210184385762491018438576249011694897653210169489765320104359876432101693879564210169387956420104339784652101823978456210182397845620117539784562100609876543210,
  207684397521016568794523101656879452301165678492531016567849253010718673492510071867349250103968745932102069876543210206987654320117698765432101769785634210207984763251016548756932101654875693201071476895321007147689532011659876234510165987623450103957869243100714679835210071467983520116597826435101659782643501039587964231016528739654101652873965401039978256341003998752364100392873954610,
  20089376542102008937654201190892657431020486397452102039487653210191953876421019195387642012049628475310078587934261007858793426011918529674310191852967430106894876532102005936784210200593678420120393867542101919437865210191943786520119598765432101959876543201181983765421020079285643102007928564301190693875421020069258743102006925874301190593786421019079256843101918426975310191842697530106893867542101817829564310,
  19778965432101977896543201197789654302120898765432102049847653210204984765312020498476531022049836754210204983675412020498367541021987489653210198748965320119874896530212046389754210204638975412020463897541021989847653210198984765320119898476530211976987543210197698754320119769875430211975894763210197589476320119758947630211975984673210197598467320119759846730211989836754210198983675420119898367540211949876543210]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p3 : audit (reps6p3.filter onlyTriples) paths3_6p3 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p4 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p4 : audit (reps6p4.filter onlyTriples) paths3_6p4 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p5 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p5 : audit (reps6p5.filter onlyTriples) paths3_6p5 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p6 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p6 : audit (reps6p6.filter onlyTriples) paths3_6p6 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p7 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p7 : audit (reps6p7.filter onlyTriples) paths3_6p7 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p8 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p8 : audit (reps6p8.filter onlyTriples) paths3_6p8 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p9 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p9 : audit (reps6p9.filter onlyTriples) paths3_6p9 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p10 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p10 : audit (reps6p10.filter onlyTriples) paths3_6p10 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p11 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p11 : audit (reps6p11.filter onlyTriples) paths3_6p11 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p12 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p12 : audit (reps6p12.filter onlyTriples) paths3_6p12 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p13 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p13 : audit (reps6p13.filter onlyTriples) paths3_6p13 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p14 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p14 : audit (reps6p14.filter onlyTriples) paths3_6p14 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p15 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p15 : audit (reps6p15.filter onlyTriples) paths3_6p15 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p16 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p16 : audit (reps6p16.filter onlyTriples) paths3_6p16 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p17 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p17 : audit (reps6p17.filter onlyTriples) paths3_6p17 (steps 3 reps7) := by
  decide +kernel

private def paths3_6p18 : List ℕ := [
  ]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step3_6p18 : audit (reps6p18.filter onlyTriples) paths3_6p18 (steps 3 reps7) := by
  decide +kernel

private def paths3_6 := paths3_6p0 ++ (paths3_6p1 ++ (paths3_6p2 ++ (paths3_6p3 ++ (paths3_6p4 ++ (paths3_6p5 ++ (paths3_6p6 ++ (paths3_6p7 ++ (paths3_6p8 ++ (paths3_6p9 ++ (paths3_6p10 ++ (paths3_6p11 ++ (paths3_6p12 ++ (paths3_6p13 ++ (paths3_6p14 ++ (paths3_6p15 ++ (paths3_6p16 ++ (paths3_6p17 ++ (paths3_6p18))))))))))))))))))
private theorem step3_6 : audit (reps6.filter onlyTriples) paths3_6 (steps 3 reps7) :=
  audit_three step3_6p0 (audit_three step3_6p1 (audit_three step3_6p2 (audit_three step3_6p3 (audit_three step3_6p4 (audit_three step3_6p5 (audit_three step3_6p6 (audit_three step3_6p7 (audit_three step3_6p8 (audit_three step3_6p9 (audit_three step3_6p10 (audit_three step3_6p11 (audit_three step3_6p12 (audit_three step3_6p13 (audit_three step3_6p14 (audit_three step3_6p15 (audit_three step3_6p16 (audit_three step3_6p17 (step3_6p18))))))))))))))))))

private def paths4_0p0 : List ℕ := [
  1987654321000198756432100019875463210001987543621000198754326100019875432160001987543210600198576432100019857463210001985743621000198574326100019857432160001985743210600198547632100019854736210001985473261000198547321600019854732106001985437621000198543726100019854372160001985437210600198543276100019854327160001985432710600198543217600019854321706001985432107600195876432100019587463210001958743621000195874326100019587432160001958743210600195847632100019584736210001958473261000195847321600019584732106001958437621000195843726100019584372160001958437210600195843276100019584327160001958432710600195843217600019584321706001958432107600195487632100019548736210001954873261000195487321600019548732106001954837621000195483726100019548372160001954837210600195483276100019548327160001954832710600195483217600019548321706001954832107600195438762100019543872610001954387216000195438721060019543827610001954382716000195438271060019543821760001954382170600195438210760019543287610001954328716000195432871060019543281760001954328170600195432810760019543218760001954321870600195432180760019543210876001598764321000159874632100015987436210001598743261000159874321600015987432106001598476321000159847362100015984732610001598473216000159847321060015984376210001598437261000159843721600015984372106001598432761000159843271600015984327106001598432176000159843217060015984321076001594876321000159487362100015948732610001594873216000159487321060015948376210001594837261000159483721600015948372106001594832761000159483271600015948327106001594832176000159483217060015948321076001594387621000159438726100015943872160001594387210600159438276100015943827160001594382710600159438217600015943821706001594382107600159432876100015943287160001594328710600159432817600015943281706001594328107600159432187600015943218706001594321807600159432108760015498763210001549873621000154987326100015498732160001549873210600154983762100015498372610001549837216000154983721060015498327610001549832716000154983271060015498321760001549832170600154983210760015493876210001549387261000154938721600015493872106001549382761000154938271600015493827106001549382176000154938217060015493821076001549328761000154932871600015493287106001549328176000154932817060015493281076001549321876000154932187060015493218076001549321087600154398762100015439872610001543987216000154398721060015439827610001543982716000154398271060015439821760001543982170600154398210760015439287610001543928716000154392871060015439281760001543928170600154392810760015439218760001543921870600154392180760015439210876001543298761000154329871600015432987106001543298176000154329817060015432981076001543291876000154329187060015432918076001543291087600154321987600015432198706001543219807600154321908760015432109876]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_0p0 : audit reps0p0 paths4_0p0 (steps 4 reps1) := by
  decide +kernel

private def paths4_0 := paths4_0p0
private theorem step4_0 : audit reps0 paths4_0 (steps 4 reps1) :=
  step4_0p0

private def paths4_1p0 : List ℕ := [
  365498732100036549837210003654983271000365498321700036549832107003654938721000365493827100036549382170003654938210700365493287100036549328170003654932810700365493218700036549321807003654932108700365439872100036543982710003654398217000365439821070036543928710003654392817000365439281070036543921870003654392180700365439210870036543298710003654329817000365432981070036543291870003654329180700365432910870036543219870003654321980700365432190870036543210987003564987321000356498372100035649832710003564983217000356498321070035649387210003564938271000356493821700035649382107003564932871000356493281700035649328107003564932187000356493218070035649321087003564398721000356439827100035643982170003564398210700356439287100035643928170003564392810700356439218700035643921807003564392108700356432987100035643298170003564329810700356432918700035643291807003564329108700356432198700035643219807003564321908700356432109870035469873210003546983721000354698327100035469832170003546983210700354693872100035469382710003546938217000354693821070035469328710003546932817000354693281070035469321870003546932180700354693210870035463987210003546398271000354639821700035463982107003546392871000354639281700035463928107003546392187000354639218070035463921087003546329871000354632981700035463298107003546329187000354632918070035463291087003546321987000354632198070035463219087003546321098700254398762100025439872610002543987216000254398721060025439827610002543982716000254398271060025439821760002543982170600254398210760025439287610002543928716000254392871060025439281760002543928170600254392810760025439218760002543921870600254392180760025439210876002543298761000254329871600025432987106002543298176000254329817060025432981076002543291876000254329187060025432918076002543291087600254321987600025432198706002543219807600254321908760025432109876,
  589765432100058976542310005897654213000589765421030058976524310005897652413000589765241030058976521430005897652140300589765210430058976254310005897625413000589762541030058976251430005897625140300589762510430058976215430005897621540300589762150430058976210543005987654321000598765423100059876542130005987654210300598765243100059876524130005987652410300598765214300059876521403005987652104300598762543100059876254130005987625410300598762514300059876251403005987625104300598762154300059876215403005987621504300598762105430059786543210005978654231000597865421300059786542103005978652431000597865241300059786524103005978652143000597865214030059786521043005978625431000597862541300059786254103005978625143000597862514030059786251043005978621543000597862154030059786215043005978621054300597685432100059768542310005976854213000597685421030059768524310005976852413000597685241030059768521430005976852140300597685210430059768254310005976825413000597682541030059768251430005976825140300597682510430059768215430005976821540300597682150430059768210543004987654321000498765431200049876543102004987654132000498765413020049876541032004987651432000498765143020049876514032004987651043200498761543200049876154302004987615403200498761504320049876105432]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_1p0 : audit reps1p0 paths4_1p0 (steps 4 reps2) := by
  decide +kernel

private def paths4_1 := paths4_1p0
private theorem step4_1 : audit reps1 paths4_1 (steps 4 reps2) :=
  step4_1p0

private def paths4_2p0 : List ℕ := [
  79546328710007954632817000795463281070079546321870007954632180700795463210870079543628710007954362817000795436281070079543621870007954362180700795436210870079543268710007954326817000795432681070079543261870007954326180700795432610870066543219870006654321980700665432190870066543210987007594632871000759463281700075946328107007594632187000759463218070075946321087007594362871000759436281700075943628107007594362187000759436218070075943621087007594326871000759432681700075943268107007594326187000759432618070075943261087006564321987000656432198070065643219087006564321098700754963287100075496328170007549632810700754963218700075496321807007549632108700754936287100075493628170007549362810700754936218700075493621807007549362108700754932687100075493268170007549326810700754932618700075493261807007549326108700654632198700065463219807006546321908700654632109870063216549870006321654980700632165490870063216540987006321564987000632156498070063215649087006321564098700632154698700063215469807006321546908700632154609870059432108765,
  1064953872100106495382710010649538217001064953821070106495328710010649532817001064953281070106495321870010649532180701064953210870106493587210010649358271001064935821700106493582107010649352871001064935281700106493528107010649352187001064935218070106493521087009654329871000965432981700096543298107009654329187000965432918070096543291087009654321987000965432198070096543219087009654321098701195432876100119543287160011954328710601195432817600119543281706011954328107601195432187600119543218706011954321807601195432108760109465387210010946538271001094653821700109465382107010946532871001094653281700109465328107010946532187001094653218070109465321087010946358721001094635827100109463582170010946358210701094635287100109463528170010946352810701094635218700109463521807010946352108700945632987100094563298170009456329810700945632918700094563291807009456329108700945632198700094563219807009456321908700945632109870093526498710009352649817000935264981070093526491870009352649180700935264910870093526419870009352641980700935264190870093526410987009352469871000935246981700093524698107009352469187000935246918070093524691087009352461987000935246198070093524619087009352461098700894321876500089432187605008943218706500894321807650089432108765,
  149876321540014987632150401498763210540149876231540014987623150401498762310540149876213540014987621350401498762130540138976210543014897632154001489763215040148976321054014897623154001489762315040148976231054014897621354001489762135040148976213054013987621054301487963215400148796321504014879632105401487962315400148796231504014879623105401487962135400148796213504014879621305401397862105430148769321540014876932150401487693210540148769231540014876923150401487692310540148769213540014876921350401487692130540139768210543012987621054301298761205430129876102543,
  178769325410017876932514001787693251040178769321540017876932150401787693210540178769235410017876923514001787692351040178769231540017876923150401787692310540149543218760014954321870601495432180760149543210876017786932541001778693251400177869325104017786932154001778693215040177869321054017786923541001778692351400177869235104017786923154001778692315040177869231054014594321876001459432187060145943218076014594321087601776893254100177689325140017768932510401776893215400177689321504017768932105401776892354100177689235140017768923510401776892315400177689231504017768923105401454932187600145493218706014549321807601454932108760169873216540016987321650401698732160540169873210654015876921543001587692154030158769215043015876921054301587691254300158769125403015876912504301587691205430125432109876,
  189543821076018954328107601895432180760189543210876018594382107601859432810760185943218076018594321087601854938210760185493281076018549321807601854932108760185439821076018543928107601854392180760185439210876,
  199865743210019986574320101998657430210199865473210019986547320101998654730210199865437210019986543720101998654370210188976543210020876594321001968957432100196895743201019689574302101968954732100196895473201019689547302101968954372100196895437201019689543702101879865432100196859743210019685974320101968597430210196859473210019685947320101968594730210196859437210019685943720101968594370210187968543210018594387621001859437862100185943768210]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_2p0 : audit reps2p0 paths4_2p0 (steps 4 reps3) := by
  decide +kernel

private def paths4_2 := paths4_2p0
private theorem step4_2 : audit reps2 paths4_2 (steps 4 reps3) :=
  step4_2p0

private def paths4_3p0 : List ℕ := [
  14985432610701498543216070149854321067014958432610701495843216070149584321067014954832610701495483216070149548321067014385492610701438549216070143854921067014593248610701459324816070145932481067014358492610701435849216070143584921067014539248610701453924816070145392481067014354892610701435489216070143548921067014532948610701453294816070145329481067,
  177496352180017749635210801774963251800177496325108017749632158001774963215080166495321087017749365218001774936521080177493625180017749362510801774936215800177493621508016649352108701575410632980157541036298015754103269801895210643870189521046387018952104368701794763521800179476352108017947632518001794763251080179476321580017947632150801694653210870179473652180017947365210801794736251800179473625108017947362158001794736215080169463521087015457106329801545710362980154571032698015150746329801515074362980151507432698015150476329801515047362980151504732698,
  256532174980025653217490802565321740980256532147980025653214790802565321470980246543210987025563742198002556374219080255637421098025563472198002556347219080255634721098024564103298702343769528100234376952180023437695210802343769258100234376925180023437692510802254763219800225476321908022547632109802343796528100234379652180023437965210802343796258100234379625180023437962510802254736219800225473621908022547362109802245721639800224572163908022457216309802245721369800224572136908022457213609802194532108760204316952870020431695280702043169520870204316925870020431692580702043169250870195426310987020431965287002043196528070204319652087020431962587002043196258070204319625087019542361098701945210639870194521036987,
  3156893472100315689342710031568934217003156893421070305649328710030564932817003056493281070305649321870030564932180703056493210870296945328710029694532817002969453281070296945321870029694532180702969453210870306293458710030629345817003062934581070306293451870030629345180703062934510870275942318760027594231870602759423180760275942310876029964352871002996435281700299643528107029964352187002996435218070299643521087030269435871003026943581700302694358107030269435187003026943518070302694351087027954321876002795432187060279543218076027954321087602929543687100292954368170029295436810702929543618700292954361807029295436108702829543187600282954318706028295431807602829543108760281945328760028194532870602819453280760281945320876028914352876002891435287060289143528076028914352087602719243587600271924358706027192435807602719243508760269832107654,
  346539842710034653984217003465398421070346539824710034653982417003465398241070335649321870033564932180703356493210870346935842710034693584217003469358421070346935824710034693582417003469358241070335946321870033594632180703359463210870336241953870033624195380703362419530870336241935870033624193580703362419350870325942310876034963854271003496385421700349638542107034963852471003496385241700349638524107033364952187003336495218070333649521087033264915387003326491538070332649153087033264913587003326491358070332649135087032954321087603598432107650349836542710034983654217003498365421070349836524710034983652417003498365241070333946521870033394652180703339465210870332946153870033294615380703329461530870332946135870033294613580703329461350870329345210876033924165387003392416538070339241653087033924163587003392416358070339241635087032394251087603219420538760321942035876,
  0,
  36987542310603698754213060369875421036036987524310603698752413060369875241036036897542310603689754213060368975421036036897524310603689752413060368975241036036879542310603687954213060368795421036036879524310603687952413060368795241036,
  3848791032650384879102365039476938215003947693821050394769381250039476938120503649635210870394769832150039476983210503947698312500394769831205036496325108703639641052870363964102587039467938215003946793821050394679381250039467938120503646935210870394679832150039467983210503946798312500394679831205036469325108703636941052870363694102587038987432106503898742310650373769281054037376928015403737698210540373769820154,
  403876519204040387651902404037865192040403786519024040376851920404037685190240403765819204040376581902404098765132040409876513024040978651320404097865130240409768513204040976851302404097658132040409765813024,
  469874321065045987524316004598752431060459875241360045987524130604487692310540438763192054043876319025404689743210650458975243160045897524310604589752413600458975241306044786923105404378631920540437863190254046879432106504587952431600458795243106045879524136004587952413060447689231054043768319205404376831902540429874213065042987421036504198741320650419874130265,
  519785423610051978542316005197854231060455964321870045596432180704559643210870519875423610051987542316005198754231060455694321870045569432180704556943210870483879421650048387942160504838794210650504879312650050487931260505048793120650414653210987049987432165004998743216050499874321065045196342587004519634258070451963425087040984321076504997843216500499784321605049978432106504516934258700451693425807045169342508704094832107650481874923650048187492360504818749230650421654320987042065342198704798732106540410652314987,
  494865293170049486529310704948652913700494865291307046496532108704946852931700494685293107049468529137004946852913070464695321087049465829317004946582931070494658291370049465829130704646593210870473654192087047365419028704998652431700499865243107049986524137004998652413070462965341087046196530428704619653024870499685243170049968524310704996852413700499685241307046269534108704616953042870461695302487049965824317004996582431070499658241370049965824130704626593410870461659304287046165930248704796541320870479654130287]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_3p0 : audit reps3p0 paths4_3p0 (steps 4 reps4) := by
  decide +kernel

private def paths4_3p1 : List ℕ := [
  0,
  0,
  52875463910205287546390120528754369102052875436901205285746391020528574639012052857436910205285743690120528547639102052854763901205285473691020528547369012,
  53985473201605398543720160539854327016053958473201605395843720160539584327016053954873201605395483720160539548327016,
  54976854210305497685420130549765842103054976584201305497654821030549765482013054796854210305479685420130547965842103054796584201305479654821030547965482013054769854210305476985420130547695842103054769584201305476954821030547695482013,
  54297683105405429763810540569743658021055975364812005597536481020529683721054055975346812005597534681020529683271054054198376205405318765490320559735648120055973564810205296387210540559735468120055973546810205296382710540541938762054053186754903205398547610320539854671032,
  0,
  5753619284700573652847910057635289147005756347829100575369128470057365824791005763582914700575637482910,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_3p1 : audit reps3p1 paths4_3p1 (steps 4 reps4) := by
  decide +kernel

private def paths4_3 := paths4_3p0 ++ (paths4_3p1)
private theorem step4_3 : audit reps3 paths4_3 (steps 4 reps4) :=
  audit_append step4_3p0 (step4_3p1)

private def paths4_4p0 : List ℕ := [
  32438796251003243879621500324387962105032438792651003243879261500324387926105032438976251003243897621500324389762105032438972651003243897261500324389726105,
  3454379106280345437910268034543971062803454397102680344531079628034453107926803445310976280344531097268034345796210803434579261080343459762108034345972610803332159684070333215968047033231689540703323168950470333219568407033321956804703323186954070332318695047,
  356472951830035647295180303564729158300356472915803035687295143003568729514030356872915430035687291540303594726518300359472651803035947261583003594726158030359872651430035987265140303598726154300359872615403,
  37845627310903784562371090408432769510040843276915003985437621090408432796510040843279615003985437261090397534810629039753481026903684530726190368453072169036845302761903684530271690389543072618038954307216803895430276180389543027168037246581073903724658103790360435861729036043586127903604358167290360435816279,
  446789354210044678935241004467893521400435689342107042674932510804267493215080426749321058041794532610804179453216080417945321068042729346510804272934615080427293461058041974352610804197435216080419743521068042279436510804227943615080422794361058041295437610804129543716080412954371068,
  51856341729005185634172090518563412790051856341270905075643210980547934562180054793456210804675346210980537934265180053793426510805379342615800537934261508052693425108704575234061980457523401698051165348729005116534872090511653482790051165348270905026543710980491643507298049164350279804904635172980490463512798048943652108704793254061870479325401687046235467109804502534761980450253471698,
  55763985241005576398521400557639852104055763982541005576398251400557639825104055793685241005579368521400557936852104055793682541005579368251400557936825104055973865241005597386521400559738652104055973862541005597386251400559738625104055983765241005598376521400559837652104055983762541005598376251400559837625104,
  6074529631080607452936108059743896251005974389621500586437952108059743892651005974389261500586437925108057754831062905775483102690567430962518056743096215805674309265180567430926158060945276310806094527361080599438762510059943876215005894376521080599438726510059943872615005894376251080573548710629057354871026905715480736290571548073269057154803762905715480372690569430762518056943076215805694307265180569430726158,
  64674325918006467432591080676789325410066674392518006667439251080667649321580066764932150806156432190870647935421680064793542160806272564310980627043561298066619243578006661924357080655832914076061693142058706497345261800649734526108062275463019806207453621980661694237580066169423750806196341250870658539210476063925834107606419532476800641953247608062126534709806221635407980631285439076062013645279806210346572980610913246587,
  706735421980070673542190807067354210980715943621870071594362180707159436210870696053241987075985432671007598543261700759854326107073965432187007396543218070739654321087070273456198007027345619080702734561098074981432576007498143257060749814325076068952431087607341592368700734159236807073415923608707298432107650712946351870071294635180707129463510870705136247980070513624790807051362470980693156420987070413265798007041326579080704132657098069215463098706940523619870684029135876,
  828546217390082854621730908285462137900828546213709081754632109808784937652100878493762510086749365218008674936521080857493615280085749361520808574936125800857493612508084649352108707985431762900798543176209079854317269007985431726090787543261098077754310629807775431026980839543261087082256481739008225648173090822564813790082256481370908135647210980802564017398080256401379808005462173980800546213798079153487629007915348762090791534872690079153487260907825347610980771534706298077153470269807694320651870769432061587,
  936749352810093674935218009367493521080946539824710094653982417009465398241070925649321870092564932180709256493210870937245936810093724593618009372459361080907256431980090725643190809072564310980907153462980090715346290809071534620980926142935870092614293580709261429350870885942310876093274953681009327495361800932749536108090275463198009027546319080902754631098090175436298009017543629080901754362098092164923587009216492358070921649235087088954321087609198432107650901256347980090125634790809012563470980899145320876090215364798009021536479080902153647098089194352087608909432518760880942135876,
  978943527610097894352716009789435271060978943521760097894352170609789435210760965943128760096594312870609659431280760965943120876097984325761009798432571600979843257106097984325176009798432517060979843251076096954321876009695432187060969543218076096954321087609749853276100974985327160097498532710609749853217600974985321706097498532107609649513287600964951328706096495132807609649513208760963915428760096391542870609639154280760963915420876096193452876009619345287060961934528076096193452087609691342587600969134258706096913425807609691342508760959832107654,
  99654298731009965429871300984653982107099659248731009965924871300984693582107098651309842709865130982470996952847310099695284713009849638521070986153908427098615390824709969825473100996982547130098498365210709861935084270986193508247098691305842709869130582470999652874310099965287413009826539841070981653980427098165398024709996825743100999682574130098269358410709816935804270981693580247098961308542709896130852470999862754310099986275413009829638541070981963850427098196385024709891638054270989163805247099987265431009998726541300982983654107098198365042709819836502470989183605427098918360524709898130654270989813065247]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_4p0 : audit reps4p0 paths4_4p0 (steps 4 reps5) := by
  decide +kernel

private def paths4_4p1 : List ℕ := [
  10053692847101005369284701100356947821010035694782011005369824710100536982470110035697482101003569748201,
  10198752641301019875264103101987526143010198752614031018975264130101897526410310189752614301018975261403,
  102987652431010298765241301029876524103102978652431010297865241301029786524103,
  1079765824310107976582413010268943251071017963420518101796342015810348569203171034856920137106985462310710597548132061059754813026104984362051710498436201571010936427518101093642715810308659243171030865924137,
  1044875261930104487526190310448752169301044875216903104478526193010447852619031044785216930104478521690310498752614301049875261403104987521643010498752164031049785261430104978526140310497852164301049785216403,
  108987621543010898762154031088976215430108897621540310887962154301088796215403,
  111598642310711448765913201133764981205110697532104811158964231071144786591320113367498120511067953210481094985621037112387549021611119846325071100973512648111189463250711007935126481090986512437,
  0,
  117986532140711798653210471169846235107110984621530711098462150371178965321407117896532104711689462351071108946215307110894621503711598652143071159865214037,
  121695742318012169574231081146824391570114682439150710869453210871223754981260122375498120611557643210981095734621098118594631208711256132904871211954732680121195473260812019654320871200964523187108094351268711507634125981190956423187109073641259811919546320871180943621587,
  120987326514012098732651041209873261540120987326150412089732651401208973265104120897326154012089732615041208793265140120879326510412087932615401208793261504,
  1238743210596123874321095612198632754101219863275140116975326410811197532604181119753260148117974320651811797432061581237843210596123784321095612189632754101218963275140116795326410811179532604181117953260148117794320651811779432061581198763205419119876320514911887521643091188752164039,
  1242376548901124236754890112423657489011242365478901,
  1254987523106127387649102512548975231061273786491025125487952310612737684910251263876491025125098753214612508975321461250879532146]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_4p1 : audit reps4p1 paths4_4p1 (steps 4 reps5) := by
  decide +kernel

private def paths4_4p2 : List ℕ := [
  1295987423106132587629143013148652913071285976321048129589742310613257862914301314685291307128579632104812958794231061325768291430131465829130712857693210481304765190328129198743250612809763125481291897432506128079631254812918794325061280769312548,
  135587492316013558749231061385863291470138586329140712559643210871355784923160135578492310613856832914701385683291407125569432108713747652913801374765291308134476532109813348739120651364652190387135187493256013518749325061291965342087129096532418712509643125871351784932560135178493250612916953420871290695324187125069431258713407653124981330873921465,
  12839854210761283895421076134398452107613898754213601389875421306131987432106512819845230761279853201476138978542136013897854213061319784321065128189452307612795832014761341985423076139187439026513908734912651369874310265,
  1322985341760132298534170613229853410761372984531760137298453170613729845310761301984230765132928543176013292854317061329285431076137928435176013792843517061379284351076130918432076513219835427601321983542706132198354207612498732106541371985432760137198543270613719854320761261954320876126095342187612690532418761300982431765,
  140387651492014038765149021403786514920140378651490214037685149201403768514902140987651432014098765143021409786514320140978651430214097685143201409768514302,
  14598765243101459876524130144978542310614248753192061424875319026145978652431014597865241301449875423106142478531920614247853190261414985621307141498562103714398754132061439875413026142987351420614298735140261429783514206142978351402614119865243071411986524037,
  1499678542310145568943217014556894321071473985462170147398546210714898754312601489875431206143456932108714561839425701456183942507140598342107614791865423701479186542307141517643209814150734621981435062931487145168934257014516893425071409584321076147198564237014719856423071411574632098141057436219814305692314871469874321065140098324157614101763425981411073642598,
  146437651982014643765198021464367519820146436751980214643657198201464365719802146497651382014649765138021464967513820146496751380214649657138201464965713802146947651832014694765183021469467518320146946751830214694657183201469465718302146987651432014698765143021469867514320146986751430214698657143201469865714302,
  1508756439210150875643920115085764392101508576439201,
  1519875642103151987546210315198576421031519857462103,
  15298675432101529867543201152986574321015298657432011529687543210152968754320115296857432101529685743201,
  1524386792105154916572830415398765432101509468732105152138762940515131765829041519175628304150306879124515220876149351529086741235,
  155987546320115598574632011559854763201,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_4p2 : audit reps4p2 paths4_4p2 (steps 4 reps5) := by
  decide +kernel

private def paths4_4p3 : List ℕ := [
  156976854203115697658420311567968542031156796584203115676985420311567695842031,
  1579875643201157987546320115798576432011579857463201,
  0,
  1599867432105157785639102415887652390141599687432105157758639102415886752390141569768431025,
  15989675413201598967541302159896574132015989657413021598697541320159869754130215986957413201598695741302,
  160386754910216038657491021603865479102160368754910216036857491021603685479102,
  161376852901416137658290141629867532104158985743102616298657321041589854731026161985762301416296875321041589587431026162968573210415895847310261619587623014,
  16597854320161649876543120159479853210616498756431201594795832106160978543201616228674931051639786432015162286479310516397846320151590798523146159079582314616208674391251620864739125,
  1633786592104163378569210416338765921041633875692104,
  156498531207616135849210761649876432150164987643210515598673210541562985134076160978632105416598763210541563589421076156158924307616036879120541619485312076,
  16696745123801669674152380,
  0,
  1677659423180167765924318016776954231801677695243180,
  1671873569402167817539640216698432765011670837564912]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_4p3 : audit reps4p3 paths4_4p3 (steps 4 reps5) := by
  decide +kernel

private def paths4_4p4 : List ℕ := [
  0,
  1682735694810]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_4p4 : audit reps4p4 paths4_4p4 (steps 4 reps5) := by
  decide +kernel

private def paths4_4 := paths4_4p0 ++ (paths4_4p1 ++ (paths4_4p2 ++ (paths4_4p3 ++ (paths4_4p4))))
private theorem step4_4 : audit reps4 paths4_4 (steps 4 reps5) :=
  audit_append step4_4p0 (audit_append step4_4p1 (audit_append step4_4p2 (audit_append step4_4p3 (step4_4p4))))

private def paths4_5p0 : List ℕ := [
  909465230871090946523081709279243568100917924316850091792431680509006425398710900642539817,
  932543187960093254318790609325431897600932543189706,
  94985432761009498543271600949854327106,
  975634908271097563490821709756349028710975634902817096534698721009653469827100955342987160095534298710609553429817600955342981706,
  995674932108098579264310809859743261080991679423508100175298304609817962345080993705149268099270159436809819734625080993074951268099207941536809849051263780984092651378,
  101685432071910168543201791025943620718102594362017810498543261071012853460719101285346017910398432165071039843216057102294635071810229463501781014056238719101405623817910130526487191013052648179,
  10584652309711058465230917107893542706110789354270161068932417650106893241760510506452389711050645238917,
  108784352096110878435209161095739126840109573912680410870453289611087045328916108984352076110898435207161098739126540109873912650410890453287611089045328716,
  1116742351890110674231985011076394128051105693142087111705123496811189254137061108091324657111072453198611198432157601100834921675,
  1208591324670115765341280911975913240681148462573019118826143507911872163450891127245361809117709132456811696432157081150635142879114142675308911392436517081120254631879,
  123854639107212385463910271256493287510121754329806112175432980161248542390761124854239071612475243098611247524309816123056431987212305643198271229432587061122943258701612105342897611210534289716,
  12695463182701269546318207126954631287012695463128071288493576210128849357261012784932761501278493276105127849327165012784932716051261564398270126156439820712615643928701261564392807,
  13756342987101375634298170136563428710913556432807191355643280179134562430871913456243081791335476310829133547631028913252634087191325263408179131534628071913153462801791305342680719130534268017912951342876091295134287069,
  14185439762101418543972610141745398106214174539810261388543907261138854390721613885439027611388543902716140843207695114084320769151408432079651140843207961513994358072611399435807216139943580276113994358027161380453986172138045398612713804539816721380453981627,
  14385364290711438536429017147849357261014684932765101457492368051145749236801514484932706511448493270615142954230876114295423087161432563489071143256348901714205243987611420524398716,
  157754321906815475364298101527536428019153754623081914975324681091566491328750148653142870915575324180691556523140879151157346820915415632489701501562438709153156432807915215632408791510537642819150052634781914905236418791480513247869,
  15964572308191596457230189161469235710816045923176081604592317068159247563081915924756301891585362418709158536241807915843265187091584326518079,
  162784935261016278493521601627849352106163763982541016376398251401637639825104162824593761016282459371601628245937106162284953761016228495371601622849537106]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p0 : audit reps5p0 paths4_5p0 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p1 : List ℕ := [
  1708459327610170845932716016974593261081668564230719166856423017916585347621091648534621709164853462107916874293561081677429316508167742931605816605624387191660562438179165253746810916415364287091641536428079,
  171894352610717189435216071718943521067171984325610717198432516071719843251067171498532610717149853216071714985321067,
  17885473621091778536241970176854623170917585463210791848493527610183749352601817385426307191827493256108181749213685018074931265081797493216058172753124086917825743681091771563248970176156423870917515643280791741562340879174052634187917305246387191720513247869,
  193745932610818984536917201898453691270188754368210918784536017291878453601279192743928651019274392861501916439275108185745328061918574532801691907439206518190743920615818914563987201891456398270188254638710918614563807291861456380279187145630872918714563082791860453681729186045368127918504523876191850452387169,
  202653742819020265374281092016547230198197654372109819565324170982034592130687202257346819020225734681092013574260198200456132879020045613287091992563417098198456213079820025163487902002516348709199153642709819835261407981972534761098196349152068719515234670981943490126587,
  20576453210982076419523780207641952370820659436210872046413025798209956432108720526435710982094169235087208984210357620724159637802072415963708206294635108720551472360982043516204798205314275609820405126347982042410365798,
  213649352718021364935271082136493521780213649352170821264935210872116543127098211654312079821495342610872139465327180213946532710821394653217802139465321708212946532108721145613270982114561320798211351642709821135164207982111534627098211153462079821094231560872109423150687,
  216784351096221678435109262185849376210217573926084121757392608142156843207951215684320791521671453809622167145380926215604238795121560423879152169843510762216984351072621828493765102181849376052218184937602521787392605412178739260514215984320765121598432076152169145380762216914538072621590423876512159042387615,
  22675432891602257654382109224754320916822763452179082236354298710223825439617022052431769082237245391680221524317960822261432790582295893217640219635421870921982543160792197245310689228158346290722506453812792270354219768226924358761022523546870192251345680729224924350761822313452978602229243176508221023417695822002341796582190345217869,
  23585732461902358573246109240856214379024085621437092337563241098240752613489024075261348092367536241098239749153268023974915326082327532641098230751423609823864910325872379543621087234057432619823605632147982351537264890235153726480923415473620982330536214798232052361479823194213650872300541263798,
  2507563421098254734592861024975463281902497546328109253734592168025373459216082477546321098244754236819024475423681092437542360198252634192758025263419275082416542317098251634192058725006532417982491456238790249145623870924894352160872470456231798246943265718024694326571082459432650187244145263879024414526387092421543627098243145263079824204532671982410452137698,
  2565643921870256564392180725656439210872565943612870256594361280725659436120872555941032876256164932587025616493258072561649325087255954321087625798432107652562346951870256234695180725623469510872562946315870256294631580725629463150872551345290876256134965287025613496528072561349652087255924350187625531490528762553049125876,
  261784935162026178493512602606749352108263763982541026376398251402626539824107259674932051825967493201582618145937620261814593726026072459361082588156430729258815643027925880534617292588053461279259704293651825970429361582611849537620261184953726026027495361082581854630729258185463027925808543617292580854361279259074923651825907492361582580156348729258015634827925810536487292581053648279,
  2685938246710268593824617026859382461072675938241760267593824170626759382410762665439216870266543921680726654392160872655439210876269954321087626994523108762688935426710268893542617026889354261072678935421760267893542170626789354210762669435126870266943512680726694351260872659435120876266934152687026693415268072669341526087265934152087626613492568702661349256807266134925608726513492508762649832104765,
  27057649813202705764981302,
  2714587639120272426359870127150837629142710587369214,
  273786521394027378652139042717854291630271785429160327398562317402739856231704,
  27439187652042749326587140275937658204127490265781432740917865234]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p1 : audit reps5p1 paths4_5p1 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p2 : List ℕ := [
  2799648312075278948723165027783759016422769876201543,
  28287523196402828752319604281967324805128196732480152799573218640279957321860428098632175402809863217504,
  281698542371027849653218702856974321805285594731208628449863120752845968321704283385419076228109584321762780956312784,
  28596583217402859658321704,
  2806857412309276783540216927663845012792846547832109283532761904828005847132692840458731269,
  28678659230412867865923014288785329164028878532916042876873291540287687329150428608659327412860865932714,
  28898764215302889876421503,
  0,
  287296754130828729675410382879265741308287926574103828719765423082871976542038,
  28998573120642898957312064,
  2909873421650290987342160529089734216502908973421605,
  29368743291052915987421360292487521906329367843291052915897421360292478521906329109874231652910897423165,
  294798452306129479845230162956873291540295687329150429478945230612947894523016295678329154029567832915042940984532761294098453271629408945327612940894532716,
  298985431207629798742316502969863102754298895431207629789742316502968963102754,
  2999874321650299987432160529989743216502998974321605,
  30485639127402979563421708299965341207829497632541082909654132078291956312470828994630127583039754132068302875301264930184693120573008369201547,
  0,
  296395472016830239476201582959865431207292984362015729609457231683020974623158]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p2 : audit reps5p2 paths4_5p2 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p3 : List ℕ := [
  2984976321508298497632105830348673215093034867321059293986523140729398652310472981967324508298196732405830318763245093031876324059,
  305496578203130549657820133079685472310306986547132030698654713023059076582431305907658241330509675824313050967582413,
  314987642351031397658214303127895321604309897352106430869785210433119865721403310987641053230909375218643080987521643,
  316968523714031696852371043099486217530309948621750331598752164303159875216403,
  31898476235103129847621530312984762150331798765214303179876521403,
  32197658214303176794321508315786342105931965784230193087368421059311639472150832094763125083107295310648315083642175931905874236193080386421759,
  3187895326410314789532604131478953260143168974320651316897432061531979683205413197968320514320789521643032078952164033160947328651316094732861531909863275413190986327514,
  32248765291033224786529103,
  3269874312065325987423165032498431026753268974312065325897423165032489431026753239873201654,
  3286287431905328627843190532752984317603277198432506327619834205732752894317603277189432506327618934205732938769105423289187432650327029834167532891784326503270289341675,
  333675429813032579653421083267956321408322684320915733058643192073326874302159332584730126933147529180363250956341278328986521430732609653241783300846312957,
  0,
  327397652410832719756423083241976532048324097562314833209675231483321965732048,
  3233267540198323315467029832998543210763232365741098323135647209832989534201763230276453198323207465139832310475623983230145763298,
  0,
  334987431206533489743120653348794312065,
  339986452130733887432109563378753920146336985420316733989645213073387843210956337785392014633689542031673359864203157,
  344687342915034169753421083396975312408343586230914734467834291503416795342108339679531240834356823091473425762319048341097354126834087639142053390973514268341079354126834086739142053390793514268]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p3 : audit reps5p3 paths4_5p3 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p4 : List ℕ := [
  0,
  34139864251073413896425107341198645230733629763410583360976314258341189645230733627963410583360796314258,
  3433587492106343357849210634394875312063439478531206,
  33546753201983444685293170344468529310733445963201873423584192076335167530249834495862413703449586241307334269534108733406953142873341596302487335257634109833505763142983429485130276,
  3454985721360347487261905334548957213603474782619053346387651904234509857231643450895723164,
  35098572316403499857210643350895723164034989572106433489876210543,
  3519876231540351987623150435189762315403518976231504,
  3609658231740359954723160835897642310583579457213608349943620175835697462135083558735210649354836519042735396572310483529547120638,
  365987423651035998632175403649863217504357986321705436398432107653658974236510359896321754036489632175043578963217054363894321076536298732106543619862107543,
  3679874236150367987423610535898532176403589853217604367897423615036789742361053588953217640358895321760436698732165403669873216504,
  3749654321078373856329741036595632470183679653240718360947321865035094632175083459463217058351954321076837298632175403718753216409356875321604937087432106593698469230517353847321065936883691254073528362107549,
  37469873240513746987324015376687429153037668742915033746897324051374689732401537667842915303766784291503375587629143037558762914033740987342651374098734261537408973426513740897342615,
  0,
  36439547216083713947621508376986532104736419457236083479843510627371197462350835519746205383550947621538,
  36339756214083633975621048370396752140837039675210483631957623408363195762304837019765234083701976523048,
  37235847216903723584721609366367542109836236457210983612534710698372185472369037218547236093661765423098348174352069834804735216983759546321087346932641058736214657230983610354712698,
  377487651290337747865129033774768512903,
  378598742136037948762190533785897421360379478621905337858794213603794768219053378098742316537808974231653780879423165]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p4 : audit reps5p4 paths4_5p4 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p5 : List ℕ := [
  3869874231650385874923150638497632410583849854213607383974320165838689742316503857849231506384796324105838489542136073837943201658382986421350738187632105493809863120547,
  387458762913038843765198023874578629130388436751980238745768291303884365719802387508762391438750786239143875076823914387058762931438705786293143870576829314,
  383398652104738338965210473893985621047383198562304738318956230473891986523047,
  386496532178038649653217083784965321087390384692157039038469215073824756321098380375421069838798543210763861956324780386195632470837819563240873779843210576390186492357039018649235073821765324098389176432059838907463215983800745213698,
  3792984531076381319654208738130945621873799285431076381139564208738103954621873889874321065379098435127638101964523873811094652387,
  0,
  391387649120539137864912053913768491205391987643210539197864321053919768432105,
  393946837125039394683712053914385291076393948637125039394863712053914358291076392397628015439374683921503937468392105391938524017639192853041763910285391476393748639215039374863921053919358240176391925830417639102583914763928976231054,
  397967854231039549765318203954976531802394498657213039449865721033969876541320396987654130239598736514203959873651402394918765243039491876524033958976351420395897635140239419867524303941986752403,
  398485963721039998675431203964659832107398961785423039456179432083945603947218396650298314739891687542303945169743208394506934721839660592831473946017394258394610379425839819685742303941569473208394056943721839606598231473940617934258394160397425839401697342583941069374258,
  4009416285730,
  4018726549031,
  0,
  4035876924130401487691305240238759640214024785693021,
  40697684320514059876254103403287539614040497684320514030875369142,
  4049876321504,
  40598765431204059876543102,
  402638951204740698732150464021385962047]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p5 : audit reps5p5 paths4_5p5 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p6 : List ℕ := [
  0,
  40797865421034077986542103,
  4089785624103,
  4107865341920408897436105240989736510424079786351042,
  0,
  0,
  40919853462074090983564217,
  41197865431024117986543102,
  41289765412304128976541203,
  412987463215040879825310644119786521043,
  41398763250144139786325014,
  415987635214040998762410534159786352140409978624105341489765410324148796541032,
  41687654910324168675491032,
  417874215903640789632410574118932641057415985436120741398542610374149726531048,
  414618954320741691875432064142198534607416408759231641430985264174144089562317,
  41758763290414105687329140412679853210441368973410524155879462103413587943016241207893512644150897641253,
  0,
  41878564319024187586431902]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p6 : audit reps5p6 paths4_5p6 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p7 : List ℕ := [
  0,
  0,
  41998765421034199867542103,
  421785642193041979683210544208976521043421758642193041976983210544208796521043,
  0,
  0,
  4201987453206420197845320642009875432164200978543216,
  4229867532014422986573201442296875320144229685732014,
  4239786541203423976854120342379865412034237968541203,
  426975613802442595763418204219687431205418968732104542328965310474221876249035423186935204742298674210354249865431027,
  0,
  42029865431074202968543107424178632490542417683249054200986534127420096853412742407863429154240768342915,
  4192897543106423197845320641908974531264230978543216,
  0,
  42798764532014279867453201,
  43097864210534299876452031430798642105342989764520314287685439021,
  431987654320143019875634024302978654301,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p7 : audit reps5p7 paths4_5p7 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p8 : List ℕ := [
  0,
  4306895312047429598463102743018935620474293986451027,
  434947658320143234786925104339876543201432347689251043398756432014329087654312432908675431243209876453124320986745312,
  42969753120484353672948015432987543210642798753210464292975136048429379562104842917952630484358672493015,
  4339876432105,
  4284582391076428498135207642815829340764349874321065428238459107642813849520764282981534076,
  0,
  0,
  4369654321780,
  0,
  0,
  0,
  0,
  0,
  4379876543210,
  4378657423901,
  0,
  43898746532104389847653210]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p8 : audit reps5p8 paths4_5p8 (steps 4 reps6) := by
  decide +kernel

private def paths4_5p9 : List ℕ := [
  438376485290143795487631024389678452301,
  0,
  43836857921044389586731204,
  0,
  0,
  0,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_5p9 : audit reps5p9 paths4_5p9 (steps 4 reps6) := by
  decide +kernel

private def paths4_5 := paths4_5p0 ++ (paths4_5p1 ++ (paths4_5p2 ++ (paths4_5p3 ++ (paths4_5p4 ++ (paths4_5p5 ++ (paths4_5p6 ++ (paths4_5p7 ++ (paths4_5p8 ++ (paths4_5p9)))))))))
private theorem step4_5 : audit reps5 paths4_5 (steps 4 reps6) :=
  audit_append step4_5p0 (audit_append step4_5p1 (audit_append step4_5p2 (audit_append step4_5p3 (audit_append step4_5p4 (audit_append step4_5p5 (audit_append step4_5p6 (audit_append step4_5p7 (audit_append step4_5p8 (step4_5p9)))))))))

private def paths4_6p0 : List ℕ := [
  2098906521437,
  21053761429802105376142908,
  21557136429082145724316980213560324198721252743619802115063412897,
  218457263098121845726309182175461238970217546123890721654163298702165416329807,
  221573164290822057243619802195634102987,
  227653142908722654736219802255463120987224452361789022345231678902224513207896,
  2296537124908229157362490822835601249782281506324978,
  23053762419802305376241908,
  23192758043162313278540916,
  0,
  2325943621870232594362180723229463518702322946351807,
  2345473629081234547362901823354631298702335463129807,
  2357854321906,
  0,
  2362436518970236243651890723624365198702362436519807,
  238834692571023783459217602378345921706,
  0,
  24085437629102398542613907243845326197024375423169802427342190865241943651280724014573269802390456231987,
  247734592861024485342690712448534269017246734291865024673429186052459324658071245932465801724403546298712440354629817,
  24965374290812496537429018249257346908124925734690182484561329870248456132980724825163498702482516349807,
  2538564273109251854713260925573459021682508541723609254845260317925475420613892530654721389252943712650825104573162892500451276389,
  25676531024892586943721508257594362017825606513724892582947361508257294635017825632570164892561250736489,
  259587239140625952387941062598572931046259978325410625939275810462599327851406,
  26367345921082626734291508264652139804726370534192682607934261508262702345916826307354912682609743216508262073249516826198321654072600932465178]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p0 : audit reps6p0 paths4_6p0 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p1 : List ℕ := [
  265564392170826556439210782655943612708265594361207826516493257082651649325078265234695170826523469510782652946315708265294631507826513496527082651349652078,
  26727580439162669785403216,
  26895713642082718450913276270842693517026984059312762680571634298,
  2755734621980274560312498727352763149082725061324978,
  2808549231706277954376218027695436120872798349251760278734901268527715473629802760546312987,
  2818572346190282856024139728275062143982810527364198,
  2836537241980283653724190828325736419802832573641908,
  286547263098128654726309182855461238970285546123890728454163298702845416329807,
  28768095132472871805963247,
  2886537124980288653712490828825731649802882573164908,
  2896493521870289649352180728994653218702899465321807,
  290874316259029187342591062917843912560292647280915329080431652972917043915268290974361258029107345291862909043615287,
  29357392418602935739241806293583924176029358392417062939735421860293973542180629398354217602939835421706,
  294957346210829685723416902959561423087296952743618029585162403972940537641298,
  30157324619803005620314897299537162409829851602348972975106324897,
  30275463219803069546213708306845612307930584516230793059541263708304843091265730394362158703020456231897,
  307784691325030878459032163086849503127308864905132730780491653273070849613527,
  3155632701489314570312648931354873216093125476130289311517032648931051267034893095130762489,
  32174352918603168546132907320843529107631985423619703197452316980318743029186531794365218073160456123987,
  3248563472109328843659127032285476321093277435091268326743059126832585412603793257451206389324065342718932394376215083220457623189,
  3385463219870337456312980733654613290873354563120978334452763910833354273691803325416329087331451263970833054123697803294503129867,
  347547326981034645631298703455463219807344456123908734345631209873424537629180341452613908734054236198703394502139786,
  3575624731809356457613298035554762318093544576213089353547123680935245601328793514527163089350450612378934945317620893485402613789,
  360754832610935975360412893586531704289360258437610935945630712893580513764289]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p1 : audit reps6p1 paths4_6p1 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p2 : List ℕ := [
  366854329107636285437629103618542613907365845326197036574523169803647342190865363943652180736215473269803610546231987,
  372754190326836885471326093717345902168367854172360937084526031793707452061389369943721650836805473162893670541276389,
  3745873291406373798352401637385739210463730985342716,
  377658437210937845902163783761563072489377154873260937645367021893753490651278,
  379754623198038495462137083848456123079383843165290738284516230793829541263708381843019256738094361258703790456321897,
  38594572360813859457236018386954613287038695461328073868541623970386854162390738504527639813850452763918,
  39045723690813904572369018389546213987038954621398073885426139870388542613980738754216398703875421639807,
  3957564329180393753462981039885436290173987453620918391643521987039769431287053968534129067396735412096839506543219873949324658710393035462891739293241587603910345218976,
  3999573246081399957324601840195621438704019562143807401852613497040185261349074008491532760400849153270639905372649813990537264918,
  40365437290814036543729018403254736908140325473690184023546219870402354621980740215426398704021542639807,
  4074572369810406456231987040645623198074055437629180405543762910840445263198704044526319807,
  40853291478604085329147806408532914876040853291487064089325417860408932541780640893254187604089325418706,
  41185471326094157345902168414834165927041085427631094098542713609413854160327941374510623894129437126508411045731628941004526713894090452176389,
  42665317240894254571263980424547326180942345712630894225473126809421456120387942054271368094194526013879418542173680941745206138794164501263879,
  43245362987104315346289071431534628901743045362908714304536290817429345620987142934562098174285342689071428534268901742745312987604274531298706,
  4456541320879444465231870944345376291804425347628109441453762018944034561297804394356218709438453612807943735461207894365342768109435453162807943443512687094333450218769,
  45365103428794524572361809451457231680945045613208794495438762109448543761208944745273618094464506123879,
  45565437128094556543712089454354726180945435472610894552547316809455254731608945415427638094541542763089,
  463546239871046254632980714625463298017461546239087146154623908174605462309871460546230981745954376910824595437691028458542639087145854263908174575423698071457542369801745654123987604565412398706,
  47175432190864687543269801466745326908146773452608914646453219780470643291870546973542180964696345120897465154362987046815346289074671354628097466143562098746505342689714640435127986,
  47984693257104788459312760477845923170647485621340974739534762180472851362409747684293517604757409123685474056123489747315374629804720516324897,
  48358496132704816853724109482675103248948170526314894807053126489483184695327048128573641094803857214609482185630427948018527346094820853614279482375016248948130562714894802051376489,
  484593824761048459382471604845938247106484893542761048489354271604848935427106,
  4916547321809486654327180949114572368094909435210768489943265187048894326517084879432651078486145372680948535426018794851452063879]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p2 : audit reps6p2 paths4_6p2 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p3 : List ℕ := [
  497694352871049769435281704966943527108495693452071849569345201784936543128709493654312807949493452671084931453628709493145362807949293421576084929342157068,
  499693825410749859382416074985938241067499893652410749889354216074988935421067,
  505645371298050465437218095036453712089500645201387950514573629805042547361809503145736208950235472168095011456302879502154273680950104536128795001450263879,
  520645213087951954637281095184537269810517543726801951634572608195153456128970514453621870951353461280795123456120879511354162897051045326187095095431628079508345162087950754312687095063451027869,
  5236845932170523864521930752178413625905227841359206522874192356052457308291645238045129367521794163258052270415392865230845931276521084136529752207419253685210941635287,
  53584593217605308543769210529854362917052885436291075278542630197534743925861053374392186505327439218605525754213908653174391206855302547369810529154632987052815463298075261546239087527154623089752605426391875250541239786,
  539579381426053667439251085385743910268537683291540753660342951785398793541260536974365210853897435012685381743059268538074319526853798326514075369034562178,
  543643925871054364392581705426439257108541643925071854164392501785406543218709540654321807954394365287105439436528170542943652710854194365207185419436520178540354612870954035461280795402541638709540254163807954015423687095401542368079,
  550756130429854865473120985456541072398550265103479854994362150875480457132698547943276518054794327651085469432650187544354270619854534517026985441452076398,
  55979436251805597943625108558693452178055869345217085576943521087554754312609855364350127985562645103798556146520379855593452610875541453726098553034561279855293421650875519234051687,
  5647843259160561785436210956487423951605618753426109564672439158056267432915085636531298047560794532610856270324591685618043516279561703451268956097435621085610845361279562073429516856107354216895600954321678,
  5757459132068570854723691056885472360195748546132970567754623180957385461320795747541623980571754263180957375416230895657541326809572643902175856905473268195710546213879570154276398056915437628095681542763089567054261387956694321657085650543162879,
  5776743218905576573421869057675341289605767814325906578462981753057668134295075768613249057577682341795057669431285705784789216503576892314607557650312496875779532147680576964321875057698234167055780598216743576053142986757709342187655760941325876,
  5806743251908583783492561058387394251605796743215908584678923154058167349215085817639421058580793542106858371923456805826823914507579793142506858160923415785809734521608583179324586057997341256085828629314057581069324175858009532417685790913245768,
  5917546312098588635417289058863541728095876543172098585645320179859295432106875912564137098590924365178059092436517085899432651087588234571689058823457168095872534716098586235461079858603451627985851435026798,
  59558329641705955832964107593643925018759363429051875945389210476596985432107659598365214705959836521407593243569108759428351490765939436012587594238159407659393406215875930431965287,
  5985964321087603978432561060285693241706028569324107600958432167060095843216075979564321087602951823467060295182346076018479213065597450923168759829634510876009183425670600918342560759791634250875999783210465598490523168759839025416875974102935687,
  6054893210765607987432561060798743251606079874325106606985432176060698543217066069854321076606981342576060698134257066069813425076604348921076560631894257606063189425706606318942507660498432107656053984210765605289143076560529813407656049802314765,
  6085862931074,
  0,
  0,
  0,
  0,
  6099486213075]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p3 : audit reps6p3 paths4_6p3 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p4 : List ℕ := [
  61096732148506109673214805,
  61098542317066099753201864,
  6117864351920612896345120761279643150286110872594316,
  61239875240166120978542316,
  0,
  615968425137061485621390746138573192064,
  61878534291066156975321480617586231907461687639142506150973524186,
  61735847192066179485713026,
  6184786293150618478629310561896872413506189687241305,
  62085630912746196973402185,
  0,
  61935984102766190958413276,
  6237895320164621756832910462274952180636210586329174,
  62339487621056230984762135,
  0,
  62445872930166246578239104,
  6259785413026,
  6288964351027628796341502862778543902166266874390215,
  63287495123606259634502187631973625410863096540312786299854031267,
  6309873254106,
  6317985461230633896354021763379635041286310985416327,
  0,
  63398745213066289875243016,
  6279876214305]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p4 : audit reps6p4 paths4_6p4 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p5 : List ℕ := [
  629486731052962926873150496269657214308,
  6346958230174,
  6355967321480636694732108563654973201866350697324185,
  63595842137606349473201865639497320186563875832910646376472190853,
  63696582130746396598231074,
  0,
  64498542137606439743201865642685923107464156832917406405849120763,
  64336985201746430968523174,
  6444697321850644469732180564419673248506441967324805,
  6459658243107,
  6499684251370648967324018564795842130766469874213065,
  652968423017565195842031766509874203165,
  6489584231076652957321408665495842103766539874210365,
  6599753241860658973524180665796452310876499753214860645973420186565698452310766559734120865,
  658968425137065196732410856479673204185,
  65996842531706549673240185,
  65798732541606579873254106,
  65085632401796468563201479653586320417965676832541096556582143079,
  662948721365066183759106426604986210753,
  6624965321870665697432180566559473120866645497312086664647932180566342651908736620956312784,
  66089375210646606395712084664765892130466364387901526640569812374,
  66596582137406659658213704,
  6668957231064,
  6698659213740666946321087566879542318066674963201875]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p5 : audit reps6p5 paths4_6p5 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p6 : List ℕ := [
  66738957210646671985723064,
  0,
  0,
  6684896321750668489632170566819863247506681986324705,
  0,
  6739864251370672875213906467195742130866709864213075,
  6749764321085,
  6809654321087679873415269067397352418066789654213870677953421087667698542137606759834210765,
  671986324017568285721930646819874213065,
  678987325410668485631290746839874231065,
  67687632154096838563214079670785324016968158632041796855684310279,
  6779867240315,
  67538765214096750785624139,
  680698735124067479853402166746958304127685598730412668569783402156800978315426,
  6869684510327,
  6898749512360686973540218668897461532086879735041286,
  68739684250176870968452317,
  6884985326170688498532610768819853624706881985362407,
  6903685921740690368592170469018659237406901865923704,
  0,
  6949865241370693865923017469295742130866919864213075,
  694974325186069497432518066969753214860696975321480669598532147606959853214706,
  69698642531076929863240175,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p6 : audit reps6p6 paths4_6p6 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p7 : List ℕ := [
  0,
  0,
  6955786421309691478532106969518764253096911875324069,
  6979468371250697946837120569774683921506977468392105,
  6989876243105,
  701987325410670098632410756999783241065,
  7059864251370704986324107570396742130857029864213075,
  70998652413707089753241086700957420318670798642130757069784231065,
  711987524316070898642301757109784230165,
  710865320417969985642103797146853240179713586420137970656832041797128753142069,
  71196432518707099743251806705973524108670196542138706989534201786716985421376071598342016757129624130785,
  0,
  0,
  71537685240197150786524319,
  7043975420186714397842016570409574231867140987423165,
  7034985320176713497832106570309583241767131987324065,
  716578632140970747853210697024758320169716187632540970718753240697020578324169,
  71895681230747179857123064,
  72397543210867229584213760721957312086472098742136507199863120754,
  7288563129740722967321480572797531240867189473120865726986312075472597841230657249683012754,
  7279684213750727968421370572998742136507299874213605,
  73285631297407208563214709729865312407971784631207597316854321079730486312075972556831240797244572013869,
  7213964821075730395872106472109468213757300985721364,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p7 : audit reps6p7 paths4_6p7 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p8 : List ℕ := [
  7193854721069726345872106971908457213697260485721369,
  72349863217507234986321705731497832165073149783216057231968324750723196832470573119873246507311987324605,
  0,
  0,
  7333986521407733389652140773309865241377330896524137,
  736986425137073598452301767349854203176736896425137073589452301767348954203176,
  73798742503167378974250316,
  0,
  7359763254108739967425103873497632154087389764251038,
  7409864253107739983524017674089642531077398935240176,
  7429645310278736975326140873397342501687409753216408737963521407874186492153077388735214069,
  7424987325016742489732501674209873524167420897352416,
  0,
  74398564013277438956401327,
  74498754132067449785413206,
  743597432610874458623904177464759380216743197346250874529734610587450974316258,
  0,
  7453985624017745389562401774509856423177450895642317,
  7473876419025747378641902574798764132057479786413205,
  74898752431067488975243106,
  7499875423160749987542310674997854231607499785423106,
  75397854231607495869324107748596432017875298654231077519784312056750986342150774809634251787479852310467,
  75048752913607504875291306750478529136075047852913067509875243160750987524310675097852431607509785243106,
  758984762135075778395210647569376518042754765892310475595487120637540659823174]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p8 : audit reps6p8 paths4_6p8 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p9 : List ℕ := [
  7627895321640758789532160476089743210657597568329041754847932106576174952186307558396210754760094732186575905863297417540497321865,
  7623948762150762198476235075719847620537570948762153,
  7603695821740760369582170476019658237407601965823704,
  765986721435076498752130647639768213054,
  7664876521903,
  0,
  76848576912037674876591203,
  7728756214309771876521304977076853210497695768213049,
  7756754281930773798632140576878432910657697984321065769694831207577458762901437730968312475,
  778976432108577395742138607649643120785777987421365077198431206757769583210764,
  780675428193077778653214097676743291058779768542310976375843210697636548312079774735419026877708563124797790658432179,
  782675429810377869583214707666843219075779598732146077069843210757705948320176781987621435077809853241767790978324165,
  78172854319067656295431870765819543260776571953420687725298431760772719843250677261983420577834872910653781918543276076502953417867720298341675,
  77623768410597761367482059783896453012777620847613597761048672359,
  78498752431067848975243106,
  786687431290578579853214067856983521047786678431290578578953214067856893521047,
  78798742503167878974250316,
  78898742531067888974253106,
  791985624137079098352410767899835204176791895624137079089352410767898935204176,
  796975432160879587942531607919743265108784964325017878896352041787879635210478794873520416979387352104697928693142057,
  0,
  79679863512407977984350216797698430512779678963512407977894350216797689430512779609863154277960896315427,
  0,
  78939674215087933976421508786986521430778909764251387930967425138]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p9 : audit reps6p9 paths4_6p9 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p10 : List ℕ := [
  7979765321048785976425301879097642503187949674250318,
  0,
  799986412307579989641230757989874123065,
  80298742130658019854210376802897421306580189542103768009874210365,
  807965432107880295631240788069654210378805865391204780497542103688039574210368,
  811687349125080879853214068106872391054811678349125080878953214068106782391054809687239015480809835124768080893512476,
  81479654231088197853491260813796532140881868423910578176873491250812687532140981657623910488156742390158814096453217881309635124788120873512469,
  8139874215360806987312406581389742153608068973124065,
  0,
  82097643201588089674215308801967312405881297642153088048763124059,
  8149873251460807987324016582098532140768148973251460807897324016582089532140768219873214065,
  81838756912048183785691204,
  81038456912078163864591207,
  8194867291350811485629130779949753210688034867321059815385619024779909573124688030876312459,
  817475629138081747562913087984765321098800456732109880934561902877980756312498821167543209880005763124988210657423198,
  0,
  822287531940682227853194068238763914205822087351492682386739142058220783514926,
  0,
  831856329174082996732418058309753241086829958421376082894732018658279874213650826986321075482597842310658249683120754,
  8283965821074832395872106482819568230748321985723064,
  83039864217508303986421705833397842165083339784216058301968423750830196842370583319874236508331987423605,
  834958632174082745863217098334685321079825465832107982435472108698341856329740827185632470983318653240798321846320759832048632175982515683240798240457213869,
  0,
  826318547206982630458721698261358472069826035487216982601845723698261048572369]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p10 : audit reps6p10 paths4_6p10 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p11 : List ℕ := [
  0,
  835387649120583537864912058353768491205,
  837387549120683737854912068363875491206,
  840897643125083979684312058379486321057840896743125083979864312058379468321057838897632014583790862314578379068231457,
  84129854310768408475921360840847592130683594853210768427985431260842798543120683694653210878388354910276841198534207683590852314768369065231487,
  841487621903584147862190358414768219035841987621430584197862143058419768214305,
  0,
  0,
  0,
  8436742538091,
  0,
  0,
  0,
  0,
  0,
  0,
  84597834620158448753641902,
  84685634019728459837512064,
  84658326791048445876329104,
  0,
  8459865471203,
  0,
  84897235408618479876431052,
  84718627549038470867254913]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p11 : audit reps6p11 paths4_6p11 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p12 : List ℕ := [
  0,
  0,
  0,
  85078365210948498965731204,
  0,
  84919847632058490987463215,
  8548745120963853897523106485278561329048517845120963,
  85319847632058530987463215,
  0,
  8558965721304,
  8559874623015,
  0,
  8519876543021,
  85298765423108509876541203,
  8539876541320,
  849897451230685589745130268568756492013,
  85498654302178569843651027,
  85774586930218579456873021,
  0,
  0,
  8589847652013,
  0,
  0,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p12 : audit reps6p12 paths4_6p12 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p13 : List ℕ := [
  0,
  0,
  85879483610528583984761052,
  8599748653012,
  8599487621053,
  0,
  0,
  858978325106485998327510648608697541032,
  0,
  86074596230188602456973018,
  0,
  0,
  0,
  8618965721304,
  8619867423015,
  8629865721304,
  8645764380192862689742130586258947123068635674380192,
  0,
  8612987543106865978645210386108974513268650876541293,
  8639876543210,
  8629876543210,
  864987543210686592834651078659085643127,
  0,
  86697865413208667986541320]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p13 : audit reps6p13 paths4_6p13 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p14 : List ℕ := [
  8679876541320,
  8689876543210,
  0,
  868786593120486789753420168669786342015,
  872987653210486995687431208719857632104870357869210487015768293048694067891325,
  86987653294108677986213405,
  87038764591028703867459102,
  8713765849210,
  8723768492015866489563210787098754320168660896523147,
  8737846531092,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  87598746310258748976532014,
  0,
  0,
  877987546102387698647510238748967451023,
  8759875642013,
  8779876352014,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p14 : audit reps6p14 paths4_6p14 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p15 : List ℕ := [
  8769476532018,
  0,
  87898765320148788976532014,
  8799876352014,
  0,
  875895732106487989547210638789874621053,
  88098765420138808976542013,
  87789374210658809876321054,
  8819875432106,
  88398764321508739876321054876298763105487618973620548829876541032,
  87998736410258847856439012,
  8859876542103,
  8789674351028880964375102888696543721088828426539017,
  8879854321067874297463105887419473620588849832651047,
  88787634109528858937521064883785462190388178634109528869876421053,
  8862987365104886289736510488609876351248860897635124,
  88529847361058850987436125,
  0,
  88878654210938887685421093,
  0,
  0,
  0,
  8909786421035889987653102489079864210358898976531024,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p15 : audit reps6p15 paths4_6p15 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p16 : List ℕ := [
  89187654910238909876532014,
  0,
  89089564310278899865432017,
  8929786452103892976845210389207865421938920768542193,
  0,
  0,
  89298754321068889875431026889297564103888917954620388939672348015,
  89498756432108949857643210,
  8952768549103895276845910389527865491038952786459103,
  897987654321089498467321058952596873104894980672314589626958731048957896521304,
  8996875391042898587463902189998735610428983876459021,
  89969857432018994987563201,
  0,
  0,
  898675239104889869513720488981752936048898235679104889813569720488982951736048,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p16 : audit reps6p16 paths4_6p16 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p17 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  9008764325190,
  9007684253901,
  0,
  0,
  0,
  0,
  9018765342190,
  9019765843102,
  0,
  0,
  90195876432019029745613280,
  9029876532104,
  0,
  0,
  0,
  0,
  0,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p17 : audit reps6p17 paths4_6p17 (steps 4 reps7) := by
  decide +kernel

private def paths4_6p18 : List ℕ := [
  90336752948019038675249301,
  0,
  0,
  9039876543210,
  0,
  0,
  0]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem step4_6p18 : audit reps6p18 paths4_6p18 (steps 4 reps7) := by
  decide +kernel

private def paths4_6 := paths4_6p0 ++ (paths4_6p1 ++ (paths4_6p2 ++ (paths4_6p3 ++ (paths4_6p4 ++ (paths4_6p5 ++ (paths4_6p6 ++ (paths4_6p7 ++ (paths4_6p8 ++ (paths4_6p9 ++ (paths4_6p10 ++ (paths4_6p11 ++ (paths4_6p12 ++ (paths4_6p13 ++ (paths4_6p14 ++ (paths4_6p15 ++ (paths4_6p16 ++ (paths4_6p17 ++ (paths4_6p18))))))))))))))))))
private theorem step4_6 : audit reps6 paths4_6 (steps 4 reps7) :=
  audit_append step4_6p0 (audit_append step4_6p1 (audit_append step4_6p2 (audit_append step4_6p3 (audit_append step4_6p4 (audit_append step4_6p5 (audit_append step4_6p6 (audit_append step4_6p7 (audit_append step4_6p8 (audit_append step4_6p9 (audit_append step4_6p10 (audit_append step4_6p11 (audit_append step4_6p12 (audit_append step4_6p13 (audit_append step4_6p14 (audit_append step4_6p15 (audit_append step4_6p16 (audit_append step4_6p17 (step4_6p18))))))))))))))))))

private def colors_5p0 : List ℕ := [
  820155300072430490442660709810158102013838691136040701459392312927586668,
  897714665860223814524772318847990502802499536829807778768253964342176108,
  410210894705926418748373326852045698774651513144757774441256663896876396,
  234567198918625046315786798154333354992357428463079142279732076472437100,
  1537594408660206264333413002584703023213803752674288210520078718273233260,
  39378679424991217537786360403127438973856239566607137001746109853250924,
  1908761296908790710549577661263485439439827200850438206812606111724858732,
  830687235764815991951586204145189966927801277478841567374395720634540396,
  213152225982730919335176775602406491173218007068571646471973051068809580,
  1092775475620117443308093610450947330577636566420782547449232385341803884,
  77486820142831705233044986845377250920749962250624714244248189859487084,
  1909799773825364476704134756650224379686773074910751935519366861228607852,
  388650316133099764803870955713906286190032687774847527556313130464189804,
  1921110776717645572564120129359050653694711851916354997864653925892856172,
  661503114995527523909475764349354843118124319161009090613011211500202348,
  1914059673297580987050779576130794281907772756142386746628863699759664492,
  1939382848636947403527955722064818324649174641833360222789336880627215724,
  217590161283266626334736147936103670264956131194937138746222624609598828]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p0 : audit reps5p0 colors_5p0 paints := by
  decide +kernel

private def colors_5p1 : List ℕ := [
  676270672395942257691675826404198022959609419927126375145009640843990380,
  1192935986891734325663969480410116022748574240111585325170079104844676460,
  1526184120978670149739138204159079114850233014159557974278960570676449644,
  1993453632235582557801032847260070931272414046910090740982122830931743084,
  802379110150501209728795907920125056957761506898460433081357837097373036,
  713328198605347796829493945366979010707149004712879244693556346432954732,
  880127861226874502112450275146794750239348991711890472196207285416520044,
  406246342707506984421902196884416256070170900614433498110439422309904748,
  1721891063841168849645567015850905332750944915153825549870418911037942124,
  909825258435445863966257242199427131053343801645146669793248893583014252,
  176307615505886175235039085137915999002504402735218318013074682242410860,
  694408418617825965198152561977028916238250847307898018654114566373550444,
  1979468302886774028545228000960695148189391166614820872518275995857328492,
  338441749751150812021798001908434359449428903525593435723058296837584236,
  912855265425430135964874126337056502359365527544652089664190937333100,
  1032822377770183768856652614336541365305966215996034895618904894759276,
  1088516851755260756554100465856993723328578186415450896858600965458284,
  1154825130183034694259166188593947430825396758806736811606421860010348]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p1 : audit reps5p1 colors_5p1 paints := by
  decide +kernel

private def colors_5p2 : List ℕ := [
  1089597201626631755447569066103492869792409371012158068036073784555884,
  91604689253054520261589237483387379404799862822238187792985887560044,
  1137056323094561929186091192484355672617890633438436750084260967883116,
  219637691171276391370018073504020827322568440557473761252717060760940,
  660398989947682073484203364642997387866507233317085047193401770899820,
  1021926744831892066295815421422065815422283136275552860804642057831788,
  538786651703995687938397073114937011884528043829825381587819467606380,
  1097070257860969984076511932897085828171267406216150058872095450156396,
  1084254147500002612980781386563015201801289997057247286197884281003372,
  130342362727840800156690613182804376133528533994812822030530990679404,
  910411199285342260862462425659929355498315827774180781005613458585964,
  201770687296730838406950481710110450513981596802689542823646943820140,
  870214419404286944424450018628443161621774873000515551254815168671084,
  1084586606538785740520545974549984966597598312510959543746521186685292,
  1149780462984813556948765181715153215758701567681762368119954409787756,
  18599885646034109999399222349564695521631570839772161304987544348012,
  1098382395105487701520900944259392274115153047692629203755820479042924,
  576628477580190988192263693072584189223383509465918812561586689536364]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p2 : audit reps5p2 colors_5p2 paints := by
  decide +kernel

private def colors_5p3 : List ℕ := [
  1049811155280984048531744096724422456475930962894091231757962059195756,
  991232297421863803099745617560722737317686378464074366927142200808812,
  1145768033050975621268785271638549892217173044339831436448243509796204,
  365610496058293193800231286213962128184494322868206793529327908885868,
  153517880376611620124549547719578370271922445477103158588125708019052,
  274545233630099700821366822681630731648601562587570680698143165121900,
  75003714679790180870014306648865754299836420591634866458563825205612,
  255579740191483137622421554815864785617080309457017363177946748306796,
  569123707418286467075215650072798747469137773027474580737130282113388,
  874946833460338221679342574827892002758591950651646747470049959223660,
  130418348524580600147866908482717444462441764588784522743170870641004,
  1156417074491132418340090792217748478866651054811808536886549845431660,
  210553111379135226970923596438315265625973923886214500664890201640300,
  203439199705289810275912663020553213529045445185907342307310306377068,
  456895979790847639126476085519052603215250120088766714533583256047980,
  268055719680064215383565712187702965196617148805950038659936019985772,
  83632790308274798240887464127644382251597887050554899677894684384620,
  588134666577595475190699021508203616644793997099974947812843995990380]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p3 : audit reps5p3 colors_5p3 paints := by
  decide +kernel

private def colors_5p4 : List ℕ := [
  692947068948018880974118513012989499669927054163985778968924332958060,
  404878536448095907631063367652944643004622279773069643201102859885932,
  1029822206886583063952537754410022875623007809906550928695035537676652,
  413579039192363139465890122095833715750822175426046557186911530707308,
  354761218945358663050804046546115835610404922162820857295112211523948,
  190037590142583018915693605968099729001842151938364227929635327864172,
  448361577761584442000561528940134221400443088407931469384381790137708,
  1106898874953920859493276004283078191629726479807281167125981682872684,
  559657855132760249097324297797675184921607573283276377753416302898540,
  78958326349824786794408282266580862772340439228686930166332107216236,
  172909032482550018658194340023608275528877009653391356878513105822060,
  78666735071278024193392817742353774402216008808644600304715963644268,
  290762618149674971862061697787869581228649546013454245024304202476908,
  1098168513149483144528746114283229088855396089684075200965286767054188,
  209199851128424958772791174988616625119437449478386282072484240621932,
  470300097143389534375774786076778520424393678727374132415465443268972,
  300890673964558120114631085819677287477315774864453417354742480353644,
  274869835114206341459195564602492952976171892240706291986064585062764]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p4 : audit reps5p4 colors_5p4 paints := by
  decide +kernel

private def colors_5p5 : List ℕ := [
  82466838869397702306567533772436640657982821643164980107287554411884,
  140813234008366743749521168567220971041872927635904827645645520289132,
  626546834932922773874672840915323181250908812459304805620589584074092,
  1125223374400441548545460487848941175761573242512925192960664810397036,
  822668592127434273806191037047943748988311186919540822749617275348332,
  1110424359871145452525903179941768423396220013333906142690468992213356,
  977900195937873412568303531683497796319335037716101215406384282488172,
  238116704636068467331074878811657689565800042002333248508341778187628,
  900031507367508409585601511910181176081782147102327351584364979408236,
  549244217857401397490050533893796870825318599484762689870708436399468,
  633207793460399553896644968179847106615435025999299970060220631404,
  17043770765795667250418402090364024799881641542543438627207547244,
  259034029470933164069384514263078694563443064165437170402262692204,
  164646656116968299039091807249851338206828914863239144490609449324,
  281258422716202262760222002119151742447064303657529756915836525932,
  666967983651865475056444297785950200426394905030006466169064045932,
  395195348306629620770569437478657320101108310363368194503964175724,
  147423898027688923003828249544325066724975177623451180063582976364]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p5 : audit reps5p5 colors_5p5 paints := by
  decide +kernel

private def colors_5p6 : List ℕ := [
  239852421344659578766799685744721455651705605872530432965783153004,
  574294854561490756037473475214933387147764676752850545878477221228,
  261617575166105431943444874202110557992378227914763806383250026860,
  16995103190031066053122014969853224336804228713885374872308732268,
  623869459730311966295835405426350972417774964970238349205121853804,
  188172082468916408945141163166784769575378673809305744466912319852,
  669427328700812160623745228014820371733592826729464209834918346092,
  224309185611190993949643195175546660961601111897215821829972449644,
  207232585973877536578820867649225532530331624734615321716213525868,
  631468915907900100737711687645993898845232342987310331071434973548,
  623394387322442514349805432798644971200829710231492193620074720620,
  55505745900261619481235474153576790622812386447976293004369821036,
  643371170749849722940804755150158624456045668762209492078130838892,
  515833232380914822334190516242403813804753870245364015752521547116,
  139210360103267297709957962844749404131159603529205510384344522092,
  239127853888251095008432399819882983198739657742377404800660203884,
  598625408900389809387102845931755925610630529252432182995600791916,
  637855821196852267655119219377716655034309318230168152100240549228]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p6 : audit reps5p6 colors_5p6 paints := by
  decide +kernel

private def colors_5p7 : List ℕ := [
  267593689108461847639108212221823798677832026601771902907131737452,
  281129072475077574503233369467735151242472332771432963534083161452,
  262004683756401323322435549390446301826158489121375503556971979116,
  261428054831316810661546821489433322259169860326137860552911965548,
  119697883083302159603490403646428471059646740200724642056102915436,
  39426885407514942284757154981283662822160263504667528624213126508,
  6064652432748049401329550338833589112447584273642647679419317612,
  181476456555223359222150228404081144139285035577993338760616592748,
  295402388312595745617383904353215273787672423453897059524548587884,
  575522898080760607808724868489610892890695463411536775422347684204,
  8745167945796344411227123754302227880366551228897783508203647340,
  279580687383722488292125247214561367442062293142493593088459921772,
  493119277623998069441425488237106670820858843440666548462372063596,
  127105156013974003439821129020721864990485680406709250410950260076,
  81706534406954994620508776712952350321920969732786636947062530412,
  195691797490357593956034620732890488834270381911022013348135181676,
  259311441341432933743086984172580137892021377341460646957542784364,
  291780881927697697062408131684147080331106328062198451390656678252]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p7 : audit reps5p7 colors_5p7 paints := by
  decide +kernel

private def colors_5p8 : List ℕ := [
  667325596905359731214182979660528531359039268888444577926206411116,
  529400506242401740210947328420151358146952146752982440962073880940,
  15868417321109847355596446533305676136935543945217288564274904428,
  582127628629600278500908989164555294349626769396633582392867702124,
  479163016017111780572903524078301942946803262311798800481235317100,
  668801345490705796122822043744403856302252978652224394956755180908,
  162328853248972160183113583164332600346124920449397385001458028,
  173878900276801802530485569293134690889419902071947941979122028,
  29691923678181629960341986577816345968592667286527486615444844,
  192219040936050711189558793737079669630180289337157981832693100,
  362976722603479187868782778690537544779701776565130806145640812,
  40978688579096066770260984325339765612855746944855966190092652,
  130115025186978648470234649382523461341278616351473412911882604,
  122230305947623574642116671574408829060215122430863583069774188,
  78421727232893010332107550218745827675723260134647646974122348,
  351949145960445350699966601571131128670358475551027686926913900,
  29763396651387814876751027509755878636248513084582168372877676,
  95325948323195173799875315960190682991430233077682726172322156]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p8 : audit reps5p8 colors_5p8 paints := by
  decide +kernel

private def colors_5p9 : List ℕ := [
  383759145963641252363429230423592835424992491745053396341038444,
  362373279816991197289788782087802113893314795936843501121108332,
  9682183160832815232177621254276329162921848365414426946581868,
  12193879173876448028616225139786221825391950742296808530001260,
  190199860210525980609001115747692636594548812857586075295084,
  56456077009912757084392702585356444164934626779716894046572,
  53453582996711124242292415425478044927941935733754813804]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color5p9 : audit reps5p9 colors_5p9 paints := by
  decide +kernel

private def colors_5 := colors_5p0 ++ (colors_5p1 ++ (colors_5p2 ++ (colors_5p3 ++ (colors_5p4 ++ (colors_5p5 ++ (colors_5p6 ++ (colors_5p7 ++ (colors_5p8 ++ (colors_5p9)))))))))
private theorem color5 : audit reps5 colors_5 paints :=
  audit_append color5p0 (audit_append color5p1 (audit_append color5p2 (audit_append color5p3 (audit_append color5p4 (audit_append color5p5 (audit_append color5p6 (audit_append color5p7 (audit_append color5p8 (color5p9)))))))))

private def colors_6p0 : List ℕ := [
  1406415490551872168374450099225763818700494088687226466669990600611180,
  13214739658069867421144318262660762844330667044952873897798675557569900,
  5717365223230748429192745929935418998645621145403225749623972727592300,
  13082355629798973640579393692949909011929230275502994685433518873630060,
  13312142919154182113839908328042964084988441439899461232357887666300268,
  13364318565991521395428927579624991214521578877799511594287311628244332,
  5637383921374232927130606243606152917128581583419090971263245091612012,
  3769995275487957780049464159781929585855485446692170661790026604123500,
  13149792560923061403254523767588105899558246039687579502440915215721836,
  3410685771900330558623263107383291913716628066547972603285831977571692,
  5799085351480666544083066841573020360229240124251106591713069294228844,
  12999355724800368602109227693843302564940677708695669091646249040475500,
  12779702691556422758788547447381455422270297492793236150165430164755820,
  4598673845841889997010625944780846931291956703998765045395412435375468,
  4539847050375685254534113704692276093086313072783927197405034905818476,
  3223895535567712274791070761588723908954038406147577288936301376214380,
  3701814443432436428521555004062470379378793470427878413888621680805228,
  11968759696410661673717639545431182265655406772829118085219894237640044,
  13836330041328339282579148092459663652752471158781317415801274372429164,
  1257880836611404424844365218314165191225697842130283550746694550164844,
  3915336862457857196924839803725070541360881105461941677629414503839084,
  3311445127554591520681673524986905408141376114078072918400751249995116,
  4692424291211437669506319255603054532330029438890055038158659423217004,
  1541154738363480070576241452789937063357275294935691061154471179470188]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p0 : audit reps6p0 colors_6p0 paints := by
  decide +kernel

private def colors_6p1 : List ℕ := [
  1003446694859608344146695834187261051743876219216344258081205928465772,
  6225969113310849059225765627914110483548721188287289567730511784748396,
  5823387067993881153725189962712207339191687060905205278442553557259628,
  2114725979740879958771967810704076861091647783741596525694133704074604,
  5234246989954905868672713339749386576261914747646328874105455379780972,
  3353675513577294558308948220852230416119227716271207929816443444368748,
  817580114589602918642725190677717233545190680008721730100888146277740,
  2158770135473721936903807555669087761724215108533493852240338036364652,
  3957725865419874877855395246547061288529523039635970059297940070884716,
  11600415983650469565942537386236270285108624238292835293052086393378156,
  2839673512816516192194246994184978302916059612926548198060787746444652,
  232034213434070683439581045812825870211056523848990873011805212865900,
  6934373399182028516685003669567354313835287902174190738839612182562156,
  8162935691327563979261997218615372124758134766844528190070499300980076,
  12173371852467896506025851824225451054579084894001798988334819824592236,
  577208100779139713985279666549220736978779720381931292460938603054444,
  3494719475031102913219906555927989502450491114877182881943517697303916,
  6885802071739684094022796421685746395936297458453401875180228146799980,
  13325438799492516750342315901698177246714980675916804035114452295042412,
  3304484151971673525629144328678922064839952627000317044005927726277996,
  10975291408840319298664778855769132079377045796514293939582098761164140,
  11072659875244877735403536939386471779410670185752003236167133543032172,
  2796331581772127323015573029637650513736174032078821980743792400078188,
  6838149455161836022711497550052397867573510153190094741571082955494764]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p1 : audit reps6p1 colors_6p1 paints := by
  decide +kernel

private def colors_6p2 : List ℕ := [
  8959358501472604293067459037142267091984642886867976173793690391491948,
  7876776925510569873516626065210219411650004112714037723498334576280940,
  2082284328500373338736595788225678719540136101431872392174024356250988,
  4004034762271930596515071921353395964391570574683437422447122399167852,
  6226271772134466059074759466834989207086865145583307519201365038155116,
  7198717014289765854575078703380221817231691351242077047653824453674348,
  11054239537808620699996456481282419671270774217217798196920798828733804,
  13358390818748247061319911413736784175322919428847936729116613675488620,
  605725708525304136642072740416729098548718049902803498037272283395436,
  13081737824602307762082713712909254034138119216438906179160570540500332,
  4633496436386713364788312034669093312080907922234136735687914493605228,
  5657950587249193447152304331863891292352017798382558760926767001556332,
  192861643095079317278000480760090233489415385321806151336531126818156,
  4734753120065486728229255755634825089894078829425645159187278393902444,
  13835090787317967903885190059358897405250237151514354471451114025780588,
  6097719886593854239365290786805023485869945512453909612733444120986988,
  10966168359471061175170387508253336249726063244872889627889245176649068,
  4275453794077091846159539351834519844335578803842721409835510790153580,
  6974103948580741522213963321228303746987357627224427082446672764110188,
  3899200672675074213174145471678846649497519592342690198042514355168620,
  13265761483249756499942224519726900824601005485212320624436142647657836,
  6884036617935934107287261969878931258196438740007401575200710200399212,
  1833889584157880380863825794036891429800559369679133543338881608488300,
  11855726581402641894494188618498480352885024175895450875294844116239724]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p2 : audit reps6p2 colors_6p2 paints := by
  decide +kernel

private def colors_6p3 : List ℕ := [
  1889249684962184996678579224254206090816022208106733967234345057363308,
  2524176406663889323829992522045557470383780226039335073855513627264364,
  3989951664033309781668158642472638134400028381814755035589577882600812,
  3998291093001863666118056790837969041960411883402356190895753434752364,
  7076116854157077189866967853603486679686474868575212222786206075454828,
  1454702665327339766727735724054648306419106313750621684307592352286060,
  8112112247962793551070057890296444837183635820836920738897385458931052,
  6748833538303677185807590273367233862265916512643563306685083382916460,
  3386351810720912755999944069875832644200324804725278120463213504791916,
  8341857768354448002313110129262119947384862164094222300500263367693676,
  13868268302390153616956383528172978436596645643011175304500116580341100,
  759143402379331002579287559882320670589206650290045087873227289834860,
  2351652594818838527275539586496689006477607111912812247124778642457964,
  6019660219705273932098716982216558836658860382095214777111976343811436,
  6914281713904264455309111909690343088006701526428481856684563689407852,
  10801044007457143342157048576861915409809458743533851674132866717668716,
  12805091105555808550706896379042051224527973209893769285565559533356396,
  10991151172506741877191809872400185040464255472908674527883290860049772,
  7665728900975957286870119096316337337824617303902471001417304245612,
  5606007082488279075460488913965807528647742317120573410718674421100,
  7938521728303930781071910780724675899009203776074253183143916397932,
  1461057861495287476272062982634608457878595943935135377148320748908,
  7710383702362695133506279212249330200933962195617718583296064701804,
  8010787585992928883692171256487730554085746974195462873520289191276]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p3 : audit reps6p3 colors_6p3 paints := by
  decide +kernel

private def colors_6p4 : List ℕ := [
  7946247181410402749694696056697164671698935746660400960954152629612,
  326945218131452609850401131286030085697100606520813757873602372972,
  631132996416492608247532273989800069162508766732332148176344536428,
  3362174027906956989259598903445410671465007210979589970781873259884,
  7553300766953810128933065842488588072989184375062274295981299930476,
  2118502407704444985858140982515363134656689660858763224741159036268,
  7256086349304284039532968396761399196380789409025479382527949428076,
  2692604329998226307619750901333255425686134657025734551526324610412,
  5305004174863094382331366048079015021464198668120976931766881039724,
  6805765647057250095606305145777551501605538225154081164000156140908,
  1103107314919195666940676117408219234225154321377604281168595285356,
  4348897816863142045215670164812294778668378098410156775494026261868,
  972312472077123198553578215703105584798186490620958444937405703532,
  3182861458068933973530092764365967902183161862050014753028773705068,
  8017968099717906979847216297093913847054211710948824175107419080044,
  1177523897919309395384842842706826854793583818963782593392444110188,
  7904559827789827193226073367829333410460854831029635696312918988140,
  864785616502255042899833682747893510894370005087352537704371217772,
  3996768052278821773338643407727910720593907978227661478914703586668,
  1651355035197018801554207541474995236888879513631212059210651506028,
  7279848554764170563090614127534718272013844620099797394427462231404,
  7636419761482465381463617268556337984167193528082019613021731796332,
  1139213635143433197989361084384567685541377416589454006415130318188,
  3436117069288420950559927092813841632832950798104261519772369487212]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p4 : audit reps6p4 colors_6p4 paints := by
  decide +kernel

private def colors_6p5 : List ℕ := [
  6876678237113645257478770047757628492303150849095104792987641578860,
  7611063145265738697375458253593838764078249102876042132162554926444,
  3330249821823126083451803930790383452814279666980761549204091766124,
  6711317672162299722824395392354484737178714892923444772662906594668,
  7617047695383003850322398410095234228293049300295502713887339943276,
  1986972090286792270412820361144740952674388271012010671414230025580,
  4222778690380216514223094555485137146045453482798227932214049527148,
  3929963976848426278249708844214772580109114268798257177901988652396,
  6368254396120002482582549566119983065207203974198818749074804102508,
  899546314550321725217119703768031868194568707249492254429838329196,
  7958192900345353712794111551849593839841389910753452892852539200876,
  4010725283026368488239373579300924952538323122744790796452334749036,
  6307303443552054359472425432218740559016781547112273695665370527084,
  8016478154019328275600819498221142559168341302246636766518491182444,
  2016056957789487137561901687962870797898658131755583713756073465196,
  4015577557406901922740848371151036186296597258328568321043528979820,
  1648559870082832514495797023493647111382949667226772504004608574828,
  980236487249165525244551428983178903383106566919525625978672080236,
  7959156281765304692079693990381085902488269826246447773087302284652,
  4043451371958753360858586449768905972658700730940074787654156330348,
  4760582048339658322772455616211887271058806475163495201128889062764,
  1558181974954362676041592940245731802611931052596697439156209816940,
  7387475967482598070157098184963095567735024794590216674572589675884,
  5010431232534263286819558295855289776849052956776212405583336830316]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p5 : audit reps6p5 colors_6p5 paints := by
  decide +kernel

private def colors_6p6 : List ℕ := [
  6869775104603935968066568331700007295393422224824639575967057380716,
  3339313132602324195637797382441718301055319028835414155107312964972,
  3348792105296773512044702224042350039609268529383847397194224440684,
  6420880433819598061810442163486922908034171223105785157716057589100,
  7486661503566696990767224383169080642956692643731243183929916077420,
  2304381868603186639293503979594212656985667215586450086734332020076,
  561592575383384188323448364522713741452327566963315432191728665964,
  2299298770249025198085731819486113744345767919579786852592281306476,
  7049730742107234393899671704506916085650580449143824274804853896556,
  6357982072262150775493795056764108104560000442354542096991699015020,
  7993169553619359663184680241255596482238322497670854421699572442476,
  7654180953374445281633393514745666456937656779747624439277570266476,
  3116909626521511879580908551667905348832304823393398716713388811628,
  8028486397019562331742328915729317125551245999973476568390797972844,
  470578506768622954295718334695940044920717268151484827226872583532,
  7731881779822462524179879948066099217731281405029496587924876932460,
  2927533075591999169857613878009297968684162428404521059011548628332,
  1988445550641753307889010346051803938945741544059391615993882678636,
  7518383725194050452042451894360675613448451989203128890365349397868,
  1825766121496416476588457343917362371657739023647011645480026588524,
  1668831821709154029858957155477466497281742966825991132998896797036,
  7504123151488739993540271138792254597074779603127592399551268468076,
  6145887257872321025199623071328230278814862525951406524890973951340,
  7003160242007351218089449141473996312817104865339653987082249766252]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p6 : audit reps6p6 colors_6p6 paints := by
  decide +kernel

private def colors_6p7 : List ℕ := [
  2460600420068266106534294280481154195454366692938627596284077675884,
  7630432799120560208395157285126453571232283859564348483309069342060,
  6372243770219454874451341855527532657231942182779418157053631591788,
  7654883453272372037383487315348126594670060276546111299549668459884,
  7677388517850588426697114915436808556648955662239467842701129172332,
  7819884768891795449259267905153258191724117704807607346859611100524,
  3545589906707596494088080597703006684611048345151222053947077588332,
  7664789736116776500727258224190194484487744537759245554998960952684,
  3018934460424557097414949457428132174767716420673686037882185078124,
  3661472249724767736822389410869016531915216184787733040955059754348,
  843774997737504727212397596130323158905473642466943946183503209836,
  1231462006220716443739242963275051577514125495290995939161011324268,
  6926288630529988748163728309667801557408118723934211983525818045804,
  7575490888780047357892203777156859302672060548262040373670030415212,
  6226072302593150517903176876862422296343536488338804268415711585644,
  1298422631386611629629799072934550815994667582599909559898832803180,
  2259641916864758689193935350025737130831202165631382316136458261868,
  2173162176356417072649243751829550687430922220648056939783554454892,
  2309081496693196717268429706384394123438404505907623824396963157356,
  8004907878753928300310029346266943872142478350733426237249060930924,
  900533789867271055806022611364350070871408148021708647664719824236,
  6963951015033034340913876920618880247647174746996940310307970606444,
  7424281748726655855456033979183826165769003386437214123205718492524,
  7574407904838479996623593157212678601520011050321379210622255805804]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p7 : audit reps6p7 colors_6p7 paints := by
  decide +kernel

private def colors_6p8 : List ℕ := [
  6282712996471722678683885503194111975705606298119212146331203368300,
  1463498178370078767234279429143135844138249129114428597953073165676,
  2696272527737286530282471457524551214848777921585491803920053663084,
  1573585755582589432959879668190646474514018553415242260648143177068,
  7963003249613326543874427906183880820133305409588393589645715453292,
  3337376268243877621816060038904145700732253691086578139931622511980,
  1193017100471745258254951250057180650150542698155778227476509640044,
  3203398099395717893399918735185285948044024730713104974249442801004,
  4005495075188541265009230288050015424206706712925068740555356841324,
  3375867620894860295119272684751019782173046717474160589006168802668,
  7572211189637578959210061963918169760225920049954741710963311416684,
  7676300188529422053619856148144515704580858006216909368057966994796,
  7100703529945713814521419119581370477963746117449159181424318051692,
  5645771085176231041237113947394684610940540058072065102017461552492,
  3369998530394024855103811573315953645366543300033386080590289667436,
  7296686779859100173196028882340861199868695417275066242168285807980,
  1576125691913130929682949833425744112129050388147376429425958262124,
  8026025398180358774282425773615404349365868328220929231601493276012,
  825935870628549562234066575105203847666055967048688098115331196268,
  8017295776721869667413063420704620679371433174257094703813062862188,
  2842065641706514320832022180876472085475692010426510450037556561260,
  2561842089732485287944576630810163357691758281627190537410686330220,
  2774358888155745509654666842989455531355191983649152312056309749100,
  7537426712753895945955845084206223177438894670365682151136158360940]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p8 : audit reps6p8 colors_6p8 paints := by
  decide +kernel

private def colors_6p9 : List ℕ := [
  2480130521178694784637626386611132122763144097991436025368666764652,
  295682494418337407877683631214579093349986735503311475052762686828,
  4703392811349116408546012205778067811251770639710631853166560617836,
  7964438738483238443306409780708580747726197209549799939731702998380,
  7950027439682179497140996794484724148735213359599929192556256515436,
  7958280436939335490495553205365887507677309071446357232483292321132,
  7960213736484714652843835426341203865118596218849033978010599695724,
  7671943304189274540604572177850793683420790978105760008842294031724,
  647663137645790218492377213117580482838727639401781488328408438124,
  2540037599879273923327557172260600827599106386533730615496236000620,
  6704609458623054685394161248714554128311571533322074102431969420652,
  7729378740831732186975946612004414698083848576142964271612645061996,
  4014166707575240514308193153661953433599696289941630628630221821292,
  7697986440075337287095630758517883397609433146998297681495739876716,
  7674245252341384601964239344858635274036213525756003579096809583980,
  1586895720405792002082676884080133835085532451602881848497068156268,
  2698845615984274538722563715027950939036265458411289515996829881708,
  3723774746606508166259428069377259999632961552382878377136828495212,
  7813561921935890549512332851414411396038759050872774392888744371564,
  1907640470204648310810643373704068929337619075924611582126677169516,
  661370673553429246435572956920585497526593005291396583701627602284,
  261602683475200568692553744056796225294590372183256272348317136236,
  8017371123232825003639431834871614516894163349758543647275272414572,
  73935925659976328803545930167042168717170232747873959567447455084]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p9 : audit reps6p9 colors_6p9 paints := by
  decide +kernel

private def colors_6p10 : List ℕ := [
  8043706392831672470367551848715280729899890198695540179606325564780,
  1991658367563177797931205362938118846198991325993508895504178238828,
  3159143136747457969247551312208299896914185515370025676939780703596,
  3796483769371564534936118946157673923512487072869684925015524451692,
  2723319591106356175254716035896941451511789849247207230281146504556,
  7818957370534085020244913820879579985073306749715519345926966076780,
  1735064595684688016905619805043596832234567388577918261203292886380,
  1138232495146697915149454407560839566863434445341749618799296664940,
  460769659496551356672574351104799390482362237547657324554584429932,
  8005154809091719950832288932403504785339225405406668023298627913068,
  7485538452161657199411074690755352271172057966744834805484117005676,
  8016188819335455109335019661361522064747869256108135439818509489516,
  1912624685802253975003872448414979555126877046847025132034131277164,
  4701336366660524492277060902305581385011068930457287565857425421676,
  5920638609068360064981350832352152569561675948771091834761702602092,
  844718686383787262587042740763917631788429438581483023955576321388,
  7498236591672205900950284877978373566075072736488685827511349421420,
  2816692948401028216181120559534515626776632233218007245089466721644,
  6264635820854960392774866530598118592798761599664137483896438420844,
  3784484571179040126441537778050428248835338328508562576816814732652,
  3208215513190108721320527061394360242945662699608243578989075608940,
  3531928223361195755930634483935491919950640507890173075705070626156,
  2925725464484421683823510157899019097709165661909856059175442302316,
  2878648959044744023914736152291000894686650616840472517359702570348]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p10 : audit reps6p10 colors_6p10 paints := by
  decide +kernel

private def colors_6p11 : List ℕ := [
  213846344701629851151437541002819586681748742261267673652889105772,
  2651260084797108403509057885927630179931087402506168745438846473580,
  7890179412988867184127105667484642797148957653485035202877221168492,
  4385525705490270873044492544880664855854903614225305308515316647276,
  7570433889322112012420051768189208293740731165422474022621278446956,
  4014030512990540409771146775241951461626106242890269824383002813804,
  1553478272254669495727235720511431535912014946204397484322067820,
  898546603484421813050779940319853832897141595932665610464068972,
  1928949956230144410868476438772020461156380570747007028121785708,
  881234690626396960923165204407551537665832207738544651013223788,
  2320343990199701489989983901913303271391798069754853251524662636,
  4280104151649209962866345755802809049157647846852757868304057708,
  547977241625534819845690442399025157460836173727433168246556012,
  1551172339697926223112732875493307681572377399324517609162823020,
  4655384583125551922677500547686389432983787896293704356911641964,
  774499765944204997335963652050470418708401718996693239629632876,
  4352797726431664274208771011150667879688790878555188120095335788,
  898690550322490512025896327363260870747694494265205203076097388,
  824949738080847524795793666944329442138157313775217691958445420,
  2286139301456417802736623209582513983281692958649019223167919468,
  4057747246246207772893121498613611626085443511658277955272758636,
  683661044318577915359523190933457725391249151013305376874587500,
  3134836383746013110028134977379826357322305767788277182237132140,
  4010327117738926239099486148876708994857073001070200128795166060]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p11 : audit reps6p11 colors_6p11 paints := by
  decide +kernel

private def colors_6p12 : List ℕ := [
  116188869311039656581348207105454041614910247665028827929363820,
  1339355167500560460990148660535190232990681556005250414750987628,
  4494772928095537127985541577187721459505328224647616592518694252,
  1627763008597216925266091668323838963213863293457625260991493484,
  4297502529795788998742074936736314177437980960632392487666464108,
  4382615481235014352799952377802250401804180052999223952763127148,
  760227431709926822281319844700594280237962474198780897387640172,
  4594354910301651989193206121253750061321916104841663728031024492,
  4638110273306875608242610154030849766907446719169181751269143916,
  660534445551763919341506154431345053323756129390934002673829228,
  4650161765088242464858392988683050453856231914718409567122314604,
  1654601614358832313049815111115693055966585641593811111785641324,
  3962990284414909984933699851512317093496227876121696710172214636,
  1109810446674406810293908677996003501681872352109888486921557356,
  727531014377774669604304372686539617240265503337556076494882156,
  1508010464400451544023960829825214528693698464352444949003552108,
  1842740613566311581100028611492782229126398920803868785818383724,
  1139946118466032117781251860102119720139842750396729403386123628,
  4631574457945623968615690261082047919416437721881067550195701100,
  194323821881297825283767218870038296435450266650064587646555500,
  2328480380719993577786356949786901607555345341622540329342252396,
  1086431740570282014319371169710528926572548416024360149946897772,
  1660341714885687764738557495123385190694792476191908336206218604,
  4635171231200428926080417780238824429146559531813958791441257836]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p12 : audit reps6p12 colors_6p12 paints := by
  decide +kernel

private def colors_6p13 : List ℕ := [
  3037671667027387656409709641112203068418478055427147179484317036,
  3884468414119330430675063178595630562260529944280786467695506796,
  1546669522116074668021936418019186401202899735217584631653528940,
  4382226972371883731472680556174505889877486500828269836936320364,
  141012263444667964365879014251254412262191990300718356093900140,
  4106320031075169242449804459898994688602645002933474709622855020,
  4383253894783840769508000631963264087953934648216209412636575084,
  4068018022923291523060098689773449284927253700523383613364565356,
  4631040978707824195748281683700353015709410641122249796079887724,
  2159382928588139428903416159480164361164515333622672806329230700,
  116380010601645668209957163775926205076785842470469844958057836,
  3961779689851651769449707687853204348214608186622682987686307180,
  911909131836266741243080492244139603786455935904607788551071084,
  4490489063886036148419800170726958499046811302215271798253069676,
  2317603105865603794916181640444744862707819008856257450904479084,
  2445075047019101493820757731196046366363918299102299671474652524,
  2344427876346211623671631972412695475153700556695388746860086636,
  3958216033581397397145371483611978827529003321750901363686372716,
  1766265097895807691503947421997189435152349262226893066563249516,
  4311416341006269592969945127673014279159558571530772181333493100,
  4272570925588075785154596726128668937631006365924887426726913388,
  581576236725629373682971539799275396196164896820713744686962028,
  399585475472534240085498894062405069951123641820431241095992684,
  4113944634102625934072215843977841867986781805007663094800831852]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p13 : audit reps6p13 colors_6p13 paints := by
  decide +kernel

private def colors_6p14 : List ℕ := [
  2022154439073928530676842586040621620446694769987383280047625580,
  4485951158520014680251802220833708336016586944111076130235356524,
  937296003394040674250536817174794660711686369599215003448112492,
  4636695946520685099703839973090071480728517992070436288925963628,
  787453589704833933232977173165529345888939409647771413642593644,
  4295563319489480460637120341598957152444366481872709423674721644,
  4296857602426857641090641518398779654260453916649683526810916204,
  3138285239757869180363829967844497894951804249178978653309089132,
  4208690856850578386312113023915059367035210057163042225292903788,
  410479344937265751615236626882228056360552589216855951732917612,
  1219650319971619159283270316826965238501670092924344582018286956,
  4370424994442585636867096211512792865047530869890507290415400300,
  2067889006053785466897065571623457948657330713324528800123716972,
  4308900655146328722556975098135436608908125926688280970221241708,
  2831474109029161137534937877058500943952885139128323967165420908,
  1869254209698821143589865400886960332589974070268396679685018988,
  4217500228356037302266742495253041782113662778003561217710736748,
  4496655813702997147451346536334491455657964615808444518762059116,
  4346633329558930841309936995439767789727054396837552509677127020,
  279703023917277375883602634162220058282943159468166813957731692,
  4415072582854432229796775869181209583172883342776476447159547244,
  4074040800845428405939480853221432235089399948276495605343647084,
  999559372191571032841501783530001011155694075169877430522684780,
  4469315009997737069399515234101921914752854800569384821820409196]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p14 : audit reps6p14 colors_6p14 paints := by
  decide +kernel

private def colors_6p15 : List ℕ := [
  4345551890423229664613964758570790172978046409918769195317736812,
  4370349633344603859595960651420000840224234333439165531433219436,
  195384151551770707405669581610294480334591255493940795451233644,
  2679224245761864712883985971214836234657520390702388156462404972,
  364841059865683549802477089952410112838718803300035532360455532,
  2081489938651576010726740077587836311828862893765577996323685740,
  1918051608599946997944408727976208775524433674974034114457982316,
  3855917887769088630649538366716249989548122872049986799861622124,
  1517337231101515720825013815386904372808362537586320345774011756,
  490936647616796322892225256103847520700400051194762757601949036,
  4442945157366800706885894421796857246955947757109827580458341740,
  776741072178549089628419896082037135123201558560163248972911980,
  190935883848953143676408405886507166617569591365580043214411116,
  4647754157545237745905546360153728237274099407980194085545395564,
  129702788742449616876507060160781203206783816476594931969754476,
  3353410754001957475348003297602926382619995941491516676269380972,
  4040854617698080349749636925507720400027377548500422227755410796,
  2687353206576189008815356303623850937622484442174172831083234668,
  2488668170596880354449987400692595252211084409381260214961128812,
  372907721176932992759840408509967721922552409653523275507844460,
  366564612763573323420988893157355817690603908890008076285949292,
  2214473999922174367189110298550297556314068399838884011425727852,
  422014493421218670547355130265675047582158232142127070360372588,
  4212821790399769720738469447759304335381893033036351099591673196]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p15 : audit reps6p15 colors_6p15 paints := by
  decide +kernel

private def colors_6p16 : List ℕ := [
  4298012268741149066959943291067736230951509848614158938609661292,
  3908535418434403606433235552434421545347639997380873298219107692,
  384576786921427027017331547622501270820509932086690778892477804,
  4338492330172327026470286139443861151545706629189802829702632812,
  708902502170122712921446180579173328737922913603350470470030700,
  4310638187850208660769126430068586497133623368255546442413553004,
  44061353571639058797158454185714134252868481069772485005186412,
  4429538376379238921031354748149968996597250693682552412781200748,
  757780677501689217379561217986987680709179922185568669386122604,
  561526499275226441913384190319865497741734508579757284554118508,
  3809992158962177968173903291719674820555375456995887431932396908,
  1244086368830213977648694086592857867684916143334049391500981612,
  4222315246874017313326125294026409536830320186591918009534621036,
  670926456423709973591861672442810156451201574973876376759006572,
  363460057901825959007378960279290989758873489858202420124267884,
  1264253036916537210199683303300851559266313031957596684325999980,
  2695144821076123726812855792193288543778509376351704330474860,
  210907032065029247189220914117305252869734388191819264918892,
  445020905630617464754425531472735466675780527694995246699884,
  2693860836562640271539487009563691468229839336850963596391788,
  2479641901661431614739731194540336342131997696638030915294572,
  2118042027728501222049803623146202191304475951510979528283500,
  2683748530946785382247218914319335452599275256076151662040428,
  1127143852148306049008694075224978000400567950542734757557612]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p16 : audit reps6p16 colors_6p16 paints := by
  decide +kernel

private def colors_6p17 : List ℕ := [
  2473004332249649090978011643515720362061444563426426470233452,
  2682879548158495048992794523971476411409144938975479525573996,
  2480910694958154472833489836129083912122463036751401731532140,
  1095430263990122478945031652927128671344658130481593653245292,
  2569170323367202283043760732905088298295786274671044167943532,
  2683977895232289325326196567037652026569571214060222935979372,
  2319708788049151613394703963246990920893875543444813305415020,
  2436881886415856966416100870838793359735703221193148007658860,
  2335631842942920311622772057400364263948530441563286459581804,
  2420371576759197422550277113971767375831637164287382984316268,
  2537520964795193955662559502588308204246823419084324930618732,
  1665180344946030946546483370174635115255719682993870264259948,
  450174535201230592361885281744767196797866909119492988552556,
  1021895498868701366976292027302426913414887145349061005653356,
  2651538088549181011251195829529352081362644611630203331925356,
  2693166234718443064502975854437566928360061799899649407665516,
  1100615740760305190229461250864382653543602840693300229703020,
  2024867634686094915228519289293574793724176167564958715315564,
  2684736313302899966760779990090346826087349713000848901342572,
  894501083389748483062150255441175658429416863419394510423404,
  2694467518716675881689296032446633659597285762304013156812140,
  2684044415355348919664381114380944212389736782457994846430572,
  1342722789712154617488767953288830255710697702717649210004844,
  101802907784782005812556241834311744180279543024299744273772]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p17 : audit reps6p17 colors_6p17 paints := by
  decide +kernel

private def colors_6p18 : List ℕ := [
  153494667169909904260960247197533824949632861654976721974636,
  2601408592340739761095709916814711124184763619068408104375660,
  273485487197195805521619712775405361179271320129641915446636,
  1356764154480482936879914011273769907382098097191478337983852,
  1338512629613599443319611832416567322315754415823531332972,
  1559020259053660337231039258117733996406036270404607960428,
  1544104630292702530834510720104277666277515100037350491500]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color6p18 : audit reps6p18 colors_6p18 paints := by
  decide +kernel

private def colors_6 := colors_6p0 ++ (colors_6p1 ++ (colors_6p2 ++ (colors_6p3 ++ (colors_6p4 ++ (colors_6p5 ++ (colors_6p6 ++ (colors_6p7 ++ (colors_6p8 ++ (colors_6p9 ++ (colors_6p10 ++ (colors_6p11 ++ (colors_6p12 ++ (colors_6p13 ++ (colors_6p14 ++ (colors_6p15 ++ (colors_6p16 ++ (colors_6p17 ++ (colors_6p18))))))))))))))))))
private theorem color6 : audit reps6 colors_6 paints :=
  audit_append color6p0 (audit_append color6p1 (audit_append color6p2 (audit_append color6p3 (audit_append color6p4 (audit_append color6p5 (audit_append color6p6 (audit_append color6p7 (audit_append color6p8 (audit_append color6p9 (audit_append color6p10 (audit_append color6p11 (audit_append color6p12 (audit_append color6p13 (audit_append color6p14 (audit_append color6p15 (audit_append color6p16 (audit_append color6p17 (color6p18))))))))))))))))))

private def colors_7p0 : List ℕ := [
  17527450059782593390982724445358123217566393770043977743213996717420,
  15435819584098223956814447969025620481494626914095902436212730541420,
  2446491387932858856089858628086983729620333212604765168886386357612,
  94471401828195347031936633536308243615658039062281374520062711592300,
  43760861403750640118728897589313889445545909874134400046891858228588,
  56520239567083013666045749941059478493244706615304501662500231165292,
  32265644589231025666529183783040163581228382359578078768582394672492,
  89427698665873659137346880859030903430731698859063527821921732113772,
  83804484010109814169719061221697444915620178972622495551697485116780,
  56737355655703253904392064597914040854003464317832606244026478867820,
  28207781678904491903324923330542056154606280200026109439764330853740,
  24007012392169597959175848541899851796923984407626427084663445353836,
  93121551902986825167380291832287486756120375227763731004052975875436,
  95570360882512173552295983034771979195442603877420022301292620821868,
  50027993923878393266298580667907465565946155342441613135035634201964,
  92075088597822335865537507417924172908190767601135659912028258399596,
  39983430206310767553206610527437602053461514810220586423527352104300,
  56536295291713163912244423276189731203067631160788012259670964024684,
  8039975789977536526232735065956414418573233934666902631185781044588,
  94103760260524515764183090159679604076994404292648660082762587075948,
  56526386330816674549591176884045523680987589342078564924205094860140,
  85352956304609588432378560593451737192933922179452619357530257765740,
  49082878652453568344564918764211145838546892485532890225169085658476,
  48587214162670438624532115116478989910990953594832813759426291922284,
  20251085160775846203606310026371661971792201244325460604626462766444,
  88820744283171478686228446350458568822115193475267169155469437089132,
  59321504905257981882426403956895352624434264014304282141338025358700,
  48416882164798125300306821764125629087696624002931801193500716381548,
  96115053708485506656669855941385976795221538089576693325101081212268,
  92251727222085956869892523239885897232789959971253431769712589976940,
  50003863706955201364262713004155521771368383024604941161612574389612,
  11836886586992549445404323870545897942324631134811064103523387323756,
  48836310599470944167576262273452662992559506411979996532091226207596,
  23967147412687167269738878300425877629850416886860761822807896651116,
  73696177777934293978246935117738268261080288415463352467701878257004,
  35105564074269547317166292023794978606278014621105716072866849568108,
  73264180188080200335092373718751752323161525413687632479446211376492,
  32265824291534689545500077161937128062832758314702942435956121073004,
  47140979765006435261111760153958465287227862522840824349409081472364,
  89507899837928553283640314151481533799444239924661301051815479850348,
  1344080307868868968799318530874287207026103406780711407919812097388,
  93565479235940513523851683461360445874509305746534381131784432055660,
  96307018903562083003959694111484343876258035609931231635713497888108,
  90218049884376546022728832303068087603948805576080213989813088269676,
  10179971137484360745371381672251462204463154290318887295269721683308,
  91567694892098322006006374521121707161427604513363312045591657870700,
  96424964129607367252662666039270148327902524590226667804588703905132,
  93203500062848868532349761876397814126667839664497296952025086129516]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p0 : audit reps7p0 colors_7p0 paints := by
  decide +kernel

private def colors_7p1 : List ℕ := [
  76383073586536267127827924489251702182994628379467571830119024260460,
  74864522480983144219966497952684295862175561976124381339438802187628,
  92032551004790406757807198200601774054315513452998169679405303854444,
  48421578246214176990144919030633628898978883346535577412040030074220,
  16037716440629450603221172451847892558613859401783774536320527807852,
  18669031843034306077778622270318826921477295243963489614859292210540,
  14838707969046906930527312889381289728135321139532999083251132511596,
  45938914531161392991920122044741590367153594471989728460039762294124,
  33816890748256336806737572865364574773073896767882775670279746385260,
  27331564998113954701334894138217691357325514976911672637917527881068,
  23996104678457319588292257173784280614524737862115017523414855923052,
  32182999728698680216004774573138461618320826070621532096299186828652,
  91120471494249587771711399458591724148735409270711914396411226453356,
  43911007239943737364626054337054413665764306184236007514962206782828,
  30715245985675209640274907452260053242830134119351717488861052761452,
  15581067931337789285330877180668053146779650784150361585880774784364,
  45660236812826971155159042221254447491605882841651425295352765592940,
  7861133184430265210360662192166065261629578770030204478455275877740,
  40458003180369482220032418435886027383984192799909036386740879357292,
  12674228629356534457390806470656969434845953168652460072990729516396,
  10300616258250567680426902115629698310112281610377755720624020993388,
  96412658577422201566763011505864247871520812759766233921633090958700,
  25642050039065858037272718349305302283780823729927105593023337608556,
  91559709513950903678994290149349376986867565358943440689705624237420,
  48363834076193874237609490626292560839547839871682177823603672708460,
  96045546743895951912939243715781312372359102146982224739917826848108,
  7235608176795977828521114071536567701546518653974970146534150010220,
  31114552890403359752190445561147717142582048285960698736860660610412,
  48055855206063284971424673054006897596591245579142056702273206465900,
  91179845786795296537297654097156553319080749753685128086309085754732,
  32198094241716055369966272327330953442628484133420821429688519849324,
  33531057297035643064772315253452139643249329005732312685761709323628,
  91187776377974809724089103435236766183890093846670654334086842692972,
  81773790215528375313263177126502282405057498130667217399015849964908,
  90930299259524170362589245774010161318532301725569332412772975097196,
  48582793753612266231924924513226289670831346442370169300507925575020,
  93895186851809836013827408076617607922666807372618766864571649570156,
  85682041379725762304132041921478895063684893933195120618365550671212,
  96354698790737567035720224189716764525527761180507917006004890465644,
  43107008313051381743835092993908128485222098054093960637909895296364,
  83653528352354321271953019657546727691066920953010029693674294261100,
  19419079669598541914599938949240825806538802203499390248696004130156,
  15600935604232780901207028436542485450507762956575290269465269957996,
  24150794011783792474985725065971739511344129042416428900595477968236,
  95391534894194743609446396782536882106766354290437909998110547572076,
  81872004321893004124442239184003833740344295971761012412786580878700,
  43329629899208100454523877213394539439102186808487543913856376894828,
  49309860196832764932643708214561611040588536426178292748110695773548]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p1 : audit reps7p1 colors_7p1 paints := by
  decide +kernel

private def colors_7p2 : List ℕ := [
  77568987436839278937839067007086889159521104745998986387358398002540,
  94103760216484864152863468937257741332810592824029311111529979753836,
  56292927408376960293714383275968991197979260995708162482102037771628,
  56160799062709685815074611705880888923482772021026594989824842511724,
  24180618130169965807224613779700802519645009102948512172019616265580,
  73601790419018162538135773428268854463872078867401980645296743167340,
  16080408973540639660789735560811563454878812234681312239035519841644,
  83510036278533679751039527245065986263932804779558406252942686893420,
  92740190232216182236909792166296290064869954857940265644546408658284,
  48577516711696006177235414811002199311187768879462577113155733583212,
  20214951708960809492547490159764410544395271562272465520515403609452,
  36569127097772549546906456565444068112373444322034645856263755986284,
  17410331685693137715798994101267786770655347805353986456832016905580,
  42303232253373504576430956985426532336476160186595344169308428842348,
  19015689785464494613075317832148644464641304769821504559857593578860,
  96340786918053814796519839301109039814053533599827824674908795598188,
  4039692352893081500436695194740987347048983667772542994964384904556,
  88860444923293213641780602803120120698490527467590358430810670232940,
  14511399112414279608431153504071731029858963546554276794837674194284,
  21247743855998740272271886878382209644379918035614637681350354072940,
  92072469716313769318334837762965971197268589148282132521448284943724,
  89522841612350934803275601090551036967188025004812697055582853313900,
  93356994581841278458114966753534546570478734850054122440583851717996,
  91699598856351422744190102603274140020289207342520288020043990381932,
  96147421093574793527774492276518513138724848194296926913201156486508,
  58712571885410594475743641718724633922221451301542343921171716306284,
  19345163466948070475189758282523925423835075115830359920368453219692,
  49573570983558818889771708330478246548518617027604700679326903612780,
  80519564647497929418868039679608690852748847529515980415099153462636,
  96230095466743464568463701110122303439837965812177897514129671992684,
  40481094606375876142864936697607651224906697635933273817432800802156,
  33119623092460740334255024447039532739544758761490041509226003871084,
  76216868202471285538352179048922921152504454033255561929203628258668,
  54885499443308604516510049293346940810683736700304567487604735178092,
  18363050338894924786656764802862833111118151508691896710923053299052,
  39251752255100860992607766847016148653384150661294163293048052725100,
  49598224320688510031806889381524665487604376312949486435193819116908,
  96303661351957474658477785117413224610350962504321852032528022418796,
  27152836548090527649267057786965215746596003734746142913699225892204,
  90204386953476783731571361497311746479384962682216233169524762031468,
  48135090048586492759343936430779227507253508087050202847265418737004,
  96501956969428815588662967798514061125769937029123208353118797346156,
  96194879395927910832971952152999666438224851585459970960707917886828,
  23651887654555424377135238830198795868302028303057104257897426695532,
  41958746571435628159151275450426976626724641341319766697426373440876,
  90805921900409509833080593049667135954540127393545759108811322406252,
  28803023905429644922692220580461099279742427730877493528788725560684,
  31597271338535153997950905783866348339178837353034620692690878444908]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p2 : audit reps7p2 colors_7p2 paints := by
  decide +kernel

private def colors_7p3 : List ℕ := [
  95582491612094429048642567323588998379717703987295093217161928095084,
  56269104613684598296500369379608815633783880454457371234558402295148,
  92840989165594049586843632881044029473064197797713869204956483237228,
  88705576941015675831731461965502567830155401595775503358220075726188,
  84729655597026283126567990699596111492967357738957875747276215530860,
  15893019323617209170459165784892891707359283515699866770358462641516,
  76051345764463129244142924648261409800748946951817115285994061280620,
  91803888913142220627893488486256519660374829989911196556685965112684,
  88976136693108390786663706930539154526807901243861760298220773602668,
  84536030636620808346578978072062401015886468173990114936103125890412,
  92381914563980251467251334930780181930360126700568708101433358202220,
  71083517885445394701461309516137119681323499280382601209638745486700,
  69386995827556131305556643704043454682655999367263567471941096830316,
  39865970959796780864043612087928322716439688666333251526737424020844,
  40010537544158358163321012957548839589451708561684087973509918930284,
  33141185756069124321262661406028966091263823614609261514398724240748,
  88876946191536891126255786768136209504486895129193446436392028386668,
  96305753597480085614249412546852497232270113283828103623270259537260,
  8756121231224825667691732522393945770628161023143731275815811609964,
  56403323220040364371119880679939482699302359215237497927357133043052,
  56237586455577873210277755313291570003303902121602302797904354456940,
  83222393171032658535484466213566252595985030875056152985748520007020,
  4708821330181923408149394676533160818604054008487810356299833718124,
  19868021417682894862932053007103094330492954657309502950513177474412,
  80693052052588357799928394619669745871473836228052526732704535590252,
  12332020481920948340933671400872354023616434951412331928841674405228,
  15995424124931388994388139480452937140206914550191354377527096522092,
  48081876366750427408518480517842723533352905965615410920014860662124,
  29066948569745728928822395932191615748955352913979171130695583642988,
  80737022673666035407911108596959995537882908059920948065085126997356,
  81488337834282513409541933146282216112857900334998551443742725092716,
  92755639859217176250853991999383849111416147786726307704845088109932,
  1958517403431821197652535276155718358068187821031413316095119701356,
  8523477177060869587464008550786441887493504329375039305170985825644,
  92300200576983267591994298948065978569281187000072963732748223575404,
  90519291724912933728172870823979533553313836011357267998182562805100,
  82760902564502738296976059220178390654518570481035489332823362172268,
  87266392467633286386506014625760222057973932870425071389556987360620,
  94593587345700061674443178897986300977153819762735239843878057833836,
  39559366565874926215474722015928583208452048863584520349260614727020,
  81950659846690663542770332010625744776199377699815834467515716564332,
  16106409450749944926490413054538937121338255186326374685178343830892,
  85325823316486653765988333207591126628367007277149199217063917942124,
  56364621407825735263184594561490718887946339465432676231987272217964,
  32176793731796593357618865003735868595857428460130433514715700802924,
  72450542847059589947575991999814298468521899518260730854648894092652,
  94542231225795151349592473394109985002450252741200102091836438558060,
  91004369671424433431429497392859648560191297395799518283201849013612]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p3 : audit reps7p3 colors_7p3 paints := by
  decide +kernel

private def colors_7p4 : List ℕ := [
  74668268077282841331972564637948622005379370175715130939852892894572,
  31881829135418568719602080933613936518407633713961059137853063476588,
  14836326998036435017719357485600959355924174765134134488650197251436,
  16892458427589813606579551412579299302021675779483015284718135588204,
  40411963023936742455443624042232993378502181469790612767602502382956,
  4345407395023425033355942708913261249055325621408522099682799334764,
  4656598878010081108183469961495191298396539050222345029536618132844,
  80414209342479288782544372865643482766795853252899745042277157614956,
  16644946609979066167378376421215336249876841656595753630014630638956,
  19652893121310413753879211998107063369192949961458430715792983471468,
  32326216787017753306154564168710931160878905357077234698998031971692,
  81860784712183044618705094367143073242448873542582600939672664831340,
  33083118995396112518216773846342939041823351531983088089617424905580,
  15847864480099052955132514064608010365910036950684012277450286691692,
  86666834528423420023651369481299036090167213959326079028496289199468,
  84702512049385890622147371081409737974168095577286620423696517838188,
  3531314956866502100083592942693006664410632619745559960080831559020,
  27985967562510093970206640754345137291995948227592479451791111532,
  47118647682952639968883497241309092025680580755341194184638690668,
  18663433758093988343944220080107697583188786469694895590209697132,
  55607579755209405186582488110320397985792308337935079783532852588,
  51530742954870599399000234624195172213753505482966918304845526380,
  31717653026999300325046736491970692464152709437696039858295354732,
  55737919594749420421188430877851282843861460818370099357808801132,
  14016529840079609169693345812245276084030191840832330151059371372,
  2638083921526119061199319415026914401946038343426225719224218988,
  19736747073482532359142936536970372144709025935123986392779339116,
  49372231932684092612735257636168149000455720346122520798832981356,
  55594614694199014280284377385719626283872183092917419424979137900,
  9099109340104060602511253981004629923308764338710723070215026028,
  55690230378163181701992569136533103478381585380046713052238591340,
  52915566768229429244716629153016753707652168435816791760605689196,
  53613464517655381301013977058914256450444434131007113202102187372,
  53546630715333926182001864806682007053806636936094726168976635244,
  13036480825253153272560586527164213632056589995643276415302858092,
  19966880547241896456627314143490774584219736458215166834466665836,
  51327694453357489175920031873627004787091092430188051872554268012,
  9327855390718141006589390393179077904141590973628918355817444716,
  55625190427387358858357301587897415681334979221761426919220901228,
  20312437626056832762660945657270323881385297523956368446164612460,
  51697353791253500538028732700566939662341700173521356683203687788,
  22765573572620102505123714018973850168781780822458182488386254188,
  55801873209670517748579566067261423834506676787781607450611545452,
  1661510341712394463178524879228331432419105905497656944161912172,
  8995044986664528601249834619347882932715733539940954785909093740,
  13795838581301292915816967895873778125823470288363304822297802092,
  55667589570080105459366456490930923382932953860166829227320636780,
  53635992216542454634411651712816713360306210410974532905553474924]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p4 : audit reps7p4 colors_7p4 paints := by
  decide +kernel

private def colors_7p5 : List ℕ := [
  6953762808781869565570729619500627332099595882475984771046782316,
  14817157347783265619728322028214949518739428830066965480415393132,
  48635815626206996610605494141656437539072718842623479294457722220,
  481055650846372876586890209812928677904048251490980476913399148,
  53384807080330490036019602208057435808121578583483372900490343788,
  4625939694038794945507148614149075836132773335017176650491835756,
  17967798480275873917812332864955349888558059315117391116547994988,
  11016941316399430034580956338748692837358798781265580326525433196,
  14042604870410584659770212598814307898709972267789602806153033068,
  53224640813883285403453306100682799833340294268945810721914074476,
  51981640960130130551217725078915856225473620689565588778631247212,
  48546814166424226179241594901382670458666544823704246313144235372,
  53739075665481075295702914671973540918986617846007006854594393452,
  54068504431586531918943456653437459049655011673007261704203040108,
  51431143843076094951927602293439018302641456129941199222118495596,
  14852914926069789529130569050067328048962025212113920343390369132,
  48589431629075889861778560156219447334947599359316452166677837164,
  51339020830060593918603866585334186174495076150960828241809175916,
  55763152272048749221584303729309973899830424381757383519188956524,
  32809610361754707656900611069309841176862550313903140816966481260,
  8147254064965297473580309376941362990257522323589203882282186092,
  4823336872101685708675118948018349016116195460392334979320460652,
  23772727439682517742132706956668623385786946676556680593481577836,
  4429577820037672150514150223710341160532207833030373516725040492,
  55296136440238923390721480530415293026257786815547457786851718508,
  27991311368918958633735769940238016018853153383991492283100771692,
  55769761010769593090578483221847085288648380281629115836142925164,
  55655392971111330519701572992458099717480541813207401930018174316,
  51374302286469765372725783252990999785608843482700114169668187500,
  9648115445628370251689714014477057249077257909362856866330883436,
  17301458107979585266790669282071472784263812793359805656542344556,
  23215471327881817673164851723372819995314525330132679745380627820,
  55676118026078734587142683084740388956906924826802441529376060780,
  2111424851000350196895843692465052644472278645118798675525334380,
  55643130524793694834819767856222381743256353563170736907391776108,
  28128295195233069972407998559492633821140489693274918952972334444,
  53106043272112472045022347176823442175145740550720727040831665516,
  53513166153987930500156056596098094423093463120869556501480519020,
  23180296833916341121602044837938007038951754337529631662891775340,
  34733075113965033145091204804062450152176559597611607363438114156,
  55587644620674711964156303320892802834263091318576867615590348140,
  53923902115569103239885258095358950087595442779123483672178980204,
  51844202137117444252662457362966394542526805320428157600247346540,
  51396103590876851541041877766376219144660635065124432332217791852,
  55676826264060175523772616984020381353534073291420830862171420012,
  51372531058383113011527462646983017847344762893017168661929276780,
  4103302204365551613168413390606067653723593251320693853801805164,
  54027368575702051966326311440608982402540802356991896463965697388]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p5 : audit reps7p5 colors_7p5 paints := by
  decide +kernel

private def colors_7p6 : List ℕ := [
  52864899635327536540449295503845744780535024467271030737057445228,
  52635549585358097670031427717822782003401987829399581483164448108,
  21489444037127371577236605798550396139059079275709196285031839084,
  47177413968254446648930103165218665101353349873069797537085306220,
  34883113747932442443833921024633571364766748698555231250451985772,
  19790861042896254687343062222098609519187200714801776232980346220,
  30103167770571526327428088681173476764493008425264178255056450924,
  53226857724391291000919711714313213139525953264765722548173157740,
  54336888314792456727433247743911267475410064959239858282562188652,
  14030891859801802023696772407628277553916184455883000859694429548,
  55627272982637800301518427815139244291233154549968790200318834028,
  1536303175783593284980085168804984252652547309159054788189369708,
  48197633784971819263473019197904375358699388686760723449993508204,
  52848614355097438304665084858470267544862768723931733526745789804,
  55793882621757078861171352724576835458758299257706786094275016044,
  15256446079088876846706196654108962946432425968410320541659002220,
  24597014816246201641907881851667853903758668610027884431544071532,
  49356428124277038624558904103535197663864227005565700363582600556,
  53630392555731178614574595738870812860894582868398984786826081644,
  18131801882462402128914551137741674517152802313152384270383887724,
  27887905972108188419330287203755477156467673010005887343466067308,
  53456037446038670415790243371587055327399236135092342627198186860,
  23079622965639504539811279027994799886269786847534097821870470508,
  55646239948983810622895813073045567189783288205233302545694029164,
  32649807527903424017021972294606207186213673519649381551104537964,
  1506367622097134844250863608309053054703866829929541996808910188,
  9976397005118389954501581858237636813508542878908686823347467628,
  49040769225174100581582642342895656382859272394483837182800573804,
  46912919587630054703755183295973302571379931762730765570429252972,
  26413787649811087847435756421301503022490072564864030485378577772,
  18359751985700993249222179706677074134136778157748824330859361644,
  13315809113826354315557707305896111146614945221170718104894420332,
  10118895820543768445944397157395813812307619254974424777573381484,
  55658909465774042996000314057194562736931879109486022861057045868,
  55624576497552040616857123311896991506256033830889596669497521516,
  27440556691120399491141488977690298705584574822102753043746469228,
  55584430071206442059410975294062522823904238375383968033067316588,
  53946038721523916327319927003999640586988663886697420868866143596,
  55691069759145491166539773876736282402000570043524346796680050028,
  55641741536555003473141684623313138898009417218292380506991785324,
  55773937591354814283341448528120889905897969876822255140959892844,
  14901055146914278042363710260799864547602004244335489414079722860,
  19894823447289940300434956335576338364450511292365047148220855660,
  9092473230652614358828217914009506764719397885674134848819606892,
  4655814025350734295365035218879157536076831391711303289478329708,
  53522175919021001896952167508513984737042284277897640368346707308,
  23080439907424740049336127637632475303866034282756265079030101356,
  11014407437053942940466318732829183425064454655097864994495624556]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p6 : audit reps7p6 colors_7p6 paints := by
  decide +kernel

private def colors_7p7 : List ℕ := [
  50581237477491087871735993037728839846802279044524364191821854060,
  53845040047778918447990969268338535597133430253714021603033052524,
  5082251834996920188424211916335457944595529621018263135960249708,
  50197451567290186199281051014157029238029995882356145360084219244,
  51776707120486950415385763761259820853093726307846081792473511276,
  53934783276706872369906631659521701954334783399212518011345417580,
  6007200661459496432276692122750043301068835534533057841968526700,
  11056319071601323168665783636594849215273084495766740782686909804,
  10621692180781747805174770491873439208850378269315814381154252140,
  55719865851654314527836959577593402114582425639200534730319197548,
  23143268051571832450603369256664975714145608633603256587836994924,
  34173993996422685966861312190928213700013072652896072642349167980,
  54329009144999677987578223045747805874357254011626753566172788076,
  53665597154856760607830220763560350122642319224114506750796969324,
  49073792742477479855176036269858971338351465702671663695678305644,
  24719534127924129203982606616190563616871920974602278832769430892,
  54528926426085962551474714162199988622318094349352396070367147372,
  27923343544027103466254725784989525972522961796673450150727300460,
  53937207546400051494171340411531949110853597934571446042990261612,
  53549360620371632593207788030697837625389336051722693664965064044,
  49687613985790783986011815012764167388270383213901808744742810988,
  55408531382530911700625161771387290333075379369041725823278167404,
  51428700719351221976884469188064692032276239309941342225991300460,
  55723664805528203149528185809305145559706630728723704307219658092,
  49293365640968361797465192366099205861293770776768864190768084332,
  33559560129000197217635121562350813433701813148273532981010904428,
  54140365378625234310557908171770777459363374346083416311995872620,
  55655322619662490731503401598258584745150645885673147009441920364,
  37711064351700511753222989311702071284577081709971651701010691436,
  53155103786523294252123109659320456236347910105773396838673724780,
  52396236058524457930392748939158598721087878398073332744275932524,
  53909769590134288516044891197917512280533939137439368943088317804,
  23215560023639424170122763381041077312665445967160285412703696236,
  55820141698976879396522443876180972055321790563602606571087492460,
  5805433910135515695011243034333557917593103069367220486933460332,
  48991181739036688191723012320190384916078284521248803411482719596,
  55788738297672428211935739215084782095788007335143216747097830764,
  52703660356929196031090380318085498052083427343374542912091567468,
  12695421632857663635107550704269264105328463272823131201750955372,
  18616028216228154778620872022205465129354096416978868494060041580,
  32451235611519924897851950542008529673679157680937406110013420908,
  18411042056933665546987395078053121802619160317583101868488963436,
  54079376494143125275374681293627681006019938737577736613120259436,
  13309212488781477522769799868677424185383574991884565306858583404,
  29866480923477431508575016578914931206043910740130556273573066092,
  46249161770906577562005982010552093362400498303666266662916355436,
  32603441687251636939334508764466276054296910138911619125301589356,
  31804834844571565524770004022774561795466936215272507083913491820]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p7 : audit reps7p7 colors_7p7 paints := by
  decide +kernel

private def colors_7p8 : List ℕ := [
  29055870900562772862042999683206078861695351710732127736785352044,
  55687695184271999330349105772649069223037355047959089758758745452,
  23383715028660372131337701862724616618370761686887619256008881516,
  4280467208800285034247897371144690820867478724989246573936981356,
  27822948470771739509897052110662686599664520928718308095470433644,
  51325232201142900211976466950746435066948272137039900594353943916,
  53472587159746329348622557089667482276073893302521029994204444012,
  4456974698113070184224572716231377268429258904191623015211300204,
  18455743657816639379231351661804271614748890555916345139880179052,
  18527398626076882763110262153483004125347742942536644847870063980,
  4606479827817357371799972291471628305126812385718179391898596716,
  8907999778692015000120280655620362083147428986962082637004076396,
  32554398650335604650304088458785526310503497615668980019347256684,
  30108582695111981339929072571328983468904926028735754349994177900,
  52849216060583845960755125214410119063661406160050286619671786860,
  26213861216070377718550620844606535784806891765748672818869007724,
  38372885581300031908981717374411562857394240519736599437016528236,
  31665097329010797127608584631256584718940478823568399044124570988,
  2045800226234148694286702578522760185882815972693473244459791724,
  53739575646742595710504189630625923554307331307430436545648440684,
  25168301096491985517138927205436846387135138263610974410110711148,
  52554990697885631753499002357289134396976372850163916283167896940,
  46663791529814442105562927781757532073633556633192324242544113004,
  53130410918143697268751102260066242900532697824992247335856420204,
  52655025193386835446609506998061960034106466973406585996920796524,
  31822987243009265988273858932755443783882499571595809613998536044,
  29863649370207452805294926680701111037543525772906615065091143020,
  53322856318635683926028952326277255186823278626904781831000110444,
  28327502291458888663405193252534236581938492532845010342487749996,
  53733813822857027601664901861579822463112028240936277453923038572,
  54326109839714239100487009022347177655667619331332065151982908780,
  47453173457510291280799152592708658867634089301481827702473962860,
  53944537574356860698259360664785902759478651143275632631878481260,
  55804508127093063820654777013121770628562812077302583235454973292,
  1489158088077719941782835853864239889626793359277919639135614316,
  55640097471123485762948685911262780187721430805258024756690433388,
  23377636994117347546355237674084672302530594061048758987304547692,
  27944632041880205356428021985272263982624964867587274927521871212,
  52284209718725706988269409791455453670773446979446610177313551724,
  23213830236338886657286699989893637448763782933870667116150289772,
  1863968890947658672245950723510351721362772178623031273129850220,
  43466212075602990982174853036721207364419054346624657780387460460,
  29842223566908887910292423307708940646307921062944819706657387884,
  18527488223807222538765045745849105689045967937538829113159382380,
  53224612905510802029683014095779788575058488371231054222963324268,
  55248141969945534694882282545236715365886709869083622717491459436,
  28087217000155852016025543205141527655391899823124569848202999148,
  18487350685363850271221831685013852793570391654855817150962087276]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p8 : audit reps7p8 colors_7p8 paints := by
  decide +kernel

private def colors_7p9 : List ℕ := [
  55177965337234002714186246576189985969633047673346071944269935980,
  4429587328024782671321306189583179002802915433815796974080357740,
  11083295874686924804406213387784660339373093242777977535290094956,
  55676194662711413867616899494600605232004430874982575981101938028,
  25348194306393114435899281225676936324707224479764862531037345132,
  32808020209392498234604898822914486729545729266640142196997371244,
  18396144253153204554173136660902274388929404931708939516777461100,
  55796416404655013470864819602088211372031101926066757071056598380,
  3063024176118640374210670737877482285610818979492475562007737708,
  53382180398840430848944104612042422021294749444145517155989468524,
  23411333331297247063163006327880221332309327300599095481672775020,
  50644860310447025135884254343471372766483543957401572720635786604,
  18364880694371975860976959655321780206485531028382958946693870956,
  52962907023517262170799608195168982327283576761186712134224803180,
  7059221459728082200158921221034767236520749010312130898491290988,
  51341751344211302286442568316661073621245315929671871108637930860,
  54075343162166953311287062305536293554828424052746442971880306028,
  55735375703993352787212837637486782332963376496878109278582502764,
  51567202277379505709434811880578421955641202407463936977599870316,
  23127188101474962806892187305397970597822914869084352398142125420,
  53549360620372115351775507486450348262699485664281031944742040940,
  33291767412446798761569442960837083538232875685012411179669910892,
  53734047469197253754387636702769891987984971015995030481622742380,
  11272846492591149854311876221407824311474069277609472281180452204,
  53648878494160529382125135626579385207067996594948761622358701420,
  9234616178385184341892227434330626833407615616125727839004210540,
  8989922776792506910498642780320199118815619771231694835648394604,
  31804384901501736581503615064217916102638409018884529889400943980,
  55252436409962220255298427071212348351987998673621438149989545324,
  42752452161968128298372830257817114342935983141920857654497506668,
  9324267194264560685730092112992203678139892644593768018379617644,
  12578816202685980759174198578542705179415051405656863265156543852,
  25053827236032970896867824291377791389250536976448160013901411692,
  27457235005193089198452249450389833113378346782629713415001519468,
  43179550837111387764089910425154915844382523181867102166371251564,
  55640333214657605015287702191591911813301263573854841287954003308,
  3456189718120178619038194455995257142535743829680447845896861036,
  9258512987121299454617856870071332919757080218778322764378584428,
  47488852382253288757899773311407955318405378625287330989374551404,
  13757491328759502544873473228499246051323539529679507315703199084,
  47628434695934683240365476552838701931579536568142096295528576364,
  16179467865068648407997644671043167616347957810824177193366533484,
  1625059399059479594698488145061710917607068269297456632812139884,
  19170476061520888828773540419697901110496018368420396014203778412,
  55099133116482440575017299257274432312019710004119289347383129452,
  36422670692476598032675666608714033631893548605355086143874332012,
  16018482084092322708605155214616941426073351020879128156562404716,
  14012383892402020902440953237253196548179105695398432747088426348]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p9 : audit reps7p9 colors_7p9 paints := by
  decide +kernel

private def colors_7p10 : List ℕ := [
  843507593582275163338710422148739941140025553060527350416815468,
  32739265738477068958890554630840370844412548244624042937879311724,
  55723353112779421457048805848646800086160455084895295709813290348,
  20943320706459144594445205169143477855972515874262354321749046636,
  49327507870922144692604860251242484272650829533722049767597520236,
  53948341594888523947793070221842439846973218226855565133134263660,
  18747420885583628302744981709165842223045180680562894508018677100,
  5062847449843647132881749073795122117835080010950855014298072428,
  13685005998058425723358541753537907023885102710890192218482341228,
  21223402121241066608853797108762623652878833512595813643937592684,
  51757606702781998099848326265801642976227530920750497245141316972,
  55277805743210800492243083771216030417367313403723086709146301804,
  55195650995839338440523003523255427271243824623525095344807196012,
  52901504891979709416667039239411091099894057537555448979668612460,
  5896012179368035571704983059186384871328245911825524583059518828,
  46913064562280812175385737213213716266267695332324217540114085228,
  25159786556012713052065072487675271818026124526513283494561723756,
  52239658158299560244147954494373861974231051609063065244978378092,
  10823794125253929893819556524816463692831994063059348046027208044,
  16048572769008883695304841564402818359574198455749926031153952108,
  11216940443164633912811976199841726660386046724314799061484844396,
  25323518842110385850275385041993416490347555296831033704224601452,
  23260101899654916537835059112220670250896176716675126654297748844,
  11328458878862709672314206392364616075441311059490757246380750188,
  5843221343683037940674626545013886399551373848494234455238063468,
  6221075743325926513339022400023759986348060752611686619897247084,
  55723690809760434635248407804488370844621426387532295756543079788,
  1220703216009021098063790726469922177417254165154284571167978860,
  4497770150418553284021826217065383844641468457044897396651570540,
  19200738220435991366162731157861487532489275728324836139146524012,
  19952111891592441938185399630483031420289192148441425025832416620,
  18850045786912996801724972981625112091841859609064835661575517548,
  27810726029526072631604242508709862448694485590210485839760930156,
  52120051932318818550421984047262140112494120311883984887378441580,
  20866529867565170659406011745440335585169061968581036566082876780,
  53246360612663963695406433112689082896717105899472327566706554220,
  53277370287149149591659999557715510118043755244844210634059232620,
  53269467374366061973125519494626114934329658151020131493016581484,
  51981771217818460003981161597755115334146555772562266321422955884,
  22993570496832450461744917888971539653442380901242396671791117676,
  2304406780291868911855901747383447266106062882557396480343078252,
  28263420521223267823181408363517034196599504089872504837176030572,
  32777957873317773088147828357777834628450679026015196616747234668,
  41908925170211436070185002738027234692661631176388898517870916972,
  51366229033447289783876382329132398354666913737657620231931114860,
  55241186270333408577431885484594568643995419785218100032038942060,
  47334453278128528753313846411482033750135747798723015325711775084,
  52469145604378916235423500979662459041842676592524939105869526380]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p10 : audit reps7p10 colors_7p10 paints := by
  decide +kernel

private def colors_7p11 : List ℕ := [
  25415211286850905027452064006251705880402700187106941276649370988,
  18421645413821725147671538874305146905221559412292053263771055468,
  23417825310034944530393107007046990206729615196815555714323199340,
  23055160968740846322229572191206492229039144097640101628486022508,
  51380320837503548792118680396652488648661904066986034098523649388,
  17669157301447798317809287090379893600036230325925334004597978476,
  16012156665609263919778917557710512179359766468353262539120244076,
  14485635654507990242095889642754317638217535044527506805451617644,
  840422400286461337115992615230816145350694152314951072326907244,
  29318847395931052279108273464640967976534626037526277272631702892,
  55669175396790698555654833313116186354537408259559724651339216236,
  28311646352785567551325063327786269251777436516381702949505316204,
  15742647936900806229868345992776374345680657040475947904173946220,
  46607602378264927629142396185679535393823241366976156413428872556,
  10070582388049910178998122019898299380390586731319606073596245356,
  13165897863481525918286503965346649008649247666228281910982194540,
  28053705336265175221867877714806116102351731402729546840623969644,
  24814759843982623795877348242611680194971292706124821423403890028,
  18215694006905492801332486928640506798665716376558079080603219308,
  48587466356391591955951046596429521424429077585702917529854834028,
  51742528547537960504059326625561473503560173190820821450721801580,
  55769902412782896063951811776855215796231828009121096441445037420,
  17410441679147898300060308240788773074323650183119819942628439404,
  22918573358310320011053166648807046953878013390679724751675864428,
  34783777883364666768991608155266148918206377980708267621614712172,
  52901299215579720808920665308946281082482256940626550688169489772,
  47095285995783221901534011867609768608440738085755365263715480940,
  32539320049494924205321809951076659695967459182028201362477118828,
  13347137252630090562596552763458826568381128231291327401890018668,
  32799248045352799480801121063092197392266706680157508739998774636,
  48507458877400521232280234043594338492809250038035663537676793196,
  22753486526001896484568791385079277561672804910165660518386054508,
  51499776165373391559765465199138967512538862944502367418781234540,
  5509024578266863015205525797478069373455595607595953750418994540,
  55763354410630816240347130665709382745870249474259350027072386412,
  53342744579596547270588657219599005900470775625972094267172992364,
  11212334307918931252153746260184409212539210065992144611737023852,
  48137681258152812993343620371047305965002420320205081661743969644,
  1812474365299821945169458647974615058579243733365090008229492076,
  7339488006505325661858305365030816759505027818679380637109908844,
  51980071246066792250106874817863972251103341703016955883532186988,
  9315257364780072731958234180972063397015778895020253967564092780,
  13736885719714200819605158047967327355959065884276023862587913580,
  11932211643025065456741349930185769898791516812168610488376620396,
  9940836632546276461402357509442359253485042778937396830845252972,
  28114883473501231619884736843588323027011529890023928510700959084,
  27891199035183870348139293167923888492950334999278344194505864556,
  36028581848487462013349919973953913639951252538446595300794938732]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p11 : audit reps7p11 colors_7p11 paints := by
  decide +kernel

private def colors_7p12 : List ℕ := [
  13840302903838881529274336301856687365513845510182543595125388652,
  48498902915156281143584391846295429575208367736533821212105553260,
  55234168265125162122896002272668087186236812686379423055074932076,
  50843105227484550967621876263870967445419561056104227861203891564,
  49426112033046564667534027676653836290970976707960508888879674732,
  16381243937766098916782923902708184473026981260792135580370449772,
  52652736272528441686854008894936063264662277068098536589445084524,
  55634444041115867233774499341705198274429904044950286132303836524,
  14800462437356736706212493881409594712056123859827317960088073580,
  48111406787954711164883788697021701568318825244890773036706198892,
  55670223021158611166657031802443689953165261297696087659826820460,
  10937761753228382183843713436844343304422673573296722815344391532,
  32806922589233407670232022549171932416452746891591565816055493996,
  18720144728205071401263358351236891711354510281694728213091267948,
  23947857707449532064203019833175261105292457074305181389769291116,
  2592214529758479059749254684888201681687409129533993436556457324,
  28109047593568815420197694344145894217826297876952117946266580332,
  32180138724091529652975923179761188608184176804989084901159433580,
  53762803602422683243602264982378211527740596172329621476497290604,
  48692815080535941254226022970181635271458946394206072087953503596,
  53106143181185612836964274893526944821733134175557537015529157996,
  17438108411890276891609021307337918738170359703821148809022846316,
  52760882450878757847212624716493000027154009688456549853960779116,
  53686490696380058925567413377993152754539665593152231865528595820,
  55846183070834725479330424509059675757555235139938818182859601260,
  26194454991380646444049941926338495481353523081633558745059308908,
  53650885968554834618100516318435242468949683021238610711180670316,
  4113930114797585437842589098429700272750470929889347089128797548,
  10951209684895870601705121005085243212344867922944834301676483948,
  55720600997466628922161155993237712116664064997549582712679822700,
  20331506235010771199152997866992797813517443445078004559433381228,
  55834253824508621459148404663208880601396205084151766673489229164,
  29962539471398311133022952589397750496811802151246295247598956,
  10663269200621266693464463140711027634280715012038187712394604,
  4998004898733440737266026770202236312102857162397088597587308,
  30993127429200772877334465084383012734546134562477793581823340,
  32306765838409670130110495693821818133650500098895451419915628,
  30745625231948789464639251942753229581340704170767920089019756,
  31813236927526747935472152601503215942867373471801779570865516,
  32229498762378853906490482596262044216400143737295603458831724,
  1424301032005189533304542119020232822672961141388839358346604,
  2113314675550735876561671273212256435824761177626149253248364,
  11079201156841200710123197105536981700711103901637265338889580,
  18932553424148574926677001152481338074583523266924565385393516,
  5122118626048246335628375341544985165800629781794853173343596,
  30455568424387943388793576961587866166725829362783735717426540,
  28082558220159390241617274188848281737332489698252032789411180,
  28514597005809221930826319760197975944023984734548032519730540]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p12 : audit reps7p12 colors_7p12 paints := by
  decide +kernel

private def colors_7p13 : List ℕ := [
  5735196156664113704909161674992555813635517835469641150313836,
  29705336272165708551398380213224071210150719184818447669622124,
  5402055635687798370148958070221931301724896123947658612929900,
  30309833658481517948514214664203628177657789347761283355473260,
  28147528930340417496466953187618796745924237848205270060545388,
  32209516519794691998972344902930303188073755557597333944153452,
  16075142380603435102194065297698384915956346848858623851591020,
  24875650442712818885620557796957881426739603707565515643581804,
  27386747295316026360674967755887029114667470309215982792406380,
  2337077205643469772658556801249575688856817077981387368772972,
  14057595872689017729237211262328302410293985020579085743371628,
  8058136797292632699761400687719877290108958382834652590650732,
  6867448161005330684682719969110327432750419324559849348674924,
  1072868387817854884259863838539472834615070404505233239995756,
  5377078704999673732440845587394508903623575165237436813751660,
  30425393067489382686843735375800410070277469908916212798829932,
  32254600513246484470444640323484602037837513120511492628051308,
  554492425812167744827645412877016073824771521858534068680044,
  16093025441352695544882722782124150463679578645040654056338796,
  6754525242317252833550068097639490801114237173262022717863276,
  18617527500399236524039347407297581915593953829840140588610924,
  3244281154564257786145336334511004362142590678087181017888108,
  32265709348865269147379423805910794193215975729265980280681836,
  27944175777661394556046068918667777551671885756128602064434540,
  18812635800177421004579822778552452717171887579738798328935788,
  26800453724399717511819026257636184675489843650379809251685740,
  31089277425868647941428038802761104562365713187787150217426284,
  32295087909172676864003238268440582542475625349738896351278444,
  17227076548537351896410195747654511564940588244805193199940972,
  30617311942162885628458967531953309658466713672908428026492268,
  30623773546014427500584798054104059575453169533487700782003564,
  18905540215057216338872563235976996442603420568872147445839212,
  16270336051155233696111168822375540345460758843548101468665196,
  28595741914383008642660213850462132304058428445274101623731564,
  10203199419562041210760506115350252992654175173341185733391724,
  31102241531072603322907390250656455983578761803007362967827820,
  16059242936384729630680960417773153406536762872029760969373036,
  16278189015885265862389425177948040662441455778007368307930476,
  12148287875151946504545460633175910354300695429931796903458156,
  29434592087453988382306281257252655907736557796592331350275436,
  13167654599530769836776597513598863227149514337998390379902316,
  29735993513025340733908657950745381724095990232166461846205804,
  13378343087933445804394147292255301577592091408873540357076332,
  9988897467452483134832895763748859127109445890327512520078700,
  6941693221120225758373378411487139017812336655885108590638444,
  15876399914024823836482076054147117704770589981043525401982316,
  30834807722507097411531549747641772207606892259017760109114732,
  8125492515286642163624739015398879441483525493474499139695980]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p13 : audit reps7p13 colors_7p13 paints := by
  decide +kernel

private def colors_7p14 : List ℕ := [
  2764457290171248275291425169933953179576008300656891593110892,
  11306468365049836793136162558989688325173886268971308304397676,
  7998265203175714584515303757205785668816334072284847707780460,
  32247104137395490260636414571067744245187124899470784975566188,
  5411734122970240808562462115031917153410768578073306285372780,
  32212785812719093632645386648443378572527509552422879923828076,
  1044087970322370125643089798516524399850038465973063020541292,
  590308351883573205607770438285172302673292167264556341671276,
  30610956792786026272030622540026055162153858576334969918731628,
  29936329340379153300704040115595863338391463230135205960889708,
  16019265283706712139719992337878435067232234582362229882680684,
  32162347179646111621728284834556592351947511835870739975124332,
  5263584888942003232289660730037354552906916083179700842263916,
  30761071640756152136444414897948972120366091440014367488161132,
  31294362087900780129458043027450984083197761719705549003765100,
  2555155341237155136833918510782380801595285415284324577703276,
  6489932050425522894365336158023349543445973344963940583617900,
  30743051070313625763413620997818961388260019337029741721367916,
  16265345236752749636866133363153086958738603543521389455455596,
  32307117173646458449353212734921773068938992145073501061789036,
  17418966223450967753356033676978842216523776903996697299137900,
  5250767306746761791717740464707723020855463053160140231046508,
  3617149452995394044344181742982311112612201288229888848459116,
  9320264895931129034613217263583293029756126134226028602160492,
  31100940099864253985020973150849335825028480410000067410998636,
  31164866810828684514639645624871562126061927570730921175758188,
  28519493540012442169494476207551631970189648229547362786080108,
  6988819880456587897811871775403506957665123149014097314411884,
  30740564789638593101467736458188090192657540208432348331046252,
  10460871752862303581025771458883303417439010840540155610756460,
  29710078198348939849596243290991174170588534072510877368726892,
  9601917602605311869262882905545150447838492905021910720918892,
  13676676950329506260384392790965365236273686967989989337724268,
  27759317737881261951590720873591507439956594397385700038391148,
  6274227337866647652806756405498410932594282028101299800356204,
  32314317441890630766813327926211378056460716904099368073442668,
  5280143428641347422868957760411845297365048981278079178225004,
  9060990324082526911474510515945037034490701269505001993418092,
  8027747109007907677153845457171154754505426119681391451682156,
  10662506047794489165335246111703220961572625972436910543435116,
  32170089530172852974206091058296753187096228581390534246626668,
  13554121489287744453765859102449235091382274837073425547752812,
  30086816479326520289417182835101590894743049005810181773849964,
  7865839196028998263616153276676805039072863232859875529323884,
  4184274306926078236223884814350160986019402676202298708292972,
  30892561146147896555010298861086693180596047918657422438905196,
  32209662233958914238292244763693261574071029036434808772752748,
  32302174420923195077094730419862529912867150506258800637064556]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p14 : audit reps7p14 colors_7p14 paints := by
  decide +kernel

private def colors_7p15 : List ℕ := [
  32334399286724714579601768623023209577679968726414104372098412,
  13378079170483042788201562013013089853073990273220254021563756,
  31934847897295237157096315112236052119175794869424684792001900,
  27137884013284028161393175121208838629977005238257083226043756,
  31214097932613460917566503331827154767738636171168009006478700,
  30763091192909029783672458005964055007374229957462842618901868,
  26011013383565517267171271239870112051233489118940935588853100,
  25386716159107276546051692905861506951965781043912174500951404,
  30666246060208618198535264819411576404042334235132887638160748,
  10355309247840868761131439174873214287416705866667934448219500,
  29804486441386561106171244970845066951173378872818897129780588,
  18299304156485570744994391567503524363226375605800590050260332,
  16904993317230791283640508172023419904483382029246156455556460,
  18799532905447968290843198193189066513978043254774494214567276,
  13552813958340645230377875445827368678164261907688482305701228,
  32301904135508259794975397393101641514412732919951381614015852,
  11045390004949347173944372359884737121467788026470038238868844,
  2337423148846378718395265721370056087498268696416517986907500,
  32190642029406668995557725685169193667085422454346280964207980,
  8002232561965716541643563009127260383360158627408546382574956,
  28452658427003789387683686203292273058236121008557971550975340,
  29761953509495520829231944954713098893376102933832210938164588,
  4731492751643358263182903702790036654990137297707525242221932,
  3893291350614014418289020143427583891627242417823796344436076,
  9674199786819488177252637110439289368263793539066364307912044,
  26242311042981588734622132809908025465780975794033933394834796,
  30219519393727533799618313129998736420928198160670795463996780,
  32327572687990489309323712305014912349831850860310070866703724,
  29738786959515611147972621327268120305262610196310126313321836,
  5406614684998346068289085855086063926372641010317521341691244,
  723636409025606618039393823255075157399047216304353195865452,
  32283584184195627267279085693106663433957916687111278125020524,
  13489813564856399861722855025301082058616016460779055062627692,
  13706778945628184516190223902336187042108268747331860153382252,
  5252564567184830781204471513708234075413347290150898996622700,
  31949446465288421853770831059703501556573626694353141329458540,
  7545958921870027351656079712077797072660315738735049748428140,
  18855995140635765903899047352428221120319115460398700742686060,
  27868168340991473931922659683160227331063628007292938178950508,
  32040317739401094802809241457789730855084945071598365675943276,
  13795886056800768872896886473850529494307767390465445784614252,
  6791198108148739092032597866519654105894734152038908166305132,
  4966960195582548998309449176597858298966359402715009339520364,
  13415120747713056004155254231271402929015988921367231818773868,
  32178822852417695786431721926735720997476448822436639437567340,
  31936420301338023965892669553400542053251783270360721703482732,
  8093568784160153286160967555931538929926284832689598272910700,
  8126016407343428573554571074284465670492421533904966738638188]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p15 : audit reps7p15 colors_7p15 paints := by
  decide +kernel

private def colors_7p16 : List ℕ := [
  28067031509651347891635720777036308047385632198007602263815532,
  9235575869472995611793768871995026940825216998776065332180332,
  8815471915315703386073016379983325409618407796566615442552172,
  32216863108642270009796684550435760402025198310950151414035820,
  30979775266299174710797896823839252078423928131831651041850732,
  32231275405362602120328087305124179182659006053023647560791404,
  7771621582975557415692669731395455999044292972070953072702828,
  30604132819236383178194323654796911111898529243587728760567148,
  30194411331411312852412542109753748038182384760457102191637868,
  12443806317811576390352650982529955952781620822076858706064748,
  7257681248530309533829089186336113504583523777267523370104172,
  31046031015469913409968730851981960420128148461368804382438764,
  30577800436020170248023817292998950730486004721071874837607788,
  25579356707037640510471649795040866715986094602567045391758700,
  9726006621694239266534854220364640941165249873604811211257196,
  13151015507492445494677535733188621116830539203250323490469228,
  30417533198039704595344906616449497776938056717455432752035180,
  13194879790096796144787315773970776684042003184377650452559212,
  16727659203579193179136341807137015500906798806266362136180076,
  31039521317500662286614269321768568149597217175154340883936620,
  32313323220869721101035270239750889843937020038166205064787308,
  24666103294339592552280854265718479572581156073770438999553388,
  13302653583105702439167610304758205421797468529377073265882476,
  4675662260469261556647518177165486969168321242762685077714284,
  600490665102895558824676733032539666883447687360108208584044,
  15942726263280856679263394924031729896130885627482948985697644,
  30661848583850497879568626197125047186253097722929499691791724,
  27843454932656529112024704750458073485435159458472533220210028,
  17020058157088701849453037930726361968461344633590858214700396,
  30198052078874194352976645705091478958734366065019628478739820,
  18859686923129517974309468854792057825822323840846404698453356,
  30623823358246679312590243538977807016321106311626863441622380,
  28398939986198321816379287859280759886434345205310926651012460,
  29755455176100029445121809417055013024579598929011833333429612,
  30987236608939049943243535579335171425929048748155852429079916,
  13567004038545636214088420421183462906981586391111847213151596,
  13528329009408585033958564983705284389282892130122063376758124,
  5257930556595293926731376023985328380903119759647092234941804,
  29812252906406295844434884714778799830426199812150526889440620,
  15865788148103651587097161762410600480888109137098720344405356,
  720014768012318089185663583912957516953166681926657614935404,
  32020543448687697085944001507596866757792751791751898646312300,
  30033735798444363641640825754976073226467634558589688168559980,
  32247188048101953469623036420138173602778748218524495902209388,
  30970346296880156201364934184329875342048015380270426963883372,
  30802666278300678635085059173052859589879175379382100553086316,
  16996489500169535685964209139581058669703420680787661348992364,
  2806872490100265905596696926286234755344954758253338411529580]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p16 : audit reps7p16 colors_7p16 paints := by
  decide +kernel

private def colors_7p17 : List ℕ := [
  1117416586818116942425347833658555919083592963609462083138924,
  7846016441141017596256118562079498032563310297873066988860780,
  22548229407473624758035246814974272825007393640714232053658988,
  32124201014761309791334541587708827914003699090966244695389548,
  32199048942200074494165882927938626407125744529914489360528748,
  5250875256652877266218776759525323676344102018549025546532204,
  10625781229923394820240738743089736797949755835904779680232812,
  1179284270049459167184948412622322897100051928546207283541356,
  29837687800744934549052255519973659622403775776745300721808748,
  8002227131269344121419673714945398714157050971256944490853740,
  16156570041862821242546346546084554491958110885168219791734124,
  5390763215254204929260679302850130020311262962957283224548716,
  2474085244908568989886565503555872559978274465238044573398380,
  10810294685618632719206538459164720723878405771895723755468140,
  26960379414635883523566216092822994124520431739000192310097260,
  24780362361215181439238151074911830945168024244351153261983084,
  561835943893498036956495300582576118760071583418653864539500,
  7763846738745558548923093740609682519241781887469178732836204,
  4543821707215217217107391404826305140655913689100392958965100,
  32316953520034113287580255542621455827101532850784280696255852,
  24671414517507626654170323859567642150088460552947401448600940,
  30733258869904149659461810640795365728125218120520969338090860,
  2656329458224322665902064338029811476465029420860460908410220,
  29698862485607649351759974150062569991515725907707675627599212,
  27613867595704878793110945390624255076327283072289930165908844,
  7693054827727926943841428742730256578405533877168958441420140,
  13313128544370110691889360572808618114816632685944953427817836,
  18616904673036973652401877860928372577779684401940137899372,
  18065323265220094287316172611130129012735128359528077456748,
  9315909839293091339610429620445640590604686432330881561964,
  17175613010173344147572447928029943420020899329753253655916,
  10940839561856511441876356973709987733701006602280988718444,
  16267832148904138407296451707313603959689268830290983122284,
  6268469591134370828595167348732534188893457008775268283756,
  2092798955351015425284758870084785881222427166701100070252,
  4316555378323145480885130996989056125444194201929237001580,
  1615172357362322747901548942998245458935520169438184961388,
  4593666003317380398324865480662119252246608261328137844076,
  14436022441525173235704351754249901536657715996141818410348,
  18705231105130937574474040472763800152563306021950710216044,
  4580609694439356440768403157313947588328020827666068993388,
  18643898643315677828549244511705465195837790775562148345196,
  14733614803231137526890486923751521769314047609186078094700,
  17266424226849494117120961877323146874056881766787612603756,
  18651289022935008881998812135510957856330600425896992683372,
  18705066751345569111758817327211805760854524084810636522860,
  7698312551750893129104170197655621434094988316165723600236,
  4365643573823516659863225990447481228282076105549488600428]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p17 : audit reps7p17 colors_7p17 paints := by
  decide +kernel

private def colors_7p18 : List ℕ := [
  5272709209212008772643475966727344327864525089252293752172,
  17806997260318324976983578773489668385890928857104300766572,
  17694679782366850716471688828654226138103743202577670337900,
  6213690922166557040162442184395268562785581321778846365036,
  18137105690713620184607445843005529441962772554420511700332,
  16482800514146174791433346965686169290119137297665558541676,
  17401771515763627162040601204474278378767451953605045024108,
  9415779524613624211766602661768583815637787661927222261100,
  18509029093694781683194435522071335511267375587153959581036,
  17208785110853611835041925957145123907123894423951430055276,
  18649660820548031347187711310298593511722350540821378086252,
  18627142316989243033672536895577361159961285643282894468460,
  18615990689540784212280084550705374078584739566645088466284,
  18610191741506136816831506655542364636144604860354428319084,
  10987975243225126551872611877845182126625054913653598041452,
  18617657953801976806712759870817707980530046369525261841772,
  14173496747080774161359272482721476147281393473989690094956,
  15826733883422528236313372916303533039207777506707248657772,
  1544208361514900678745416117486235719551003497610987812204,
  18661375545290860018658901529975606565969064602413601420652,
  6029780923890805026273006136161000005611587336656304862572,
  7740972985763148148349576152512261273212486922307164419436,
  18707446826302882539510032945635810679723525194252990788972,
  14061239617140978509544620787231013128896168595151806412140,
  17528965000002831559873715733226837767939834628930990060908,
  18486392592290754919172800973669895699252614646404174542188,
  18616545234169906930646220929588450603189169523826162742636,
  14463333113667656614011951094073823986151376535942723401068,
  6168824594582010386954696630522758539460773721099666765164,
  18648656712437907512458609828095183795907343883824423220588,
  4668837470006045455968688454726457154745026024287389742444,
  17841472307748574438726484127798151567812689844500717745516,
  6156681681014388273487238389838949874994872919021726791020,
  3187591330200475288025335720872713934779957898121826973036,
  18708931523693242045862231805384242843132628706614141891948,
  17540209054262978700083804536976898652628753444313613841772,
  10790433630784081668491850314670847490889901351757542764,
  10708236569563815369241036394744958881508701047610406252,
  9117866221869824884404939941068041392066252955716056428,
  812643112618675213583624045778862585537336432689296748]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 16384 in
private theorem color7p18 : audit reps7p18 colors_7p18 paints := by
  decide +kernel

private def colors_7 := colors_7p0 ++ (colors_7p1 ++ (colors_7p2 ++ (colors_7p3 ++ (colors_7p4 ++ (colors_7p5 ++ (colors_7p6 ++ (colors_7p7 ++ (colors_7p8 ++ (colors_7p9 ++ (colors_7p10 ++ (colors_7p11 ++ (colors_7p12 ++ (colors_7p13 ++ (colors_7p14 ++ (colors_7p15 ++ (colors_7p16 ++ (colors_7p17 ++ (colors_7p18))))))))))))))))))
private theorem color7 : audit reps7 colors_7 paints :=
  audit_append color7p0 (audit_append color7p1 (audit_append color7p2 (audit_append color7p3 (audit_append color7p4 (audit_append color7p5 (audit_append color7p6 (audit_append color7p7 (audit_append color7p8 (audit_append color7p9 (audit_append color7p10 (audit_append color7p11 (audit_append color7p12 (audit_append color7p13 (audit_append color7p14 (audit_append color7p15 (audit_append color7p16 (audit_append color7p17 (color7p18))))))))))))))))))

private theorem ten : ten_case := by
  intro H X hv hl h5 h7 hu hun
  have g1 := advance initial step3_0 step4_0
  have g2 := advance g1 step3_1 step4_1
  have g3 := advance g2 step3_2 step4_2
  have g4 := advance g3 step3_3 step4_3
  have g5 := advance g4 step3_4 step4_4
  have g6 := advance g5 step3_5 step4_5
  have g7 := advance g6 step3_6 step4_6
  have hc : H.card = 5 ∨ H.card = 6 ∨ H.card = 7 := by
    omega
  rcases hc with h | h | h
  · exact solve_family g5 color5 H X hv hl h hu hun
  · exact solve_family g6 color6 H X hv hl h hu hun
  · exact solve_family g7 color7 H X hv hl h hu hun

end E19Ten

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H1
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ E19Ten.paintable F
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
  have h10 : ((G.erase x).biUnion id).card = 10 := by
    dsimp only [coarse] at hlow hupp
    omega
  have h7 : (G.erase x).card ≤ 7 := by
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
  have hs (a : Finset (Fin 13)) (ha : a ∈ G.erase x) : 3 ≤ a.card ∧ a.card ≤ 4 := by
    refine ⟨(hV.1 a (hsub ha)).1, ?_⟩
    by_contra! h
    have ha5 : 5 ≤ a.card := h
    have hx5 : 5 ≤ x.card := ha5.trans (hx.2.1 a (hsub ha))
    have ca : 9 ≤ a.card.choose 2 - 1 :=
      Nat.sub_le_sub_right (Nat.choose_le_choose 2 ha5) 1
    have cx : 9 ≤ x.card.choose 2 - 1 :=
      Nat.sub_le_sub_right (Nat.choose_le_choose 2 hx5) 1
    have hr : 8 ≤ ∑ b ∈ (G.erase x).erase a, (b.card.choose 2 - 1) := by
      calc
        8 ≤ ∑ _b ∈ (G.erase x).erase a, 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha]
          omega
        _ ≤ _ := Finset.sum_le_sum fun b hb => Nat.sub_le_sub_right
          (Nat.choose_le_choose 2 (hV.1 b (hsub (Finset.mem_of_mem_erase hb))).1) 1
    have hcost : (∑ b ∈ G, (b.card.choose 2 - 1)) ≤ 23 := hV.2.2
    rw [← Finset.add_sum_erase _ _ (show x ∈ G from hx.1),
      ← Finset.add_sum_erase _ _ ha] at hcost
    omega
  have hcolor := E19Ten.ten (G.erase x) x hs
    (fun a ha b hb => hV.2.1 a (hsub ha) b (hsub hb))
    (by omega) h7 h10 h12
  rw [Finset.insert_erase hx.1] at hcolor
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hcolor⟩,
    Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    ext i
    rw [Finset.mem_map_equiv]
    rfl
  rw [hid, Finset.image_id]
