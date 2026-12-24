import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-!
# Coloring the ten-point support interval

This proves H2 of the reduction in PR #284153, including the four
smaller ranges proposed in PR #318733. It uses the finite transport and
coloring arguments developed in parallel for neighboring intervals.

The upper part of the key fixes a residual support of ten points and
seven through ten residual blocks. If any one of these is not a triple,
the maximal erased block also contains at least four points. Charging
both of them leaves room for just six further triples. Consequently,
we may grow triples first, adjoining at most one four-point block last.

Map the ten support points to 0 through 9 and the full support to 0
through 11. The erased block contains points 10 and 11, so we can give it
a spare thirteenth color. The other twelve colors must cover the residual
family and every pair covered by neither the family nor the two private
points. This is sufficient for all possible choices of the erased block.

Each transition row is an integer in base 10^13. Its successive digits
correspond to the admissible additions, in order. Within a digit, the
last ten decimal digits give the images of the ten points, least
significant first. The remaining digits index a destination family.
Surjectivity of the map follows by testing the full 13-bit mask. The
checker also requires equality of the moved and destination families.

Each coloring gives the colors of the required blocks and pairs as
successive digits in base twelve. A bit at 13i + v in the occupancy
record means color i already occurs at vertex v. Distinct intersecting
blocks therefore cannot receive a common color.

The Lean kernel checks all 16,950 extensions and 1,786 colorings.
Completeness follows by induction, independent of the choice of
representatives or the search algorithm.
-/

namespace E19Ten

open Finset

private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val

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

private def required (L : List ℕ) : List ℕ :=
  L ++ (pairs.filter fun a => !(a &&& 3072 == a || L.any fun b => a &&& b == a))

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
    rcases List.mem_cons.mp hu with rfl | hu
    · have h0 := congrArg (fun x : ℕ => x.testBit i) (eq_of_beq h.1)
      simp [hw, hi] at h0
    · exact ih h.2 hu (by simp [hw])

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
    apply Bool.of_not_eq_true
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

private theorem audit_append {S R : List (List ℕ)} {Z W : List ℕ} {f : List ℕ → ℕ → Bool}
    (h : audit S Z f) (g : audit R W f) : audit (S ++ R) (Z ++ W) f := by
  simp only [audit, Bool.and_eq_true, beq_iff_eq] at h g ⊢
  rw [List.length_append, List.length_append, List.zip_append h.1, List.all_append,
    Bool.and_eq_true]
  exact ⟨congrArg₂ Nat.add h.1 g.1, h.2, g.2⟩


private def regular (H : Finset (Finset (Fin 13))) : Prop :=
  (∀ A ∈ H, A.card = 3 ∧ A ⊆ smallSet) ∧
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

private theorem advance {S R : List (List ℕ)} {Z : List ℕ} {r : ℕ}
    (prev : exhaustive r S) (test : audit S Z (steps 3 R)) : exhaustive (r + 1) R := by
  intro H reg hc
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hsub : H.erase X ⊆ H := Finset.erase_subset _ _
  have reg' : regular (H.erase X) :=
    ⟨fun A hA => reg.1 A (hsub hA),
      fun A hA B hB => reg.2 A (hsub hA) B (hsub hB)⟩
  apply extend test H X hX (reg.1 X hX).1 (reg.1 X hX).2 (reg.2 X hX)
  exact prev (H.erase X) reg' (by rw [Finset.card_erase_of_mem hX, hc, Nat.add_sub_cancel])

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

private abbrev Vertex := Fin 13
private abbrev Block := Finset Vertex
private abbrev Family := Finset Block

private def charge (a : Block) := a.card.choose 2 - 1

private lemma min_charge {a : Block} {n : ℕ} (h : n ≤ a.card) : n.choose 2 - 1 ≤ charge a :=
  Nat.sub_le_sub_right (Nat.choose_le_choose 2 h) 1

private lemma family_charge {F : Family} (h : ∀ a ∈ F, 3 ≤ a.card) :
    2 * F.card ≤ ∑ a ∈ F, charge a := by
  calc
    _ = ∑ _a ∈ F, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun a ha => min_charge (h a ha)

private lemma charge_after_erasure {G : Family} {x : Block} (hx : x ∈ G)
    (h : ∑ a ∈ G, charge a ≤ 23) :
    charge x + ∑ a ∈ G.erase x, charge a ≤ 23 := by
  rwa [add_sum_erase _ charge hx]

private lemma support_after_erasure {G : Family} {x : Block} (hx : x ∈ G) :
    x ∪ (G.erase x).biUnion id = G.biUnion id := by
  simpa only [biUnion_insert,id_eq] using
    congrArg (fun S : Family => S.biUnion id) (insert_erase hx)


/-- A residual family of seven or more blocks has at most one nontriple.
In that case it consists of a four-point block and six triples. -/
private theorem last_block {G : Family} {x : Block} (hx : x ∈ G)
    (hs : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (hmax : ∀ a ∈ G, a.card ≤ x.card)
    (hc : ∑ a ∈ G, charge a ≤ 23) (hn : 7 ≤ (G.erase x).card) :
    ∃ y ∈ G.erase x, (y.card = 3 ∨ (y.card = 4 ∧ (G.erase x).card = 7)) ∧
      ∀ a ∈ (G.erase x).erase y, a.card = 3 := by
  let F := G.erase x
  change 7 ≤ F.card at hn
  have hsub : F ⊆ G := Finset.erase_subset _ _
  by_cases all3 : ∀ y ∈ F, y.card = 3
  · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < F.card)
    exact ⟨y, hy, Or.inl (all3 y hy), fun a ha => all3 a (mem_of_mem_erase ha)⟩
  push Not at all3
  obtain ⟨y, hy, hy3⟩ := all3
  have hymin := (hs y (hsub hy)).1
  have hymax := hmax y (hsub hy)
  have hy4 : 5 ≤ charge y := min_charge (by omega : 4 ≤ y.card)
  have hx4 : 5 ≤ charge x := min_charge (by omega : 4 ≤ x.card)
  have hcost : charge x + ∑ a ∈ F, charge a ≤ 23 := charge_after_erasure hx hc
  rw [← add_sum_erase F charge hy] at hcost
  have hlow := family_charge (F := F.erase y) (fun a ha =>
    (hs a (hsub (mem_of_mem_erase ha))).1)
  have he := card_erase_of_mem hy
  have hfour : y.card = 4 := by
    by_contra hh
    have hy5 : 9 ≤ charge y := min_charge (by omega : 5 ≤ y.card)
    omega
  have hseven : F.card = 7 := by omega
  refine ⟨y, hy, Or.inr ⟨hfour, hseven⟩, ?_⟩
  change ∀ a ∈ F.erase y, a.card = 3
  intro a ha
  have ha3 := (hs a (hsub (mem_of_mem_erase ha))).1
  by_contra hh
  have ha4 : 5 ≤ charge a := min_charge (by omega : 4 ≤ a.card)
  rw [← add_sum_erase (F.erase y) charge ha] at hcost
  have hlow' := family_charge (F := (F.erase y).erase a) (fun b hb =>
    (hs b (hsub (mem_of_mem_erase (mem_of_mem_erase hb)))).1)
  have he' := card_erase_of_mem ha
  omega

private theorem dims {G : Family} {x : Block} (hx : x ∈ G)
    (hd : 6 ≤ G.card ∧ G.card ≤ 11 ∧ (G.biUnion id).card = 12)
    (k : ℕ) (hlo : 3085797171313066334920 ≤ k)
    (hhi : k < 3144019759451048718598)
    (hk : let p := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
          p * 2 ^ 64 ≤ k ∧ k < p * 2 ^ 64 + 2 ^ 64) :
    ((G.erase x).biUnion id).card = 10 ∧ 7 ≤ (G.erase x).card ∧ (G.erase x).card ≤ 10 := by
  dsimp only at hk
  have hn := card_erase_of_mem hx
  omega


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

private theorem position {r m : ℕ} {S R : List (List ℕ)} {Z : List ℕ}
    (hrep : exhaustive r S) (test : audit S Z (steps m R))
    (H : Family) (Y : Block) (hy : Y ∈ H) (hm : Y.card = m)
    (hv : ∀ a ∈ H.erase Y, a.card = 3)
    (hl : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hc : H.card = r + 1)
    (e : Equiv.Perm (Fin 13)) (he : (H.biUnion id).map e.toEmbedding = smallSet) :
    represented (H.image (Finset.map e.toEmbedding)) R := by
  have hsub : H.erase Y ⊆ H := Finset.erase_subset _ _
  have map_small (a : Block) (ha : a ∈ H) : a.map e.toEmbedding ⊆ smallSet := by
    rw [← he]
    exact Finset.map_subset_map.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
  have hG : regular ((H.erase Y).image (Finset.map e.toEmbedding)) := by
    constructor
    · intro A ha
      obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.card_map]
      exact ⟨hv a h, map_small a (hsub h)⟩
    · intro A ha B hb hne
      obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hmb, rfl⟩ := Finset.mem_image.mp hb
      rw [← Finset.map_inter, Finset.card_map]
      exact hl a (hsub hma) b (hsub hmb) (fun h => hne (congrArg (Finset.map e.toEmbedding) h))
  have hcg : ((H.erase Y).image (Finset.map e.toEmbedding)).card = r := by
    rw [Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding),
      Finset.card_erase_of_mem hy, hc, Nat.add_sub_cancel]
  apply extend test _ (Y.map e.toEmbedding) (Finset.mem_image_of_mem _ hy)
    ((Finset.card_map _).trans hm) (map_small Y hy)
  · intro B hb hne
    obtain ⟨b, hmb, rfl⟩ := Finset.mem_image.mp hb
    rw [← Finset.map_inter, Finset.card_map]
    exact hl Y hy b hmb (fun h => hne (congrArg (Finset.map e.toEmbedding) h))
  rw [← Finset.image_erase (Finset.map_injective e.toEmbedding)]
  exact hrep _ hG hcg

private theorem solve_family {r m : ℕ} {S R : List (List ℕ)} {Z W : List ℕ}
    (hrep : exhaustive r S) (test : audit S Z (steps m R)) (hcol : audit R W paints)
    (H : Family) (X Y : Block) (hy : Y ∈ H) (hm : Y.card = m)
    (hv : ∀ a ∈ H.erase Y, a.card = 3)
    (hl : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hc : H.card = r + 1) (hu : (H.biUnion id).card = 10)
    (hun : (H.biUnion id ∪ X).card = 12) : paintable (insert X H) := by
  obtain ⟨e, he, he'⟩ := place (H.biUnion id) X hu hun
  let G := H.image (Finset.map e.toEmbedding)
  obtain ⟨L, hL, d, hd, hLd⟩ := position hrep test H Y hy hm hv hl hc e he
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
  obtain ⟨t, ht⟩ := audit_sound hcol L hL
  exact cover_of_paints L t ht _ hpriv
private def reps0p0 : List (List ℕ) := [
  []]

private def reps0 := reps0p0

private def reps1p0 : List (List ℕ) := [
  [896]]

private def reps1 := reps1p0

private def reps2p0 : List (List ℕ) := [
  [112,896],
  [352,896]]

private def reps2 := reps2p0

private def reps3p0 : List (List ℕ) := [
  [14,560,448],
  [28,352,896],
  [280,608,896],
  [112,672,448],
  [152,672,448]]

private def reps3 := reps3p0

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

private def reps4 := reps4p0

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
  [82,276,296,672,448]]

private def reps5p1 : List (List ℕ) := [
  [22,552,208,352,896],
  [7,152,112,672,448],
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
  [392,176,336,800,704]]

private def reps5 := reps5p0 ++ reps5p1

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
  [56,584,208,784,352,672]]

private def reps6 := reps6p0 ++ reps6p1 ++ reps6p2 ++ reps6p3

private def repsAp0 : List (List ℕ) := [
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
  [81,22,138,292,104,560,960],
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
  [67,134,100,280,168,560,960]]

private def repsAp1 : List (List ℕ) := [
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
  [35,577,70,148,280,552,480],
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
  [49,70,146,292,88,552,960],
  [19,98,76,148,296,560,960],
  [19,70,164,88,296,560,960],
  [19,70,164,280,104,560,960]]

private def repsAp2 : List (List ℕ) := [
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
  [41,74,50,140,276,592,480],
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
  [69,274,164,152,104,560,960]]

private def repsAp3 : List (List ℕ) := [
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
  [13,146,100,88,296,560,960],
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
  [25,74,148,100,296,560,960]]

private def repsAp4 : List (List ℕ) := [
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
  [37,50,84,152,584,784,480],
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
  [49,98,84,292,152,552,960],
  [37,98,148,88,296,560,960],
  [21,98,164,88,296,560,960],
  [81,98,164,152,296,560,960],
  [25,522,82,44,276,656,480],
  [19,42,524,84,280,656,480],
  [11,50,524,84,280,656,480]]

private def repsAp5 : List (List ℕ) := [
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
  [49,38,530,84,152,552,480],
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
  [37,14,50,532,88,552,480]]

private def repsAp6 : List (List ℕ) := [
  [7,521,138,530,268,644,368],
  [14,530,52,580,280,552,480],
  [259,14,530,276,644,120,776],
  [262,28,548,296,584,240,784],
  [44,148,580,280,648,560,480],
  [7,521,26,770,268,532,240],
  [7,25,522,274,268,532,240],
  [14,530,52,772,280,552,480],
  [44,148,772,280,648,560,480]]

private def repsA := repsAp0 ++ repsAp1 ++ repsAp2 ++ repsAp3 ++ repsAp4 ++ repsAp5 ++ repsAp6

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
  [13,386,148,776,560,352,704]]

private def reps7p1 : List (List ℕ) := [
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
  [7,138,388,536,304,224,832],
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
  [290,76,164,392,336,656,608]]

private def reps7p2 : List (List ℕ) := [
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
  [259,70,388,88,168,656,608],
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
  [35,322,140,548,88,656,224]]

private def reps7p3 : List (List ℕ) := [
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

private def reps7p4 : List (List ℕ) := [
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
  [261,322,196,88,168,304,896]]

private def reps7p5 : List (List ℕ) := [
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
  [42,580,392,208,784,352,672],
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
  [56,584,392,208,784,352,672]]

private def reps7 := reps7p0 ++ reps7p1 ++ reps7p2 ++ reps7p3 ++ reps7p4 ++ reps7p5

private def reps8p0 : List (List ℕ) := [
  [67,133,266,580,648,560,336,416],
  [131,69,266,644,584,112,400,800],
  [67,261,546,140,88,656,416,832],
  [97,134,266,532,168,336,800,704],
  [131,261,82,524,104,656,416,832],
  [97,134,42,276,648,592,800,448],
  [131,69,266,388,584,112,656,800],
  [97,138,290,148,548,328,784,704],
  [7,73,386,772,648,176,336,608],
  [7,73,642,772,152,304,608,448],
  [97,14,146,292,776,592,672,448],
  [515,322,140,84,552,784,416,704],
  [67,641,770,268,84,168,400,352],
  [7,137,530,772,584,304,672,448],
  [97,262,162,548,152,584,784,448],
  [97,38,386,772,152,328,592,672],
  [97,134,290,548,152,328,784,704],
  [517,98,164,536,328,400,800,704],
  [515,70,140,776,560,336,416,704],
  [67,518,140,776,560,336,416,704],
  [131,545,70,772,56,200,336,416],
  [67,133,266,524,112,400,672,832],
  [35,321,386,140,548,88,656,224],
  [67,545,386,324,644,280,104,176],
  [97,266,162,148,548,584,784,448],
  [67,133,266,580,648,112,400,800],
  [35,577,138,276,548,328,208,416],
  [67,133,546,268,88,656,416,832],
  [97,38,138,276,584,656,800,448],
  [515,322,524,84,168,400,800,704],
  [7,521,386,644,280,560,224,832],
  [515,261,194,84,168,776,400,352],
  [7,321,578,388,88,168,656,800],
  [7,73,386,772,152,592,352,672],
  [35,642,76,292,392,208,784,608],
  [35,322,76,148,776,560,416,704],
  [515,37,194,388,88,168,304,832],
  [35,194,76,388,776,304,656,608],
  [7,73,146,772,296,592,672,448],
  [35,70,772,152,296,592,672,448],
  [35,70,140,776,304,592,672,448],
  [69,289,74,146,388,776,592,672],
  [35,577,134,292,200,776,112,400],
  [7,73,146,580,296,784,672,448]]

private def reps8p1 : List (List ℕ) := [
  [515,74,148,548,392,784,352,704],
  [7,145,522,580,296,784,672,448],
  [193,70,522,548,280,656,416,832],
  [131,261,82,524,104,400,672,832],
  [515,37,386,196,296,584,176,336],
  [97,38,138,772,328,592,400,672],
  [97,262,42,148,648,592,800,448],
  [515,69,42,292,392,336,656,224],
  [131,289,518,268,536,208,672,832],
  [97,134,266,548,584,176,784,448],
  [41,26,386,164,324,200,304,592],
  [67,641,262,148,104,776,304,448],
  [35,577,134,324,168,776,112,400],
  [131,577,42,52,772,328,208,416],
  [131,69,266,772,584,112,400,672],
  [97,38,386,772,152,552,336,704],
  [97,134,290,548,280,200,656,832],
  [7,73,322,644,152,784,608,416],
  [97,14,290,196,648,560,400,832],
  [35,194,76,292,648,560,400,832],
  [67,133,274,76,776,656,608,416],
  [97,134,266,548,200,304,656,832],
  [67,641,38,388,552,328,304,208],
  [97,38,138,772,328,560,400,704],
  [131,517,578,268,536,176,800,448],
  [35,577,134,324,168,776,304,208],
  [97,134,290,580,168,776,336,656],
  [97,262,138,548,584,176,784,448],
  [145,98,52,772,280,584,672,448],
  [97,146,290,140,548,328,784,704],
  [81,162,28,292,776,656,608,448],
  [35,386,76,164,776,336,656,608],
  [21,98,388,168,776,560,336,704],
  [515,322,76,388,648,176,592,800],
  [515,70,388,152,584,784,352,672],
  [259,642,140,532,776,304,608,448],
  [41,134,266,276,200,176,592,352],
  [49,70,146,292,280,648,608,448],
  [49,70,770,148,104,648,336,416],
  [49,194,268,84,552,656,416,832],
  [515,70,140,776,304,592,672,448],
  [67,642,524,276,168,592,800,448],
  [67,518,140,776,304,592,672,448],
  [515,194,76,644,776,560,336,416]]

private def reps8p2 : List (List ℕ) := [
  [67,642,140,580,776,560,336,416],
  [49,518,74,148,392,336,224,800],
  [21,98,164,280,648,592,800,448],
  [21,546,76,392,176,784,352,704],
  [515,194,28,324,648,784,608,416],
  [35,322,76,164,648,592,400,800],
  [35,322,76,148,648,784,608,416],
  [35,322,76,148,552,784,416,704],
  [515,44,196,776,336,656,608,416],
  [515,322,76,148,552,784,416,704],
  [67,641,262,148,104,776,336,416],
  [7,137,578,772,536,304,672,448],
  [515,194,76,532,776,400,352,672],
  [193,70,546,772,280,584,656,416],
  [515,322,76,148,648,784,608,416],
  [49,70,146,276,296,648,608,448],
  [577,134,522,548,280,208,352,896],
  [11,529,290,28,100,200,176,832],
  [35,70,140,776,336,656,608,416],
  [515,70,140,776,336,656,608,416],
  [577,518,138,276,328,656,224,800],
  [577,134,82,524,296,784,672,448],
  [577,138,546,276,196,776,656,352],
  [49,70,642,276,152,104,800,448],
  [289,70,642,268,168,112,784,448],
  [515,261,82,52,152,104,672,448],
  [273,38,82,388,552,328,656,224],
  [97,134,290,548,200,776,336,656],
  [97,134,290,772,552,200,336,656],
  [19,98,148,292,168,328,784,704],
  [19,98,532,164,296,200,400,832],
  [97,38,138,324,776,560,400,704],
  [35,70,388,168,584,336,656,800],
  [49,194,84,292,536,392,672,832],
  [577,134,522,772,328,560,208,416],
  [577,70,138,532,776,400,352,672],
  [97,642,524,292,200,560,400,832],
  [97,134,266,548,648,304,208,832],
  [19,262,548,104,648,176,592,448],
  [73,50,524,148,392,336,224,800],
  [577,134,266,532,648,336,224,800],
  [7,73,322,644,392,176,592,800],
  [49,146,578,276,196,168,328,800],
  [545,578,140,532,296,336,224,896]]

private def reps8p3 : List (List ℕ) := [
  [577,14,530,196,776,400,352,672],
  [35,322,76,388,648,176,592,800],
  [35,70,388,152,584,784,352,672],
  [73,50,140,276,776,208,352,672],
  [517,98,388,296,648,560,208,832],
  [517,98,196,296,648,560,400,832],
  [545,578,140,292,776,336,656,224],
  [97,546,140,532,776,336,416,704],
  [37,578,524,392,208,784,352,672],
  [35,386,76,292,648,560,208,832],
  [259,577,134,772,88,296,400,224],
  [515,161,386,44,84,200,304,832],
  [515,82,148,292,280,104,672,448],
  [515,133,386,276,168,776,208,352],
  [35,386,76,644,776,176,336,608],
  [35,642,76,388,776,304,208,608],
  [21,98,388,536,168,336,800,704],
  [259,546,140,532,776,336,416,704],
  [21,98,164,328,648,592,400,800],
  [259,518,140,776,304,592,672,448],
  [7,137,642,772,536,304,608,448],
  [259,194,548,324,280,104,176,896],
  [67,642,140,532,776,336,608,416],
  [67,530,140,580,776,400,352,672],
  [517,546,388,88,168,784,352,704],
  [577,14,194,644,776,560,336,416],
  [577,70,146,524,296,784,672,448],
  [97,642,268,532,584,176,800,448],
  [13,70,146,164,88,648,304,608],
  [545,578,140,100,776,304,656,448],
  [49,578,644,536,328,400,224,800],
  [261,578,644,536,328,400,224,800],
  [97,546,140,580,776,336,656,416],
  [37,578,644,552,392,208,784,352],
  [19,386,44,580,200,176,336,800],
  [11,52,196,168,328,592,400,800],
  [67,386,140,772,280,208,352,672],
  [259,148,100,88,296,784,672,448],
  [261,50,196,88,776,400,352,672],
  [67,530,140,548,776,400,352,704],
  [131,532,388,56,584,208,352,672],
  [67,770,140,532,552,336,416,704],
  [265,530,292,200,112,400,672,832],
  [37,578,772,536,200,400,352,672]]

private def reps8p4 : List (List ℕ) := [
  [517,98,292,152,584,784,672,448],
  [37,522,644,328,208,784,608,416],
  [97,642,268,548,584,176,784,448],
  [7,529,642,772,152,296,608,448],
  [259,97,162,140,548,88,656,448],
  [97,518,290,388,280,168,208,832],
  [11,193,322,52,388,648,592,800],
  [19,98,524,164,392,304,208,832],
  [515,289,322,76,148,280,224,896],
  [515,290,268,164,200,112,400,832],
  [259,50,524,84,152,104,672,448],
  [133,266,532,56,584,336,224,800],
  [11,276,548,104,648,176,592,448],
  [11,134,50,76,532,168,208,352],
  [131,290,196,772,104,392,176,336],
  [259,532,104,392,176,336,800,704],
  [385,134,578,276,168,776,208,352],
  [289,194,76,164,392,336,656,608],
  [14,530,52,324,168,584,208,800],
  [26,98,268,196,552,336,656,416],
  [266,84,292,152,104,784,672,448],
  [70,162,388,328,648,304,208,608],
  [522,82,268,52,200,400,352,672],
  [138,532,388,56,584,208,352,672],
  [82,770,148,292,280,104,672,448],
  [42,642,28,388,200,176,592,352],
  [262,194,28,548,296,648,112,784],
  [67,37,162,388,104,776,336,656],
  [131,69,74,388,776,304,592,672],
  [35,577,134,292,200,776,176,336],
  [67,133,266,84,552,656,416,832],
  [67,133,266,548,88,656,416,832],
  [515,161,386,44,84,328,304,704],
  [97,38,578,388,152,328,784,672],
  [7,73,146,644,296,784,608,448],
  [97,134,42,276,584,656,800,448],
  [35,70,292,152,584,784,672,448],
  [515,70,548,152,328,784,416,704],
  [7,529,578,644,280,168,800,448],
  [97,134,266,548,648,304,592,448],
  [67,133,262,88,552,656,416,832],
  [49,70,642,772,88,168,400,352],
  [7,73,322,388,648,176,592,800],
  [515,37,386,580,152,296,336,224]]

private def reps8p5 : List (List ℕ) := [
  [35,770,76,148,296,592,672,448],
  [67,641,262,84,168,776,400,352],
  [7,137,522,772,304,592,672,448],
  [35,642,76,388,776,176,336,608],
  [521,74,642,84,164,152,304,608],
  [67,530,140,548,776,336,416,704],
  [131,577,42,52,772,200,336,416],
  [67,641,262,84,168,776,304,448],
  [145,769,22,42,76,112,672,448],
  [517,97,26,194,292,328,400,672],
  [515,98,28,324,392,304,208,672],
  [7,73,578,644,280,176,800,448],
  [67,545,642,44,324,392,304,208],
  [7,73,146,324,648,784,608,416],
  [259,21,194,292,88,168,656,608],
  [97,262,138,164,584,560,336,896],
  [289,70,642,772,280,104,176,448],
  [97,134,290,772,552,200,592,400],
  [97,38,194,772,296,648,592,400],
  [35,194,100,772,296,648,592,400],
  [97,38,138,324,776,592,400,672],
  [97,38,138,388,776,560,336,704],
  [19,38,84,168,328,400,800,704],
  [49,194,84,388,536,296,672,832],
  [259,38,268,200,112,400,672,832],
  [577,134,522,772,392,560,208,352],
  [577,74,546,148,324,648,784,416],
  [35,70,388,168,776,336,656,608],
  [97,134,266,292,648,560,208,832],
  [515,74,148,324,648,784,608,416],
  [259,14,100,392,176,336,800,704],
  [577,134,274,524,104,656,800,448],
  [289,70,642,388,280,104,176,832],
  [97,38,322,388,152,552,784,704],
  [35,386,76,548,648,304,208,832],
  [69,145,74,290,388,776,592,672],
  [97,14,290,388,648,560,208,832],
  [131,517,530,268,584,176,800,448],
  [97,38,322,388,152,584,784,672],
  [21,98,388,168,584,336,656,800],
  [259,530,140,548,776,336,416,704],
  [517,546,164,88,392,784,352,704],
  [193,14,530,580,776,400,352,672],
  [35,134,76,776,304,592,672,448]]

private def reps8p6 : List (List ℕ) := [
  [259,42,76,148,648,304,592,224],
  [289,518,194,324,280,104,176,896],
  [7,266,292,200,112,400,672,832],
  [49,321,134,546,76,648,208,416],
  [259,69,194,388,88,168,656,608],
  [19,545,98,84,388,168,328,656],
  [35,134,580,88,296,784,672,448],
  [515,82,140,548,328,784,416,704],
  [7,161,522,644,280,592,800,448],
  [193,262,522,548,88,656,416,832],
  [515,74,276,164,648,592,800,448],
  [517,98,140,776,304,592,672,448],
  [193,262,546,580,88,648,784,416],
  [49,82,140,292,776,656,608,448],
  [577,134,546,324,88,648,784,416],
  [289,70,642,772,56,328,400,224],
  [67,770,140,532,584,400,352,672],
  [11,546,276,196,104,648,176,592],
  [97,642,140,548,776,304,592,448],
  [25,82,386,164,324,552,200,304],
  [49,82,148,772,296,648,608,448],
  [261,274,52,104,392,208,672,832],
  [21,274,292,104,392,208,672,832],
  [21,262,104,392,304,208,672,832],
  [7,521,98,164,328,304,208,896],
  [35,322,44,196,648,592,400,800],
  [7,42,580,392,208,784,352,672],
  [21,50,580,200,776,400,352,672],
  [11,274,100,644,168,584,560,208],
  [19,84,548,168,776,400,352,704],
  [7,276,104,648,176,592,800,448],
  [131,530,100,388,56,584,208,672],
  [259,276,104,648,176,592,800,448],
  [67,133,642,580,88,168,400,352],
  [11,529,290,28,100,168,208,832],
  [67,641,38,324,552,392,304,208],
  [49,70,642,276,88,168,800,448],
  [273,82,546,44,324,392,656,224],
  [49,146,578,164,324,296,200,784],
  [97,134,290,772,168,584,336,656],
  [97,38,138,644,328,592,400,800],
  [49,194,276,100,536,392,672,832],
  [515,386,76,532,648,336,224,800],
  [577,138,546,84,388,776,656,352]]

private def reps8p7 : List (List ℕ) := [
  [577,518,74,148,392,784,352,672],
  [577,14,530,388,648,336,224,800],
  [273,38,82,324,552,392,656,224],
  [21,98,164,280,584,656,800,448],
  [193,518,74,276,776,656,608,416],
  [49,530,194,76,164,296,400,832],
  [25,70,146,292,552,392,336,224],
  [67,518,140,776,336,656,608,416],
  [35,70,388,552,200,304,656,832],
  [289,70,642,268,104,176,784,448],
  [97,38,386,644,296,584,208,784],
  [515,70,644,536,328,400,224,800],
  [577,134,522,772,200,560,336,416],
  [577,70,138,644,776,560,336,416],
  [97,642,524,292,392,560,208,832],
  [49,82,164,324,552,392,784,704],
  [517,546,196,168,328,304,592,896],
  [385,134,522,772,280,560,352,704],
  [517,546,76,392,176,784,352,704],
  [545,578,44,388,648,208,784,352],
  [273,50,194,84,388,168,328,800],
  [161,134,266,292,200,112,400,832],
  [577,134,74,532,776,400,352,672],
  [289,70,642,772,104,392,176,336],
  [97,546,524,196,392,304,656,832],
  [25,266,194,84,164,552,400,352],
  [273,262,82,164,152,104,800,448],
  [577,134,522,532,328,400,224,800],
  [82,162,52,388,536,328,800,704],
  [22,98,388,168,584,336,656,800],
  [22,98,164,280,584,656,800,448],
  [769,134,266,548,536,336,416,704],
  [522,50,164,324,296,200,592,400],
  [38,522,644,328,208,784,608,416],
  [385,134,578,772,152,296,336,224],
  [82,770,148,292,280,168,608,448],
  [14,274,548,104,648,176,592,448],
  [545,578,140,292,776,112,656,448],
  [545,578,44,196,776,336,656,416],
  [261,578,524,392,208,784,352,672],
  [97,642,164,772,552,328,592,400],
  [37,578,644,552,328,208,784,416],
  [97,386,140,772,296,176,336,704],
  [265,290,76,148,168,112,784,448]]

private def reps8p8 : List (List ℕ) := [
  [161,134,266,324,200,112,400,800],
  [97,546,164,772,328,648,592,400],
  [97,546,140,580,776,304,656,448],
  [262,532,104,392,176,336,800,704],
  [49,530,580,200,776,400,352,672],
  [530,84,548,168,776,400,352,704],
  [262,50,84,168,776,400,352,704],
  [530,322,268,100,168,304,208,896],
  [67,386,52,196,88,168,656,608],
  [134,770,292,104,392,176,336,704],
  [545,578,524,164,392,208,784,352],
  [273,82,162,148,324,104,392,800],
  [517,546,196,104,776,336,656,416],
  [321,770,524,196,392,304,592,672],
  [13,546,276,196,104,648,176,592],
  [14,530,52,324,152,584,224,800],
  [522,148,100,88,296,784,672,448],
  [38,578,644,552,328,208,784,416],
  [131,261,274,140,328,176,800,704],
  [259,52,388,88,296,656,224,832],
  [261,770,580,536,200,400,352,672],
  [11,276,104,648,176,592,800,448],
  [26,44,580,392,208,784,352,672],
  [321,770,524,276,200,656,608,416],
  [50,322,84,388,280,168,800,704],
  [145,386,276,196,168,328,112,800],
  [133,386,268,104,176,336,800,704],
  [7,56,584,392,208,784,352,672],
  [14,276,104,648,176,592,800,448],
  [134,56,584,392,208,784,352,672],
  [73,194,84,164,56,392,656,608],
  [134,52,580,88,552,392,656,224],
  [386,148,324,280,168,112,800,704],
  [44,84,644,152,328,784,608,416]]

private def reps8 := reps8p0 ++ reps8p1 ++ reps8p2 ++ reps8p3 ++ reps8p4 ++ reps8p5 ++ reps8p6 ++ reps8p7 ++ reps8p8

private def reps9p0 : List (List ℕ) := [
  [41,81,26,290,140,580,784,672,448],
  [41,81,50,386,140,580,328,656,800],
  [11,145,98,52,772,280,584,672,448],
  [41,193,26,322,52,644,392,592,800],
  [13,161,22,74,548,392,208,784,352],
  [11,49,194,28,772,328,656,608,416],
  [19,517,546,196,296,584,176,336,896],
  [515,49,98,276,644,536,200,416,832],
  [259,97,642,524,324,392,176,592,800],
  [25,97,138,50,268,580,784,672,448],
  [25,97,42,386,148,580,648,336,800],
  [11,145,98,532,292,280,584,672,448],
  [35,13,578,386,532,100,280,200,176],
  [25,289,42,578,140,84,784,672,448],
  [11,145,98,28,292,584,784,672,448],
  [19,517,770,100,152,552,336,416,704],
  [19,193,546,532,292,104,648,400,832],
  [19,97,578,276,644,536,168,800,448],
  [13,97,22,162,196,536,296,400,832],
  [517,41,26,386,164,324,200,304,592],
  [11,49,194,268,532,104,400,672,832],
  [25,769,262,82,164,552,200,400,352],
  [515,49,194,276,100,536,392,672,832],
  [19,517,162,100,536,328,400,800,704],
  [25,577,138,50,268,100,656,800,448],
  [521,50,194,276,548,104,392,656,832],
  [521,82,162,276,548,296,200,656,832],
  [35,261,578,524,392,208,784,352,672],
  [515,49,194,84,292,536,392,672,832],
  [19,517,162,100,328,648,592,400,800],
  [11,145,98,276,548,88,776,416,704],
  [517,41,138,274,292,196,328,176,592],
  [515,265,98,276,164,648,592,800,448],
  [19,517,162,324,536,104,400,800,704],
  [19,97,578,524,148,296,784,672,448],
  [19,517,162,324,104,648,592,400,800],
  [25,97,138,50,268,580,656,800,448],
  [11,49,194,84,292,536,392,672,832],
  [521,42,82,148,772,392,560,352,704],
  [273,518,266,100,648,176,592,800,448],
  [19,161,770,100,644,552,328,592,400],
  [19,97,578,148,548,296,648,784,448],
  [19,517,546,100,152,776,336,416,704],
  [515,81,162,52,644,280,584,800,448],
  [19,577,642,276,100,536,168,800,448],
  [521,50,770,84,644,152,296,608,448],
  [19,545,578,148,772,104,648,304,448],
  [259,97,578,268,548,648,176,784,448],
  [19,577,642,276,100,168,776,560,448],
  [19,545,578,148,100,296,648,784,448],
  [35,261,578,644,536,328,400,224,800],
  [7,81,546,772,536,168,400,352,704]]

private def reps9p1 : List (List ℕ) := [
  [19,37,578,772,536,200,400,352,672],
  [19,37,522,772,200,336,656,608,416],
  [19,97,642,524,164,328,592,400,800],
  [521,22,98,644,168,328,592,400,800],
  [19,37,770,580,536,200,400,352,672],
  [35,193,770,268,548,584,336,656,416],
  [69,41,22,162,292,536,200,400,832],
  [41,193,26,322,52,644,584,400,800],
  [73,161,26,386,52,580,648,336,800],
  [521,26,98,532,388,168,336,800,704],
  [521,26,98,148,772,296,592,672,448],
  [25,769,82,386,164,324,552,200,304],
  [515,49,82,276,644,168,584,800,448],
  [273,518,290,388,104,648,560,208,832],
  [521,273,82,386,164,324,56,200,800],
  [35,321,578,268,548,648,208,784,416],
  [7,521,274,578,140,100,88,176,800],
  [515,81,274,52,644,168,584,800,448],
  [273,518,322,388,56,584,656,224,800],
  [19,545,770,84,644,168,584,304,448],
  [273,262,546,644,536,104,208,416,832],
  [19,161,546,100,772,328,648,592,400],
  [19,97,578,148,772,296,648,560,448],
  [25,42,770,532,196,584,400,352,672],
  [13,97,22,162,292,536,200,400,832],
  [7,521,274,578,148,100,88,168,800],
  [521,42,82,148,772,328,560,416,704],
  [521,42,82,148,548,328,784,416,704],
  [259,97,546,268,580,648,176,784,448],
  [19,97,546,148,580,296,648,784,448],
  [25,522,98,164,772,328,560,400,704],
  [19,517,98,164,536,328,400,800,704],
  [273,518,50,324,584,392,656,224,800],
  [133,146,290,76,276,168,776,112,448],
  [515,265,98,276,164,584,656,800,448],
  [49,262,530,580,328,648,400,224,800],
  [259,530,52,580,328,648,400,224,800],
  [259,517,98,164,280,584,656,800,448],
  [19,517,98,164,328,648,592,400,800],
  [19,517,162,100,280,584,656,800,448],
  [35,261,578,524,392,336,656,224,800],
  [259,518,52,328,648,208,784,608,416],
  [131,529,290,196,772,168,328,112,400],
  [19,517,98,164,280,584,656,800,448],
  [521,273,262,82,164,152,104,800,448],
  [515,49,194,276,644,536,104,416,832],
  [41,81,26,386,164,580,328,656,800],
  [25,577,266,50,140,100,656,800,448],
  [521,82,770,532,164,56,392,352,704],
  [515,49,194,84,772,296,648,400,608],
  [521,273,82,386,164,324,152,104,800],
  [35,321,642,268,548,584,208,784,416]]

private def reps9p2 : List (List ℕ) := [
  [11,49,194,268,532,584,400,352,672],
  [11,81,162,268,52,584,656,800,448],
  [19,97,642,532,292,552,200,400,832],
  [19,97,546,532,196,296,648,400,832],
  [131,265,530,100,388,56,584,208,672],
  [515,49,194,84,388,536,296,672,832],
  [259,25,98,148,772,552,200,336,416],
  [521,518,50,196,88,296,400,672,832],
  [19,97,642,164,772,552,328,592,400],
  [35,321,770,268,580,648,560,208,416],
  [11,49,82,164,324,552,392,784,704],
  [11,49,82,148,772,296,648,608,448],
  [19,577,770,524,100,168,304,656,448],
  [19,545,642,292,196,104,776,592,400],
  [19,193,770,44,532,584,400,352,672],
  [11,49,194,84,292,552,392,656,832],
  [11,49,82,140,292,776,656,608,448],
  [7,521,82,148,292,280,104,672,448],
  [7,521,50,164,324,296,200,592,400],
  [19,545,578,148,292,104,648,784,448],
  [13,82,162,52,324,536,392,800,704],
  [13,22,98,164,328,648,592,400,800],
  [515,26,100,644,168,328,592,400,800],
  [13,82,162,52,388,536,328,800,704],
  [19,161,578,524,276,104,656,800,448],
  [25,518,42,196,776,336,656,608,416],
  [19,97,642,276,580,168,776,560,448],
  [25,42,770,548,196,584,336,656,416],
  [11,145,98,532,292,88,392,672,832],
  [49,193,146,546,292,580,536,328,896],
  [19,289,642,532,100,552,200,400,832],
  [7,521,50,268,84,168,400,352,704],
  [259,517,98,388,168,584,336,656,800],
  [19,517,578,164,280,104,656,800,448],
  [7,265,530,388,104,176,336,800,704],
  [19,517,290,196,104,648,560,400,832],
  [35,261,642,580,200,776,560,336,416],
  [273,50,578,196,772,552,392,656,352],
  [21,41,162,322,292,580,536,200,400],
  [517,41,138,274,100,388,328,176,592],
  [11,769,134,50,76,532,168,208,352],
  [19,289,578,148,548,104,648,784,448],
  [81,545,98,642,532,292,152,776,448],
  [515,273,194,52,644,536,104,416,832],
  [81,769,26,386,44,324,200,304,672],
  [69,41,134,26,772,328,560,208,416],
  [11,81,162,28,292,776,656,608,448],
  [19,545,770,524,84,168,400,352,704],
  [515,81,162,52,580,280,648,800,448],
  [19,193,546,532,100,296,648,400,832],
  [19,97,642,276,580,536,168,800,448],
  [11,37,146,578,140,532,296,336,224]]

private def reps9p3 : List (List ℕ) := [
  [521,42,82,532,388,200,304,672,832],
  [521,74,50,148,548,392,784,352,704],
  [515,273,98,52,644,152,584,800,448],
  [19,545,770,84,644,168,584,400,352],
  [19,193,546,100,772,296,648,592,400],
  [25,42,770,524,196,336,656,608,416],
  [7,521,274,578,84,164,152,104,800],
  [521,26,98,148,548,328,784,416,704],
  [515,49,274,84,644,168,584,800,448],
  [259,97,546,524,324,392,176,784,704],
  [19,97,546,164,772,328,648,592,400],
  [25,522,98,548,388,200,304,656,832],
  [11,49,194,84,292,584,392,784,672],
  [7,521,50,140,324,296,592,400,224],
  [11,21,578,44,392,208,784,352,672],
  [19,517,578,164,104,776,304,656,448],
  [521,22,98,548,152,328,784,416,704],
  [521,22,42,580,392,208,784,352,672],
  [19,577,642,532,100,168,776,304,448],
  [13,82,162,52,324,584,392,656,800],
  [13,22,98,388,552,200,304,656,832],
  [145,289,82,546,532,324,168,584,896],
  [259,517,98,388,168,776,560,336,704],
  [137,81,26,290,268,100,784,672,448],
  [49,577,146,546,84,772,296,648,448],
  [515,273,98,52,644,536,200,416,832],
  [131,49,322,164,772,296,200,592,400],
  [11,37,146,578,140,532,328,304,224],
  [13,22,98,164,280,584,656,800,448],
  [521,82,546,532,164,280,200,352,896],
  [521,50,642,84,548,280,200,416,832],
  [259,97,642,164,772,552,328,592,400],
  [41,321,138,274,268,84,560,224,896],
  [521,42,82,148,548,392,784,352,704],
  [521,22,98,644,280,168,592,800,448],
  [273,518,98,388,296,648,560,208,832],
  [35,261,578,644,200,776,560,336,416],
  [521,82,770,532,164,104,392,304,704],
  [521,50,642,84,772,152,296,608,448],
  [13,530,52,580,200,776,400,352,672],
  [273,82,546,164,772,296,584,656,448],
  [273,98,770,548,388,328,648,176,592],
  [521,82,162,276,548,104,392,656,832],
  [259,97,642,268,548,584,176,784,448],
  [25,522,162,100,772,328,560,400,704],
  [273,262,546,644,104,776,176,592,448],
  [25,98,770,164,580,552,392,336,656],
  [259,26,268,548,200,112,656,416,832],
  [35,577,770,268,196,552,336,656,416],
  [259,530,84,548,168,776,400,352,704],
  [273,38,578,772,328,648,560,208,416],
  [69,289,138,98,388,328,208,784,672]]

private def reps9p4 : List (List ℕ) := [
  [131,265,578,532,324,648,400,224,800],
  [49,262,530,580,200,776,400,352,672],
  [13,262,50,84,168,776,400,352,704],
  [131,529,290,196,772,104,392,176,336],
  [13,82,770,148,292,280,104,672,448],
  [273,518,82,292,168,776,656,608,448],
  [13,82,290,148,324,104,392,784,672],
  [35,321,770,524,276,200,656,608,416],
  [131,262,532,104,392,176,336,800,704],
  [131,273,290,196,772,168,328,112,656],
  [35,321,770,268,548,648,592,400,224],
  [259,530,52,772,328,648,208,608,416],
  [521,22,546,580,152,296,336,224,896],
  [515,26,44,580,392,208,784,352,672],
  [19,545,642,164,324,104,776,592,400],
  [515,26,44,196,776,336,656,608,416],
  [19,193,770,44,580,648,560,336,416],
  [259,578,524,52,392,208,784,352,672],
  [35,193,770,268,580,648,560,336,416],
  [259,545,578,100,388,168,776,336,656],
  [7,521,274,578,76,164,152,112,800],
  [273,518,290,388,536,104,208,672,832],
  [385,42,146,164,324,200,776,304,592],
  [131,769,50,164,324,296,200,592,400],
  [259,14,532,104,392,176,336,800,704],
  [19,517,578,100,168,776,304,656,448],
  [35,261,770,524,200,336,656,608,416],
  [259,517,98,324,168,776,560,400,704],
  [131,261,522,580,392,208,784,352,672],
  [259,97,546,164,772,328,648,592,400],
  [769,146,546,276,100,536,328,416,704],
  [769,262,82,548,536,168,400,352,704],
  [273,518,98,388,536,296,208,672,832],
  [11,529,290,100,388,280,200,176,832],
  [13,262,50,196,168,776,592,400,352],
  [261,26,546,76,644,168,592,400,352],
  [261,26,322,148,100,552,200,304,896],
  [193,26,546,76,644,168,592,400,352],
  [49,577,82,546,148,772,296,648,448],
  [273,530,98,292,644,552,392,208,832],
  [11,49,82,164,772,328,648,400,608],
  [13,22,98,388,536,168,336,800,704],
  [521,26,642,52,580,328,400,224,800],
  [19,545,578,52,644,200,776,400,352],
  [273,98,642,532,292,552,392,208,832],
  [19,97,386,148,292,168,328,784,704],
  [25,138,290,164,324,776,112,400,704],
  [11,529,98,148,772,168,328,304,704],
  [13,50,578,532,388,168,328,208,800],
  [7,522,148,100,88,296,784,672,448],
  [19,97,642,148,548,296,584,784,448],
  [25,74,546,164,772,648,304,592,448]]

private def reps9p5 : List (List ℕ) := [
  [521,82,162,28,548,392,784,352,704],
  [265,14,530,292,200,112,400,672,832],
  [35,261,770,580,552,392,336,656,224],
  [25,42,578,548,196,776,336,656,416],
  [265,530,524,292,200,112,400,672,832],
  [273,98,770,532,324,552,392,176,704],
  [769,50,322,532,388,296,584,208,672],
  [769,262,50,580,536,392,208,352,672],
  [517,74,50,140,276,776,208,352,672],
  [19,37,578,532,200,776,400,352,672],
  [25,522,98,164,580,392,336,656,800],
  [521,50,642,84,548,296,200,400,832],
  [385,74,50,140,276,776,208,352,672],
  [35,193,530,28,580,776,400,352,672],
  [529,161,98,386,148,292,280,200,832],
  [769,22,290,580,552,392,336,656,224],
  [261,522,50,76,644,152,336,608,416],
  [35,321,770,268,580,648,560,400,224],
  [19,193,578,44,532,776,400,352,672],
  [11,530,52,580,200,776,400,352,672],
  [259,522,148,100,88,296,784,672,448],
  [35,265,770,532,196,584,400,352,672],
  [19,193,578,44,644,776,560,400,352],
  [25,98,386,140,292,328,208,784,672],
  [25,98,386,140,292,776,176,336,704],
  [517,266,84,292,152,104,784,672,448],
  [161,262,578,644,552,392,208,784,352],
  [49,262,578,644,536,328,400,224,800],
  [259,578,52,644,536,328,400,224,800],
  [261,522,532,104,392,176,336,800,704],
  [161,262,546,644,200,776,592,400,352],
  [385,522,146,164,324,296,200,112,784],
  [265,770,52,580,536,200,400,352,672],
  [11,290,268,532,200,112,400,672,832],
  [529,161,134,266,292,200,112,400,832],
  [515,145,386,276,196,168,328,112,800],
  [35,577,770,268,196,648,560,336,416],
  [25,38,578,644,552,328,208,784,416],
  [259,642,52,580,536,328,400,224,800],
  [11,578,52,644,536,392,336,224,800],
  [259,578,52,772,536,392,208,352,672],
  [273,38,530,772,328,648,208,608,416],
  [19,97,386,140,772,296,176,336,704],
  [193,70,386,524,88,168,304,656,608],
  [133,146,290,276,100,88,168,776,448],
  [25,98,386,140,292,328,176,784,704],
  [137,386,268,532,104,176,336,800,704],
  [193,82,770,148,324,104,392,304,672],
  [73,386,148,324,280,168,112,800,704],
  [521,386,276,164,152,328,112,800,704],
  [67,386,276,164,152,328,112,800,704],
  [25,134,770,292,104,392,176,336,704]]

private def reps9p6 : List (List ℕ) := [
  [11,386,148,292,168,328,112,784,704],
  [259,44,84,644,152,328,784,608,416],
  [133,50,386,76,276,168,776,208,352],
  [70,642,44,148,584,392,560,336,224],
  [22,42,578,292,196,152,328,784,672],
  [134,266,100,772,56,200,336,656,416],
  [14,50,578,148,324,296,200,784,672],
  [518,266,84,292,152,104,784,672,448],
  [38,194,140,84,56,584,400,352,672],
  [386,28,164,324,200,776,304,656,608],
  [11,49,82,164,772,280,648,608,448],
  [11,49,194,532,292,88,392,672,832],
  [41,81,26,322,140,548,784,416,704],
  [515,49,274,532,196,104,648,416,832],
  [73,161,26,322,52,644,392,592,800],
  [11,49,82,140,772,296,656,608,448],
  [19,517,546,84,168,776,400,352,704],
  [19,545,642,292,196,536,104,400,832],
  [37,73,22,162,196,536,296,400,832],
  [517,25,82,162,268,196,552,400,352],
  [7,521,82,276,100,152,296,672,448],
  [131,49,290,196,772,168,328,592,400],
  [25,161,42,82,324,644,584,400,800],
  [515,261,266,100,648,176,592,800,448],
  [19,517,642,100,168,328,592,400,800],
  [515,49,98,148,324,536,392,800,704],
  [19,161,642,524,100,328,592,400,800],
  [19,517,98,148,296,584,784,672,448],
  [25,769,82,162,268,196,552,400,352],
  [529,161,134,266,324,200,112,400,800],
  [515,265,386,44,84,200,176,784,352],
  [19,161,642,100,772,552,328,592,400],
  [521,42,642,84,772,152,304,608,448],
  [19,577,770,532,164,104,648,304,448],
  [19,97,642,148,772,296,584,560,448],
  [25,42,530,196,772,584,400,352,672],
  [515,21,42,196,776,336,656,608,416],
  [19,517,578,100,152,296,784,672,448],
  [521,50,194,28,772,328,656,608,416],
  [19,517,770,100,168,584,304,656,448],
  [259,518,324,56,648,208,784,608,416],
  [19,193,578,44,644,776,560,336,416],
  [35,641,770,268,196,584,560,336,416],
  [13,146,98,52,772,280,584,672,448],
  [515,49,162,84,772,328,648,400,608],
  [41,321,74,274,268,148,560,224,896],
  [35,261,578,548,200,776,336,656,416],
  [11,49,82,164,772,296,584,656,448],
  [259,25,82,164,772,552,200,400,352],
  [19,289,642,524,100,200,560,400,832],
  [517,25,74,386,148,292,552,336,224],
  [131,529,770,100,388,168,328,304,208]]

private def reps9p7 : List (List ℕ) := [
  [11,529,770,100,388,168,328,304,208],
  [13,50,770,164,324,296,200,592,400],
  [19,545,578,84,164,296,648,784,448],
  [7,81,530,548,168,776,400,352,704],
  [11,81,162,532,292,280,200,608,896],
  [19,577,642,84,292,168,776,560,448],
  [11,578,52,644,536,328,400,224,800],
  [529,98,386,148,772,168,328,304,704],
  [81,769,26,322,44,388,200,304,672],
  [11,49,82,140,292,584,784,672,448],
  [515,49,98,148,580,280,648,800,448],
  [7,521,50,140,292,328,592,400,224],
  [259,13,546,276,196,104,648,176,592],
  [19,289,546,84,644,168,584,784,448],
  [67,265,386,84,164,56,200,656,608],
  [259,133,50,578,84,548,536,104,392],
  [273,518,98,292,536,392,208,672,832],
  [13,22,98,388,168,776,560,336,704],
  [521,26,578,52,644,328,400,224,800],
  [49,769,82,546,148,580,296,648,448],
  [259,97,578,164,772,552,392,336,656],
  [261,14,274,548,104,648,176,592,448],
  [521,74,530,52,644,296,400,224,832],
  [13,22,98,164,280,648,592,800,448],
  [7,26,44,580,392,208,784,352,672],
  [35,321,770,548,196,296,648,592,400],
  [265,262,26,548,200,112,656,416,832],
  [41,273,74,386,148,324,776,560,224],
  [49,193,146,578,532,292,552,328,896],
  [521,26,98,140,772,304,592,672,448],
  [19,133,386,276,168,328,112,800,704],
  [259,14,276,104,648,176,592,800,448],
  [521,42,770,84,644,152,304,608,448],
  [273,98,770,532,388,552,328,176,704],
  [67,385,138,84,164,56,328,656,608],
  [769,262,530,580,56,392,208,352,672],
  [515,50,76,644,152,296,784,608,448],
  [35,261,770,580,552,200,336,656,416],
  [521,50,194,268,532,104,400,672,832],
  [259,517,546,324,104,392,176,784,704],
  [69,137,98,770,388,328,304,208,672],
  [385,266,642,44,84,200,176,784,352],
  [19,545,578,52,644,200,776,336,416],
  [25,38,522,580,392,208,784,352,672],
  [19,289,546,532,196,104,648,400,832],
  [273,262,530,548,104,648,208,416,832],
  [273,38,578,772,536,392,208,352,672],
  [11,262,532,104,392,176,336,800,704],
  [259,73,194,84,164,56,392,656,608],
  [259,134,52,580,88,552,392,656,224],
  [131,769,290,52,324,88,168,400,704],
  [11,529,290,100,388,280,168,208,832]]

private def reps9p8 : List (List ℕ) := [
  [25,74,546,164,772,648,592,400,352],
  [273,98,642,148,772,296,584,560,448],
  [273,518,98,292,152,776,592,672,448],
  [273,530,98,148,772,296,584,672,448],
  [131,14,530,100,388,56,584,208,672],
  [13,262,532,104,392,176,336,800,704],
  [133,386,268,56,584,208,784,352,672],
  [67,386,28,548,196,104,648,176,592],
  [7,521,274,578,140,84,104,176,800],
  [7,521,274,578,76,148,168,112,800],
  [35,13,578,386,532,100,280,168,208],
  [73,145,26,290,268,100,784,672,448],
  [13,262,50,164,200,776,592,400,352],
  [261,522,274,84,164,152,104,800,448],
  [529,161,98,386,148,324,280,200,800],
  [521,42,530,84,644,392,304,224,832],
  [259,577,642,100,388,168,776,560,336],
  [261,26,770,84,164,552,200,400,352],
  [261,26,322,84,164,552,200,304,896],
  [273,146,546,100,772,536,328,416,704],
  [25,74,546,532,164,776,400,352,704],
  [193,522,50,76,644,152,336,608,416],
  [273,50,578,532,388,328,648,224,800],
  [131,769,274,148,324,296,200,112,672],
  [273,50,770,548,324,584,392,656,224],
  [769,50,322,532,292,584,392,208,672],
  [769,262,50,532,328,648,208,608,416],
  [259,26,98,44,148,772,200,336,416],
  [385,134,546,772,296,584,336,656,224],
  [193,82,290,148,324,104,392,784,672],
  [545,321,50,194,84,164,152,104,896],
  [133,138,274,100,772,56,328,208,416],
  [769,50,386,532,324,296,584,208,672],
  [14,50,322,84,164,552,392,784,704],
  [14,530,52,580,200,776,400,352,672],
  [262,642,52,196,88,168,776,400,352],
  [193,82,770,100,388,168,328,304,656],
  [161,290,578,548,388,200,776,336,656],
  [193,138,274,100,388,88,296,176,832],
  [265,770,532,292,88,648,176,608,448],
  [69,522,194,52,388,88,168,656,608],
  [70,642,140,548,56,328,592,400,224],
  [522,386,276,164,152,328,112,800,704],
  [49,22,42,578,76,548,536,336,224]]

private def reps9 := reps9p0 ++ reps9p1 ++ reps9p2 ++ reps9p3 ++ reps9p4 ++ reps9p5 ++ reps9p6 ++ reps9p7 ++ reps9p8

private def reps10p0 : List (List ℕ) := [
  [7,41,529,522,82,292,644,328,400,224],
  [517,265,262,530,100,56,200,400,672,832],
  [7,521,50,642,84,548,280,200,416,832],
  [7,521,26,98,148,772,296,592,672,448],
  [7,521,50,194,268,532,104,400,672,832],
  [7,521,161,530,98,28,324,296,400,704],
  [137,273,146,546,524,324,296,592,224,896],
  [7,521,26,98,532,164,392,336,800,704],
  [13,273,262,546,644,536,104,208,416,832],
  [13,273,518,290,388,88,552,656,224,832],
  [7,521,50,642,84,772,152,296,608,448],
  [7,521,26,98,164,772,392,560,336,704],
  [259,13,530,52,580,328,648,400,224,800],
  [13,273,290,578,84,548,168,776,656,448],
  [13,273,290,578,164,772,328,648,560,208],
  [261,545,522,274,76,148,296,592,224,896],
  [261,529,522,290,28,100,200,400,672,832],
  [13,273,290,578,548,196,536,328,176,896],
  [69,273,134,74,772,152,296,112,672,448],
  [7,521,26,98,164,580,392,336,656,800],
  [13,273,262,546,580,200,776,112,656,416],
  [259,641,42,146,140,84,772,328,304,224],
  [25,385,138,546,324,644,776,304,592,224],
  [137,289,530,386,196,772,56,584,336,672],
  [7,521,49,74,146,276,644,296,608,448],
  [7,521,26,98,148,548,328,784,416,704],
  [13,273,262,530,580,104,648,176,800,448],
  [7,521,50,642,84,548,296,200,400,832],
  [7,521,146,98,28,548,328,784,416,704],
  [7,521,49,74,146,276,580,296,672,448],
  [7,521,26,98,532,164,328,400,800,704],
  [13,273,262,546,644,536,200,112,416,832],
  [13,273,518,290,388,88,648,560,224,832],
  [515,261,26,322,148,100,552,200,304,896],
  [7,521,26,98,164,772,328,560,400,704],
  [259,13,530,100,644,584,392,176,336,800],
  [21,41,262,578,644,200,776,560,400,352],
  [21,41,262,578,548,200,776,336,656,416],
  [13,273,518,290,196,536,392,112,672,832],
  [7,521,82,162,276,548,296,200,656,832],
  [13,273,530,290,84,644,552,392,224,832],
  [7,521,82,770,276,100,152,296,672,448],
  [11,21,38,578,644,552,328,208,784,416],
  [261,49,14,770,580,536,200,400,352,672],
  [7,265,770,52,580,536,200,400,352,672],
  [261,521,274,546,76,148,296,592,224,896],
  [7,521,50,770,84,644,152,296,608,448],
  [515,133,162,322,28,292,200,776,112,400],
  [13,273,290,578,84,644,168,776,560,448],
  [7,521,50,578,548,196,152,296,336,896],
  [21,265,518,42,324,648,208,784,608,416],
  [69,273,134,74,772,56,392,208,352,672],
  [13,273,518,290,100,536,392,208,672,832],
  [7,521,50,578,196,772,152,296,336,672],
  [7,521,50,194,276,548,104,392,656,832],
  [769,14,146,290,532,100,280,584,672,448],
  [13,273,290,578,532,164,552,328,208,896],
  [137,577,266,162,276,644,536,112,800,448],
  [25,161,290,642,580,388,552,328,208,784],
  [25,385,522,162,324,644,296,208,784,608],
  [25,289,522,162,196,772,392,336,656,608],
  [131,265,530,524,292,200,112,400,672,832],
  [131,261,522,532,104,392,176,336,800,704],
  [259,13,530,100,644,280,584,176,800,448],
  [21,577,262,42,644,200,776,560,400,352]]

private def reps10p1 : List (List ℕ) := [
  [13,289,530,322,148,772,584,392,112,672],
  [133,577,146,290,276,100,88,168,776,448],
  [515,133,162,322,84,292,56,200,776,400],
  [21,41,262,578,644,200,776,560,336,416],
  [131,529,290,268,644,88,552,400,224,832],
  [25,289,522,194,164,772,392,336,656,608],
  [131,265,770,532,164,88,552,400,352,704],
  [13,273,518,266,100,648,176,592,800,448],
  [7,521,82,162,28,772,296,656,608,448],
  [131,265,530,524,292,200,176,336,608,896],
  [13,273,530,290,100,772,584,392,208,672],
  [19,13,38,578,644,552,328,208,784,416],
  [7,521,82,770,148,292,280,104,672,448],
  [385,518,138,268,52,584,208,784,352,672],
  [13,769,274,546,84,644,296,584,176,448],
  [25,161,266,642,196,772,584,560,400,352],
  [25,289,546,194,164,772,328,648,592,400],
  [131,265,770,524,148,104,304,592,672,448],
  [13,769,262,530,548,88,168,400,352,704],
  [13,289,22,770,580,552,392,336,656,224],
  [13,769,262,530,100,552,392,176,336,704],
  [13,769,274,546,84,292,584,392,656,224],
  [25,641,266,162,196,772,584,560,400,352],
  [13,769,530,290,148,100,280,584,672,448],
  [69,137,82,386,268,148,104,304,672,832],
  [13,289,22,770,580,328,648,560,400,224],
  [13,289,22,770,548,328,648,592,400,224],
  [11,145,770,292,644,584,392,560,336,224],
  [131,25,770,292,644,552,328,592,400,224],
  [7,521,386,276,164,152,328,112,800,704],
  [13,49,262,578,532,200,776,400,352,672],
  [261,137,70,146,164,280,584,112,800,448],
  [7,521,26,98,532,388,168,336,800,704],
  [13,273,518,290,388,536,104,208,672,832],
  [7,521,49,74,146,292,644,280,608,448],
  [261,521,530,290,28,100,200,400,672,832],
  [13,273,518,290,388,552,200,112,656,832],
  [13,273,290,578,532,196,552,328,176,896],
  [261,521,274,546,28,100,200,656,416,832],
  [7,521,26,98,548,388,200,304,656,832],
  [13,273,518,290,388,104,648,560,208,832],
  [25,385,162,578,292,644,552,328,208,784],
  [13,273,518,290,84,552,392,656,224,832],
  [385,134,522,532,324,280,168,112,800,704],
  [261,545,522,274,28,100,200,656,416,832],
  [137,577,274,162,268,644,536,112,800,448],
  [13,273,518,290,84,168,776,656,608,448],
  [385,134,522,52,772,280,200,592,352,672],
  [13,769,274,546,52,580,328,648,208,416],
  [25,161,290,642,196,772,552,328,592,400],
  [131,321,70,522,52,388,88,168,656,608],
  [131,265,522,276,644,104,176,592,800,448],
  [67,385,642,276,580,168,776,560,208,352],
  [67,37,50,642,148,324,88,552,392,224],
  [7,521,530,322,268,164,104,304,208,896],
  [7,521,266,82,52,772,168,400,352,704],
  [13,769,274,546,84,644,584,392,176,352],
  [265,145,522,162,276,644,104,592,800,448],
  [13,289,530,322,148,772,552,392,112,704],
  [13,273,518,290,100,152,776,592,672,448],
  [259,13,518,52,328,648,208,784,608,416],
  [25,385,522,162,292,644,328,208,784,608],
  [193,74,770,276,644,552,392,176,592,352],
  [25,193,266,546,164,772,648,592,400,352],
  [131,289,770,524,276,88,168,656,608,448]]

private def reps10p2 : List (List ℕ) := [
  [133,266,642,52,772,536,200,336,608,416],
  [25,321,38,770,524,196,296,592,400,672],
  [7,137,386,268,532,104,176,336,800,704],
  [25,289,162,578,196,772,552,392,336,656],
  [131,273,770,524,164,88,296,656,608,448],
  [133,138,770,276,548,536,328,112,416,704],
  [13,273,518,290,388,536,200,112,672,832],
  [7,521,49,74,146,292,580,280,672,448],
  [133,769,138,274,44,580,328,560,208,416],
  [7,521,82,770,148,292,280,168,608,448],
  [13,273,530,290,84,644,168,776,608,448],
  [133,262,522,580,56,392,208,784,352,672],
  [25,161,266,642,196,772,552,592,400,352],
  [265,145,522,386,164,772,88,560,352,704],
  [259,22,546,44,580,200,776,336,656,416],
  [25,641,266,162,196,772,552,592,400,352],
  [133,577,74,386,52,772,152,296,336,224],
  [131,265,530,292,644,88,552,400,224,832],
  [21,41,262,522,580,392,208,784,352,672],
  [69,137,146,290,164,772,280,584,112,448],
  [133,262,522,532,168,328,304,208,608,896],
  [25,161,266,546,196,772,648,592,400,352],
  [133,522,274,268,548,200,176,592,352,896],
  [133,577,146,290,76,276,168,776,112,448],
  [131,265,530,164,772,88,552,400,352,704],
  [259,13,530,52,580,200,776,400,352,672],
  [515,133,50,386,76,276,168,776,208,352],
  [67,641,262,84,164,152,104,776,304,448],
  [13,769,274,546,84,388,296,584,656,224],
  [131,261,50,770,76,148,296,648,336,224],
  [7,521,49,74,146,268,644,336,608,416],
  [13,273,262,546,532,104,648,208,416,832],
  [7,521,50,578,196,772,88,296,400,672],
  [13,273,530,290,100,644,552,392,208,832],
  [7,521,82,162,276,548,104,392,656,832],
  [259,137,134,50,76,772,296,336,656,224],
  [13,193,82,386,148,292,280,104,672,832],
  [7,521,82,386,276,164,56,328,800,704],
  [7,521,82,770,276,164,152,296,608,448],
  [131,261,50,770,84,164,280,104,648,448],
  [259,517,522,84,164,56,328,400,800,704],
  [13,289,530,322,52,772,584,392,208,672],
  [7,521,42,642,84,772,152,304,608,448],
  [13,321,50,578,196,772,280,552,656,416],
  [13,321,50,770,532,196,280,648,608,416],
  [13,321,50,770,532,196,296,648,400,608],
  [515,261,26,322,84,164,552,200,304,896],
  [7,145,522,386,164,324,280,200,112,800],
  [7,145,522,386,164,324,296,200,112,784],
  [259,22,546,76,644,168,776,592,400,352],
  [13,769,530,290,276,100,152,584,672,448],
  [7,521,26,642,52,580,328,400,224,800],
  [7,521,274,268,580,168,112,656,800,448],
  [259,13,530,100,772,552,392,176,336,704],
  [41,81,138,290,100,388,328,176,784,704],
  [21,577,262,42,644,200,776,560,336,416],
  [517,385,138,274,44,196,328,176,592,800],
  [13,273,518,290,196,552,392,112,656,832],
  [13,289,262,530,580,152,776,112,672,448],
  [7,521,50,322,84,388,280,168,800,704],
  [25,321,38,770,524,196,392,304,656,608],
  [13,769,262,530,100,152,552,336,416,704],
  [131,521,274,268,644,104,176,592,800,448],
  [131,265,70,42,52,772,200,336,656,416],
  [19,13,38,522,644,328,208,784,608,416]]

private def reps10p3 : List (List ℕ) := [
  [25,161,290,578,196,772,552,392,336,656],
  [133,262,522,532,168,328,112,400,800,704],
  [25,161,266,642,580,388,552,208,784,352],
  [133,769,266,146,44,580,200,560,336,416],
  [521,145,274,162,268,644,104,592,800,448],
  [25,161,266,642,548,388,584,208,784,352],
  [259,22,546,76,644,168,776,304,592,448],
  [13,385,146,770,52,580,296,200,336,672],
  [259,13,530,52,772,328,648,208,608,416],
  [25,321,38,770,524,196,392,304,592,672],
  [7,521,266,82,164,772,56,400,352,704],
  [137,273,522,386,164,772,88,560,352,704],
  [265,161,522,146,276,644,104,592,800,448],
  [13,289,530,322,84,772,552,392,176,704],
  [259,14,530,52,580,200,776,400,352,672],
  [131,13,262,532,104,392,176,336,800,704],
  [131,273,770,524,292,88,168,656,608,448],
  [7,521,42,770,84,644,152,304,608,448],
  [131,265,770,532,388,56,584,208,352,672],
  [13,769,262,530,52,328,648,208,608,416],
  [67,641,22,162,100,388,152,552,328,592],
  [131,265,70,50,44,772,200,336,656,416],
  [289,193,138,770,532,388,56,584,336,672],
  [13,769,262,530,548,88,392,176,352,704],
  [259,518,26,44,196,776,336,656,608,416],
  [133,321,74,386,28,100,296,176,784,704],
  [265,161,522,386,148,772,88,560,352,704],
  [137,273,266,642,164,772,584,560,208,352],
  [385,518,138,52,324,280,584,656,224,800],
  [193,518,266,84,388,152,104,304,672,832],
  [67,145,770,292,644,584,392,560,336,224],
  [385,518,42,146,164,324,200,776,304,592],
  [133,266,642,276,548,536,200,112,416,832],
  [133,266,642,524,324,56,208,784,608,416],
  [69,137,82,386,148,292,280,104,672,832],
  [385,14,642,276,548,200,776,176,592,352],
  [273,193,146,578,100,772,328,648,560,416],
  [133,266,530,276,548,104,648,208,416,832],
  [25,641,290,194,164,772,552,328,592,400],
  [145,577,14,386,276,196,168,328,112,800],
  [13,385,82,162,148,324,296,200,784,608],
  [131,265,770,276,644,168,584,560,208,352],
  [259,517,522,28,100,392,176,336,800,704],
  [131,289,770,28,548,328,648,592,400,224],
  [67,37,50,642,84,388,152,552,328,224],
  [97,134,290,52,324,88,168,776,400,704],
  [25,545,50,194,84,164,104,392,656,832],
  [131,261,522,644,56,328,208,784,608,416],
  [273,161,138,770,524,388,88,560,352,704],
  [145,97,274,578,196,772,328,648,560,416],
  [97,138,770,292,196,56,328,592,400,672],
  [69,138,770,276,164,88,296,656,608,448],
  [67,521,386,276,164,152,328,112,800,704],
  [133,266,642,532,324,56,584,400,224,800],
  [13,529,290,194,84,164,328,648,400,608],
  [259,74,642,28,548,196,168,592,400,352],
  [385,22,42,578,292,196,152,328,784,672],
  [261,193,70,386,524,88,168,304,656,608],
  [13,321,50,642,196,772,280,552,592,416],
  [13,273,290,578,100,644,152,776,560,448],
  [261,25,38,770,580,552,200,336,656,416],
  [259,26,546,76,532,164,776,400,352,704],
  [13,385,146,770,532,100,168,328,304,704],
  [385,134,770,28,548,296,584,336,656,224],
  [25,385,162,578,268,644,552,208,784,352]]

private def reps10p4 : List (List ℕ) := [
  [517,25,134,770,292,104,392,176,336,704],
  [13,529,162,322,100,388,152,776,304,704],
  [7,522,386,276,164,152,328,112,800,704],
  [69,138,770,148,292,280,584,112,672,448],
  [69,138,770,52,388,280,584,208,352,672],
  [25,385,138,770,292,644,584,560,336,224],
  [193,266,578,324,644,152,552,112,784,416],
  [21,521,98,386,140,772,296,176,336,704],
  [515,138,274,76,52,388,776,208,352,672],
  [385,14,50,578,148,324,296,200,784,672],
  [517,25,290,194,76,164,392,336,656,608],
  [259,74,642,524,52,196,152,336,608,416],
  [131,289,770,28,644,552,328,592,400,224],
  [517,193,74,386,148,292,280,168,112,832],
  [131,289,770,28,580,552,392,336,656,224],
  [517,74,386,148,324,280,168,112,800,704],
  [69,522,386,276,164,152,328,112,800,704],
  [545,321,74,146,292,196,280,168,112,896],
  [73,146,770,324,644,552,392,304,592,224],
  [97,290,642,44,84,388,280,200,176,832],
  [67,386,524,276,164,152,328,112,800,704],
  [273,38,530,322,268,84,56,584,224,800],
  [82,162,28,548,196,104,392,304,656,832],
  [74,274,162,140,84,292,776,656,608,448],
  [70,138,290,276,164,88,776,656,608,448],
  [38,194,770,140,84,56,584,400,352,672],
  [7,521,26,98,140,772,304,592,672,448],
  [259,13,518,292,88,648,176,784,608,448],
  [13,273,290,578,532,100,152,776,672,448],
  [7,521,42,578,84,644,280,176,800,448],
  [7,521,26,578,52,644,328,400,224,800],
  [13,273,530,290,196,772,584,392,112,672],
  [19,13,321,38,74,148,776,560,416,704],
  [67,641,530,162,44,84,388,152,328,608],
  [13,273,290,578,148,548,536,328,224,896],
  [13,577,262,50,532,200,776,400,352,672],
  [13,321,50,770,532,196,296,584,400,672],
  [133,265,70,146,276,168,584,112,800,448],
  [133,577,138,274,100,772,88,296,176,448],
  [7,145,522,386,276,196,168,328,112,800],
  [517,265,262,530,44,200,112,400,672,832],
  [7,521,26,546,100,644,392,304,208,832],
  [25,769,266,162,548,196,648,592,400,352],
  [137,273,162,578,268,644,536,112,800,448],
  [259,517,522,52,388,88,296,656,224,832],
  [133,577,138,274,100,772,56,328,208,416],
  [517,321,74,146,292,196,280,168,112,896],
  [25,193,162,770,292,644,552,328,592,400],
  [7,265,770,532,292,88,648,176,608,448],
  [13,769,262,530,548,104,392,176,336,704],
  [133,262,642,524,56,328,208,784,608,416],
  [261,25,38,770,524,200,336,656,608,416],
  [21,577,262,42,548,200,776,336,656,416],
  [145,577,14,386,164,324,296,200,112,784],
  [13,769,530,290,276,196,584,392,112,672],
  [259,137,134,42,84,772,328,304,656,224],
  [13,273,290,578,148,772,328,648,560,224],
  [515,133,146,290,76,772,56,392,336,224],
  [545,321,14,50,194,84,164,152,104,896],
  [7,521,530,322,268,100,168,304,208,896],
  [7,521,266,50,84,772,168,400,352,704],
  [259,69,522,194,52,388,88,168,656,608],
  [273,161,22,42,578,76,548,536,112,448],
  [73,145,70,386,292,644,280,168,112,832],
  [35,321,518,194,44,84,280,584,560,416]]

private def reps10p5 : List (List ℕ) := [
  [35,321,194,44,84,644,152,584,560,416],
  [385,134,770,268,532,56,584,208,352,672],
  [49,385,22,42,578,76,548,536,336,224],
  [25,97,82,386,164,324,552,200,304,656],
  [7,521,385,274,578,140,84,104,176,800],
  [7,521,385,274,578,76,148,168,112,800],
  [25,193,74,50,44,148,648,336,608,416]]

private def reps10 := reps10p0 ++ reps10p1 ++ reps10p2 ++ reps10p3 ++ reps10p4 ++ reps10p5

private def paths1p0 : List ℕ := [
  987654321000098675432100009865743210000986547321000098654372100009865432710000986543217000098654321070009687543210000968574321000096854732100009685437210000968543271000096854321700009685432107000965874321000096584732100009658437210000965843271000096584321700009658432107000965487321000096548372100009654832710000965483217000096548321070009654387210000965438271000096543821700009654382107000965432871000096543281700009654328107000965432187000096543218070009654321087000698754321000069857432100006985473210000698543721000069854327100006985432170000698543210700069587432100006958473210000695843721000069584327100006958432170000695843210700069548732100006954837210000695483271000069548321700006954832107000695438721000069543827100006954382170000695438210700069543287100006954328170000695432810700069543218700006954321807000695432108700065987432100006598473210000659843721000065984327100006598432170000659843210700065948732100006594837210000659483271000065948321700006594832107000659438721000065943827100006594382170000659438210700065943287100006594328170000659432810700065943218700006594321807000659432108700065498732100006549837210000654983271000065498321700006549832107000654938721000065493827100006549382170000654938210700065493287100006549328170000654932810700065493218700006549321807000654932108700065439872100006543982710000654398217000065439821070006543928710000654392817000065439281070006543921870000654392180700065439210870006543298710000654329817000065432981070006543291870000654329180700065432910870006543219870000654321980700065432190870006543210987]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check1p0 : audit reps0p0 paths1p0 (steps 3 reps1) := by
  decide +kernel

private def paths1 := paths1p0
private theorem check1 : audit reps0 paths1 (steps 3 reps1) :=
  check1p0

private def paths2p0 : List ℕ := [
  189765432100018976453210001897643521000189764325100018976432150001897643210500189746532100018974635210001897463251000189746321500018974632105001897436521000189743625100018974362150001897436210500189743265100018974326150001897432610500189743216500018974321605001897432106500198765432100019876453210001987643521000198764325100019876432150001987643210500198746532100019874635210001987463251000198746321500019874632105001987436521000198743625100019874362150001987436210500198743265100019874326150001987432610500198743216500019874321605001987432106500197865432100019786453210001978643521000197864325100019786432150001978643210500197846532100019784635210001978463251000197846321500019784632105001978436521000197843625100019784362150001978436210500197843265100019784326150001978432610500197843216500019784321605001978432106500098765432100009876534210000987653241000098765321400009876532104000987635421000098763524100009876352140000987635210400098763254100009876325140000987632510400098763215400009876321504000987632105400098736542100009873652410000987365214000098736521040009873625410000987362514000098736251040009873621540000987362150400098736210540009873265410000987326514000098732651040009873261540000987326150400098732610540009873216540000987321650400098732160540009873210654]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check2p0 : audit reps1p0 paths2p0 (steps 3 reps2) := by
  decide +kernel

private def paths2 := paths2p0
private theorem check2 : audit reps1 paths2 (steps 3 reps2) :=
  check2p0

private def paths3p0 : List ℕ := [
  29658437210002965843271000296584321700029658432107002965483721000296548327100029654832170002965483210700296543872100029654382710002965438217000296543821070018974326510001897432615000189743261050018974321650001897432160500189743210650026958437210002695843271000269584321700026958432107002695483721000269548327100026954832170002695483210700269543872100026954382710002695438217000269543821070019874326510001987432615000198743261050019874321650001987432160500198743210650026598437210002659843271000265984321700026598432107002659483721000265948327100026594832170002659483210700265943872100026594382710002659438217000265943821070019784326510001978432615000197843261050019784321650001978432160500197843210650014328976510001432897615000143289761050014328971650001432897160500143289710650014329876510001432987615000143298761050014329871650001432987160500143298710650014329786510001432978615000143297861050014329781650001432978160500143297810650008769543210000876954320100087695430210008769540321,
  357968432100035796834210003579683241000357968321400035796832104003678954321000367895342100036789532410003678953214000367895321040028976543210002897654231000289765421300028976542103002897652431000289765241300028976524103002897652143000289765214030028976521043004876954321000487695423100048769542130004876954210300487695243100048769524130004876952410300487695214300048769521403004876952104300397568432100039756834210003975683241000397568321400039756832104003876954321000387695342100038769532410003876953214000387695321040027986543210002798654231000279865421300027986542103002798652431000279865241300027986524103002798652143000279865214030027986521043002695874321000269587423100026958742130002695874210300269587243100026958724130002695872410300269587214300026958721403002695872104300269578432100026957842310002695784213000269578421030026957824310002695782413000269578241030026957821430002695782140300269578210430019876543210001987654312000198765431020019876541320001987654130200198765410320019876514320001987651430200198765140320019876510432]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check3p0 : audit reps2p0 paths3p0 (steps 3 reps3) := by
  decide +kernel

private def paths3 := paths3p0
private theorem check3 : audit reps2 paths3 (steps 3 reps3) :=
  check3p0

private def paths4p0 : List ℕ := [
  1986543721000198654327100019865432170000896543210700196854372100019685432710001968543217000086954321070019658437210001965843271000196584321700008659432107000921065843700092106548370009210654387001486593721000148659327100014865932170000496583210700169435872100016943582710001694358217000049653821070002965108437000296510483700029651043870014685937210001468593271000146859321700004695832107001649358721000164935827100016493582170000469538210700026951084370002695104837000269510438700146589372100014658932710001465893217000046598321070016439587210001643958271000164395821700004659382107000265910843700026591048370002659104387000621095843700062109548370006210954387000621059843700062105948370006210594387,
  58697453210005869743521000586974325100045796832140004579683210400586947532100058694735210005869473251000467895321400046789532104003879436215000387943621050038794326150003879432610500387943216500038794321605000897652104300798543721600079854372106007985432716000798543271060079854321760007985432170600687695210430059687453210005968743521000596874325100049756832140004975683210400596847532100059684735210005968473251000487695321400048769532104003978436215000397843621050039784326150003978432610500397843216500039784321605000798652104300347389621500034738962105003473892615000347389261050034738921650003473892160500069587210430034739862150003473986210500347398261500034739826105003473982165000347398216050006957821043002975436821000297543862100029754382610,
  1087932645100108793264150010879326410501087932465100108793246150010879324610500787695214300078769521403007876952104301078964325100107896432150010789643210501078946325100107894632150010789463210500778621954300077862195403007786219504300969758432100096975834210005857693241000585769321400058576932104009697854321000969785342100058579632410005857963214000585796321040055873269410005587326914000558732691040055873296410005587329614000558732961040018976543210001897654320100189765430210087685943210008768594312000876859431020087685934210008768593412000876859341020038796543210003879654320100387965430210087689543210008768954312000876895431020087689534210008768953412000876895341020038795643210003879564320100387956430210037894365210003789436520100378943650210037894356210003789435620100378943560210009876543210,
  1279865432100094976583210009497658231000949765821300094976582103011495768321001149576823100114957682130011495768210300998657432100099865742310009986574213000998657421030055986743210005598674312000559867431020055986741320005598674130200559867410320119456783210011945678231001194567821300119456782103009896754321000989675423100098967542130009896754210300595876432100059587643120005958764310200595876413200059587641302005958764103201198765432100119876542310011987654213001198765421030105987643210010598764312001059876431020105987641320010598764130201059876410320104978653210010497865312001049786531020104978651320010497865130201049786510320109476853210010947685312001094768531020109476851320010947685130201094768510320054968753210005496875312000549687531020054968751320005496875130200549687510320049876543210004987654320100498765430210049876540321,
  11657984321001165798342100106789532410010678953214001067895321040116975843210011697583421001069875324100106987532140010698753210401073829654100107382965140010738296510401073829564100107382956140010738295610400779856432100077985643201007798564302101196785432100119678534210010578963241001057896321400105789632104010378926541001037892651400103789265104010378925641001037892561400103789256104007978654321000797865432010079786543021013876549321001387654932010138765493021011987654321001198765342100105987632410010598763214001059876321040103987265410010398726514001039872651040103987256410010398725614001039872561040079687543210007968754320100796875430210109382765410010938276514001093827651040109382756410010938275614001093827561040076985743210007698574320100769857430210074985376210007498537620100749853760210074985367210007498536720100749853670210069876543210]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check4p0 : audit reps3p0 paths4p0 (steps 3 reps4) := by
  decide +kernel

private def paths4 := paths4p0
private theorem check4 : audit reps3 paths4 (steps 3 reps4) :=
  check4p0

private def paths5p0 : List ℕ := [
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

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check5p0 : audit reps4p0 paths5p0 (steps 3 reps5) := by
  decide +kernel

private def paths5 := paths5p0
private theorem check5 : audit reps4 paths5 (steps 3 reps5) :=
  check5p0

private def paths6p0 : List ℕ := [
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
  69576932814006858746391020433857426910046586934172003948675329010615943687210044497658132005138597264100414975826130027497583620104139572816400043986752410037387654912006808473619520631985476320055087546931206429845376100462896437150028987463510204318752496300051985642703039087635924106329587436100551857643902064194835672000509584672130280847361592067985476320106119348627500489864732501044296785314004808463752910511895274630012974625138000419685742300270957382641]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check6p0 : audit reps5p0 paths6p0 (steps 3 reps6) := by
  decide +kernel

private def paths6p1 : List ℕ := [
  6487695324100648769532140058876954210305496754821030389876542301038987654203106598653742100579865472103047789462531004778946251300307895634102006987654130200698765410320645796832410064579683214005857968421030516785394210051678539412000778965341020276897451302027689745103205137586942100513758694120007586973410202748796513020274879651032054465798210303858679423010385867942031033957648310203297654321800329765432810,
  706985473210016947865321003059876423100305987642130030598764210307063789542100586389752410058638975214005863897521040586285793410058628579314005862857931040309284765310030928476513003092847651030703679854210058368795241005836879521400583687952104058268759341005826875931400582687593104030298746531003029874651300302987465103058238957641005823895761400582389576104058328597641005832859761400583285976104,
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

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check6p1 : audit reps5p1 paths6p1 (steps 3 reps6) := by
  decide +kernel

private def paths6 := paths6p0 ++ paths6p1
private theorem check6 : audit reps5 paths6 (steps 3 reps6) :=
  audit_append (check6p0) check6p1

private def pathsAp0 : List ℕ := [
  8906521437,
  153761429800015376142908,
  657136429080055724316980004560324198700352743619800025063412897,
  9457263098100945726309180085461238970008546123890700754163298700075416329807,
  12573164290801157243619800105634102987,
  18653142908701754736219800165463120987015452361789001445231678900134513207896,
  206537124908020157362490801935601249780191506324978,
  2153762419800215376241908,
  2292758043160223278540916,
  0,
  235943621870023594362180702329463518700232946351807,
  255473629081025547362901802454631298700245463129807,
  267854321906,
  0,
  272436518970027243651890702724365198700272436519807,
  29834692571002883459217600288345921706,
  0,
  3185437629100308542613907034845326197003475423169800337342190865032943651280703114573269800300456231987,
  38734592861003585342690710358534269017037734291865003773429186050369324658071036932465801703503546298710350354629817,
  4065374290810406537429018040257346908104025734690180394561329870039456132980703925163498700392516349807,
  448564273109042854713260904673459021680418541723609045845260317904575420613890440654721389043943712650804204573162890410451276389,
  4776531024890496943721508048594362017804706513724890492947361508048294635017804732570164890471250736489,
  50587239140605052387941060508572931046050978325410605039275810460509327851406,
  5467345921080536734291508055652139804705470534192680517934261508053702345916805407354912680519743216508053073249516805298321654070510932465178]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem checkAp0 : audit reps6p0 pathsAp0 (steps 4 repsA) := by
  decide +kernel

private def pathsAp1 : List ℕ := [
  56564392170805656439210780565943612708056594361207805616493257080561649325078056234695170805623469510780562946315708056294631507805613496527080561349652078,
  5827580439160579785403216,
  5995713642080628450913276061842693517006084059312760590571634298,
  665734621980065560312498706452763149080635061324978,
  718549231706068954376218006795436120870708349251760069734901268506815473629800670546312987,
  728572346190073856024139707375062143980720527364198,
  746537241980074653724190807425736419800742573641908,
  77547263098107754726309180765461238970076546123890707554163298700755416329807,
  7868095132470781805963247,
  796537124980079653712490807925731649800792573164908,
  806493521870080649352180708094653218700809465321807,
  81874316259008287342591060827843912560083647280915308180431652970827043915268081974361258008207345291860819043615287,
  8457392418600845739241806084583924176008458392417060849735421860084973542180608498354217600849835421706,
  85957346210808785723416900869561423087087952743618008685162403970850537641298,
  9257324619800915620314897090537162409808951602348970885106324897,
  9375463219800979546213708097845612307909684516230790969541263708095843091265709494362158700930456231897,
  98784691325009978459032160996849503127099864905132709880491653270980849613527,
  1065632701489105570312648910454873216091035476130289102517032648910151267034891005130762489,
  11274352918601078546132907111843529107611085423619701107452316980109743029186510894365218071070456123987,
  1158563472109119843659127011385476321091187435091268117743059126811685412603791167451206389115065342718911494376215081130457623189,
  1295463219870128456312980712754613290871264563120978125452763910812454273691801235416329087122451263970812154123697801204503129867,
  138547326981013745631298701365463219807135456123908713445631209871334537629180132452613908713154236198701304502139786,
  1485624731809147457613298014654762318091454576213089144547123680914345601328791424527163089141450612378914045317620891395402613789,
  151754832610915075360412891496531704289151258437610915045630712891490513764289]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem checkAp1 : audit reps6p1 pathsAp1 (steps 4 repsA) := by
  decide +kernel

private def pathsAp2 : List ℕ := [
  157854329107615385437629101528542613907156845326197015674523169801557342190865154943652180715315473269801520546231987,
  163754190326815985471326091627345902168158854172360916184526031791617452061389160943721650815905473162891580541276389,
  1655873291406164798352401616485739210461640985342716,
  168658437210916945902163781671563072489168154873260916745367021891663490651278,
  170754623198017595462137081758456123079174843165290717384516230791739541263708172843019256717194361258701700456321897,
  17694572360811769457236018177954613287017795461328071778541623970177854162390717604527639811760452763918,
  18145723690811814572369018180546213987018054621398071795426139870179542613980717854216398701785421639807,
  1867564329180184753462981018985436290171897453620918182643521987018869431287051878534129067187735412096818606543219871859324658710184035462891718393241587601820345218976,
  1909573246081190957324601819295621438701929562143807192852613497019285261349071918491532760191849153270619005372649811900537264918,
  19465437290811946543729018194254736908119425473690181933546219870193354621980719315426398701931542639807,
  1984572369810197456231987019745623198071965437629180196543762910819545263198701954526319807,
  19953291478601995329147806199532914876019953291487061999325417860199932541780619993254187601999325418706,
  20285471326092067345902168205834165927020185427631092008542713609204854160327920474510623892039437126508202045731628920104526713892000452176389,
  21765317240892164571263980215547326180921445712630892135473126809212456120387921154271368092104526013879209542173680920845206138792074501263879,
  22345362987102225346289071222534628901722145362908712214536290817220345620987122034562098172195342689071219534268901721845312987602184531298706,
  2366541320879235465231870923445376291802335347628109232453762018923134561297802304356218709229453612807922835461207892275342768109226453162807922543512687092243450218769,
  24465103428792434572361809242457231680924145613208792405438762109239543761208923845273618092374506123879,
  24665437128092466543712089245354726180924535472610892462547316809246254731608924515427638092451542763089,
  254546239871025354632980712535463298017252546239087125254623908172515462309871251546230981725054376910822505437691028249542639087124954263908172485423698071248542369801724754123987602475412398706,
  26275432190862597543269801257745326908125873452608912556453219780261643291870526073542180962606345120897256154362987025915346289072581354628097257143562098725605342689712550435127986,
  27084693257102698459312760268845923170626585621340972649534762180263851362409726784293517602667409123685265056123489726415374629802630516324897,
  27458496132702726853724109273675103248927270526314892717053126489274184695327027228573641092713857214609273185630427927118527346092730853614279273375016248927230562714892712051376489,
  275593824761027559382471602755938247106275893542761027589354271602758935427106,
  2826547321809277654327180928214572368092819435210768280943265187027994326517082789432651078277145372680927635426018792761452063879]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem checkAp2 : audit reps6p2 pathsAp2 (steps 4 repsA) := by
  decide +kernel

private def pathsAp3 : List ℕ := [
  288694352871028869435281702876943527108286693452071828669345201782846543128709284654312807928593452671082841453628709284145362807928393421576082839342157068,
  290693825410728959382416072895938241067290893652410728989354216072898935421067,
  296645371298029565437218092946453712089291645201387929614573629802952547361809294145736208929335472168092921456302879293154273680929204536128792911450263879,
  311645213087931054637281093094537269810308543726801930734572608193063456128970305453621870930453461280793033456120879302354162897030145326187093005431628079299345162087929854312687092973451027869,
  3146845932170314864521930731278413625903137841359206313874192356031557308291643148045129367312794163258031370415392863140845931276312084136529731307419253683120941635287,
  32684593217603218543769210320854362917031985436291073188542630197325743925861032474392186503237439218605316754213908632274391206853212547369810320154632987031915463298073171546239087318154623089731705426391873160541239786,
  330579381426032767439251083295743910268328683291540732760342951783308793541260327974365210832997435012683291743059268329074319526832898326514073279034562178,
  334643925871033464392581703336439257108332643925071833264392501783316543218709331654321807933494365287103349436528170333943652710833294365207183329436520178331354612870933135461280793312541638709331254163807933115423687093311542368079,
  341756130429833965473120983366541072398341265103479834094362150873390457132698338943276518033894327651083379432650187335354270619833634517026983351452076398,
  35079436251803507943625108349693452178034969345217083486943521087345754312609834464350127983472645103798347146520379834693452610873451453726098344034561279834393421650873429234051687,
  3557843259160352785436210935587423951603528753426109355672439158035367432915083546531298047351794532610835370324591683528043516279352703451268935197435621083520845361279353073429516835207354216893510954321678,
  3667459132068361854723691035985472360193658546132970358754623180936485461320793657541623980362754263180936475416230893567541326809363643902175836005473268193620546213879361154276398036015437628093591542763089358054261387935794321657083560543162879,
  3686743218905367573421869036775341289603677814325906369462981753036768134295073678613249057368682341795036769431285703694789216503367892314607536750312496873689532147680367964321875036798234167053690598216743367053142986736809342187653670941325876,
  3716743251908374783492561037487394251603706743215908375678923154037267349215083727639421058371793542106837471923456803736823914507370793142506837260923415783719734521608374179324586037097341256083738629314057372069324175837109532417683700913245768,
  3827546312098379635417289037963541728093786543172098376645320179838395432106873822564137098381924365178038192436517083809432651087379234571689037923457168093782534716098377235461079837703451627983761435026798,
  38658329641703865832964107384643925018738463429051873855389210476387985432107638698365214703869836521407384243569108738528351490763849436012587385238159407638493406215873840431965287,
  3895964321087394978432561039385693241703938569324107391958432167039195843216073889564321087393951823467039395182346073928479213065388450923168738929634510873919183425670391918342560738891634250873909783210465389490523168738939025416873884102935687,
  3964893210765398987432561039898743251603989874325106397985432176039798543217063979854321076397981342576039798134257063979813425076395348921076539731894257603973189425706397318942507639598432107653963984210765396289143076539629813407653959802314765]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem checkAp3 : audit reps6p3 pathsAp3 (steps 4 repsA) := by
  decide +kernel

private def pathsA := pathsAp0 ++ pathsAp1 ++ pathsAp2 ++ pathsAp3
private theorem checkA : audit reps6 pathsA (steps 4 repsA) :=
  audit_append (audit_append (audit_append (checkAp0) checkAp1) checkAp2) checkAp3

private def paths7p0 : List ℕ := [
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

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check7p0 : audit reps6p0 paths7p0 (steps 3 reps7) := by
  decide +kernel

private def paths7p1 : List ℕ := [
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

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check7p1 : audit reps6p1 paths7p1 (steps 3 reps7) := by
  decide +kernel

private def paths7p2 : List ℕ := [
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

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check7p2 : audit reps6p2 paths7p2 (steps 3 reps7) := by
  decide +kernel

private def paths7p3 : List ℕ := [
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

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check7p3 : audit reps6p3 paths7p3 (steps 3 reps7) := by
  decide +kernel

private def paths7 := paths7p0 ++ paths7p1 ++ paths7p2 ++ paths7p3
private theorem check7 : audit reps6 paths7 (steps 3 reps7) :=
  audit_append (audit_append (audit_append (check7p0) check7p1) check7p2) check7p3

private def paths8p0 : List ℕ := [
  1398623710450128615903724011895473621001095873241600097896123045008978321605400785914237600067892450613005953871426000496487120350038539174260002694837021500196237081540007923068154,
  193976548210022376581049201836798452100153975821460021289674531001619764832500210869475132014278643915002025874369010190967458123017079648325101806974851230171769843520016096784352101509572816430140768349512,
  3186537910240309720138456029895734261002895842713600278695170234003769241835002657824960130219683120754014952814736000068495270130259627031854024952478136002356348729010006920713845,
  309843657012019895437261001379635840120408694732510039689274315003876948531020378794236510036587243609103569387241500098659743201034784936215003396584732010327958436210,
  4697548321600459765832104044895427631003995873426100057698423150043679853201401586934721500088694572103032869012573400486593270140028609152734042674389501200087359416020419634178502,
  5298326417050188954376210040958473621002876938412500517684539102033879512603402587934516020507649823150038875963201404986493721500488547361902041875920361404796358270140069654387102,
  469682153740055867359402101789543762100117965382140044679835120402967948213050548547216390049975842610305386793415200279867541302037956487312003496547812030248673914520002986571403200797642853010479685372401,
  4598647210350529715023846035859743621001086974321500436897420135036867912504301685912437600017894520613050953817426005775482609130208597026143053954278316005657438609120237821695043,
  4786741059230437395846210043819475263002672648390150229674328150047067148592304343985762100435197482630026326847901504742780195630471270849563,
  261795483200205968241370002607283549102095643872100021674392580002067342985105119874365200021078253946051918357246000201759842360200962814735,
  55784523916002167594208310046710485923038197548263002737852940160094982517603021379524806103839578462100271758920436009092815674305726908743150042701849563,
  68971062834506785942713600666584379012065759241836006468935270140588693210745063754983261006275498312600616758912034060752914836002568594270130257629031845059852197346005876549831020017620913845,
  7997865412030689876105243078697582314007769732841500768459376210075756948213003776594812030748749326501005785931620407386794135200047869415032072954283760107187549261030708573941620069867453291001487512964030009785463210,
  869863724150085967482130503097821063540778965471203084689732415007787923651400839648237510082856739410208186579324100278976435210080845271639000375938162040249864723510002798463521006095821764030259875463210,
  8839765482100123876910542087376985421005949758213600581986754320073397548126005809685742310243785429160023987643521008809674581230870796584123074195483276007309578416230740945382671059095728163408097432186500240758249613,
  88987543162001397863520410867983256140031786534192009276958132040918697354210090785936241008986573491020399678245130063796843152003897864521300769753864210062895476130207598647351200619875642130,
  88986453271008898645327010858964257310085896425730109687946532100959758463210095975846320109497584362100949758436201093795843261009379584326010638954762310063895476230103798547362100379854736201,
  99986217304509887953016240978954736210095859743621008975863921400386897420135008879123604507385914237600587894520613082753896214002769483702150218619307245071954287316006957438609120589623807154,
  10198621537400988765394021100796584120308786945731200909548376210063865947213009385694712030838659327410028857942610308176483915200279678514032072846392750106795748261030709764832510066857463291000795724861030069865473210,
  1019875214630099987621504310289654712030847893625140078879526413009179486352100398759623140094856974120307485692374100108579236104059876912453000998672150430039684725103026876452391006595842761030649875364210,
  798956437210079895643720109797854632100979785463201102978543621010297854362011009874532610100987453260109696487532100929857643210092985764320101197583642100119758364201087985743261008798574326010299753862410029975386240107797548362100779754836201,
  104869524371010565423891070648963241705069867219305410429658173400813458279160061496817320510335482976100334689237015033286941073506116984023750699853760214064269380714505696501832740429650138724,
  11096853172041096984712305108698537120410786953721401027894326150083547983260110686597321400286589731204093785923614006056891273040627869231540009967812035405389637125400279785610243070986427153006687643590210418975206431,
  1117845392610048578632190411274583962100667385296104105485679130211437846921501138574629103048976831250406698760321541129385472610111935487621004823687591040481386795204066306789125410597658431020669258371604,
  124975482361012396758421031226974583102100869324715012154793826011208659372140119657948210311876489251300736579238104049785921364002787694320511178649725130116657394810207079538126400698654739021115975218364005896754820310419764138250,
  12876985421031076879432150120697538214012576584921030646987541032128296845710310727893461501279546872310126879465213008995468721031202795836140125256894710306728769315400382976841053067178639254003817964820530641897456032,
  123986423710512897624318051328964731250108796134285013165984732100679658273140119695827310411585693127401165869312704008986732105404995628713400716753981204070856391724013058437961021298693710254021987326105405889731260450068791320654,
  1249876325140112875649103214079658324101396957842013104896743150213865974821031378659472310136685947213001876893215400729567824310135584679312013486957214300509568731402082574863902113398754613200659658473201125695847302105979864351200098796543210,
  141675498321011978549231600648765904123006876209134514228690517341413759486210129167839024511938594271600644769508123125375924186004146893217051290673891245125175294386004116839247050061760298345,
  9357693428101205764983210133576392481014598765432011449548237610093167943825003317695483020330679453812120167489235004896548732010080675943812133167329845000817654983021439652438701,
  14997865421300689875643120136795348260110269753812041487649835210095675983214013465789213041218649237510065867934510211176583914200046978453120147765498213014675649812030078673915402047786491052311697643825100428764352910,
  15197865421301428765432910137795438260110769745812030907649835210150746983250104067598421301066578941203016867934510201587591236400217968542031060867394510210376598314200216874951032115867349510211597634825101056547238910,
  1527895643201106687943251006169785432011346974382510129697548320115239854672011062789346510061379845620112686937524101189653872140113875364290113427948365101293795846201,
  15597658421301549675841203052978501624315375843691201488549376210141865947213013385694712031277358926401050857931620411475863924100578567423910135835972640105375849261031308653729410056876453291001695721864030019865473210,
  15598643271501019765438102152978312046513989543726101097962583104156859764321014189576231400599658734201147985736214001596584732011438765190432111865279143000489726530411259762381540047879046125311689542176300018973546120,
  1549783241650099987543206115789645731021408694735210132769584210315096583742101446478351920062856947120304079683251400636789321540038896753204112089647251301176583791420048876453192014696832751401299785462130]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check8p0 : audit reps7p0 paths8p0 (steps 3 reps8) := by
  decide +kernel

private def paths8p1 : List ℕ := [
  15189637241501498953721406145873190526415697864325010189687324150097968742130508797823651401538769251403157978231564015297812063541319847236510112864791520310497183426500558637905142138984372651012897538162041109734821650052976580413212298321765040689835472601,
  15997643825101589672583104158698274130511069752481030928796432150078869243715007597586231400246579813204034895726314001456791823040328967012453071896273154005786795420310657962381540004789046125311598542176300589873546120,
  16597653821401649657482103110986742305116379684325101228967542301162769483521016165978421030877689231540121954682730107278459260311479785641320111854763920107169578430211607543962180054486317592014678954612300719568472301053596748203101597864352100089786543210,
  1697458936210147786549321014778654932011176874925310117687492530116898765432101689876543201167965387241016696548732101669654873201147368594721014736859472010344685923710034468592370103438652947100343865294701,
  17139768542100555867091324097467953821007127869341500579587643210147296548731007319763824500041968573420004098653724117109678451231700685973241097069758312417016589374201608643791520071076894351214709564781320730967328541,
  173879635241017387963524010757965843210075796584320114679653284101467965328401173497632581017349763258011728597364210075269583471007526958347011189874365210118987436520114646953827101464695382701,
  171987643152017398674125030469786542031164897543612015879864510321368796325401011689741250317465987432101567569832140148896475231007496748530120958975641320166874651930200596857430211219875364210005896745230111998764352100438976543210,
  17198765324101719876532401165896534712016589653471021757695834120175769583410209658693724101697468925310167876354921007696548731200769654873102134987564321013498756432010397895364210039789536420112097853462101209785346201,
  163786953412016378695341021695874963210136796548312013679654831020786987543210078698754320116348963571201634896357102172876954231017098547631201709854763102169985673421013639568471201363956847102044598764231004459876423010442978465310044297846530107839784562100783978456201,
  168876549132014989756134020798976153042163978546231007997836215401748796534201175985764213015698675241031708756924301017975824603117398674512300979876514302011986715403216298437652101619874653102159986372514015898756340211249854276310123987546320104698745362100459875634210,
  178978643512010996874510321597958462103104698754203113778963254010978796412503177765982340117665798321400448679341520076986475231008064578329010359875641320094895671340200365987430210729867354210050976845230106789764352100389876543210,
  1797896534201106796483251007568749321500617865943102180976432580117938956742011063968472510075387946215006148695731020943789426510032478953620109427849365100323785946201,
  863976548210180376581049208436798452101031865739240021198765432006019764832500210978564231014198643725002096874352100860967458123176089647325108406974851231761869743520060096784352110308563794210140968347521,
  85978532164003097865421301817864352901179897653214017787946352100926895712403150875936421007678693524100629768453201095786942513003568793215400098976542130093986473512003479648315200339875642130,
  8479584362101587958342160045795834102610979538241600997954832016179791024835608439854762101584985372160045498537102601329845170360685983240716013194852703606849382507161092935874160099394587201614298217046351794901278356,
  1519853724160079984327516017695874326010199687324150029968753120408896823741500779684571302181867921453017997812064531599548237610104985721630404696183427500558746532910178954283761010897548261031019623841750098874563291011098531764020529836472510,
  1739854372160152976358410217979648531021847845236901183768539241018297865243011348692437510146879432615012986935471020949638724510032964873510216668972534101436847253910,
  1755869743210133589672314014759673821400375697328140185986532714018198654371021849876432150175289647351015727965841031571769854203147197683254000828976451301331869273540008187946523003716792385400369687435120,
  16448965327101575798623104161486597231013848569273011142768453910073496857320107338965471200074869537102073298564173001649586217031823987652410164198563724017819675382041570976821354178069573281416116895732401380589623741073069587234101605968271430070685931742,
  17548976521301394896573102162387695421013148569730121709765482310017475869213012798754632100743978564120183965874123008998754632010103968574021175198675243013919856734021591967583042159069578314216227896543101310589673412017157689243007417958643200100695874321,
  1497986432150164796482351015579658231400787965834102012687534291014929846371501393968472510171396857214004449685721031643968427510155396852714007849685371021841876590432139296487351017129658731400442965874103184087569143202297643528100122873546910,
  168879253164014587563419201409784365210165978436251013298754631021719783426150154978352164009998756421301779648735210185864753912009297568134020199738256140088973825164001398574621301759743865210157985476320117397538261401529865742130,
  17168954327100955963872410147587492631017119845372600991976358402099079365481218686574392101823987652410095169837425000917693854021471789423650008296835470100906739845120080693857421,
  155689754312014849753862101415976483120155198745362004529786450310450798465231187769854321018687536491201839654871203148279583641001039768451021411796843520043297864513001017964853020431798465230,
  1855768432910185576843290116754869723101444875263910144487526390118527863459101852786345901188847965231018693765428101869376542801167246879531014438576249101443857624901,
  154789654321015478965432011336975483210133697548320115429864537101542986453701188869375421018398746532101839874653201035397584621003539758462011332795843610133279584360103527954863100352795486301,
  1783978542610108296875430110816978534021002876953140083367849251009529865731400829547683201049189764352004898765432101780795846213190965874213010007896513421899654372180150197548623008307648952131500794582631095089567134205498765243100490986745321,
  8529867451300853978651402176387954621002938796541200292867941503083298573641002829876453010281976834520051987654321008509678145231760895724631029089671543217618579624031899741526380083197856430208309578436210280968753412,
  869876543210086987654320101989765432100198976543201177869547312017786954731021917598634210096765984231009089647351200908964735102040897564321004089756432011508964375120150896437510210698754632101069875463201,
  15189756432101518975643201190768435291019076843529011918697534210096985764321017797586420311779758642013176976834512017697683451020849876543210084987654320101798637451200179863745102018987564321001898756432011379853476120137985347610210798754632101079875463201,
  86769583421008681937524600316985743201085819532746003082965473010863698574210085569823471008536928547100865197382460031498756320103060984537210305094863721085219358746003042956873011809874326510,
  165538769421009043976582101184986753120165516987423009041659782301652378964510132348796520113224786953010902379568410186897564312008993875462011181968573420113897564321016521967845301323096875241132206978534109021567984300899054876231,
  140938765412014093876541021406378954120140637895410219193654872101729865473210188986753421009193785461200919378546102126987654321012698765432011408196754320140819675430214071698543201407169854302191629458731009181597463200918159746302,
  192687539120416179548326011077964832150123796583120410879842136500987865390142192987356120416139584726011073968472150123396857120410039784261501222968317405132397841265009929786103541002974836150122196382740513219748326500991976820354108198247365009898635701421429872106543,
  1936784935120192876534902119086735214901639685732140151978326154016296583741201409857362410131967845210313797684253011249768435120171986745132009798675134021128576439021165985376241013896748531021549865741320102986571340212896857430211789863275410109987536240110198743562100999875463210,
  1967854392610138698754320119429654837101603576492180195734589162013553786924011475786942310138297853460119798765321401939876543201153378564921015327586943101969354876210138458796230113835789264011959845376120135967835420119479564382101609476531280147498675321014729687354101473768924510]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check8p1 : audit reps7p1 paths8p1 (steps 3 reps8) := by
  decide +kernel

private def paths8p2 : List ℕ := [
  200568473192012478956423011615879643210195387652491012149876352101415967843210200986471352012439856247010973978654210097279864531016127896345101998593764210131487596320113127859364011989768354120127987635420119597865423101212897653410095397865421009527986453101412697834510,
  1964967538210198398756421014842987653101965173864920162628795430116260854793211484196587320201897645321017092876543101962965783410156426879531015632678594101982985746310148329785641018698376542101709185476320196917834652016232897456011564169587320156316597842016230845976211483195678420,
  19756874392101636879543201196587496231020048752639101365987364201164698743251015569875324101979678345210163389745620114949876325101492978364510199876954231020187645329101709876543201196985672431020038576249101364978635201139498763251017159876324101392978364510171297836541016429783465101552978356410,
  12268795241301984653872910195657389241012559876341200735987461320116598724163020098542376101284987536120128297835164019296875432101223897251460198163578924008298765432100711879643520073297864315019515379842600712897465310125297836145013096873254101163978426150,
  19445693782101114578639120201526378491011259678412301144376598210111518679243020126745891301129587643210111157689342011498576321401124186792350201984756231011234786591201122968714530112147689532019487963541201119387654210114237568941011139678512401112968715340,
  1236298745310123617893542019839584726101195289764310119517983462012326897543101231687953420198938542761011925987463101191597843620123129784356012321798345602027659843210198195487623008929876543100891986753420119128796345008991687354201192178936450,
  1997918653420174892376541017487219456301999728654310174783194652017498137645201999328564710202987654321018798276543101996981735420174793285641019959813764201746932587410174753149682018769718354201993918567420174592367841017495136748201878917653420174971285463017447125896301745721498630,
  2149762108435213895473261021295874326102117698423150210679853201420986934712501299684571203208758019462320769483170252068619350724205674389501220496348517022038634975201,
  2229862173045221861530972422095874362102196785219043129879362105421887921360542047892031654217653827194021669481702352119538417260207861950723421595427831602036513874902,
  225397685421022758760913242134679582310215287693415022695876432102232965487310209397528146020728964735102070869437152225096784512321306975281342248659721430215086794351222309564781322090957218643,
  225689543721021258692743102251985432760222197635480222207963584122309768543210229978654132021216892734502199658274301228956374128020818647352902089684732510,
  220568397241022358749263102141896457302214089465371223098576432102294587629031220168937425023118693754022231879423650218196834570223108639745122180963847512,
  2076379524801207617259084320736792540812071672950483219098743165221929847361502071375928406219928437651020731752980462282378906541,
  2277854329160206674925083121039845762102161785290436231497251860320637945280612101948752630216375892401623109271568432262690874315,
  23576594382102336789431205061678493210520556893072142369584376210234875691420306117894236050642879431065235265498371023427596418032332784913605064087491326523298532760142052683970514,
  24696731582042456974583102244658973214024354793826012427548962130241657948210307568593271402095679128304240785931264002686574290312398753926140237657394810223887539216400649765832041237875129364000696745820312038764935120,
  2528563497102251698537210425075896321402497894236150106975836214021165893712042426847925130248568942710311987693215400439768421053247975386214021565849721032387964812530061896571204320797852601432048975426031,
  25797061238452567598432160032679841023524185924371600417692458013248759243186025568923407152547549863210218673890124525385291743602047629085413232754986103200686329170542046832910745,
  2609786542130257987564312024969753812042597469832501212675892314009465798312042438649237510125867943510223587592416300476978543120146865497312022375649812032588752914630206796482503123796743852012058674359201,
  2629864321750179978412036525179624813052468965427103261859764321025498576231402539658734102146975826314025896583741022087865190432235795382164004798726530412157962381540226867945203123789542176300069873546120,
  266865973214026297658421032149875342061265758436910225985693742102645746938120256865947120326376983251401418679321540043689753204124768947251302396974821530233698573204122398632751402188975462130,
  2606895372410268567210894321359687432102654867291350180976581043223648627913500229768510432252486297135026797684503212454983217560142987543621026008953721462611978643520261097864325121309687431252650876921543236087962154325208792615432450983217654,
  2636954873210240786492315023378659241032266854279013267375918260426339584762102102789461035240386942715023348695271032553879521604210178496203525518759236042269852476013,
  2428465937210264784392651024281563972402347854936201208896543270124294658732102689876543201264984376251024291567832402349854763201208496582370120839652847012082965348701,
  2739754281360272976248310527189547236102709587436210231679812034525886914372502188691547203143857410962304786497102352066948270135216861920753425596348157022697429863501,
  276987543162015298762150432746973481205275869473521027478956321402128759624130166845769120313487592641302208579361204253876921453023197682150432489674835102206987564321023596843751022079785462301,
  2809864327150276976521830422297832105642797859612403278896527140327795487326012239758632140209965874310225689571236400328976201543217875962143021687926105431259853271640041978436152024889532176402557984206531,
  28098745216302729786542031262897546310221479856321402817946523180230754863912018368457193022709768245130254786943152021097864521302599753864210256976485320122079648251302317985642130,
  22598674315201739876513402273978654203128289674351202518976451032275789536241027168974315202617569823104259894675231027796748531020948957641320220987561430221196857340122439857364210211897645230124198674352102108967543210,
  184487659102327438694752102493869524710270287596341013429658374102283764580921216198756432021609785463212329876432510274089645721324908965427132771865972340134095687341227708569273412700857936412,
  2746985473210272897251304615289172340562228913275046257894150273625139742851602140985472316152497132805627439587462102515947823160214295874031627239271580462794892763150184984376120522259317280462572914058736,
  260986437215027595847326012259684732150271978564120328295842376102789785346102262968523174017998762105431739648723150213975862140328096583721402499758361402246975831640221497682105432739634812750227875364291027696432817502218753462910,
  2829875326140278986743205128668549723102826957482013246897642350124568975420312856458792310284769482531024369748251301419875641320119968574230112569578420312837583264190224574926381007597854613202409685472301215695748203120989764352101299876543210,
  27998576431022369587643102275365798421021328769341502632897564130217945867320110628965471302171547836902219987654321028716584972302750659748213213087964315228706548792312841896573420106089567413228408956374212630895746132,
  27887965123042847954382601239876549312023887654931022159785312640203687549321014298762104532782796158304284295483760123937659481202383765948102241279583164004128967503412411795382640041089657234121527851396402033875946210,
  247729654831021670968435122718079652314283698542713024780956374120229876543201271547698321027124769385102473296584710216429867531021632986574102165096834712271307962581428319854726302474095673812]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check8p2 : audit reps7p2 paths8p2 (steps 3 reps8) := by
  decide +kernel

private def paths8p3 : List ℕ := [
  28778593642102867859362410266785946213025068794531022258975326140222798654213026897654318202879857634210286985763241026698576421302509876543102225597823614022269874521302253972856140222598476213022529735861402224985672130,
  272894635710226368934725100438795463102247879432651023397854361022907948653210289764982315028887465932012706849372510210865937401223187549632012189754836201,
  2769862154730221876539402125789763250412917948365210118864735912028986594712032777849326510211875942610320978594326102079768524031284784293651011997548361022388953742610064986574312025397534862012049864573210,
  29279645231802918965732410290896574213012697645381022128976345120219587643192022269875420312225897642031287976835421025096584721032123796845120219478653192024297853641202349765341820,
  280976352841028097635284012937948632510220765984321022076598432012236859437210223685943720128997583426102899758342601141965487231014196548723012549652834710254965283470123989532764102398953276401,
  294796854321029389567234102909875634120290987563410223068473529102306847352901266976843512026697684351022303487652910230348765290126497642538102649764253801,
  273498621537022728763594012271786395042240279583416002698756432102892985476310258179548326020629865734102060896537142273089625173429585973642102839763821540240097584361228908954671322580975438621,
  2969764853210293987645321029198754631202919875463102212697854321021269785432012255978632410225597863240122537986524102253798652401286976843512028697684351022124798563210212479856320124298764352102429876435201,
  29678965342101729765438210295976543281029597654328012617986435120261798643510221369874352102136987435201260589732641026058973264012603879526410260387952640126149687351202614968735102213497863521021349786352012859876354120285987635410224498764532102449876453201,
  244738594621024585973214601427286543901285718593642028570859362412447085946123245809732164529782674539102449385764210245359781246014252867349012452597183460142428637590124515972384601423286457901285918576342028590857632412449085764123245309781264524520971836452451097238645,
  30078543926102337896342015056638729510429848657913023012784639150288378569210423308693247152999876032154300935487621023343968702152332369807415299307689125429897658431020569287361504,
  30896758312043079674285103306769324815030554793826012476859372140240567948210328987593261400166579218304304875921364000287694320512396952837140303567394810213076538914200566854739021302864917352002378543629102559764028351,
  30957968432103085896314720240495682731030348569312702185869731204053476529813030238452796102184689371025020487621590300159783126040014798132065309097648312530809861342750530675928314302047583196224005962871343030586391724,
  3129683517204052978654031230686954721303119458732601270765982314003575698412033058469235701300756839410230497582416300029768453120254865497213013395648713023107583692410226856472391030396743852012998754369201,
  3159865372140312976548210327297852013643078965317204314753862149026378596321400508659742103133875923614031385473269012568769231540231698712035430087596124300028975610243303896427153029978643590212559875316420,
  315978342615004598754301623098695471203311865973241029058976321400107659842103316679832514031687692415300517856341920144685374912025696548713022549673821540210689573204123979843651202338975461230,
  3153976548210267276584039126337659842103133764819250020186574329030196582731400200856473921302976523814029895637248103150967458123311176498352031107468932512630756894123301078563249131308469715323020856237491,
  31667594382102996758349012001786594310225587604295133041768439250233067953821400118695347023162754983610304276489315023326759830142990753894612313965328714003696543871022555764092813,
  3368974213053176458379210299638527910404253872961043102784639150288287659310403338794126052329876132054317248539761003324978631050331479836205232317689025404213782695042991358297604,
  32297543286103219672458103320697348510231976928431502899658732140007657983120409396583721402536579182304034675932814025856791283042168769210453318895371264002597628540311169753281640001967258403130379532186400009762548031,
  32598765431022579785410263324659483721032385493726012476759482130049765948310203768593271400157659438102248876931254020667894201532396852947130318865394710211687649215300426854739021303875129463000089645731202697653824910,
  3129874231650013987542106332189645371023268594763210040785936214000586594721031208759426130304865943710224178693215402107968421053316895476213024196548731023187964821530033896572104320689753610422049875436120,
  19978632154004698764315022739678431052322897632514031778564910323278695472103326675983241032478593624103239864735210305976583412027079856214300288965742301003965784203109389754613203049865472301248965847302125397864352102318796543210,
  129876543201319286953741003927659843101202965834710216297684530131629653874102161967483502232187543629023298562437013190896354712314965487213003907568934123230756923841316095683471232317652983401200956387412,
  3258934215760145783519604232697846352100449784632150271968473120532797843265103099785326104307978342165003097862150430189738625140011964872130531997582641303069758361204321973821564027297582061433178794615203227879360514232098542761032579863572401,
  32057986231043274756983201328265481379028316543872900243976582410258485967120302417956284300144859627103130987543261011629685437011439658743201329987653210432009768321543270579638241328956843172028395634782100549654387201014058697214325805869172431160695834721,
  329278634159032549876251033253978261504017496587321032239568427012712986745130273297684530102929785631402731967483502308197845263003198765432103290768435192295876954213001709567823143240968742531029098765134232419864752303221965487203271096847153232898763254103080987546231,
  33147853961203305896341720062496587132030449568237100654865932170219465872190323749563872100364875260913232376841590202559783216040254798321065331086542791333009863412750620695871234065068593271430405968231742370596387124,
  2363476851920313238745691006012986547300602189654370228986547321033241986532702364087659213332406895723106020698573410601068953742313304875916233214896537202360478659123332048695732106002968574313130384759612060018695347233201968523743321069852734,
  6898754320613327954832610330796584210333365381724903166859372140067765948310206369582371400597659348102235786931254020768794310521176749835120318965384720123787649215302056854739021318785129463002589654731202558963157240,
  335579624183023849568327100703765924180023476582190323838654972101153756291480000576829031431847561289300004678209135204576902183420446790123853350976214385334954837621007006759428132380596823174238068547912331805761823941150576219843,
  1089874526130110978341256033979856241303208975241630335879546231033894587326103374768923150003987654321033664791358200538976435120248978634152002489764321503365842973160065987465321000797846235102157893614250070987436521030398742613502378792416530,
  109987532461030797831542601578975463210278798512346034187946352103098795642310251789412653034076482539103375689371420256978645321000589764253100507986423510059789643125030489746352100498974632510318978463215025897843652102098794362510,
  2456879231540338576498321001659876432100605987463210115598743621034398543271603319876435210252487692135034296875431202455897321640338274689351034093658721402179876543210060297864351001428976431500162978463510014187946325011529783465103029687325140,
  330987452361032197853421601328975463120246798452316015887954361203087894523610344794658321033865897312400109876543210028987643521006789764325102418796342150337975386421006297846532102118974625310253789463215024097843651202389874362510,
  34386471395203229856243701011978654321034159762813401598965372401029798654321034687954362013457896342510131876954321033476583241903378496752130083987654321033689756234102438976523410035978653421033696873541203059876354210220769845231006398764352102546978342510]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check8p3 : audit reps7p3 paths8p3 (steps 3 reps8) := by
  decide +kernel

private def paths8p4 : List ℕ := [
  33989537124063427825169304092968743215015796782314053459584372601249968347215024696834721053099874312650030987320146510296387421503219628731405306984723615032096381274052229738120654128983472165005298527103643318794261530012879516034233598432176500689862107354,
  33998463712051079785362140330968537120424487639251403359683517204123978432165004597864201533469648732510250869753214013296587321043199847326150245965842710333097482316500139768320154078974386215027896438721053089742813650031875369104222187359601422579832607154,
  3489875236140128986753104234779685324103358967542301345659748210331976895214301508564972310076675498213027765479821031218675924310305687592413021286957214300059567831402003586793104203797854613202359568472301215695847302131898764352100339786543210,
  1813487652910310936784521000713986547200073198564270229345876290118140865791233454186957320345408596237100730965872410071095682743310207846395118104867592133451486597230345048569273100703968574213100278643591007019586247334501896537243451089563274,
  18538657491202624986753201349378964521030947896523013113795684210148387659241023035768491200104895673201289389674512028928697415302882876549310262096875234134917986425303090798653241148186759423031117596824300100859672341,
  350786492513033998756420313479783462510149978532164017798576324101759658732140261956872410334998573624103459678453102085986742153027496783154022519687534021136976482530132297648351202259864751320011987561340231785746390213489863475210330987456230131298754263100139876543210,
  35329765438102524876592103245487962315028426754983100153985672140014269758340110318754369200141679538402115289654371030295874236012089865743210353096753481235296875321402450897632154351954387621033398543762102840657489312103085746392101509586271431150869534712,
  2653476851920301237648591001612986547300162189654370229928765431035441986532702654087659213354406895723101620698573410161068953742301908764325135414896537202650478659123354048695732101602968574313010978643521016018695347235401968523743541069852734,
  3549786324501084987654321033279863245010188976543210341869547312014087954632012138796435210355759863421032687695432012618679345201338897463521031189746352013337685421390040987654321034087632549101509874365201284987635241026398674532102129786435210,
  359384765912017629786543103582786549310017289765431035728769453102612867953410338298765431031129876543103381986753420090298765341023098476532101761976853420017189675342035718796435203561879543602261186975432035608759463123511765483290351976458231009019867543203111986753420,
  342876543902136075692413803479685472130260978532164035696587342102878746592310140965874213032695687421033549768235410086986745132008498674513022798576439021332976283541001998647513200189864751302236857463902135398634752103159864571320107986457130233185743690212229876543210,
  3528763241590151987653421036176843951203478795436201260978536241035586975432103579568723410341975862413027598765342013598476951320176978645320135497863425100869876534210358876954321001798746532013329783642510019987563421034387532649101379874365201225978536241035398743265103159875436210,
  103457863912035843658792102365276819430301427658391010349876352103582786593140236958764321010315768934203019857632140236418769235035823685974102369378645120236427869153023613768549201032986753410103236875914030192756384101031367895240,
  359497863521027954786912300155298764310313498673521001551789346203599476853210279457681923031394876532100152597846310015157984362035919876325402652987643510279348769215026519786453202659176854320015128976345001521879364503131968732540,
  35398654273103489657348012321978632150412289673210543468596372041363758431692036257698234012846854972310323964587213007276549831020599865721430253689571240306095678210430818745369120024689537140220995681720430708965437210303698543720123796583470210329786543210,
  3489876425130330986753104235379852364101238976531402335689753104236485693724102918594762310090685497213007476549821033238674925310243786592413003998657214300289675831402211695783104206398754613202419685472301248695748203123897864352100619876543210,
  1518973251640079897321460532589721630543658793256140339879526104335186472539103269687352410131975836201432497683254013348756324910044968735142002996874125031049867453021364978465231036298647531021009785641320306987561430233598657340123459873265410251978416250324698742563102149875364210,
  3478964732510352785463109232598721346053659684572103137965837241032497584621303329658472103124965823740133486572149302139687521430046967852140310497685210433489563827401363875362491024996857314203129675831402108986574203107798754613202769763485201278986437502130798731564200309876543210,
  91839564721004072986541302178954763102366789543621029268974351200918059467213333897654231004070895641323314985763102331395876410224492675841300404289657130217394576810223498765432103609854763120244907685413233329675483100404098567132,
  889786321540101987643250127696783420513208967452031356869437521034676954821033647659842310333875361429012197648351202548795641320067986574230106595678420313239754386201243954638702103497854613200499865472301235965748302125897864352102189786543210,
  154987653142028098675134023129786543021354897543612030889765430213067896513402366749265381031178549623101278653749012259874592630131485637249100358965731420220895671340205096758430213059874365210304896745320124098764352102339876543210,
  138587694321036874593862103405438679120080387645219036749256831702249765423180034586974321036198765421303509876543201306496875321030636978542101383789645210363276853149036316758324903409346875120080278465319019595476813201359875462310166965874321003436879452101179876532410,
  367692548137023565897421301046378941250081498763521030051876924303583687492150317958764321023515879246303109857632140317418769235010415798264301042379814650104457896213036787963541203009387654210081298675341023543897612502352387916450,
  3494796583210307589672430115347658921303053954682701223397856412030098456732011352763598401223279854613005329658473013139876532410036987654321034919765382403541965748203307098674235135406957842131350673589421053069587432130505946287313000584736921,
  369957621384017898653247010779786543210365796823540108789765432103578594376210327879546230134587953264013628759643201195874362591012198547362013365794821630072897463250113397865432103369645387120305984537620136756948273100548764251390037987645321014696873254102238697324510,
  3699875436210349987543620127498765423101398976342501044897645231035975843629101758795463201271879653241015686795432013246879345201368875964231033789745632102598974563201314867542139003997865432102779876352410270986745321032387963254103167986435210,
  3547954832610315796483215030879658421033128963124750052897643215035439584726103153968472150308496857210315439684271503073968517402262397841265021429876104531542964837150307196583740226219748326502141986720453312296138475005239746821502679763215840,
  349596843721031569783521401556973824150280697243815026618769352403091968547302155197834265004529875631403492964873510266287965314030939658741023151973825640045198573624018598732651402659854376201280197428365027229864731502721984637250,
  32579854632103695968437120312698745231010169847352102766981527430325198453627034119684375202621987546320046298745361010119874532603412964873510369296487315026229857643100461984735620312198472536035998532764101819874365210273498527163027639851724602733982517640,
  124398675412032239687541023322896754310322269857401336228657943102772965847310083279465813008026584379010622986754310256296875430125616985740323320986574132124089657421335627596483013561579468032334976854321036206859741323149873546210083097456831227706954871320620896574132,
  370278956431010049685372101223978524160068397865140231949657823103353974825160068297681504308759632874103204972183560257397548160225729745180633641968437520319096752813436219783426503350978452613364096487325110009658731243620973824561122097584261308709623781453200971238654,
  15598765324101559876532401349896534712034989653471023716548379210293689475231014896548731201489654873102167854379621025996548371202599654837102270896574321027089657432013169875463210316987546320124797853462102479785346201,
  37168439752103068964572310306896457230130679653284103067965328401153785492361015378549236013719847632510306596784321030659678432011534857369210153485736920130649682357103064968235701153985274631015398527463013063962754810306396275480130629634875103062963487501,
  149897634251014989763425013728795463120372879546310209695786324101569658743120156965874310237186759342103649857346120364985734610227498765423102749876542301169875964231032498547631203249854763102271978562341027197856234012499875462310249987546230131998745362103199874536201,
  168786592143026089764135023258976542031372968573214035697483651203499758462310346985746301227597683254011399758326140085976853142027496873145021099867534021136985372640133298547361202809865741320102987561430233098657430213229852376410321987546320127398752164302729876435210,
  37258697432103425768129403327498573260107759867321403073986742501138497538260107749683721501103986472501362498532760115398764351201222986547301279487692153018498764325103721896473250365189637240534208762915433650869732415138095783264111009687425313270958372641307096847253136209582376411220968457321]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check8p4 : audit reps7p4 paths8p4 (steps 3 reps8) := by
  decide +kernel

private def paths8p5 : List ℕ := [
  3737968354210188976435821028197643528102819764352801311798643512031179864351022637986543210263798654320131559876432103155987643201315489765321031548976532013113896475120311389647510226348965732102634896573201,
  37386974532102949684752310187896534712018789653471022939687534210290859674231029085967423012667985642310266798564230126669587423102666958742301293937856421029084697523102908469752301,
  16498764325010789876543210369896534712016589753462012498976542310372769853420131987965432103648769453201374589376241019887536429101489874653201368746982531033796548371200769874635201277897563240113498765432103237985362401120987645321028387652143902479876435210,
  376875439261034898653427011029786543210375796853420110089765432101618795436201328768532149036287694532103747943865210338758496213007498647532013378475926130083985473620133675869214300729865732410094978654321033698643752102439854376201093978645321007596874352102399876432510,
  2009876543210136298675431035736795428103242879654310364287569341036828497356103371958674320076297685431033729857634102592985763410144987654321013619685734203571697458230162189564730232418975634201620859463712377965487230136418579643203681835967420189974625318025919586743200761967583420,
  3753987452610149298765413019298765432013723985764210365298574361026029867451303392986745301079298657413033918964735023251985463720145987654321037798763254103471987536240375089754621334708973526411490897561432190987465213037208956724131630894732651079089675143216319843762503650895476312260089647153232998713265403250895647321,
  36957986421302827896543201327587694231033847596821300744987563210289597864321036919768425302822985643701092398765421009228967543103463879645210327378964251034627869453101989765483120127987546321033815769824300742895763410183987654321011898765342102892796843510,
  37589742361501927865391042378758963241037586957320143399785213604285874695231036495783621403629658472103161976832541034695783260410849768321540158976841250310996784120533288753614290363856371492007898657214303089865731402108967583104208798754613203209864573201245968547302127897851263401799876534210,
  3508769235140339897643105237886795324103729784362510286874695231016596584721303279658473102164975832641028297683251400869768321540158986753240125196785320413539752846310348975284613015598657413201239865742301128967584203108898645713203219864572301252857436902127698751264301529876543210,
  36187693512403298763451290079987632541037597854263103659783542610357974862351034195876321401599876543210369958736214017898764532103699758214630282987632451008598765342102008653794120124987463521034386597314203229873642510173978564321037687692453103489874256310280978456231015498753264100889875324610,
  1916879453210296684975231017478594621301747859462103096598764321027579865431202757986543102326695874132032669587413023789785641320378978564130234758796431203475879643102347487695312034748769531020964986753210275498567312027549856731023264957861320326495786130225098765432102509876543201,
  35698765342013269875643120341897654231017789765423012756985743120341679854231017767985423012755896743120356678953420132657896431203556945872310174976485310229596547321803749786453210366976543218034497654382102819765432180091987564312029198765342102909876543210,
  372896752143035087654913023758976541032163879652431035286754329013298675439201377765834219037597685341023569854763102162975486230135185746319201769856724310156987562413013998657431022619578621430159975684130213196857410322829865473201346987645312032796874513200929768513420262987654320113298765430213099687540321,
  35374965382101018396721540110849763150237571986423503538195627340328698543720124670968315423754596873210375259683741035324965837101012497685130246349867510210114976582302461498657302101539671284011054976138021809876543210375319862475035331956728403282985473601110309678514211010967583422465096813742,
  3799876543210294984765321029498476531202949847653102294983675421029498367541202949836754102294638975421029463897541202946389754102,
  286894765320125089265743103808639745210291954876320138096284753102025879342610187987654320129185296734011269487653210286594678320129193478652012867928563401250693875421028669258734012505937864210250792568431029183269754011269386754210,
  38079683542103748965472310344976435812009198764532013387986435120090698743520128469875324011065987643210353498763250110759876432103533897642501107489765321037896587432012449768543210285967583420133838964751200903897465201284389756240110648976532102429876534210,
  3819678543210355498765321035549876531201914987653102355938657421035593865741201919386574102287498756321028749875631203553986754210355398675412019139867541022879487653210287948765312036039765421803603976542810360297564318036029756438103609275463180360927546381028739857642102873985764120,
  287897564320128789756430213819865473210296749658310238098675342103809867534120373986753410229273965421802927396542810287798654320128779865430212875968743201287596874302128769578432012876957843021296639758410229262975431802926297543810,
  3749287543610340398765421015042987653103839865327410351597643820137491784536203669876432501150418967532034339875462101374298756310343297854631013732897564102859267584310340297865431015032897654102649876435210137319857642013741895763203829854763201285917685432035129674385011503198675420,
  383579634281035568947523101999765348120174987654320135769875342103565987634210341598674321017759867432101405987643120361487653921019048765321903475987643120361386754921019038675421903474978653120382975462318037898657431203573978564210356397865421034149687532101774968753210140497865312028698765342102669876543210,
  1933768549120365389765410237728547639103654976823510354298657431017839765841203453968574102164298654731017829756481301383968547102181987654321015729876543012659857643021365089674513238217563942803771857436920365197863254038287536492101641985674320161198657430213809658741323541985647320161098564731234509658471321570986745321,
  3786387945210151729865413034269875432013825876924310360587693412037860784952133526987321540151708956413237893876542101516298745130342598763420115152984761303424987365201151429856713034239874562012689876543210382987654231036098765431203789078564213352398761254015150897461323522987163540151608947513235219872365401514089657132,
  3579487563210357948756320109692768543103575478963210357547896320137493876542103749387654201293948756321035782957634103578295763401096739865421035772598634103577259863401096638975421009682679543101999865473210199986547320117298654732103748296754310374829675430118898765432102938295763410,
  3558976543210355897654320119189765432103839765432810383976543280129698765432103557985643210355798564320119179856432103556958743210355695874320119169587432103555967843210355596784320119159678432103836395472810383639547280129674965832103809876543210380987654320137398765432102949876543210,
  1972768543910163298765431038437658942103722976853410357396847521019628753694103599857643210175297865431036929876453103492987645310369198674352016529876435101859876543210163198675342038418576934203771867532490372197865432037798657342101961873564920162298765431035719648725301621986753420175197685342016519867453203491986743520,
  38458739642103616879451230350687945231036167849152303506784925310197867239154019386734925101686874593210384987653241036148756921303504875693210197376895214019347689532103619876124530350987623451016857869243101973679825140193467983521036197816425303509782643510168587964231036118729654303502873965410168978256341016898752364101682873954610,
  19634678592101963467859201385579846321036894786532103689478653201368958764231036895876423011673678459210384986547321038498654732013719876543210196958764321019695876432011699587642310196947865231019694786523011699478653210169246785931037134567892103682467859310368246785930116795487632101679684752310,
  3817698543210381769854320138176985430213816789543210381678954320138167895430213819876543210381987654320138198765430213818967543210381896754320138189675430213815694783210381569478320138156947830213815964873210381596487320138159648730213816954837210381695483720138169548370213799876543210]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check8p5 : audit reps7p5 paths8p5 (steps 3 reps8) := by
  decide +kernel

private def paths8 := paths8p0 ++ paths8p1 ++ paths8p2 ++ paths8p3 ++ paths8p4 ++ paths8p5
private theorem check8 : audit reps7 paths8 (steps 3 reps8) :=
  audit_append (audit_append (audit_append (audit_append (audit_append (check8p0) check8p1) check8p2) check8p3) check8p4) check8p5

private def paths9p0 : List ℕ := [
  8987632140500747952830610065649837120005847392560100445628971030036374810952002945328760100167342980150005439180762,
  17976428315001694752813060158594736120014943582760101375369182040125241690738011943528760101047362980150094593170862,
  2295470382160238945371062022894632507102156387904210206593782410019852476901301068549031270187246189350,
  299546827013028965781204302759867130240078957621403006749856120302685693274100256853972140002673985410201387496520310248576924310,
  35947683205103498647123050338945376210028694832715003276984325010317524861390030369478012500138569027410038357096124,
  419867431502040947861205303589465270130226957812043039769485321001586974512030388769325410037973856410200486475391200369876524310,
  44976410385204369743802150428594736120020863492751000075369280140244953710862030843529760100983462970150364593170862,
  4996485170230489645702183047698751302404689456207130385849362170026754931268004578439652100127645132890003984675123000397586234010188635790421,
  52986437125004196573821040518954736210049695783210405076984325100379456827301002748592603103176431852900194683175920,
  4897683521040547985236140053879463152003465978320140297859362410035758936214000269578243100116597824130,
  56985672140301796875210430518967542103044698572014303387965241030235796821403055875396421001496785431020057659841302,
  57897541602304789671405320398795361240032879536012405097586210430089758416032055984675213005498467510320459865712430043978562341002598472651300229786354210,
  4769584273100346954873210041695482371001769543872100471985243760034194578236002198547621030171945832760007094683271504119452873600071964387205,
  579864327150027978346251005397586324100529658732140042957862310405697483615200469678352104035965382740101695638271400409652387410,
  6795876231040668534690271065795483621006469584371020633584690721062864937251006146793821500609846352710059489537216005886375942010014589617032,
  7598643271500749657438102073974561038207279548632100718956473102070769842153006986945107320686549318270001879356214000198764235100107894326150,
  8298543271600819648527103074964581027308069875230140718945710623079854937261007858493721600776543927180059894765213005997586243010766837594021,
  728975621430089896753412008887954361200878795436102086879564231008575683412900849758463102070957486320106596548371020799784652310083987654321006198765243100239867534210,
  80897632450108486953721400947684352901093874963521009296587410230868759246103062976482513009198746351020649785632401078974528613009098643751020699758362410,
  6789753246010879685372140092879546320109396487352100889658732410075956381724009598746352010819784623510082975428613002998643752010739864372510,
  2357946831020765734689120010439571806209109764382510232974638015091179648352001029357816040760374698215,
  83974638205109094763802150957964832501029497683012508976984352100587346895102060845692173000149571860230594857291360,
  747695438210086649853017207481945273600636985427103086379586104208607958163420742695483710086149850367207431945728600631985472603,
  97645978230101365934801720595637418092097149572803609623548907610051964382750059267348190500509463285710132539408716,
  10395876213041028536492071101795643180200756984170320614859362170025547931268010085439671200998947356102003498536217006087396154020984386910752,
  107974538216010694752813060646794823150105954382761009986537291040247436901852104947328560101346832790150984367180952,
  10969547031820054865397210098379548216010925947308160639768321540108859376421000506853791240980975428613,
  28954703821608389453720610544976183205101879432615011057386924101046953782410002836497012506079538062140039456281370,
  1069847621503112947861205309579584260131097968512043097789652140306285793621401118643975210105967834501200098764521300009768524301,
  103897541602311389571406320658796231540008869524370108987596210430089658407123111987564213011086754329100269647812530109978652341010098671542300979786254310,
  278964732510067986473210511396823741050909568372410006975836214010796583721040549568327401096865721493011295638274011028652714930,
  1035986342701083496587321010649568327011031968437205108876954213008309567823140060968732541006198637524010619653872040669876215430,
  7397853264100409758236014118894617025311789573260411166859723401115658497231011494658721300307654982103,
  11297852361401236957382104092769843251012275438692101216473859120120645798210303787659243101196784925130,
  489875436210117985643270108779684321500577968543201102578632149012647369852101257495286130104687935421012485762914300116859372410,
  82986731254001697864235011188974561023123798642351012958963172401288795426301096756834219012798673451201199786354210,
  5658964731201193945682701011387452960105629864371500811965738204081069578321401107845926311190495628731,
  1319586312740130986542370111379685432010887694835210046879542630111675694832011249754386120037985437620112757942816300028974362501,
  13097863251401286958372104090789532640105386597234010956589732140121856374921010454789620130309857264310,
  131987542613005698745361020758975462130052897546320103487954326010066789435201126875396241012097863524101148976325410,
  81978642350110779864235011297695482130053679458310209376598342100428769435201125896437512012287632549011159876352410,
  134947513286013394561230870696794308215120945368702102054739608121155934806712000468391075213273450986210367436189025,
  136579684320103758643927100685914368027136097864235113596532874100371683497250114253849701611413548907260189653208714,
  749876325140139769832540113875986432101376589732140135875364921000559748620131328957264310]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p0 : audit reps8p0 paths9p0 (steps 3 reps9) := by
  decide +kernel

private def paths9p1 : List ℕ := [
  141896532174014089754316020708695713240050869573140203286594712031369658431702126986475321003896458712301399854761302116984761503202187652431900079786325410,
  1409684327510138869754320105696587231400159578632104051974836521011895683721400719768325104033965387240102396528730411349652387410,
  136897542061300889751320641419784326510039954876231007296487352101319643872150137978465210304998746351021179476810352028978536140202297651830421339867325410,
  13797641802351394975831062109694823715008676984325011437524861390132368479012514273468915200983856094127,
  145496753281010535784926101450695738214094965873214014496543721801221864375920105075489621312206834795211439874316520,
  13097584361021339475810362146798463215008476984325100438694530712111547398612012578532964100206758394102037973648150209996754820311427865312490,
  1459867431502134984761205312989743652100917958461203139894561702314778965120430788679325410119937856410201397685412300099786524310,
  914689537210020398472651009106958237410911658972304144974152638002019784652030200947852631,
  8098541732600919548736201128954872361013794578201630819458137260097964832710514796483017251459542873610044945387106212395408163721469452083716,
  14095876412031469768513042148685432079109756984370120557469382510079576938214012785423976100117639485012132736498051201247632589100109648725301,
  1412956478130101198756432010108957463210451674953280100157634982012419863427500199876543210143987436512014105946871320859548732160045076943528110007536948211240893624751,
  8969584732010327958013642130695483271004889457130620486954170382089098574236103249851063721010956731824130194538726010129653781041482854096713,
  147654792380101458463927010775913468027147045972836113597432865100140483697251119253479801611913574908260769653208714,
  128579641802301158364972010594395680172033097468325112839764812050331794638520148976832154001113864790250592935608714,
  1549764283150153947538120615269748302151518594107632150943582670109973469082151497452891630104863429751006036471890250994953180762,
  16198743621500179658473102160974650138215989564371021588695410732157854932761015664893271500997968352401013589736104215576413925800988795326140,
  16797543281601079648527103166945681027316569875230141648945710623163845937261015657493821601626543927180060894576213006095687243010105839617042,
  16098573261401667985236410171865937241017085937614201695743869120150765498210311486749253101685847926031,
  1069678531402107985673104215389765340120166978530412174789653104217375693842101726759381240105976458301210475694813021206945871032,
  1679658312740106985642370116159863172401548965427301046789642351015176594832011768495276130105987536421017579543816201688954372601,
  177964512378016467942381501707943865210150856397241001465739810241207834926150168736591820415564157983200248653297104,
  15396485271031798746590132178698754210306489457206131728459372610157675938214017586523947100116738594102114934578061209998456710320989568723401,
  1797834519260158576943280110548635927101624935168027158079643825116998324765101051836597240105264739801510516743908250129743186502,
  15497584361021779578630142180698742305115287954316021738649372510163657938214017679632854101046758394102168973648150202496854720310098967325401,
  178895437206116589514732060159648735210151974862351017194587201361599748263510174945826013704695480163271529542837160064954082731615895428016731809540173862,
  1816745923801150584739260118336415789201829876532104181047952836112195432876101500483796251037253479801603713574908260589653208714,
  188874351926018769857340121806948520713186574931826018564539817201849453287610176475238916000267354981020008547391602060783549106200395743286010364753819062,
  192958764210318886573092411917954836210152695842701310146958207131907649382510189567938214012485423967100316258473901030763489051214947853691200019638725401,
  1979745682310158978654321019669748513021817986543210195689324750106265974381200386594731820194865934270119375639482011279836427510175896324750100298765432100309875642310,
  200985432716004196485172031309645720183199698753102415989475126031898549362710198754931286019478439651201497846253190183764135928005968397150420038637910542,
  131986473152020298374516020349687541032201796458213015189765410321578697345102025769834150218986794351200615679831420186873694510215098765432100059875642310,
  2029685312740040957642380106678563214902047698542301174879543621020364398752101847845296130150964837520117557842916300309568372410,
  20098675423100359758643120206796485310217189675431202056497582130006859764312019556794283101908659347102126843659712017697865342101218576432910,
  2058954376210067896547012311389561074232076578134902165965874102319896458271300289584736201185985472163018198746325010259546287130022948537620119398471625301019786352410,
  1968956327140192896543710220886975241031789658473102203879365241018996458721300339754863102126975482631015795468271300359754836102116984671052300798742635010638765214390,
  208798561304220776831549200889847365210206985736214020498574610320399867315240032986730514220198672135401999876324510191985372614018287635249101979863721540187987463251006598512763400089873265410,
  209398756421009628376549010212387654901156256798341019826789431501932867359410104198756432010409857462312090985746123198067983451215605697381421930863795142,
  21068742391501128964753102193684539172002457498316020186487239150112094657138218118965407321813869457012193285493716016286914352070240794386152,
  18148597621031984685932710099387569241021298542376100902954867103090094568172321194876521031810895671243198165839724001992658743010991857964230,
  167967834152021487234695010549486751032213697548123011078654329101638693745102026679348150218587396452011008675931420185867539412010598756432100209876452310,
  165897632450121385963721402117684352901216759863421002796587410232158569017324061986472513002398746351020649786532410156984527613002998743651021649768352410,
  20998743162501039875426310215978546231011397853426102059748632510212865374912005498745623101679673812540106987462351021485631749201129874265310,
  6798753246102099685372140027879546320121686975342102059568732410210875369412008398746352011079784623510167985427613009098743652011669874362510,
  20189752136401998965324701219879436521021886954701230478695107423217764853290119496748251301529864735201186958471263015897846325011009645187230097984527630119394651827301019854372601]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p1 : audit reps8p1 paths9p1 (steps 3 reps9) := by
  decide +kernel

private def paths9p2 : List ℕ := [
  209896421375010389653247012189785463210219964873521016195738162401549874625310131957381264013098746235102009653287140153985437621020296541827301609854372610,
  524895762103083475986210319048753962101503976854102052198567240315419687520431540698572143083157968240319027859364101501796584302,
  7595867314200959867543120210786543921008389675431202197695483120042879654312019587594362101738759346102220785394610218498765342101698765432910,
  1729876345102161798564132005379856420311616895741320053689574203121669485721301089657432810172378694510220396745831201709875643210,
  206897632514020489764150230578796451032218869740153210387694501320678679405132190967584213012897658410321729586724130034968571403222096587214301519857610432,
  2148754391620112968543270104989754362012226985432701218769854320122184639752101768746295130105968437520112778562914300029685372410,
  202986741253016097864325012248947516032222896743251021576985342011167859463210223847396521017598763541201689786354210,
  2009867321540153978643250122489465170230497986432510212648731592005486954372012257659843210151687945231012498763541200379786354210,
  219896753241021989675324012058795634210205879563420108887695342100888769534201225875496321022587549632012239876543210223987654320122196875423102219687542301,
  2268957416032199897614053219187963251401827584326901225864975321005096587120340898659170234190986475213012898746510231949865721430152978563241019898472651300289786354210,
  199695824371009569548732011546954832710049794580316204969540813721991985427360095094578236111098547621031811964830725154194538726018129463870151889843127605,
  22698642371502118672351490192968437215005195687341200539648731520151956873201405297483615201599568372014224957832641002996528374011539562837140,
  19789752316401878965342701199879541602322787953426012177658342910221974386521022096748521301519864751023111976482513011087436259011859576821430181976583241004596742851300439864375201,
  2279865410372213958423761019695843271602019548763120161964387251004497846531020759743826510048978463510222294758106320289764183502179856427913010995460387121779647128350,
  2268956417023227897643251020896785130241659758461032223946387521017297548621300349764851023055974582613005497458160231869756812430158967583241002698452671301099584376201,
  21078653291401668964753102058384762951007664873291501660946571382229179584263016408954617322293759486210164385964710222886459312700589784356120,
  2317846290513182784619205322986947352100928596710324136859613702423076382945101939763852140171974865210312398476251031609467801253181968735140214796871530421779785304621,
  1224986352701068986543271023149368572012289875432610169948653271007789653427011628975342601122098362574116990832657142310938675241,
  166987643250107389674325012347698543201233785943620123275938642102237654982310184896437512016978632549011158975362401,
  2378976342501236968754201323597583461022328693754210221965487231017396457821300539854762013163975482613009598647351021649765832401079974528613008398643751020699756382401,
  23679865321042279857302164187958632071423894683721501119653874210163946387125002995478612031859743826510233946871502315396478205130499467812053101975836410213395741802631469847326501,
  2269875312604235896723015421387943652102348596170234140978531620423995687234101569763852410035984765201313497846135021589687531042016984726510322294781605231809876325140,
  20879861432052379856312074218958671203423985492763102388459372160062954386712004896487502131009743826510073945781602317496487205130289564087213179847316905214885679243011888476291530,
  240675948321015868597420132435694827310143365284790106836914582072429865327140241984365710217998764302512402795843610158089547261314396254873010129265437018,
  24058694372102315847639012245569478231014559847261031794867592301240289647351009418746529032310874693512094984762510324498542761302419843765102145194876250315829586710431580985617243,
  24134756829101692385647910241396875241016929648573102411457862930169135846792024119865724301691946587320,
  244586732914024263784295101457589462013077456913820701241562790382429287436150145269845710314515984602731450689451723244927638541001297652143080778396154027,
  247975843216024696547103822376987534012246694581072322065439872101847463289510125476329815011556374890120609654382701058683427905105995743286010015847319062,
  252975843216018097546103822276987542103251594762801325076439815202498453297610124647329815024864375891020998754391620001693548027100383645197021424236897051,
  15987659432012577459328610125754862913010469854372012568659431720255687943250125498765321402539876543201159267954380112514568297301042894537601,
  2596798532140258789654320125158769432101844759628130150498753621025919758326402582985643701251278964351018415769284301502895736410,
  25897485216031339687432051246798642305104357984216032616598374210260756938124024979532864101509674385012255653897140203696854720310368967325401,
  419875432601263796542813005279645381022627698543201221576398241025774692853101769564387120121857326490112089753624012489785326401,
  2009756431820259963475180202898765432102657956483210152897564321004558936417022647549836210186863945720125087549361201248975326410256873269540103798765432101329856742310,
  265895437216026289563721042378956104273217847692501326786497325102668649723150250984371652015998467251031819854720613188865479203119495431786202519548276013101964728150314695681720430699846107523,
  25387469215031878976412053187978524160326797483652102618793654210250965387214005298547621031899743826510083975482601325897468215030439756812043154986427510324698753620411339865237401,
  254876439512025289465273011828764539210266978542360126486394725010849568472130247965841273019796548173202599684375120198983647520126398534716202609834672501054987564231013496785342101539856732410,
  27097643821502699547682103177984750216323569875421030698945721603260845932671026883592764100306739584102248634897150200957496810321557124693508,
  26994876531022696478953102232936548721017093786451022698196753402269716985340223262945873101708169745302,
  263589476312027068974351020795869743120271587639410201439876542102631984673520270198734560212819786540321280798564132079168947352027117869345020142897564310,
  23689764230152379857241603262958736120427283579264101909543876210271965387214026995487621032609473826510090954782601304194678215031529567812043130964827510318097583610421779486217503,
  27398463271502698964371520258695738201423386597324101157694825310168495682703124875942863012559846275031,
  146869574102327167543981202495746329810009674583910205978364519022749874653201146296547018327125749318602491476238950019965243870105903865491720090475381962,
  247896742153025289647215030508957621043084859746123019186945712030899587621043267865972410327285674913022758647952130238857692143018698673542102719863754201273975864013215197658342010449587632410]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p2 : audit reps8p2 paths9p2 (steps 3 reps9) := by
  decide +kernel

private def paths9p3 : List ℕ := [
  2628967421503253876539104219287963251042748675139042275975836412017398537641202209573861420051986475201309597568241030429568721403154975683104225898653740122519687351402,
  2639856312740145987542360127989643752102787964580123123897542630127776985432011279465387120119958437620127657498613200198674251390,
  282985743260125989564271302417864325901281769852430117187594632012235863972410280746982531011479853624012489876325410,
  2857458923601078865974312024467542839012769768542310268587392640101138976542102849874653210283978643520114739586742101472598764310078156947382024495748236010112987564310,
  28889654731202878965473102136987563421028686957341021789786543210264965832740124096584371022858479256301280839567412021285723469010389786452310139967854321015798745263100359865734210,
  24789765234102318764532910290869574310223597865432102898549376210070956847310222996584371021959652387401223984356712012998534761020789786452310090987564321015698764253100299865734210,
  2907986542130286798563210427798576410320809587641032245754698310226686597314022928643975201291843675912023084367951200789568374120198976358410219497583614202448752649301282964875103204895876342101599765832401,
  28378643915201968976432501281895673104228797854621300708795462103086968571304224097684251302529768431520292974386521027098743652101579876354201278985764321003498756342100179785632410,
  2848765419320211876543291025486754293100948675432910291865732490128997538642100939547862130288975482613027997863541201729783465201161967845231005396784531202699876534210,
  2709865312740134985642370129368593742102737965480123044896542730107168974235102498496275130014947836520126858469713201328659372410,
  235689543720123369458731020716954801372164695408137224679540163822351895437026042196487352004209648732512332945873016071295480173616429540817362462954016837,
  27858964710322224798523610248364859721027829846170352220975832614294965873214014396543871202480465879213,
  27935796428102572849735610279159746823005117965483020510769453812295965487230125718359674201449746253180,
  2185987342610262598476321027759837246102959876325410092198743625021808974362150920897342651094987365214026208946723150500894732651050198437625027708932764152949871326540,
  2979765382140224976548320128879648325102518957423601296769854230117486954273011754965287130030874936520125696842715301438467251390,
  29997643825102829674581023048986542370128779684321502267968543201298769483521015986974253102437594863120031684725319012446952817300114978362501,
  24287654392100339758643120299896453712029789634571021378967543120300769548312001578965431202857468395210055865934710224997856342101358765432910,
  286978436215020887953642012259857634210300985763241028189567310422409857326140032897634520126598672315401789876243501298984376521029698547610320869863705142047987362451025298532761401369874265301,
  8297856423100299876543120167897564231009089675431203017698453102233879564312028976439852102207863945201221784539612012589765342101228765432910,
  290978436215023678945631020939857634210219985763241030198576321402348956741023072985712634008998764352010809876324510229985172634008989637451021659873624510247985237614023187632549012379874362510,
  3028769235140234968473251028197842635102699748361520241854726913025196583721042829568327410273947832615007396528374101609562837140,
  30058694732100807869501423271698547123014769845723012444856397120148485732619030028964375102771896547023080489651072327708695741232441865379420148187536249027129584176301473948527601,
  284876392154027487643215902779785463210279974386521029797548621302739845763210129957381624012898647253102639573812640145976482351008296531872400169854276310,
  283785492163014089654237013009748365210293879365421029997538624102789854763210242854371692003398647253012709654812730139976482350101798742653100749784263510,
  30089657241302018976435201302876451093229887956421300728796453201294867459032124087695214300329658742130292876594231023986479531022609876541320137975864321025096857243100159567834210,
  2268976321504277896723105430187943652102958574369102296879632510429185476239102758569731420041986573410214596857314021599587630142081985637410213097563814020469658371042,
  579857213604178897623015419297853261042049587130624303759643812023997483652100619753862410033987465201304098476135021529786531042153987436510211794781605232469876325140,
  8798745612300658945671203032986751304223986975241032389785631402206957846213019697684125301919674825130247967483152020297834652100259837654201118958674321012898675342101549876532410,
  19482576439102434176958230031298764531030469543827101948075396412243406782953130591876543201482983576410148193875462019412754693800311978463520305907843652130419458372601941057934682,
  2658967421530197896473150222698576410323077584639120199978654103230675983642102759648572103238975841620326697468251301899865374120079986357410219498673524100459853761402224984675102304998765342100719768532410,
  2879876543210240897465320119189476530213097685934120292879345610223997856430213087548369210267976854320130486537241900858635724910072967584321020196754832102979867435120190987356420105598375640210519785643210,
  31076859341202867895346201208987654231030876589423103077856342901264897365240129898765431202408974653201304874361529028898675341201918974635201070987652143005098765432101969875263410192987635421014198762354101409867345210,
  305786439152014189754326012969856741032286968754123004797856432102659758436120306869375421029296538724102428763254910189987536420120098643725100389875362401282985764321004198756342100749875632410,
  30587654193201929867534120310758462913026297865431203097548926310275875943610221995478621301959584276310299986735412019098734562010759768452310052976845312025998754263102418765423910,
  282789645103228079345862102569876534120255965873421028219846570321173976842510117279864351031196587421303029658743201,
  299689745321029968974532013136974528310257976458231025797645823012992984753610299298475360131296587432103129658743201,
  31057869342102876984372150226698547321025468739152402536874925310312987365241031198746521303029874653210287289473615022638957462100873894712650057489572361008729841736500573985274610,
  2987859643210298785964320131358946732102809876543210280987654320112649857623101264985762301298389546721029838954672013109654873210310965487320112629586743101262958674301,
  29868795431202876879543201304476538129019179654831021895987642310033498675321029838974561202873897456201032489765231003228795643103041756834290191395684710218929784653100333968574210,
  305785492163019289754236012879685731240050879562430122597483652102989658372410299984376521028298547632102009754816230035986472530103497842653100419784263510,
  288968754231028896875423012884685792310288468579230120393876542102039387654201288738945261028873894526012885384972610288538497260120372895643102037289564301,
  20489754362102968975342610311867395124029486743512902889658732410297985376214022498547632102599673812540258978462351020297532861400409864375210,
  26498765432100398965742301225589674132031148765392010396897453021225486975132031138675492010395879463021306975684312030397546380212644867593210039495678230126198765432101389865743210,
  3128765394120206897453620128198765421302878796521430050968753412030986579423102759678453201298975486213008894578261302639876452310052987654321013196784253100569678534210]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p3 : audit reps8p3 paths9p3 (steps 3 reps9) := by
  decide +kernel

private def paths9p4 : List ℕ := [
  2058976435120209897543610221589567104322298795621430089978654321031476583412902139678453102229976485320106597648352011639875642310095978654321006298765243100919687534210,
  209897653241002798675431203018697534201234978654312008786795324100929768543120289964587321022595648721301959768354210173976845320112996874523100539786543210,
  290986573124019998765432102388697435201230867352940131485372614903019578462130141965841273019795748261302009784365120198983756420108296834715200269835762401224958764321014597685342101309876532410,
  2158974263150234879462351020496847320152249468170523118947816025323397683254101719678325140174976832510422296538724011179563872041,
  1667496538210215719864235016681956273400666985427103215459687321021525968374101662496583710215319862475016631956728400661985472603,
  113589763210420659648731201234968573102048497563810211308967231543012968437510206296843715030119648735200491986573402048097658314204909856374121230965837142,
  28298673215402249786321504282897635421022479683502142246897402153282769804215322486794150232826789015423,
  29757986421302734897653201278476895013229719768425302732986753401118187965403227816798504321180786954132,
  2815869374210278597486102328259478160231164976832501281189634725029619864372052960968473215282297486105327829478160531160967823541,
  3123846795210279395847621029939546827103121847692530295186753249029598657342102991956487230051297856431027919548726300511975863420,
  29943876952102994169875230051528964730105150648973212992378965410299219678543005132984675010513046987521,
  29389376541201388619475230293593678412029379185643201389628745130293691587432013846278951301387614985230,
  27994876532102799487653201279647895321027964789532012798296753410279829675340127972698534102797269853401,
  2129186473520111128764953011121845736901449876543210212908235476131419683524701112089365741111108395647221209857263413149165487320111028679435111101854379623140963825741,
  2901879634250236198765432023608967542312252987654310213198576324021198765432100841986735240094987653421029007869345212891987465320289089476523122508967541323149875461320213089756342108598754163200840897635421,
  289986753412028998675341022169785643210216978564320109358697432100935869743201093486795321009348679532012893865794120289386579410223298765432102329876543201,
  26749857632102664985732610235598672401319959863721042275986140723307976832541023629784361052360798341625267189567234021198746521031920895742613199089673125426618953762401921985476203235189627045327498743265012272896417053,
  308568739241029067985421303056478395210245457698320128463784925102725378692401226569874231029017895246303089387654210290459876123029025897164302849478365210272967835420130593784625102458976542301226479865321022627896354102263689724510,
  3157854392610244892576431024578154936203163697854210243928675431031595834762102446297583410244429573861024378154936202443927546810243918457632031591867432502459286754310244419837562024461938574202459184576320,
  319789245316019839846752101943689754210318395478612012429875643102689654873120198194876523026637945682101941698574230266174965823031796438725102729654873120271286794531027118764953201241978654320,
  31596574328103042867543190321589364721029239756482103199876543210285987654321029939857462103158765439210304187645329029839856472102982958467310320953467281030896548732013003975846210300295748631029229574683102992958476310,
  320467539812028657986432103153476958210317427865913028746987531203054687519320283458761923028617896423503209465783210286369874512028626897415303179678254310315897645312028737986542102871789652430287268975134028396875143203059587614230,
  18939867452103199658732410260368975412025035876942102492986754310189196847523031917843695201902896754310260269857413019018695743202672765948310250157896423026717564983202491968574320,
  3177286543910264839765421022582954763103174285673910264539678421030693865472102939387645210317698745321026472985643102255398746210317598476321026462958743102254397856210225729458631030662894573102937289465310,
  3173857429610252496875312026549765813203193849725610200396785421027039857624103171875246930191298675431025229865713401911968573420307985476231026529678531403191825967430212987654321027019586742302001976582430,
  3159375246810242238756491031598746523102404297865130240419657823024229864753103151469573820240249768531024014967583202421385746920315186739542024023985764102403298756140240139586742024031956872402421984657320,
  261892376541026187219456302617831946520261981376452026179328564102616932587410261753149682026159236784102619513674820261971285463026147125896302615721498630,
  32567594328013246483510972325149570823632229534786013232547398061324253847901632313745608923221435906872,
  32994751038623288594376120115783492651003686539270143244693810752327783429651032475362980143263647180952,
  16858643927101556124379058333987653210433295432876101681683497250331152638790433102536897143309653208714,
  3379548031762336497618032533576984351202488734962150323638479120533478549023613308345976102,
  3408536927014339896437250133849761830252556739582140322837496120532678539062143269456281730,
  3434978532610322364859721034309758236143429784365210341965873214033198354761203220645879213,
  3479864327510346965743801234397456108323458946510273325849561027334478493625100367893462510155746251983033468943275103268639714052,
  346987632514034965978231043488569371420332874356921032769478521033238975264310,
  258986743150234394786120533397948526013337695871204335184975160233508659372140168973856410232489764512303249758624301,
  35398574326013478975426130269897543620133868954327013527659843210328867945320133178652413903229876325410,
  35489574106233337684329501352874965321034175486093123358659274013350957486123034997846531023449865724130233987463510234087652413903259768235410,
  354968437215034285476329103489468702531273956871023435396481705323519678325410345976832501433695628734013299653872041,
  3589857642103357857630924135649568207132336497581203350847932561035594523876101326738594102322634897150203657496810323268496315720,
  3614975180326337794632801535687943261503605638792410327856397240124896358721403598365972104,
  325485967310211545638970123659865327140364984365710234098547610323639487653012325189576340211505369874123629254786031,
  3678954376210366795638201435168597324103626583714290132965482713035975842963013239456287031,
  339465798321036417584269303390659738214364075486293132217965824303220795628431]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p4 : audit reps8p4 paths9p4 (steps 3 reps9) := by
  decide +kernel

private def paths9p5 : List ℕ := [
  35398465170323669687432510273897546103232979864235103655784316920361589642730135598673541203237689354210,
  3396954873201258695482371036679548031623666945081372339094578236136098547621033250946821735258194528736032539642871053579843217605,
  363857326149035896843721503679568734210364864752931026996587321403289568732104353957823641033896528374103439652387410,
  370976438251035396745810233699865423701354769854230134587954263102687635984120132794836520135547852916303684968372501,
  344927564381037191876543203726983754210372493857621034432574698102689187542630255918765432025560879452313716087945231344607593418234440573961822685087924361,
  3717869321540358897542360134186743521903529648725310370984376521035398547632103479563817240339978462530133898643752103439864372510,
  3495896471302368583749620133479356812403492986417035372976832154036813874690253340395618427,
  335695873410234669548237103698954713062369694517038233509853714623560956731824346194528736035629653781043722854907613,
  338417985326033840758962313381478953620338047859632133801795823643381075982634,
  353498763215035347896520313530978623154353189763542035317986250343530879653421,
  370378965421037017986524303671896473502367086947531234216748532903429647852310,
  369987635210436176983251403488479620531336758936241035967948253103687956824130,
  37457694283103734763598210114475369280137407964238151201865397240114173569820412008563927413730736592814,
  3777965328140376749265381037567438592100148754962013332753689420137385749260313689854276310,
  1708396547210376789543621037958963247101708069457213331897654132037898547621303311967548320,
  1609645821703177987642305138079548362103748957436012171749568210325685932764103318237564901368763589140202497465801323308473695210,
  380586947321033358476921033775984672103166596483710238028964375103781763594802333187462950337887365491021661946873502164198576304237719486275031640958736142,
  38496875431023839645810273174694572801338267439815203818453297610175647329815032264375891020247854391620098695348027109883475196023345347908162,
  38395874301623574875392160246879543261038675493286103857948265310184658329714000576543981020009764382501324648739105232479534286013265794328061,
  3897968542301071769543280134575694382013887943286510387658429713000598543762013816457291830020984537260135576543198203239854327601,
  3469748521603392958472306139168735129403725783429601390649387512038778532964100149764385012323673948150200996854720313348976425301,
  409846531702392967853104238379864230510426597482103393785932641038179532864101209647385102323763859140232486495710323247985326410,
  395976438521038889654273103859764385120170987543620132269785324013433968542701343269854370139496587432013222798536401,
  347956734182020297345628011099876543210397795648231004389756432103828693547102386863954710239658649317201758975326410355983265740116898547632013239876542310,
  3957896354210203789546231039078954621301089765342801382897542613004269874351023258976532401384389752460138428795346013989645723801382295748613004239784651023253967582401,
  39789542731603947845962103384895610327439873654981023998649217530382984361752007198467251031649846721503246964782105334495431786200668537264901063853726940139184572690313259854107632,
  2048956317024389985631207438496854120733999748651320393945386712004498647502133969763825410343974581602317498746315021099674185203177975438106237287569243013578746291530,
  74987543260140176985432013517659438201400637598241038858932764102499654387120135876325490132789753624013598795326401,
  739456821703133975862104340369875321043286947582103402864932751035584632975101149438675102359634987150200084596710323269845726310,
  296895641702340465874139024039758461302223957386421026096548721301379864751302400976482531033897458160233869746821530171986473150233797843652013569867325410,
  23268794532103956849752310261785946213013868794521033397986534102328695873140239497856314023584879635102358387694510233939856741023283957861402,
  358985732610429698751306242349587613204401958731620440584579613204029653872410139984765201334394786135020439867531042160974836510232997841605233839768325140,
  4056743891520350796438251007459647821033505946328710166695472810334078543906124043876591204394287469510339418476592031661945782603246196587304207419467285032460956837142,
  1179746510823366964851027325189654371023745698410273393486935172040254793168200007895362410024896735204133497853264013269758624031,
  407976538214011897654832010448975436210329895643270140685974236013814896275130020867935421035559672814303688759362410,
  40897452138603929546213087373954386702132754936807123625723896410009765391802436863450978123344367180952,
  134987653140240898567310424078964375210367694758012332989765241033456897530142373946857310202075694813023276549871032,
  40389514702363289748623501351945873106211694587310262519748253601345945827103640696481037520439542837160069954281730637495408316723839540168327,
  2229745610823369964750128340979548362104068965437102356579461038239678493625100098793462510098987645213014286724153903308637594021,
  2709876542310139985764312037089645371202978973456201336897654312041076984531023517895643120400854639712038197856342103328754632910,
  40478643520913529856724310410985763214021589576410233809857236140086897643520139798673215402359876423501288984376521035498547610324099852716340335987361540233387632549103849874362510,
  4108965721430215986571034228887956421304098796453102341857469032138085697214300869758642130405764583290139987659342013509765841320349985764321038297856243100429867534210,
  40189674215033898976431052410974836521040797438651202979643871520342876453190213797568241033499658721403044975683104236698753640123699785361402,
  37796874235014087986423501411758936421034867945820133498795436201387894637512037578362549013628756241390]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p5 : audit reps8p5 paths9p5 (steps 3 reps9) := by
  decide +kernel

private def paths9p6 : List ℕ := [
  3889287354610413986573241034279658432013889178345620376987624350134229568437014129854376201,
  410586947321035458796231043774985763102074495683710241028964375104121763594802354189763250441287365491020741965873402071198576304237719587364020710958736142,
  413579634281041168947523102937894562130138986574320137089754263103676987534210412975462318037029574863103673978564210,
  3496794581023377689541372037771945826303916984302715349189547620334908954726133492794580163377289541736037731945862703911984307265,
  394648793521041258769243103785876924130394607839521434169873215403949487653210412987654231037898765421303949078563214341398761254034129871635403411987236540,
  14284236590713596295437801359813495607235971435906824149465872310414307865912435902593487611429165327804,
  41698654271304158746325901278897543260113778954632013366895437201400874396251037397683524103599867325410,
  41789673215404018975413602086869537102429476485390124147648392501400986574321036198457601233969865714230351987461530236087562439103379876352410,
  401968427315036797486351203489578631402278956873214041586479253104069758236014139965387240140896538721403619652837410,
  33589753621044147854136092417958432761040996487123504169743861250336948675210322294867351023669864710352109958736140233795681730423929867314520,
  28198561370244188597263140281879546120330274685190234038769342501280875964321040297485621303369874561302361948751603233897481560323749786325410,
  419897563241023489567410323528695472130311768435910233597865431204189768435102380976483510222398467531203658763254901393987654231034898576431203399876534210,
  403986524710341895842736104199584372160347974385162011794857630122599543816720329948573601236997648105323379547083612133985427136034083579264011779685237140,
  25998764325104169874632501338974856103211689476510324186597841230360758634291026086794351024026759831402386875693421012098765432103279876542310,
  4198964327150358895623710438989654102732359685273104386984376152013498457620133449763815420040974582601334598647105323259847162503133974618305235697581364023929475128063,
  418586947321035469785013244085984762103073597483610241828964375103631874625903354398751062436398476521030731947863502069198675304240819487265030690968735142,
  35489654372103899875342610370965387421040798537612401189854762310365864379512036197648352102709753821640134976483251041696531872403469784265310,
  34890678452314079078645321407819675423034871986543204077169854230348618975432034880769452314076087945321,
  37187694215304178945632701204985764103239996854721034199768425130417976842153039797548261302709864375120260983756420120298643715203509836752401273984765321025898765342103469876532410,
  63987654321041726957841303561896745320356086947523139616475938202491987432650248198765432024809785642314170659874312396067495328142083592176402490978342561,
  164976854321006979586432104196597843120325769854321042175983264103935649738102350756943180234468459327101848974326510387897342650111598765432103229786542310,
  422976538421039968754931024209765324180203987643512039098764351023445986472310233498756321039738965714202354897563120397186957342023538795641203989754632810399385749610234429684753102333978564210,
  4226895374210421689472531029398765341202619876534201347598764231026959876431203713876591420358498765312037118675934203583978654120394986574312034729786453102693978645120,
  42357942631803526975483120421986573421041198657341202329865734102364387654291036338765429103632867543910378975463281035239574861203642867543910,
  415467852931037536845792101353756489120415968752413013597654832103759648573120,
  416975832164034695864327013668975436201369598743261040686794352102498765294130014968537421038757692814300058697352410,
  367987563420136757896342014116945872310138965487310238897864532103769765432180,
  3289875643120347896753241033969857431203477698532410339589674312032857896431204216945827310261976483510238597654832101709876534120,
  36489765432013647985643201364695874320136459678432013956297538410379986543217042398543762103959067583412,
  37079485326103707948532601370549873261037054987326012939768435210293976843520138889657243103888965724301,
  4139765432810413976543280141363954728104136395472801,
  335908657423140990876534214097189563240335618975432040961859732403355187964320335708569423139071895642301089876543210409508679342142098765432103909087654321,
  352987546321035298754632013527894563210352789456320135258497632103525849763201352485796321035248579632014226795483120422679548310239598765432103959876543201,
  3983576924810398537681092439839765428103985876301924398517603892439850761839243988576924301398856729403139805672948133989376810542398897654230139889674520313980967452813398987630154239891760385423989076183542,
  37549763528014249865432710425987543261037594865327104258965342701424897534260137509736258413759083265714,
  42778435192601194853692710424495316802737598324765101191835697240373268439710537306483917254269743186502,
  1477869543012276465982731036856739480124243691548207428986532714041598436571024279876430251147089645371236806374985124269467235810,
  4285378426910377658947012342529654318700762687459310428138742965037717984526033772598471063377078945621307616784539204258356497210,
  39175843609213875746329810076583642790101068357419024309874652301391285436907142995432876103871476328950362954263780101003857491620760386429751,
  14698456203714326985742013406594762801343157439816203879453287610127647329815035964375981020138745390621010694538027101883642975013343456819072,
  819857436102392974681025301689456217034277845691032433563287491038187632954103736947385102119973648150201389564710323349867524310,
  82965743182041696347518020229876543210435795684132009789765423104345782439601271863954720143185649371201278975236410355893247650111998764532103689857642310,
  808975416032432897534261027787954610324328695423701400945387621042987536491200968753649021433857369412002185736940212719674821530147967583241043487539641203728753264190,
  4358954372160401895627130443078543019622779685712034078964385712036996487502134319843716520408985471603234598476215030229564087213427847316905214798740265131469875213640]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p6 : audit reps8p6 paths9p6 (steps 3 reps9) := by
  decide +kernel

private def paths9p7 : List ℕ := [
  2747864319502389895731206443297853120643908793654210079964387125002397548612034319763825410351984671502301697648305123669647812053097987426510339297641803523918764215390,
  140897632510443087561390422957586341902389968742105305595638741204298652749310367964875102309195768241030159685721403017956783104234696583740124069867351402,
  4345876329140123758946201301836874592104263176458920123069845172312315984602731232689457103434927638541042695674123800189587463120,
  4369685731420091987654312042868745392100238976543120279879543612040778943561023498795643120429675283490138798765342103758765432910,
  432986540317243596843275101299643875210263964387125034996748512034369743826510336947581602312396748315023299476813052022978436510242785749612303929854237610,
  4366895437210408789456012342426549318700103987652410436198543276037719856437024082984561073377089564731201018976542304247564938120,
  26319875432603613984756102436189764352036128945760130219768543210431187659342037319876543203730897564231436098746325126308974536214310786953241,
  43087643215904118693754210279965387241040796548721303489854763102436965381724009198647352013779674823510428864397512002398643752014089764283510,
  17987542360143679564281300567965438201015765948320125775892643103819564378120332857326490137379853624013278796325410,
  136695873201443746597823101125964837102427487659230109229857361041360985723614092195876320443498542761304159843765102112194687350237439856710423740958617342,
  18097854312604387968432510383697452183004665974381021259563287410176685329714032765473981020046483271590013679438215033086342975013266834519072,
  478975432601440869523714026287953461024397658342901221958376241025095748621300159784653102126956382741043196458271300069854736102360857362940137497843625013569864237501,
  21889572361042278956012374439758436190244287496325104418649732150396954381762010285376249010079854720613146976483015204595431876204069548276013064984627150318096472810533569547018623,
  578956231704432897610325426296854721034429648735210393976382541001798647251031129745821603180986573204103897432865101079854376102346974628150338398563701423379564108723,
  8789654721304098946571203008987564321044197854236014389578426130252965842173044097548163204169684375120026983647520121487532694104029836752401361967854321010698765342100169856732410,
  75967543281013196745328013379876453210440796584321037489764532100078796452310250865943720144357321864901767894326510381879342650111498765432103597986542310,
  25289675314201368956743120088859467213007286954731024148476523910444765984310240397685432104438756243190400984576312011198673542014029756481320336985674321043196874253100069876534210,
  444987463521008498473625104409847362150401895746210307098472165301138957326104335896731052440398762014534389842736510389895374610213689647205132279874610352008896237150443298710643524147869015432,
  4358957621430027896574103243886957314200928695741032093854967213003986594721033359658742031442867593410222197846531204338765243901393956487132034896748520313289876534210,
  141896742513041789745261030679867541032444859673214021896875410324377546983102441876953140244295478621300629568374120025967358410225098763514202719873561402278976845103236998576342102519876532410,
  4452785469310227198765432022709785634214413945687210061296543871039629857361402221986754320100296843175022209685734210669876542130445075864391244109548627134208769215430061095634781210009863471523960958371642,
  44439768452104451875639240409398746512006539874625102521987463250294987654321041719874265301031987645320103089674352127498765132404440798642513445078653294108598732654100650894765213409089476152325208947623514170894725631,
  2537864931502384896741205317897853260141739743865210382965387124005698547612031579743826510339974682501310697648315023749657812043106984527610338398753602413929856327401,
  3846958723104172596438721008159647821031075964728103446957643208138419857326041722946378510433985427613036498437651021071946782503064196578304208119467285030640956738142,
  25478643925104388975423601333876453291016597865432104478537264190380965847123043895684173204369863475120163987436520116797843625101569785362401338986574321010798765342104089678532410,
  161197654382034098765431200641897654320064087956432138218574932601251798432650362968754321033198765431201610967453821447964387215038208759432611250789342651,
  247289654137000838957641024383859641720008285967401344829754816303862986735410185197853624009698765432103291986752430329096857234143808954612732470869451732448095784136218509873564213860968375142,
  18789572316042378957213064439857639401244886492731502209843765210386965387124000697468521031869643827510328964872501309796578314020079657813042046984725601335787549620313839647218503,
  45093628417500259874652310026946875213044179465832100456987542130448749568123018687965431202387569841230100687954132018587569432104497983625410127987654321017597584631203557695841320,
  1579875462310038964875213045059467281300558976543210402794658123027576985432103966894752130386785946231023976459831204316874952310111876549321017698756432103819658743120,
  1639785642310062976854213007979846523100618967542130450879543612017287965432103507596841230442765948312038275896423103995764983210220876594321018498765432103879867543120,
  2369875362104208897432601527598476352103998956721340027985763210444198572364103588957246013178986742051304789671320544488953762140140985476210310398527361044038962701354187986437150238489641730524329860417523,
  783978465210156389746521034436849752101252987654310156198476523007817948652302919658743210344186947523045196532874104059654387210429976548321043397654382101251896754320,
  21398756324104359856723140301978653421041996857312400849678532410438976853214045185347629100399675842310409975683421045097683542104079867543210129978654231016197865421303479867524310,
  4424985763210080598672310416559862731042375986347102452976832541044697653248014049768320514291987365241044218956732403639874653102067198572360416508967231540670895273614080089627315443098742365012370896437152,
  247498675321039749675813204504962538710082397685421016739867524102471986572340451974832651006529687543100651968573420452985476321039729678531404501962357840365987465321016719865742300821976582430,
  173938765421039391568472301736378954210390936754821038598765432101737296845310393629857413017382697453103935289674130393816594723030398543762103907295684310,
  301895647213020689546721031139857641032452648573192004796875410322727658394102448875963140244897468251300389568374120026976358410204597683524104348752649301353964875103212398765342100469876532410,
  440897643152039789746215030579876541032196879542613041987945261031039786541032441976843510226796548721301639865374120157986357410238296873514201869783561402118987645103236698756342014069786532410,
  4539786342510236978645312045278563249012899863754210264985476231035298675421300398974653102205987563412041889746352014359865723410027987654321008898763541203808974365201438987635241009298764532103589876435210,
  453896571234018798765432104489684527301265965841273044095648712301959743286510131985437612035098354672013479583461720025983457260111298765432101679653417820402983452760116098576342100409685732410,
  2838765419320140987653412031276843951204108794536201401978654312030095648721302858753964210370986735412005598734562014369785462310056978645312041698754263104158765423910,
  28669857321403095789364210209698547123040538764591023716879425310437976548320105759876432102862897536140453489752163045319857246302091894576230405978465310228397843625102729875462301302987654321005738967452102539876532410,
  701895764320065289647530122918697543200651869457302455287695341040598657432013991957648320220298756341042998672543013429865743210229089674532107008597463214550867935412454964358712039909756843212200978536412]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p7 : audit reps8p7 paths9p7 (steps 3 reps9) := by
  decide +kernel

private def paths9p8 : List ℕ := [
  45318795243604049768543201072398746521022939874625102471987463250341987654321041919874265300671987645320067089764352143098765132404530789523461454987562431044798762543102290897465213072089746251324708974623514190897425631,
  237987654321045396875431203849785632410397965841372045594538762104218693275410161985437612039398743652010759583461720062978436250116698765432102108763295410061987432650107398675342103439685732410,
  28478643915204358967432501354985764103208097865432104567596243180410965847123043597584162304288763254910079987536420108298743625100789875362401353985764321008198765342103779768532410,
  45187654329102899876543201352897546321045657693412802169876543210447684735129009359786432104475843761290093497685321045137645829102894875693201352697458321042198765432104119876543210,
  209987654321021389756432014188974653021087978654321008487965432013808794653021442976854302144786547231902649764835120409976584321045596743852104079786435210173987653420117298736540213679875643210,
  4587896351420314875643129020598765432104577465398210085857643129008897856432103177658423910264876953420128897584623104548435761290219976584321045597654832104509875643210195987564321027998756432103709758462310,
  45736457982103804976853120229496758321042838674592102103875649120229298756143022919857623404578647593120380397865421038029586713403801956872430229396578412021098765432104289864753120,
  45838675942104184968571230070497685213043639857642100753968752410458187659243041029867534104183986572140410196875432007039678512400722975684310072195768342007519867542304361958762430,
  216928765431009352987634103634987653210423487695321045658769341202169078564312447698743152009350896734124463976542180446297645318009332986754103633987564210378987654231044719873465200933089765412,
  29059867432104512876354910458578936142020949876532104579764385210087498763521037198765314202902897643510453298764315045318967432504519783654210317987436512031198765432102092896753410284987654123008728967354102549876524130,
  1978956412730440895471260316589576410322178675432910266874952610344185497216034558743965201442854697123044887459162304319857364120185986347510210097583624101939753862401116975864321017498576342103459756832401,
  4533798654210432198576342043209586743212662956487310156296543871034429578361401171968754320193298643175011709865734211029867542130453078956241326609658437124439854217630156095634781219309683471523440975381642,
  265897563142017889657431202198594627130201869543710240387956431204398657432910455856497231026787549631024438743265190126984376512011198543761023869785462310171987564321039696748253103519765834210,
  290879536214044478954621032077865493120454863752419045287465391204449758126340435987463512023898746351022659874623510266987653240129689765432101419854376120230876425390119798743625104489867352401354896745321011398763254102779876324510,
  433897625430112971986543203653987265401129618975432036529783654014332967854301390916754832037698765432101296098745321129708964532145698543762103909076584321,
  45778534926104348925764310437781459362031884759631202566327894510193832579461019363275498102767814593620434392754681025661249875302304928675310193612945783023039268574101938124975630,
  29287596432014438763452190319987654231028598765423012809876543210292379546820112648956732101263859764210458965487321030996548732014005867934210400487639521044327365481902579876543210,
  196987562341014198675231404587584926130206978653421041796857312404449658734120440967853241020196758432103198753964210450954827613029798765432102639786542310131978654213025998756243104169857624130,
  4396873245910217687235941043958793601242176783295140439578390621421748790126534393876592401439378562904121737865129042172876943501217987426013543998750136422172789634051217978240631543997805314624390789145326,
  3006875942310300687594230131348695273104004978635210400497863520140059867324104005986732401300389754621030038975462013002859743610300285974360140029678345104002967834501,
  28687964215302089786542130310865794213044487694532014048756491320292985476231020598647521302399875643201455985762431030098765341202679876534201418985672143028198765423104179865371420401987645321044098673254102629876435210,
  41189765432104118976543201411798564321041179856432014116958743210411695874320141159678432104115967843201,
  45597645382012219876543210450896753241019589675324012237986543210450769853241019576985324012236897543210455467953820122167895432103069654873201203976584321042095643721803889876543210,
  453978523164044576842395012087896531042307865734912044586573194204559863754210213986475123023989647512032019874625130399986752410319698647315202388965732401215987654321039798742653104419876354201204897645231021898764352103899876432510,
  1974957681230450897432651045059427381602024986753120450693724185020239785624102143856749120445987546231019739867521404453856749120197297856431019719658734204501923475680214987546231020219658742302022957681340,
  2861978654320307976854320145418654732904441986573420292298763541041019876453202752987654301206198764352027518975634022959876543210286079856342130818657394204549675832401444089675432130806853749213149876325410292089736451220608974653214100897463521,
  42258796432103066879452310216687945213030397654381022195987634120442598763420141979865314202345987643210453487963152023658796420314533876941520236487695203121939867541204423986754201419398567142023449867532103949876534210,
  0,
  421897654320123289765432104229856437201395987654321042179856432012327985643210421695874320123269587432104215967843201232596784321042253964872013957496583210,
  423697524318042369752438104235679432180423567943281042359764231804235976423810423297465318042329746538104234972563180423497256381042342795361804234279536810,
  3069287653410301519876432029139876542014592865934170454598743612045698765423103069078563412301508967432129041978653204523976854201290319768542045229765843013013198674520291298756430141298765432102903079865421290407968532145419873465203013089764521,
  4517986543210289829765431028981967534204516987453210289729856431045159847632102896295874310451498567321028952967843104229285643710413987654321028961985734202897195863420289519768342045998623145704229186547320,
  3202764359810308378456921032147859632104589785643210309978564321045898765423103099876542310312387564921032096753428103089876543210310987654231032097635482103089785642310310978564321031027845693104582784569310309278456931031297846532103129876452310,
  3218964537210321896453720131389675423103219846532710321984653270131398765432103215978463210321597846320131369824573103135928764310321394678521032139467852013137945826310313497628531031329546783103139245673810]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check9p8 : audit reps8p8 paths9p8 (steps 3 reps9) := by
  decide +kernel

private def paths9 := paths9p0 ++ paths9p1 ++ paths9p2 ++ paths9p3 ++ paths9p4 ++ paths9p5 ++ paths9p6 ++ paths9p7 ++ paths9p8
private theorem check9 : audit reps8 paths9 (steps 3 reps9) :=
  audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (check9p0) check9p1) check9p2) check9p3) check9p4) check9p5) check9p6) check9p7) check9p8

private def paths10p0 : List ℕ := [
  498234610750038957321604002159274308600174539826100008675439210,
  9975243816000394236810750087954283610007493621780500665987432100059017345628,
  1496475831200136974852103012679324850101164957318200108659342701,
  10973812406501739264850170114983512607016479382506101563592487100058657241390,
  1148973621500115789623104000610934287501109782361450189543876210,
  205976482130019849375160200287396415020078675931420,
  17897562143001285946271300088695437102022765984210302186352741900049756418320,
  98956327140013895326710402386943712500169658231704021736281459001195641287300199652147803,
  2379835026140228947306251018783261594000689347026510209872365140015985476310201498532716400019827651403,
  2892438510760271952473086026679328451002556972138040243695017824,
  3297523841600259423815076031795324861003049372618050299365082714,
  3789476251300369874265103035769324850103464957318200337548239601,
  39867594123002920587936410335086791324038603794852103906795142380381039784526,
  3998532617040348967321540040739528416001956928130740243596082714,
  429746821530041875936140203068957314200277869341502,
  44895672431004389745360120388796521430035875942613003184695371020289576814320,
  37895362714002689654271030439682351740040964852173004295138267400399846327501,
  36986532714003289546271030449478326510038965482173004185793246100199783426501,
  4667983241050457635924801029354870921604609738214650450369528471,
  4839674582100461674953280048069478521304796587321400460769435281,
  505976832140025869347150204987395426010498476931520,
  48489763215003248796235100453974682510032089726315404808793625140450947862153,
  51875362914004583957206140489358427016031936482705104696851274300499621587403,
  3189756214300477684315290050869425701303296458371020309758624310,
  5496538217400536982143057052739485201600445971236080246583974021,
  5898347561020168976245031022849573601201397842365010578569374102056974832650105587563194200549876543210,
  6079845361020159867345120014978342650105984597360120179738246501023965387420105596437285100399876543210,
  588796421530059796842510306298637542100619854762310012987635412005289743651020409857361420,
  579845372160015859372061406175498362100139358247016008946382705101096852174300539621857403,
  56895673142006096875421030627643985120009964583710201296352874010349758624310,
  6596574831200644978265013063679324850100365947318200535479361802,
  68398746251001027549631800680894726513067956873214001005794361820669543287610,
  7187964512300708794362105069786942530105778596214030666753842190006783596021406598372560410168975614320,
  35896453712003689563471020677684315290064859364710206996538724100079758624310,
  36987423165001389746315020689785326140009879462510307196583742100179574821630,
  63896453712006889563471020709687542103061963587240103597352864010119758624310,
  7392438710650491952643087072769483251002856971238040001940367285,
  7786473915200769523761804075796548312004658936417020746549837210,
  8089654732010799836725041070769483510204595876431200788649327510038976834250107597638245010119876453210,
  8287956413020818793462051061786945310205178563491200747864953102018785364912007897645832100729876543210,
  79896543170208196875312400439783246150063943528761007695174286300739348625701,
  689864231750048895463170208096857321400829548376210044965832741007785793264100119873426501,
  84894672153005285967214300638759426130026875943610208386749351020739765814320,
  728973521640065893624170508395862370140859378520641001962583701405494827156300499627148503,
  50986243705106498653271040858697421503084937852604100296738254100279637825401,
  89682357409108898763245010877594836012086978362504107876395281400169748623051015956782340105587415293600469876543210,
  918946527130090894562710305975968321400888759421603079874592163001194683175200399763518402,
  80978431265002387954126030829768354210071974836251008986537941200389873265140016987436510201798632715400459853671402,
  608965732140070895673210408684975216030718539476201091936852704101095837164200338526794301,
  758957421630014895462170308796857321400828649375210090963852701401098673254100469853716402,
  9387964251300807895426103092876935241008778594621030748963752401066874361529001398753614200489857316420,
  9478695341200448974356102067864732519004783476259100929654872310]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p0 : audit reps9p0 paths10p0 (steps 3 reps10) := by
  decide +kernel

private def paths10p1 : List ℕ := [
  94785429613009089754361020688796321540093965837241001294578261300769687435120,
  9189674351020958796531420037876934152006294658732100639657284310,
  95987234165001789467315020869786435102014957842163006186349752010569754826130,
  369875346201038894763502109286974351020859785634021020976843520106986549731020319674835201,
  9487569243100848975346012036879632154003596548271300429687435210,
  7097853261400819785421630058895731264009398437652100958945276130083895726410303689425716300888965371402,
  98679425381009784963271050992865379410098197245836009709436217850969548763210,
  102936258410700794382150671017932458610034498352170610047938521600999520683741,
  56932658410709794832150671057924358610104493572180610347389521600052481396075,
  10389576421300588694375201109859672403110884593276101079768432501106843697501200996748325010979876543210,
  11489643752011139836725041100859764213011286493275101119678432501110845697310209897648325010039876543210,
  1105793684021109593468271000739654218701101739864205109094386217511586492175300070956241783,
  1118956327140107895362710411676498325101139638240715109865293074110495842176300349572418603,
  117679485210310689743602510968756349201006784956103211089457613201129765284310108972658413010598765432101019856743120,
  1064795683120113384569271009729654318701060759863214113085496217311587592164300970956341782,
  11497854126300587985412603117985763421011698637542100989874265130008897426510305698643715201028954371602,
  118598437261011935486791200298506392174120670893125411930489167251181984736250,
  1258973426510124894632701512389352407161227649832051121973824065100394726185300259274518603,
  130879652413012978956431021287896430251127875936142012689674305211187543628190006986574123000998756432100329857643120,
  1327859326410084895362701413189463207151267659832140121875492163000794863175200309386417502,
  135879562413013487964531021338793450261118764531928000697586321401279654872310122986573142000898765432100319856743120,
  133968754213013195826317401299354876210125963428751011984963175200039748326501,
  128958673214013493584762101328697325410123964582173012087539264100079873426501,
  1359846327510084987643251000997856231401309638472150124965872314000895678324101198657439210,
  13667932548100307498325106137287546931013619723584600300943821576,
  139967854321013743658972011207608913245138951643872013990783254161389016874325,
  14289654732011219836725041138847563912014176598324101287648935012136976834250114096728345010349876453210,
  14489754316200378975432601123893752604110097864531201268649735012101976834250114396548732010309876453210,
  142978431265014387963125041468657243190134874936015214597483062511369872365140100987436510210298632715401388746951302,
  37986423175014089564317021468437265190084964852713013985739264100349874326501,
  1458965743210131985723416010296875321401418649372510101976853241014494623817501398576439210,
  8897562143001287954361201489684257103147956837240110596548371020979876524310,
  151789643250112287946520311439758642130150974582631007479648351021498745631290112985427631005089674253011079875643120,
  1521978653240153987654321012728659347101471986754320147089657342110819854637200479874653210152079856234112706853974121080895647321,
  1349786415032128974836201511078596124031536753842190149684375910212398372560411099857604231,
  6097864325101339786432150058986743215015089467253101528954726130130985427631014889674253100379876354120,
  13597836514201549785642310117864957230115287649351200748765934201129976348521014498763542100129876543210,
  14778964251301519784326105154876945231006087493620150966843759102006794681502310398756413201008957614230,
  102895673142015186975421030628543976210098965483710215596532874011049875624310,
  13689756214301567586314290050978534610213696458371020259758624310,
  1148796421530145786942510315787426539100749854762310155987635412012489743651021409857361420,
  1468673541290116874956230114187549361200627856934102150875639412015776543829011259876543210,
  14238796421501112985736140142078694251315798652743101570783564921153987546132015698754163201110897536412,
  98897562143015587954361201488795346102154956837240110196548371020039786524310,
  102389764215004038697425101583974682510040089647215310208794625131580947862153,
  1018956327140020892365710415883956270141009658230714159856371942003994671258300029512486703,
  16296231840751617954382610019493671280510947389251601604651803792,
  164965382174016339725846101045968213704107739584210605445921730681605864793120,
  166683527409108689736245010237395486102103879632405110872694385100158479632510165854672193005593421587601629857463120,
  5779386402151477594832610086839526071410393486270150168426930751165746218593016494652187300109621748503,
  584798653210086395468271010429465318700580789563124086094586217302198432176501040964351782,
  2279863251041067985421603166865739142014798437652101059874265130161894726510316398743615200178945371602]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p1 : audit reps9p1 paths10p1 (steps 3 reps10) := by
  decide +kernel

private def paths10p2 : List ℕ := [
  14898765321400959854762103104469378150205387395426011646784931520,
  16886597314201678534962701111697458213003967943815021628759432610,
  148987423615016189465271031138795431602163965842173016785793264100049836725401,
  95986325174004089564317021169548376210052965842713016885739264101049784326501,
  16190876534121617289563140161628597314016150867934121159875436210,
  110984537216016194826370150209328647015169836471952016297852164300029512768403,
  1055897623140014589326710401448396270150153947682150105087926341501509748625131659865437210,
  16389763254010758932765041112769354812000187946531201547649835102169863745291000197658342011598654372190,
  114986573124015895864371020759568421730155974328651016886493157200049834527601,
  15187953126400227895312604117974862531005998573162400759874365120086987536410201498643715201589857361402,
  1198754392610076968451370217179648531201706742398501,
  1735497863120125765932841007376594318021726845932710,
  175897324601517489372406150658795421630171859742160312985693742010799678425130,
  81896754213013389576321041759386257014170963528741005397683254101729537816402,
  4389675240131318976450312064879632514017387962403511749768521430,
  1398647931520042951376280414069754821301765782349601,
  769875324610042986351470212465978421300046759831402,
  779876543210155357964281015515974682301779654873201,
  1399875463210168978546321017896587432011579543287610,
  178783541692017778345169021459586732140158874952160304697683254101768752694301,
  1799427651830164948675213017579263845010106987542130086769458321015265498372100887659842310,
  104985764213003479586421300916798534201172869475213015065439872100837654983210,
  1798967342510035896753240113076983541200937698543201071765498320117087654923010217643528190,
  144946275183003994687521301747926385401046698754213015876945823101807659843210,
  37985732614010189746251031778376415920064978423065118097685314021029745821630,
  178876532149017398547321601409785632140040975863214014196548723100269675832410,
  1519865732140180859742160315485394762010919478526130065946582173007786539174201649837526401,
  1358945327610090987643251001397856321400229568743210171976843215017996352817400769786541320,
  1236957483120182769843251018187945316200028649352701,
  18962430175122958374612007295842376100769614327850181962531780417291732650840499251730684,
  182983542760105089742360511738932650741121869543170204292574186300289438726501,
  120387564921018327569438101831749658320,
  18475864291030749753862401118561374908218398632754011708937564120075985327610417189352706410459854716320,
  18598753216401838697425130020879453610213485693724101819567824310,
  182896754321013297856431201824965783210,
  18289653274011858953647102128869574210318393752864010199578624310,
  9297853624101267985462103069984372650118298372654010359874365120038894537610217498453716200329875216430,
  1846784532901023987645123012797483652100879867435201057984673250107898523764101799857416320185987642530117598547631200489857641320,
  18189132746051815192376408160345670918214995487632101699543218760,
  18539478625011622456973180185149872650316205496371821539543287610,
  156196835247015691654873201560963825741,
  1568753216490178873641592018598642307511429586732140186854739160213989653174200399583726401,
  14389543721600858935420176180948235170615975381264900349651327840025943126870504691542380671819314820675,
  1838932546701136894632705114089732406511867584926013138754892061317689573164200279512486703,
  18058692430711005824693701033285961374006907954836211801896423705069175984326010018429630750330814973562,
  1876793458210164879542130616465791423800053576091842187193758420616409572143681870379845261,
  7697648125301898735942601188697548213005476983415020975679831420,
  908963725014190893742061516387964215300568497621503187876942513010784697251030889657821430,
  18789536217401888926341705088839642071519276498352101919578326041103865293701416494827165300539627148503,
  958923641750163895643170219095862417301929548376201107964852713007695238176401649846327501,
  1488962437150105894562710319186974215030909478526130187965482173018985739164200549837625401,
  19465972813400247804523916041708913245619405927184361939562143780]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p2 : audit reps9p2 paths10p2 (steps 3 reps10) := by
  decide +kernel

private def paths10p3 : List ℕ := [
  19887456391201978695473201193847652391019676498325101957348956012032967834250104097628345011049876453210,
  20189546317200368974532601171893752604120086947532011099786345120199865947310216397683245010199874653210,
  20389732465011118947326051038893462075119976948302152027538920614198859472601303992485167301629672148503,
  4489643275100918953726014204893642071520076985321401977598632104202769482153016495763184200349346817502,
  195895763124020495862417301719458627130203963248751019495238176400549845327601,
  919876432510111978563214010797586321401969365872410161957683241020196372815401949786541320,
  168967854321002958603291472057608912345198951643872016890783254161989016874325,
  20989745316200958974532601208893752604110397865431202078659374012105976843250120696548732010259876543210,
  2107859326410052894362701520889352407162077649832150193854271963009794862175300309275418603,
  197978431265020678963125041168759364201211784936015205987493062510319872365140103987436510205698532716401988746951302,
  195968754213020896485217302119354876210210869327541020587593264100979874326501,
  569857632140059968574321020896874231501968549372610105967853241020996325817401688756439210,
  1898546391720194952376180420879584631022125893641702,
  1193846759120205378564921020327659438102031769548320,
  194897654213019467985421302106945872130,
  204897523164020385964271301888795436102211856937241017097524863012129678425310,
  959875436201111897643502103797835462011078796435021116865937401216197684352012139563874102,
  1489876543201124897463502114886974523010528794635021214976853402119286549731020269756834201,
  1908956231740043892634170511395874216032138639475201214856942713016295834176200539538417602,
  201942567183005494857621301907936482501162798654213011376894532100797649852310,
  11965784213020959476281300047945681230090769583420121268974521301917659483210,
  2079854376210124983542716018893842517601949316245870053975231860421292716380540279523160874,
  213789546213020097843612051928759326401199875932610403598632754011708936475120163985327610407998362705411099874316520,
  19969583472011117938542160119782359164003378452916031627961253084199298537460111119835247601620916235784,
  8898435210762068594732610214839724061519194683271501049763218450011972531860402893426180752129135240876,
  15589632475010988946327051075893264075121786943721502168547129603215643972580104692674185300549542168703,
  217497385126018849872361502162873456901217079835162407428734965010741784396052096987326054117798732165401880892736514,
  777684351920099780452391607770891234562165964827310077078259431621695621437802160968472135,
  3976854213009789675421302197695248130073769584123021476594832102186754983210,
  209893264175005689724356010148927345061206769438510201587965240311657658423190220754386291005583421697500499874653210,
  219894372156001789473256010138973425061222769438501208886973254012217659834102103967832504105595672184300029876543210,
  2208764395102221974832165022298537612400129843276510090984327615021889263570140729863271540016895427061310598523176400019824517603,
  221685943710219178593421600036943152870010791543280601069514230872212895473016191089532461716598217435600030934125786,
  179895643172006889754326010658937526041200968473510201697863541202238659327410187976834250122196458732010079876453210,
  6898753462011878947635021093869437510219197856340212246548397210188976853420114786349750120089674835201,
  2256894753102221978645213015287593264100666837254901006896735240105789457623102248659274310223973458612006489735642101879856743120,
  93978546213020078954621032259758632410192986372540106787531642900639847365120187895437610217598543716200099875216430,
  227795843261011479483560121588972634501217769548320119876859240310458279634501215753462981022672639184500539857463120,
  2296825374901202876352904122876958324100807594836012180978632450122373694281502167468521930100973682450122686493172500109876543210,
  13089456327101559876543210227849563271001297865432102308459672301203976854321022885469372100639756842310,
  1309785326140070897453620111097863502412319857643210199986734250122398432765102019854716320064987462530117498574631200139876541320,
  23176984531022179783461250217984735261022987546329102309743286510078973428615011297324816501449845217630190987526431006598674531200149865741320,
  197985473610221687652439102327598432610151749853601204897824365011029728346501217935687410222686325974101649876543210,
  2218796315024217879542061315497483625100828759361042087974830265122986537941201879873265140216873625490110198723615400159853671402,
  8789567432102049875234160228968432751018797865324102329468372150017967852314017994723816500778567439210,
  1359785426130071879635410223397843602511999768352401057976845203122298657423102239765284310108973548612018898674532100209857643120,
  2338965734120190987524361010696875432100659784623150219943628157020194523187601898756493120,
  2139765438201201789632451006378965234012013869724510063586972340121347569382011159645372180,
  8187953261402339785426103106895732614021389537624100648942576031190984357601218889652714302188957261403,
  22797863514201479786542310232876934512006187695342011179645872310211976538421020998756432101559875643210,
  70879546230108797864520311177859643012022896745230107189637451022248753964210230976538412017787653421900909876453120,
  5748973265012174987625103217379861254022036875190421173786954021117286794051311716789054320511678235490057097836521405717893526402170879651234]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p3 : audit reps9p3 paths10p3 (steps 3 reps10) := by
  decide +kernel

private def paths10p4 : List ℕ := [
  22587693542102316879350214061897365420107197856412301997894652103069897562431012978956140322139786521430221798562140311097832650410239876215430,
  15189764325101959876432150114986743215019689467253102328953726140227985427631014898765342100959876543120,
  2275946832710052497685321009849675832102052875649310098198576234022719386472500521958672340,
  19738796421501072985736140197078694251306229753864100620793586142234987326154004798765143201070897536412,
  2323869542710163496875321007549756823102321896457230163198657234023496548723010751957863240,
  60897463250120797864521301969748526310061796843510223587362504912069856742130108986247531005098756342101119876543120,
  144978653210209693472815020959432718601672856749310235968745231001419875623401669854762310,
  1959785321640106789642150323467583490212356857391420211986475321020898753641201138976354102,
  1969876534120062987654320111669784523101165974862310196387569412006248756932012109876543210,
  22957684319202225789361204222487396102516528745169302152763954801229076582931423628763954012361783695042089976328054115997854163201659786325401,
  114879531264016667843195020878769325140233875932164023698537642101119864275130191896527410301398642715301808956271403,
  135879364152015487956324012278739641520147875963240122897548361201929765834201236976548321021998765243102039876543210,
  10589674352010988964735021101869743520100986947350212307549628130218976853402123685639740120839765834201,
  2098967532410155896753240114486973425100128697532401236756943820108276549832012378567492301,
  233986573214023575864319021749382647015237973528641016297683254102129538716402,
  219896754321020389675324012117693548201129763945820123876439852012378756493210,
  190897645301220489674503122348574361290175978642153023886597401321909768235140,
  22887964513201928794562310238976843521008297486523102329765834120061976485321015297654831200749764583210,
  92987436251023887953610420609785312640225984763521019789573162400688942576130202876935410203789245716300889847361502,
  2319678431025206973841602522297348610522379863275410107984327605100998423760150858936270541086893427061501589432176501697831596402,
  239598437261020534785692101373456879210205670892135420530789256142391984736250,
  227879562413021178964531021957893450261239764531928009667485391202407543869210207896573042109898765432101369856743120,
  21739847562012269876543210204298746350118698743651202418756493102217089746523124096532874101849654387012145189547360214509845376122040894736521,
  203498532760113898743561201989874351620241874659210315797632854101189763254801239976325840120308935276411789873216504,
  24298564371022109785643201125586974320112548679532012423854697102,
  131895723164020886974215302427659384120218867943510223796524873011729687425310,
  1958796421530133786942153024297548631202389843762510203986735412021498673541021739845371620,
  243789631254024287493652101268749360215207875930621406398632754012378973465120026986237510412198362705411938746295310,
  24468792351040629874653210242897654230119287945621300827984651203154987562431020779846251032069875621430147987526431012278942650131439785261430,
  2449687432150243973841265023697438652101259853276410091984327615021489352760140089852371640100895427160309898523176401038954217603,
  11278952364100609874356012057798653041224479584621032219867531042231975486102308798457361020558976543210131894763520119098743650211809875641230,
  709874631502199798645103210887596342100699768453012133893745061222596548721032438956740231233984637051204398756432011919876453120,
  2488794526130247678935410219987965412302467648925310153683725490111857461392082457549862310199896573241018589735642100389856743120,
  249476859312024798457362102033957428610119985763241024717584692302031954782630,
  25056794281301856897534210248496583271003849768532101202875649310185189573246024819685372400381978652340,
  24686459372102028256947310250987654312024998674325010336983574120033493875612024692548736102029365874210,
  2485769483210186475862930113847625893012516835941720033987654321024817968432501421795843602186087695243114207594836121380896752431,
  245845693721014276985431022415876934201142368945710225164789352102499867432501202938765412024592658734102419267543801142518973460214241983756022026178945320,
  8389254310762188295340176243854973062125275968243100979753218640007975231860407393245180671729135240786,
  2447895642301243978635214015087493265100968657324901006795843160223098632754102199843516720173897236450105698675431201029857641320,
  2546957842130253549876310221267495328012374763298510,
  7965874213025679526481300287958641230255769438520118157986421300857654983210,
  179897532164000889476325012548974325061258859632741019185967324012228649573201257865732904101686759321401819876543210,
  1758945621730255895263170425975968312402578947621503214954782613000395683174200549673518402,
  2318795643021259897436250115297384265100068769345021149682735940125897642851302569843617520253896237450116398765431200179857641320,
  200698573214009457893264101486985327140083598642710326068792415302576879431502200189753264014818935276400831894627503,
  197598674321015049853726102635879362140262578931264009549876325102619876523140197189764325015018935726400951896732540,
  2609876524130261687945310217267593418021724573961802,
  204879634250120449736825010535968742130053469785213026395487326102579658743210,
  448759643201044379546820126296548732100949654873201,
  260876923154025489456317022189586427103255957823164018987693254100739835726401,
  1759847532160264897536214025496875231402599658743120188976843251021995237816400769875632410]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p4 : audit reps9p4 paths10p4 (steps 3 reps10) := by
  decide +kernel

private def paths10p5 : List ℕ := [
  25689567314202618793426501188896753204112286953740122549783426501065972835460124396458731020289867543210,
  728965742301260487653920107268974530212603867549201072587946302125297546380210724956782301,
  80879632154009387593261402658759426103236984675231004498542763101559854276130191987436510212498562714302549865217430,
  2627854921630177876532149025398547321600489785632140265965874321014495372816400429786542310,
  2328795632410264687542930106198765432101528759642310263685742930107498675432102668745936210192896574321007889546723011828975643210,
  22887943216502598794352601057879543216026696483752102219867435120089875463921025897523861401799846217530204987526341007598756431201239867451320,
  258789542613019787954361022177896530142266765983241024476598430122659768341502143986374150222987532649012268764295310175987632540112189576431200869875461320,
  20087964315022217895642031258876943512009397684351022438759640132223875492631014797648351021229756831402222975648230125598764352010859874653120,
  268987654312026768729345010272948675130027149876523012136758492101212765489310,
  26787654912302618675291340242964387521012595478261301949687435120,
  2688735291640064897534261025389362450711269687543210123978462315025694372816500418754639210,
  256894352167010289473256010488973425061265869473501218086972354011437649835102100867923504126975493186200279876543210,
  22456789234101516897435102080698457310226937895462102676872934501088389765412015119873456022443895746102080189475360224419854763020881987564320,
  26787932615402558967421503173978625413025397862514301319768425130,
  265497583612025539852476100263987426150101398542176026507985316240479873216540255089254671310108945271630260894721653,
  2009786542301080798564203123078694351200929768435102259796854103222578549620132659856742301154986437510209098765342010848975634021,
  186796548321027198765431202709867432501176698375412017649385761201863956847210,
  142879531264026578963125042738647253190272875936014214587593162401409864275130180987436510204898642715301868746951302,
  27067438915201748976531402185879632514025386972403512729658374210,
  26278936514201568754631290271756429831004786754312902738547362190,
  274874963520117098746532102745794368201264569378412024796548732011703847569210,
  2747985316042247865794123025978694521032749843765210129984672531025398543761201719867315420,
  249679483152017589765314022748596730142204978623514023896583742102749658472310,
  275587639241012869875431202486894327150268578369142027097685432100365987642130128189753462024819843726500361897624530,
  142598674312027657893624101416985372140271976548132026798765423100375987642130142189764352014118935726400371896742530,
  24878596432102482895463710035398576421003529586743102759654873210276965487230118339768542101832967584310,
  278976832541027785764239011848765429310245876954231026698657421302329874265310248987625413027487956341020707986542310200987654213012898756243100809876524130,
  275768592413027487953461020709786431250278875936241020089674315202468759624310152983672514006898763542100369867354120,
  27676859341202348675324190277754836219021397685423102638695734120153865374219020198753642100639874563210,
  14197845632100629876543210196975864321006297586341201509756843210157875463291027967423859012429865473210,
  241675492138024498675321402798764532910127986375142024087635942101418976254310228987625413023887965341021519876542310142987654213006079865243101979876524130,
  1423978654201197397685420109129867534011970798654231142079685423127996543872102779764385102273987456230114698754263010910897653421,
  24897865423102238796543201274987643521027886594731201277659483201272986743521024576438951200719864753210134986357421025898653472100449876543210,
  26868754293101827896452310268285746931018258694723101326894752310,
  2723876945102233387694125025429874365102722789641503233078964215315398732654102540894735612,
  2732863574190044298763541009218759426302739673841502092078549623115698763254100440897364512,
  23897854610322729785461023277873652419025989573261401858942576031204984357601206589653714200799857361402,
  64987643520118598674350212767584926130255978654312027286597340120439768354210,
  280768593421027497864352100719785642310278965847213022576495832012467653894120066863574219017998573642100359847563210,
  250765924831006787534612902757584369120092769458320128075482963100449548762310,
  248879653142006987956324102808657924310272976843521013497586324102489754836120069976483520125698756243101839874653210,
  60879645230114597864520311517968452301059876945203127986327549100828956734102230984527631017887653421900919876453120,
  2745876941032247578936421026168794351202579876534102274178964503213327985316401331975832640,
  192839765410208170893461521924397568102252987654321019251798463020814198763052192617948530208131986740520816089437152,
  24618675492300669876543210278176598432006909867345210691896375420223198564273006798746532102460687452931278067589342128175432968102230895467231,
  2785984736210080598674312022868953271402504769581320249376859421006859876421302782897463510080189763452022819835726400681896724530,
  26689754361200827986543210228597864231007858796432012384987635210228497685231007848769532012383986745210266397458612008249856732101329876543210,
  2663876495210231489657230122329876354101263987654210087389765241026618679425302251697843502231086975324122506794853122231978364520234968754320108718795642301261978562430,
  2784896573210245965748320128196583241701273987546210276987654231022497685432010923987654210278298675341024526587493012253987654210225289756431012728974563100922897564310,
  2786975483120135798564231027598765423102249768542301247987654321027837958461200934896753210093398657421013528954673100949876543210,
  27858764921302254986573210280987654321026457869341202479876543210130598763142009349876523102782786945130225389675421013018973654200932897564310,
  2385876934102264987546231026398754263102609876543210238178963450208127986431500811976843250]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p5 : audit reps9p5 paths10p5 (steps 3 reps10) := by
  decide +kernel

private def paths10p6 : List ℕ := [
  2754865739120092498675321028057893264102629785462310094978546231027516875394200922897653410,
  280864953721028086495372012805678943210280567894320128096358742102809635874201,
  2321978654230234987632541024098547236101541986754320154089657342111219864537201569876543210232079856243124006743852911120896547321,
  282795638241024872985643102456178493520283458679231024692876543102483289546710250987625431024651786934202829154867320245928746531024861895734202484198537620,
  283892453761025189356471202518395461720283987543216025198765432102513814569270251918546327028359278643102516937815420251639718452025149317865202511934568720,
  28545769813202322897653410284576489321015228967543102282985467310268987625431023219876354201521986745320266289547361022818954763202661985437620,
  2267426518930226724615983028498754321602699876543210269481259367026941829563702266427895130226624798153022694318657202269341687520,
  2237958642310258796354821022339854627101794983765210179293867541028595346728102249854763210256497682531025639672854102582936458710,
  2823257698410285987654321027529876543102829176458320278328976541027831798456202759168735420282196748532027823987564102781397854620275198675342027812879645302782178946530,
  282675983241028186523914702806874593210282875694321028136582491702805876429310282857963421028135628941702805784692310280987236541028097832564102802873954610,
  288695784213028775693284102865469731802,
  291596748312029086935417022898539461702,
  2869728351064073895362170428926971430852927958461230,
  287897432651029189326470152888943260715293643279851007394671258302909257418603,
  1729738124065294392648501728649836125070006351840792,
  295548796213002887694315022898745932610,
  29689475216302948597621430125854962713007286594271032869564817320,
  17398326470512958923647015296938625701404997683254102899538716402,
  2126798324105024567918324021209738214652979548763210,
  194298654137019409684513722989543872610,
  4198765432102999654873201,
  2084986327150193287435690129818632754902989672485031297987326054129998732165402080893627514,
  2909132647058301192357408630057439826010244270895136,
  303789561243030297483061252976753894012237897654321029198732650143009847651320,
  2539836240751302869754210330497264853013019657824310,
  30398345720612549438527016304865392741021298651274302899672158403,
  2617836291540294894673150230585237641902949745826130,
  2888975631420287859642713026076843951022869876524310,
  28869342857011723986521740305964387251028819438257061720968251743,
  307387964215028829874365103070789641253306976582431029898752643102880897435612,
  308289765341030808967354123069854376120,
  30798657321403089584327610287952438761019495174286302869738426501,
  12189637240513107695832410307769483502130986973524011937468521930300873695240129372534698101729876543210,
  308897342651031189473260152968963240715121965842173004995834176203019387416502,
  30994865271033119578231640291956482173004187439156200289836527401,
  296985473216029496857321402889658723140310964387251007296578234101949867532410,
  311896754132029587965340123128769345012,
  2997836519420312958732164030987694351022909756824310,
  3078943675102218897563204120897853246013038469573012288974832650112397328546010739875643210,
  30889564273102558974356012123879642153030493645872102899678425310,
  313867532149031087694531202428769453201305864573129029886453712902879875643210,
  2677842691530296897653140231385742631902969786425130,
  3068763254190313867435902130287953162403128924576031131983457601212389563714201219875361402,
  29697623845010029587641230131794683250104969874521303146759483210,
  303739864201531483924607152378435927610315745218693002897452186301819527146803,
  2186978342510286694315287000289624317050025926413078218098732415631598217436502860934125786,
  3079785412630242985376421018289642753102879857264130072897436510229698543716202949865317420,
  316965784312018165894327013047542398601,
  25458976321403165893627104316483926701525408793624153159865437210,
  2959873246051253893275064131497856314023169475826130,
  290157849326031795468721302900758943261,
  125298673541031897632541803139873265140305987436152031798745163201250897635412]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p6 : audit reps9p6 paths10p6 (steps 3 reps10) := by
  decide +kernel

private def paths10p7 : List ℕ := [
  287296473851031897412563802871967483520,
  17368973245012914976852310173089372546131396587432012911978653240,
  29189574216303168954621703255964832701500297853164202909683715402,
  317863752419018287594361203089673485210,
  312497862503102786953427013018459631720,
  31485974216033029568732140311946832705118198637154200279835716402,
  2687863259410182987356240130675483621903089578642310,
  31079853261403074987532610307389574261031028935761402689875416320267987653421026098765241302619876541320,
  309497852360130049526837010273962714850309198725306430019258630740270926174583,
  42978542361031987534926013017869432501,
  124895732164017189632417052577638925014170854392761000494782156303019562148703,
  31938476591203203687459210,
  3219854376210,
  32176592143802998753416920312984623075132089763254100309487326501,
  210928765341032228659341702985987436120321587693142021090785634122981987346520,
  3229873216540,
  19579843625012078796542031263765892431029868572439012976857439210211796483510231289735642100529876543120,
  1996587421300847965834201289796845213004376954832013016598742130,
  20189753216401618974632501288894732506111386973240513236538472091083857963240110996578230412909876543210,
  839847231650079938524017621496384270150049365218740019975231860428697236180452899135240876,
  213974832651032386247519302879862357410084984327615011398352760140529853271640109895427061316198523176403009842517603,
  28691568472302866298574130286528967413028681659472302529854376210,
  21989532617400208973642501294894723506107986972340512437659483021001867953240131576458239102899875463210,
  2597586421300307958642130311679438520129075986421303096754983210,
  308976453820130846795382011329654873201,
  12698573261403089863275410050985327614004389542760130209854271630309984726150329198543176203149854317602,
  3009876453120026789653240129138972650410265869732401291287936504130048679531203249643258170,
  3097892543106309682953401703049651328702907931482605290591342806732476495813200300956123784,
  300896423107502695843276100429613428750290961352870430192761350842899162380574,
  2148937652041081769438510230094876521301249768432501052976483250129197623845012869876543210,
  32537694528101326879425310210687942513025297654831022887986521430307287953164030718759326402881985627430,
  28798764532012877894653201287684975320128748679532013253594276801,
  32689632475100858967352401233769483501231497836240511098749632150169735684129031586245719302129876543210,
  3108794326150106879435620111087954312602439867342510323875264931032697243861502019846217530131987526341029198576431202089876451320,
  1159176542380293497623581032598654372103235976438012115986745231032497654382013239476825130323147628593029389763254103230976348512,
  1269786430512106978643015232687695341202138769534102307976843015220797568304121109756841032323874536029121898756432103099874653120,
  256896743251018389673254012727694853201134765948320130487569243013048675394210,
  1288795321640272984376251030898572643101839874365120085987436510229589452716303169865317420,
  1337934856102001987654213017197852346012598469573012294974832650131697238465010049876543210,
  25997843206511297849362150122875936120417098762543013048972564031001897436510229498432706513148937206541,
  1343987564120211397856142024348975621033034897326501277957682430130596872543012112987564130134297856143024308795612433030879325641,
  128589746301219568937450123075984637021083298765431019518973540621281894736052277985437610230729864730510831986745320,
  174895462173031189526317043149458621703085964582713002596853174200199483617502,
  5098675423103129876435021050879645320129597863540213119768543120,
  31787432165903128953627140295986325074131989473156200259478326501,
  23586723405913028794360152149865742139029787563490213039865741230326976548321002698756432101619876543120,
  12879864523011268796452031276865792431030687562439013029768452301134896473510229987653421900849876453120,
  321576934128031768574312903173854761290,
  132928765341032728659341703065976438120321987654231013290785634123061976348520,
  3279862314570,
  1495872360941304298736541031658943270613166983420751328954768120330418937645201699873265401,
  2703768549120183396542871031998576324101831964582730]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p7 : audit reps9p7 paths10p7 (steps 3 reps10) := by
  decide +kernel

private def paths10p8 : List ℕ := [
  174984753216030276985432103169687532140020976853241025696532817400429865731420,
  328745863192023398743562011109867342501303894376250132698235761402569847516320253987546321025598576241302549876541320,
  13389743625011229786542130264765892431030568572439013029847630521129796583410229589754632101249876543120,
  310978542613008189734562013039786531240207986743251012289647325012199846715320173987546321031198576241302889876541320,
  237809657423132690765438213266179453280237619875432032651749632802375197864320237709568423111598754362103264075693821,
  3109856437210287897645321021098765432101255978643210125497685321031038546972102875974683210,
  310897654321024289765431203106978453210242697845312031059748632102425974863120310497568321024249756831203259764325810,
  31859764321803184976523180318397625418031829763451803229865321470,
  3193548769120329987654321032067089321543193048917625,
  3203568749210330987654321032076089231453203068927415,
  1764576839120329739815640217650876913241760578693124,
  140793852416031978325916401767854291603301695128307414019835427603010915238674,
  271467592813031268975342101364976853210320287654931031218957324601361978652340,
  1362896743501032286974350130929765834010320896473521136086947352127396458723013090967853421,
  31139852476100313985427160136398542176027398736254103179876215430311089524671313608954271630310895421763,
  14489532617400318976342501316894273506126576954832013148793625041045874965213015975468312903019876453210,
  265987436102514397483160523049832476510032984237605104098432760151588934270651309892637051430089723065410458943207615,
  1404897632501040487963250130029675834010400897362541140087936254114696548723013000976853421,
  15849786325010454963782501269489653172017698765432101450795483612158098736254114517598436020450936872541,
  141978432651030289743560120517683521490143986753124014598467352011449847615320312984762530129698754631201409865741320,
  262875962143029987635214902958947523160032978652314003197685324103198754639210,
  1147698435102184598746310211456893471022693978542610270986743250125793876541201843978645102114419875360211431895746022576187945320,
  206978563214005989674325011509763825410018763582419029786537294012099876315420295987632540104098576431202949865741320,
  893768549120236387459621002118764253903153784625910315187426953023617849526302221875942603222078549621302197862435101599876325401,
  1308793421650022879643250130387934520610239768432150222976583421025898432765102099845217630043986732541017198764531203169856741320,
  32678925416300588795431602023789653204123186597420131668756239401206986473510222298643751020559865327410174987632540111389765431203149854761320,
  1149786432501206879564203105897684325011437859642031078875492631011697658341023039765841302236975638410231198674352012149876543120,
  258179645328017019875643201700978654231135176598432030419678453203040976485231021986534721025807695438211350756894231,
  184685742930123196785321401278764952310117796584310232876584213901129876354210258987654312027289765431023027986542310259978654123002298765243102659875624130,
  1084987325610326497862513010639876542103263987261540233389756241016638675491203312576438910231179864350223107894653121081978236540235968745231023318796542301061978562430,
  1163197846520146298673514011630879425611469287635410116139874625011603897426513189876543210116017984562311610789452631460968731542,
  196187946523030598765432101501874965230298987564321011619865743201160896547321317987635421019607894562311500784956231,
  23087953264100599785436102022978534160224486597421032208657341920023985473160208987352649010558947316520296986732540107989756431201589875461320,
  55926374581005587153642900556952837140055184725396005575864913200552394516780055413897265005556791284300553421689570,
  112984563271020998765432101089486532710144978635421023095486723102199768524310078954682731020197368524103269564387210,
  141298754631019629867543101502986574310310298564371019619876534201411985743620150198567342027998743265103101986547320,
  244479685230107829876354101453897654210059398765241024407698532412799765284310117169847520311706894725130781978634520313968754320105919786542301451879652430,
  244987643251026689736542101969873265410310897625413008179865432101359873261540195987654231011489765421302279873216540133978652431005889765241303079875621430,
  2661976854230277976854321012729675834101171987564320240975642831011708975463212301987654320306976854321027398763541202660796845231240068547329112706975384122300897645321,
  13097856423101128795642301211987653421022797586423101088769542301129986743521026686549371202139865743210236986547321032698563472103089876543210,
  146698754321014151879642303133987652410141418769523031329875634101463987456210321987654321014140789652311415078694231,
  2277298654310240598743621028453867942102639287654310227328964571027198762543102635187693420240297846351022751986734202274189637520,
  1276985473210135789654321028596753482102769876543210264578693412012738957462101305896734120130498637512013539864572102629876543210,
  2797198654320279790658243127970968542312794198657230279491856273027929185643703279876543210279290658734127949065837212793906584271279409685732127920968537412793096852471]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem check10p8 : audit reps9p8 paths10p8 (steps 3 reps10) := by
  decide +kernel

private def paths10 := paths10p0 ++ paths10p1 ++ paths10p2 ++ paths10p3 ++ paths10p4 ++ paths10p5 ++ paths10p6 ++ paths10p7 ++ paths10p8
private theorem check10 : audit reps9 paths10 (steps 3 reps10) :=
  audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (check10p0) check10p1) check10p2) check10p3) check10p4) check10p5) check10p6) check10p7) check10p8

private def colorsAp0 : List ℕ := [
  27985967562510093970206640754345137291995948227592479451791111532,
  47118647682952639968883497241309092025680580755341194184638690668,
  18663433758093988343944220080107697583188786469694895590209697132,
  55607579755209405186582488110320397985792308337935079783532852588,
  51530742954870599399000234624195172213753505482966918304845526380,
  31717653026999300325046736491970692464152709437696039858295354732,
  55737919594749420421188430877851282843861460818370099357808801132,
  14016529840079609169693345812245276084030191840832330151059371372,
  54032765379607100369331156181282620382362229163454529119657080172,
  19736747073482532359142936536970372144709025935123986392779339116,
  49372231932684092612735257636168149000455720346122520798832981356,
  55594614694199014280284377385719626283872183092917419424979137900,
  9099109340104060602511253981004629923308764338710723070215026028,
  55690230378163181701992569136533103478381585380046713052238591340,
  52915566768229429244716629153016753707652168435816791760605689196,
  53613464517655381301013977058914256450444434131007113202102187372,
  53546630715333926182001864806682007053806636936094726168976635244,
  39589459069463250727923552302459595040424100727493265301108192620,
  19966880547241896456627314143490774584219736458215166834466665836,
  51327694453357489175920031873627004787091092430188051872554268012,
  9327855390718141006589390393179077904141590973628918355817444716,
  55625190427387358858357301587897415681334979221761426919220901228,
  28806563300003112884920003203081960962767999058403260086503241068,
  51697353791253500538028732700566939662341700173521356683203687788,
  22765573572620102505123714018973850168781780822458182488386254188,
  55801873209670517748579566067261423834506676787781607450611545452,
  27006889881015561499866628307498411714142504178799455560827221356,
  8995044986664528601249834619347882932715733539940954785909093740,
  13795838581301292915816967895873778125823470288363304822297802092,
  55667589570080105459366456490930923382932953860166829227320636780,
  53635992216542454634411651712816713360306210410974532905553474924,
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
  1248830151575504031776246799470663408858277994924430491309405548,
  4823336872101685708675118948018349016116195460392334979320460652,
  23772727439682517742132706956668623385786946676556680593481577836,
  4429577820037672150514150223710341160532207833030373516725040492,
  55296136440238923390721480530415293026257786815547457786851718508,
  27991311368918958633735769940238016018853153383991492283100771692,
  55769761010769593090578483221847085288648380281629115836142925164,
  55655392971111330519701572992458099717480541813207401930018174316,
  51374302286469765372725783252990999785608843482700114169668187500,
  53461683821364169711953859041811660683692072749482819288109036908,
  44649680315268213955656158183499204238642354464620088078787540332,
  23215471327881817673164851723372819995314525330132679745380627820,
  55676118026078734587142683084740388956906924826802441529376060780,
  23142260000159150964113697617664016620291919531945997451228198252]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp0 : audit repsAp0 colorsAp0 paints := by
  decide +kernel

private def colorsAp1 : List ℕ := [
  55643130524793694834819767856222381743256353563170736907391776108,
  28128295195233069972407998559492633821140489693274918952972334444,
  53106043272112472045022347176823442175145740550720727040831665516,
  53513166153987930500156056596098094423093463120869556501480519020,
  23180296833916341121602044837938007038951754337529631662891775340,
  15192938676009129241274838068767980224794878173456683307389580652,
  55587644620674711964156303320892802834263091318576867615590348140,
  53923902115569103239885258095358950087595442779123483672178980204,
  51844202137117444252662457362966394542526805320428157600247346540,
  51396103590876851541041877766376219144660635065124432332217791852,
  55676826264060175523772616984020381353534073291420830862171420012,
  51372531058383113011527462646983017847344762893017168661929276780,
  4103302204365551613168413390606067653723593251320693853801805164,
  54027368575702051966326311440608982402540802356991896463965697388,
  52864899635327536540449295503845744780535024467271030737057445228,
  52635549585358097670031427717822782003401987829399581483164448108,
  21489444037127371577236605798550396139059079275709196285031839084,
  47177413968254446648930103165218665101353349873069797537085306220,
  43306253376282611875425536717225100519785667577895329638704756076,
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
  756183443850087275722714353344296589556303017384945250362357100,
  53630392555731178614574595738870812860894582868398984786826081644,
  33701098380950372733184863353397037705603993528283166154029299052,
  27887905972108188419330287203755477156467673010005887343466067308,
  53456037446038670415790243371587055327399236135092342627198186860,
  23079622965639504539811279027994799886269786847534097821870470508,
  55646239948983810622895813073045567189783288205233302545694029164,
  32649807527903424017021972294606207186213673519649381551104537964,
  1506367622097134844250863608309053054703866829929541996808910188,
  54565182708757529317957837405574341097532001862267062133905421676,
  49040769225174100581582642342895656382859272394483837182800573804,
  46912919587630054703755183295973302571379931762730765570429252972,
  26413787649811087847435756421301503022490072564864030485378577772,
  18359751985700993249222179706677074134136778157748824330859361644,
  13315809113826354315557707305896111146614945221170718104894420332,
  10118895820543768445944397157395813812307619254974424777573381484,
  55658909465774042996000314057194562736931879109486022861057045868,
  55624576497552040616857123311896991506256033830889596669497521516,
  33659534321030751570582641597270317071263196573012778494334973292,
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
  47208585795683831984012219755353555661886509782303427091694630252,
  11014407437053942940466318732829183425064454655097864994495624556,
  50581237477491087871735993037728839846802279044524364191821854060,
  53845040047778918447990969268338535597133430253714021603033052524,
  5082251834996920188424211916335457944595529621018263135960249708]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp1 : audit repsAp1 colorsAp1 paints := by
  decide +kernel

private def colorsAp2 : List ℕ := [
  6168603354259899161167343020340456085890032742391923968257078636,
  51776707120486950415385763761259820853093726307846081792473511276,
  53934783276706872369906631659521701954334783399212518011345417580,
  6007200661459496432276692122750043301068835534533057841968526700,
  11056319071601323168665783636594849215273084495766740782686909804,
  10621692180781747805174770491873439208850378269315814381154252140,
  55719865851654314527836959577593402114582425639200534730319197548,
  23143268051571832450603369256664975714145608633603256587836994924,
  6662473365142650772253175239154006308173073592614193627698115948,
  54329009144999677987578223045747805874357254011626753566172788076,
  53665597154856760607830220763560350122642319224114506750796969324,
  49073792742477479855176036269858971338351465702671663695678305644,
  7367701907258438120769778395478255343690561032180685086944490860,
  54528926426085962551474714162199988622318094349352396070367147372,
  27923343544027103466254725784989525972522961796673450150727300460,
  53937207546400051494171340411531949110853597934571446042990261612,
  53549360620371632593207788030697837625389336051722693664965064044,
  49687613985790783986011815012764167388270383213901808744742810988,
  55408531382530911700625161771387290333075379369041725823278167404,
  51428700719351221976884469188064692032276239309941342225991300460,
  55723664805528203149528185809305145559706630728723704307219658092,
  51379252371019964511705802888249949813110986514779601695518668140,
  25000303155242246861646922717095055913334939184787058929005196652,
  54140365378625234310557908171770777459363374346083416311995872620,
  55655322619662490731503401598258584745150645885673147009441920364,
  15212855111135383819670509811651988587393128369047368327648064876,
  53155103786523294252123109659320456236347910105773396838673724780,
  52396236058524457930392748939158598721087878398073332744275932524,
  53909769590134288516044891197917512280533939137439368943088317804,
  23215560023639424170122763381041077312665445967160285412703696236,
  55820141698976879396522443876180972055321790563602606571087492460,
  5805433910135515695011243034333557917593103069367220486933460332,
  48991181739036688191723012320190384916078284521248803411482719596,
  55788738297672428211935739215084782095788007335143216747097830764,
  29766841793767767309792211746520624814847279598206205202387907948,
  53765140233420491347110655275791688427724517425733184233249502572,
  18616028216228154778620872022205465129354096416978868494060041580,
  32451235611519924897851950542008529673679157680937406110013420908,
  18411042056933665546987395078053121802619160317583101868488963436,
  54079376494143125275374681293627681006019938737577736613120259436,
  13309212488781477522769799868677424185383574991884565306858583404,
  29866480923477431508575016578914931206043910740130556273573066092,
  46249161770906577562005982010552093362400498303666266662916355436,
  32603441687251636939334508764466276054296910138911619125301589356,
  31804834844571565524770004022774561795466936215272507083913491820,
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
  40149526792886273568546124502106034895639762533094177266464257388,
  53739575646742595710504189630625923554307331307430436545648440684]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp2 : audit repsAp2 colorsAp2 paints := by
  decide +kernel

private def colorsAp3 : List ℕ := [
  25168301096491985517138927205436846387135138263610974410110711148,
  52554990697885631753499002357289134396976372850163916283167896940,
  46663791529814442105562927781757532073633556633192324242544113004,
  53130410918143697268751102260066242900532697824992247335856420204,
  52655025193386835446609506998061960034106466973406585996920796524,
  31822987243009265988273858932755443783882499571595809613998536044,
  13478483604161770664371776316696233109181659814305080501301966188,
  53322856318635683926028952326277255186823278626904781831000110444,
  28703740979772082311793666771775814141007160298876228770101572972,
  53733813822857027601664901861579822463112028240936277453923038572,
  54326109839714239100487009022347177655667619331332065151982908780,
  47453173457510291280799152592708658867634089301481827702473962860,
  53944537574356860698259360664785902759478651143275632631878481260,
  55804508127093063820654777013121770628562812077302583235454973292,
  7787792656096903738417315418777130575318510362212791237607830892,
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
  18487350685363850271221831685013852793570391654855817150962087276,
  55177965337234002714186246576189985969633047673346071944269935980,
  4429587328024782671321306189583179002802915433815796974080357740,
  11083295874686924804406213387784660339373093242777977535290094956,
  55676194662711413867616899494600605232004430874982575981101938028,
  25348194306393114435899281225676936324707224479764862531037345132,
  32808020209392498234604898822914486729545729266640142196997371244,
  18396144253153204554173136660902274388929404931708939516777461100,
  55796416404655013470864819602088211372031101926066757071056598380,
  35346770453115277308421706854471428995706280640604777703716894060,
  53382180398840430848944104612042422021294749444145517155989468524,
  23411333331297247063163006327880221332309327300599095481672775020,
  50644860310447025135884254343471372766483543957401572720635786604,
  18364880694371975860976959655321780206485531028382958946693870956,
  52962907023517262170799608195168982327283576761186712134224803180,
  6352791393885970597942810340572819902376636785628421122856613228,
  51341751344211302286442568316661073621245315929671871108637930860,
  54075343162166953311287062305536293554828424052746442971880306028,
  55735375703993352787212837637486782332963376496878109278582502764,
  51567202277379505709434811880578421955641202407463936977599870316,
  23127188101474962806892187305397970597822914869084352398142125420,
  53549360620372115351775507486450348262699485664281031944742040940,
  54442638532628583204698514736350575616380538907609997403092465004,
  53734047469197253754387636702769891987984971015995030481622742380,
  9792039172903718806369532444145645388444474707336869381824050540,
  53648878494160529382125135626579385207067996594948761622358701420,
  9234616178385184341892227434330626833407615616125727839004210540,
  8989922776792506910498642780320199118815619771231694835648394604,
  31804384901501736581503615064217916102638409018884529889400943980,
  55252436409962220255298427071212348351987998673621438149989545324,
  42752452161968128298372830257817114342935983141920857654497506668,
  9324267194264560685730092112992203678139892644593768018379617644,
  24719386294648091932036179853592618127527383865558410737406604652,
  25053827236032970896867824291377791389250536976448160013901411692,
  23996623034938856401330641662279457962925846726281416520308782444,
  43179550837111387764089910425154915844382523181867102166371251564,
  55640333214657605015287702191591911813301263573854841287954003308,
  24741451489930911292870377413851852035311997365092776895583630700]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp3 : audit repsAp3 colorsAp3 paints := by
  decide +kernel

private def colorsAp4 : List ℕ := [
  9258512987121299454617856870071332919757080218778322764378584428,
  47488852382253288757899773311407955318405378625287330989374551404,
  13757491328759502544873473228499246051323539529679507315703199084,
  47628434695934683240365476552838701931579536568142096295528576364,
  16179467865068648407997644671043167616347957810824177193366533484,
  29260797836145059038550002565377779460579400057053909221087933804,
  19170476061520888828773540419697901110496018368420396014203778412,
  55099133116482440575017299257274432312019710004119289347383129452,
  50111439110677137307487527265524138691670856684604457754869429612,
  16018482084092322708605155214616941426073351020879128156562404716,
  14012383892402020902440953237253196548179105695398432747088426348,
  843507593582275163338710422148739941140025553060527350416815468,
  32739265738477068958890554630840370844412548244624042937879311724,
  55723353112779421457048805848646800086160455084895295709813290348,
  20943320706459144594445205169143477855972515874262354321749046636,
  49327507870922144692604860251242484272650829533722049767597520236,
  53948341594888523947793070221842439846973218226855565133134263660,
  18747420885583628302744981709165842223045180680562894508018677100,
  5062847449843647132881749073795122117835080010950855014298072428,
  13685005998058425723358541753537907023885102710890192218482341228,
  6141766485526498657232424847834747780009237699725695437682619756,
  51757606702781998099848326265801642976227530920750497245141316972,
  55277805743210800492243083771216030417367313403723086709146301804,
  55195650995839338440523003523255427271243824623525095344807196012,
  52901504891979709416667039239411091099894057537555448979668612460,
  5896012179368035571704983059186384871328245911825524583059518828,
  46913064562280812175385737213213716266267695332324217540114085228,
  30186246232930525882124290202670191955363194171243328028348446060,
  52239658158299560244147954494373861974231051609063065244978378092,
  34318293505620416151044310134347279719806394080750485950314083692,
  16048572769008883695304841564402818359574198455749926031153952108,
  11216940443164633912811976199841726660386046724314799061484844396,
  52602322493070002882808955739450543592935218034239951355451929964,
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
  31046029163244198344785190887045171511435281951964741808620451180,
  53952661233504756739960951609571644575367477040475323529865524588,
  32777957873317773088147828357777834628450679026015196616747234668,
  41908925170211436070185002738027234692661631176388898517870916972,
  51366229033447289783876382329132398354666913737657620231931114860,
  55241186270333408577431885484594568643995419785218100032038942060,
  47334453278128528753313846411482033750135747798723015325711775084,
  52469145604378916235423500979662459041842676592524939105869526380,
  25415211286850905027452064006251705880402700187106941276649370988,
  18421645413821725147671538874305146905221559412292053263771055468,
  23417825310034944530393107007046990206729615196815555714323199340,
  23055160968740846322229572191206492229039144097640101628486022508,
  51380320837503548792118680396652488648661904066986034098523649388,
  17669157301447798317809287090379893600036230325925334004597978476]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp4 : audit repsAp4 colorsAp4 paints := by
  decide +kernel

private def colorsAp5 : List ℕ := [
  16012156665609263919778917557710512179359766468353262539120244076,
  14485635654507990242095889642754317638217535044527506805451617644,
  26182085794052178188036431564745893085491761604254283116981269868,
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
  16497236770083879601884040118164727413037969857573487942208238956,
  22918573358310320011053166648807046953878013390679724751675864428,
  15197005154595959975390229737331703620094016192147648560313136492,
  52901299215579720808920665308946281082482256940626550688169489772,
  47095285995783221901534011867609768608440738085755365263715480940,
  32539320049494924205321809951076659695967459182028201362477118828,
  13347137252630090562596552763458826568381128231291327401890018668,
  32799248045352799480801121063092197392266706680157508739998774636,
  32183950858122193893882885911624873714662761367610666917688554860,
  22753486526001896484568791385079277561672804910165660518386054508,
  51499776165373391559765465199138967512538862944502367418781234540,
  5509024578266863015205525797478069373455595607595953750418994540,
  55763354410630816240347130665709382745870249474259350027072386412,
  53342744579596547270588657219599005900470775625972094267172992364,
  11212334307918931252153746260184409212539210065992144611737023852,
  48137681258152812993343620371047305965002420320205081661743969644,
  5054862564835239307096074836305959626022501930184799752923247980,
  7124576885181648382646213213330375229624675767336331381252617580,
  51980071246066792250106874817863972251103341703016955883532186988,
  9315257364780072731958234180972063397015778895020253967564092780,
  13736885719714200819605158047967327355959065884276023862587913580,
  52165440909085055966797458654386142251486312194176913277523670380,
  9940836632546276461402357509442359253485042778937396830845252972,
  28114883473501231619884736843588323027011529890023928510700959084,
  27891199035183870348139293167923888492950334999278344194505864556,
  11839037443140413754744620295394650940695797653086382618068645228,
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
  52886714261174221301793325885824135605798690052846574387618805100,
  28109047593568815420197694344145894217826297876952117946266580332,
  32180138724091529652975923179761188608184176804989084901159433580,
  53762803602422683243602264982378211527740596172329621476497290604,
  48692815080535941254226022970181635271458946394206072087953503596,
  53106143181185612836964274893526944821733134175557537015529157996,
  33710113889881726900964133981855912370602156327517279109063669100,
  52760882450878757847212624716493000027154009688456549853960779116]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp5 : audit repsAp5 colorsAp5 paints := by
  decide +kernel

private def colorsAp6 : List ℕ := [
  53686490696380058925567413377993152754539665593152231865528595820,
  55846183070834725479330424509059675757555235139938818182859601260,
  26194454991380646444049941926338495481353523081633558745059308908,
  53650885968554834618100516318435242468949683021238610711180670316,
  4113930114797585437842589098429700272750470929889347089128797548,
  10951209684895870601705121005085243212344867922944834301676483948,
  55720600997466628922161155993237712116664064997549582712679822700,
  20331506235010771199152997866992797813517443445078004559433381228,
  55834253824508621459148404663208880601396205084151766673489229164]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem colorAp6 : audit repsAp6 colorsAp6 paints := by
  decide +kernel

private def colorsA := colorsAp0 ++ colorsAp1 ++ colorsAp2 ++ colorsAp3 ++ colorsAp4 ++ colorsAp5 ++ colorsAp6
private theorem colorA : audit repsA colorsA paints :=
  audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (colorAp0) colorAp1) colorAp2) colorAp3) colorAp4) colorAp5) colorAp6

private def colors7p0 : List ℕ := [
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
  83689796825411954688138268395929335326124959767746456337882113602924,
  48416882164798125300306821764125629087696624002931801193500716381548,
  96115053708485506656669855941385976795221538089576693325101081212268,
  92251727222085956869892523239885897232789959971253431769712589976940,
  50003863706955201364262713004155521771368383024604941161612574389612,
  11836886586992549445404323870545897942324631134811064103523387323756,
  48836310599470944167576262273452662992559506411979996532091226207596,
  23967147412687167269738878300425877629850416886860761822807896651116,
  73696177777934293978246935117738268261080288415463352467701878257004,
  35105564074269547317166292023794978606278014621105716072866849568108]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color7p0 : audit reps7p0 colors7p0 paints := by
  decide +kernel

private def colors7p1 : List ℕ := [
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
  93203500062848868532349761876397814126667839664497296952025086129516,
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
  84591673925777985518769609332570133977314024776499271082387722286444,
  10300616258250567680426902115629698310112281610377755720624020993388,
  96412658577422201566763011505864247871520812759766233921633090958700,
  25642050039065858037272718349305302283780823729927105593023337608556,
  91559709513950903678994290149349376986867565358943440689705624237420]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color7p1 : audit reps7p1 colors7p1 paints := by
  decide +kernel

private def colors7p2 : List ℕ := [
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
  7879571421321107793420150380422033180367977443832663907602368165228,
  83653528352354321271953019657546727691066920953010029693674294261100,
  19419079669598541914599938949240825806538802203499390248696004130156,
  15600935604232780901207028436542485450507762956575290269465269957996,
  24150794011783792474985725065971739511344129042416428900595477968236,
  95391534894194743609446396782536882106766354290437909998110547572076,
  81872004321893004124442239184003833740344295971761012412786580878700,
  11442252046606213316093660979418764654671084911547559397973293577580,
  49309860196832764932643708214561611040588536426178292748110695773548,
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
  15033450339446555840028683329987126744423162291936274045120075150700]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color7p2 : audit reps7p2 colors7p2 paints := by
  decide +kernel

private def colors7p3 : List ℕ := [
  3226280719124523607776814579764419612315780184130270700551476688236,
  29456078456255766978912274937667423114196445055388728707401173153132,
  19015689785464494613075317832148644464641304769821504559857593578860,
  96340786918053814796519839301109039814053533599827824674908795598188,
  4039692352893081500436695194740987347048983667772542994964384904556,
  88860444923293213641780602803120120698490527467590358430810670232940,
  44899697056367443118698861474696416739760789410732324448209234212204,
  54322064057811750419793075786745734003196430923944917485407039337836,
  92072469716313769318334837762965971197268589148282132521448284943724,
  89522841612350934803275601090551036967188025004812697055582853313900,
  93356994581841278458114966753534546570478734850054122440583851717996,
  91699598856351422744190102603274140020289207342520288020043990381932,
  96147421093574793527774492276518513138724848194296926913201156486508,
  90500679285805048063038173338652821424273143235346739813837764064620,
  19345163466948070475189758282523925423835075115830359920368453219692,
  49573570983558818889771708330478246548518617027604700679326903612780,
  80519564647497929418868039679608690852748847529515980415099153462636,
  96230095466743464568463701110122303439837965812177897514129671992684,
  40481094606375876142864936697607651224906697635933273817432800802156,
  33119623092460740334255024447039532739544758761490041509226003871084,
  76216868202471285538352179048922921152504454033255561929203628258668,
  54885499443308604516510049293346940810683736700304567487604735178092,
  47422274647792528748267813455051802269525686351391064453749023847788,
  27607958655194523594954085936312226158238013859813837822916743132524,
  49598224320688510031806889381524665487604376312949486435193819116908,
  96303661351957474658477785117413224610350962504321852032528022418796,
  48044723839347376825732912106563710531686739277137432815588977587564,
  90204386953476783731571361497311746479384962682216233169524762031468,
  48135090048586492759343936430779227507253508087050202847265418737004,
  96501956969428815588662967798514061125769937029123208353118797346156,
  96194879395927910832971952152999666438224851585459970960707917886828,
  23651887654555424377135238830198795868302028303057104257897426695532,
  41958746571435628159151275450426976626724641341319766697426373440876,
  90805921900409509833080593049667135954540127393545759108811322406252,
  28803023905429644922692220580461099279742427730877493528788725560684,
  31597271338535153997950905783866348339178837353034620692690878444908]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color7p3 : audit reps7p3 colors7p3 paints := by
  decide +kernel

private def colors7p4 : List ℕ := [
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
  58938342223444649084893707032369729661029172207418657917775829661036,
  11307042810080484058203118163593496512764770097444728999126683465068,
  39865970959796780864043612087928322716439688666333251526737424020844,
  40010537544158358163321012957548839589451708561684087973509918930284,
  33141185756069124321262661406028966091263823614609261514398724240748,
  88876946191536891126255786768136209504486895129193446436392028386668,
  96305753597480085614249412546852497232270113283828103623270259537260,
  8756121231224825667691732522393945770628161023143731275815811609964,
  56403323220040364371119880679939482699302359215237497927357133043052,
  56237586455577873210277755313291570003303902121602302797904354456940,
  83222393171032658535484466213566252595985030875056152985748520007020,
  71215667337490059599044377585016899356083381257964797566936212911468,
  16722434396326780534050231528526750198701536132278482372487432697196,
  80693052052588357799928394619669745871473836228052526732704535590252,
  22229325255026187254177302108860886615901987155827821563319723341164,
  15995424124931388994388139480452937140206914550191354377527096522092,
  48081876366750427408518480517842723533352905965615410920014860662124,
  29066948569745728928822395932191615748955352913979171130695583642988,
  80737022673666035407911108596959995537882908059920948065085126997356,
  81488337834282513409541933146282216112857900334998551443742725092716,
  92755639859217176250853991999383849111416147786726307704845088109932,
  1958517403431821197652535276155718358068187821031413316095119701356,
  8523477177060869587464008550786441887493504329375039305170985825644,
  92300200576983267591994298948065978569281187000072963732748223575404,
  90519291724912933728172870823979533553313836011357267998182562805100]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color7p4 : audit reps7p4 colors7p4 paints := by
  decide +kernel

private def colors7p5 : List ℕ := [
  82760902564502738296976059220178390654518570481035489332823362172268,
  87266392467633286386506014625760222057973932870425071389556987360620,
  94593587345700061674443178897986300977153819762735239843878057833836,
  39559366565874926215474722015928583208452048863584520349260614727020,
  81950659846690663542770332010625744776199377699815834467515716564332,
  16106409450749944926490413054538937121338255186326374685178343830892,
  85325823316486653765988333207591126628367007277149199217063917942124,
  56364621407825735263184594561490718887946339465432676231987272217964,
  32176793731796593357618865003735868595857428460130433514715700802924,
  86266631593381983489623294419688710763654735395853835546726852506988,
  25029567241136456792470040174663182026427734229741671334399924647276,
  91004369671424433431429497392859648560191297395799518283201849013612,
  74668268077282841331972564637948622005379370175715130939852892894572,
  31881829135418568719602080933613936518407633713961059137853063476588,
  14836326998036435017719357485600959355924174765134134488650197251436,
  16892458427589813606579551412579299302021675779483015284718135588204,
  40411963023936742455443624042232993378502181469790612767602502382956,
  4345407395023425033355942708913261249055325621408522099682799334764,
  7398016300308409413202090284459420795808738818241472230179822630252,
  80414209342479288782544372865643482766795853252899745042277157614956,
  16644946609979066167378376421215336249876841656595753630014630638956,
  49609548250966090539882108703094921631916434492066004078347763217772,
  32326216787017753306154564168710931160878905357077234698998031971692,
  81860784712183044618705094367143073242448873542582600939672664831340,
  33083118995396112518216773846342939041823351531983088089617424905580,
  15847864480099052955132514064608010365910036950684012277450286691692,
  86666834528423420023651369481299036090167213959326079028496289199468,
  36466253944723302410246556843184534362399306213280446315526523811180,
  3531314956866502100083592942693006664410632619745559960080831559020]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color7p5 : audit reps7p5 colors7p5 paints := by
  decide +kernel

private def colors7 := colors7p0 ++ colors7p1 ++ colors7p2 ++ colors7p3 ++ colors7p4 ++ colors7p5
private theorem color7 : audit reps7 colors7 paints :=
  audit_append (audit_append (audit_append (audit_append (audit_append (color7p0) color7p1) color7p2) color7p3) color7p4) color7p5

private def colors8p0 : List ℕ := [
  329675102241622691351557891386103079442051412374160184830522815852,
  390544369539342806702193890868557325049306351504090806747336209772,
  129232846376226533570148794837583650193048372837478088228857902444,
  239957154381676789067080584673565089936084418406651361368795051372,
  108930603341061228323157458441531313849480203750260777672977020268,
  192393008795645573521160088868676622213627074635919106620132750700,
  166307210903864303445747365072355233170722705962280908043613893996,
  43339817389674684578430457050854935003261637639610939403175982444,
  668824161530159121416476132907670090191667741542525566310699169132,
  390466152432685927911959196695059327527006719826262695386168358252,
  104107571312991051298381979637004722930273134296331473578745460076,
  447071115907824416572516772311423269324555659240762499626336187756,
  668866099736273954153162739479542257889296358754001584262335624556,
  385462594075535102765517549891557959852496706666928881291028002156,
  669869713792871846346920391935858461935274858117659251009532327276,
  662791765337483457607453028365332154915172112613198941704881501548,
  643471608614371561577524015074398103236964753698925814004026373484,
  640720134787020330889749554522960114685982018032447174793801364844,
  423198899320575246514759308687068003786733705981769504790236427628,
  126962363447080281505938268298869790933902312542628345488217404780,
  335966181085049995452919734775276013279669592877262481618672874860,
  168404896997087790615709477152406254205096782215135221267987297644,
  651913235532172860360079683532028522777958654387755777266410780012,
  130094766196284431158161289329277449610831996294071127193690633580,
  633136267396724620452886308021472450744649369394641968747524126060,
  145505687254419873482840269903845463719846354338412901098684216684,
  644275896099424349404734422321876719994842708913404693558839932268,
  615280359619446779423847129862583155336509258604581810990357607788,
  615544624695783378263186327327783857212197110153393836894723372396,
  564823427182993849831066744703917452097729416584258128431503897964,
  239167963510210206626773373230618690495756649511462233027312547180,
  182314026487760614094134038890973910607781510798577959211606013292,
  628442758388835093353888642710258479080604282694554134681245906284,
  667094438273321167403816313215316957177974305947941633902507652460,
  20329847165578323405545265631160889160806703205432147677553227116,
  48189818937512385001742280664097643817929495244016454101090235756,
  117307703904658892946143788843593981822291261319883126161449350508,
  632802241208594066449965382760433856288734956145184026724155979116,
  628129233786785008611253225841880201842254509459115186010473887084,
  624875692064903980256682550005745901328484491467565948440386073964,
  407771008985545307397340416244567731971942390378560312346162951532,
  668473556948255730582935368727950531100286843917193913475303208300,
  112174841468649421125242366171823813496584307831480112846370698604,
  197968225720314438891974351806850549551522293982621421132795344236]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p0 : audit reps8p0 colors8p0 paints := by
  decide +kernel

private def colors8p1 : List ℕ := [
  165961276673695662986838325767300650051863447163464006531977442668,
  577619550851440652578326455457145786078545670148322191327736034668,
  234989153094200292597255008963473026356487123426980651716558386540,
  667565079315343176590701313891042954831952976107437451145253221740,
  31114747976766388908366327816172334612581782553376804162962716012,
  665999369994777963632215406851079443062908734963303623176628270444,
  583435496766213541611300900548969906410587777691811766782083528044,
  219061450334784584281064776120019316924785975626863266061575583084,
  667497374501833508598588185446025364678956116123698610677657236844,
  623924486071317970696567257118902351491566772810716792532306883948,
  113202833353145574967222662832970466126160595669373386964180989292,
  253689236813483594693259911578114764365958123155459469361905333612,
  666875849279847358967859727794537242239971882946843224695655167340,
  164069861949672411186807587177433124970783946121518832652600604012,
  262826584911211090463254847432561227228417362775895235682141992300,
  224024545182809041509711561421199576388027541348427441149669471596,
  271966719705247211462252716389231286316796330336090207920117052780,
  281020877470992286863654345799582732346962990527396762307607328108,
  626891759821409998144892775393827128642686998638716749492622390636,
  13013380729564866217101238669753866054894288697424686021856261484,
  585783274678136126067510089793344808200700973674667945866295375212,
  653024402036692827491046121991377518490871288747602316572555670892,
  636199205966658854613651451630046209836604590865511121798243415404,
  669213787121037532037184893324445415124992540876059573883182445932,
  220317049628244829396276122087056228728385522934759362383319266668,
  325020374371251471865633042276189178196892797557291535063774983532,
  628521901730436478930461092352224669103360089380816966144611906924,
  221354158768420428049620828469641528225609337214031262013925684588,
  221064274624474786307273368192878215466824783288599429972582987116,
  647288823969319075989108260086566330346296019798612434736755504492,
  641810311462801973941892912952446710373604131354368869978204075372,
  587448649413290948440163487211780620301237027487391827161852802412,
  623351421858411746222442566354686347494730884424810387830444586348,
  668122393178682908112871446254957260177373097094667176222887376236,
  634503566866007214280268326622255339819592631772559854044098458988,
  110217590631539280673511780127545160836903509732355073273922516332,
  633970604147490733384937008819288535174916925211882726979385816428,
  178050672467526501544592486501696854300085675639494900811063752044,
  108369834549629335378675711323043164095661539464646019667488601452,
  142104974626559286763070492776402974007516805032024377834044650860,
  615752181875847336993987517450867423918730986252781021911920211308,
  652931638535126204819447270360584403021428954094060008438372496748,
  182869965161527910527554080824640459914627549008198607192400786796,
  47549826243959001264024414793224485501496648229933219059074463084]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p1 : audit reps8p1 colors8p1 paints := by
  decide +kernel

private def colors8p2 : List ℕ := [
  279456124150572225513771411877084381819352440792179634945696658796,
  168565713842179549493447620667743515716260403212363753869120042348,
  243360036856920547463946033763183414670762872130790989938988217708,
  593342226210335224289888340031678692195171661793866740832143930732,
  110827405252892429752214432318301343892895803577469444904922051948,
  464557409764932071803490102766222769836428193104966396851887076716,
  571530219726045382699787180583194185347696816949366057703221032300,
  223046038675609227907074770428312095400998626707842009221716309356,
  298633341417352892746421191355240268204643177809687846134710400364,
  230982580858810760535010162685412470739543859721638826057220814188,
  634005060384035341537425684124186252643669948118465756900103746924,
  615185018558118446264280222756035384443784971535298976214941365612,
  651328635491642527191309689040759171252641688853053334414779610476,
  629625518656924222044827981275361717794427623009310693555765114220,
  236039527243654428545492591973824984469633866349162484430370305388,
  628735007309620972902020919338504941969183075705201375615489209708,
  621597820401721453239137282785469171239793829287783811014281131372,
  666989669177860581167911492355293366565054433619506836492057769324,
  391337163183702402188795447502965086506274132663925673127397160300,
  559613912758053280545457116038651384425813846473425385277819778412,
  634900175456522077929152971192261314300393940790253591785591076204,
  146191339647228024622949519865368749658253366151009691629317518700,
  626200954418769338710854588619116530651363354428066099438041101676,
  636782804163856219398654350923562937033869111182131259824099095916,
  258043375234405531180979785625684300673986320588627715739496150380,
  142930921205980556592162182156036212271305038154396592089127908716,
  649210028276197219617884642173345984173387209123569281038067430764,
  560410654248236931764966849162820013369437547772551355408754799980,
  59701768662079164759568338471129392794751008100816533820365927788,
  662810495714050669739990462503874313968537928982556036199806268780,
  626636003592641072652677537334106525147730093254258836757228418412,
  618850234172266671735685592727591971168470713466036270831276455276,
  390297509157655665948990732531563685682469355839569588974775498092,
  467189687146521674630713901032770360923377045851189260288021034348,
  78068913392737568262558303448309753468473939102685129993608689004,
  333873866173611950756445452416298581911340006773735740644157748588,
  304842896544842990926697154032276673576098421068512326516243363180,
  631627285490579825180128678306858922631039793877145679037671667052,
  223728480645466377575962239067964240015476573653239352666962392428,
  596142767367311890712480015311907391598421504415294288200480912748,
  279458590121138538647954211385263338004732704444266799393013429612,
  116611099276428009647428965874004074477370258930987173719221532012,
  562891557907336471669750532505428581295987496086592052088702367084,
  646521587432953488627245098538811880844648444163657430198524573036]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p2 : audit reps8p2 colors8p2 paints := by
  decide +kernel

private def colors8p3 : List ℕ := [
  115144097009027814175429568570010819498064714895704611875961304428,
  635923198017250571084724336281851371244613146989759266875106260332,
  582300977200633072581628348167973945780553614089450171210878416236,
  392081587400716338172964489243667646383095998771685705783692817772,
  667375386639370772818665523167381318907583411902030274671543055724,
  52247618994784350805860030342786976075863453431047596523130713452,
  446984219623913934281634763596900879033475496976651790484815017324,
  648191126439568646984310933856215569182947988156721394195872740716,
  93436832184249837196752997241354735128132184680907669227707561324,
  669195732986487511636062049536026652287249565574302784348438590828,
  589306888299927620046628628064696179702243354314581106534778467692,
  235399355774949848298258555097087472516469242168928636191649428844,
  621449009433753242996040171756508411829840924304238490343934653804,
  351856986330365338972542120469604811912620778002136833655895946604,
  638938275929805271961641462495766103736841877533419448429742912876,
  238085442862193508084672251829991673746041869974387418476629325164,
  337183356014961635820759494365479065675062063726773529496465896812,
  560752923323385280584377801395913548699025005595803966214504772972,
  188224371187238409752227410370431039715787049941293809984695629164,
  25271943243931014027560338719846096290716205248019405846488085868,
  334161658472114756032847349001461575474485115232021206839448499564,
  188181598864397537739953444071224982429618694714159803371419399532,
  342475711165734444456954551118301934308206336728792868517506643308,
  401103103003013324769141037706600355051033752797982700282221229420,
  616448612317320786294759814635337404381068639748100224468959753580,
  633194976799687285622946357220158108467840185416015718277832897900,
  113321955232226535007401786142235774255380837935818505314291938668,
  54554466702442109615295192915246858119454767910729778641604441452,
  639090008015855864462609723985493838067408455857349998932858107244,
  178126930654539279981208957676579627859689708131281802414590915948,
  145188541858996565286699388014290513724919734394589654997719512428,
  164557547676162594883484678934248549765006762725890072448691533164,
  117340442077711136435466574232182143126922252603408518698039506284,
  166166904104702080919947361853752396822630799562195185086165611884,
  32513062066758881113615341513609115470138951082904900912430642540,
  560219800421740530977209747091050291709047865490906896471495472492,
  211967361932465508066229199916259739641086586775709336189664425324,
  637279426564232130185732602124323745937756415891511483003495380332,
  577244800124975538820840635298670979478886583809117812756425995628,
  631188382148376016093408256668364739823929506621724126417031132524,
  617567267462828885741158115628585141781263146996560177303974770028,
  560761100851114251876916088864034748921428420559902675649524528492,
  408202642125771946890997501125340985413730636388097488666790065516,
  290754719781022974603371511922161628244678510422357947055323936108]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p3 : audit reps8p3 colors8p3 paints := by
  decide +kernel

private def colors8p4 : List ℕ := [
  647255946066270931346667849839972842708429001706616632779340379500,
  288023351471429634262661132690968255678479372218929308762037745004,
  393277816687011497317158552070275471335572597085653708985318307180,
  669855519005022369664438281755849769049810871703720511451120203116,
  586566223214652543401416738703125822375737634047476982684339074412,
  616993978818923990660494274977743793478720769248724024371616478572,
  161512798646039428699497093847251244844783272686419363072648607084,
  279276045148493179475192074140485744046517081462557725220673418604,
  52769529407776528118545463481101203448753245582089166713762870636,
  337058832668377910237335183250629569771518577036796386272685520236,
  644804917023374486315604313149138253485614555025953777536034469228,
  279112713459213513407296050028112342370822382957637926825203725676,
  514662703937974462606887330641003929519843111516088647056594302316,
  630422768320836579146213648873861168034929966313389387494167213420,
  634919133529392715576664697126267742711394316168310913088294155628,
  644570740151513156688017821841009448461436194782491369166595290476,
  243815418863799879299735641704151278257277323346856071205107725676,
  239212260916857510042035157588759247838383640256812293490962986348,
  176959202759367473269632643093116717172415134762979979935199393132,
  662667078670535955675157448390607158242514898920147188512863286636,
  50223932638586281983439471539155199177007208646089453513095378284,
  357603787187764775127688978443631112420683369432788466149176309100,
  670474622536979443146037712483103601223220876070018921493871850860,
  224631084541628705420393179177595057443325505875550684539536471404,
  330193947139204436871092394628905882444021803211416194197166552428,
  159998596241545012187690466064226637463451125863153793555929691500,
  582867798250937262304601426927930936830570160726266833312806270316,
  5850316698844681826645623766821364676018181308641312332280493420,
  668768275494991319346885110293136317644980900337733672137751983468,
  648295975279924563788636092257691549712571862044876259949501281644,
  150196917941614502114029509433999963088793783928665466053657359724,
  616894482143597959671579413945314961821457872682908063541321004396,
  295640084384431869344260053054334253295876611770086468032944010604,
  638010454668695388102874263837528851950113295030051520462679569772,
  581911766396597725455346779960911567135899404059660571004439819628,
  625425933984077208025910127290672065701669465221602548153985922412,
  277405645041531277055912408353486500902911179952294415961043039596,
  415704030171919311787391726265311908636240483879069607620040521068,
  161768347741199479787379710059602153062710837348608647964382917996,
  580371690183780770994152618339059830674320066927012072809259529580,
  166723124522803356291947908698206054296852244986345452793503872364,
  279359289001480132084377593580631655525246708790964129597066966380,
  667912197399934984495962431026518967459418559495317322946542040428,
  145216801563567302123519959755584190419290268330487933877796468076]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p4 : audit reps8p4 colors8p4 paints := by
  decide +kernel

private def colors8p5 : List ℕ := [
  627323198024702800382362376714234763251397860753747144549342508396,
  514649352344735755862816949114716646547423496714406755553949316460,
  591708460140469877645624716680370750376356130001916564258785785196,
  253287111774773746803666709019926863249095625691301130559153698156,
  640787695848821235889683045490766853144867702436894307627234162028,
  277252055843040030634116053010831806459787604148143056844785579372,
  667690567058540464990240600395777027029178914967972381387939575148,
  667676750973916284959717658290342108030257942698684512910114747756,
  335066728738499284491978937235035489395408931018291628187866953068,
  447777000129565174202521559153916628901296114387190620881288295788,
  648887995627814937477890396683259608645053237226364066099146388844,
  192754330858494026906548046931336496338548167234548894725066126700,
  635488523352902230246414334559752505828336178217815030556260693356,
  615583708958398605865012038985338939051159485768461604337177851244,
  334499102025475055980682940898405570721309666066502294192070587756,
  224220158854858034351262585144441296737498428706244629021919409516,
  286740913083442330255928940943680360234387792312983187127925667180,
  221445443727047756038826538632385959947299245283119496409457227116,
  634849947874727365211085035608991995512748570352614458879740933484,
  451721858592097951020648888364824789455709256790892185415648736620,
  644479169125332531646740813473793423567949924894957145101748139372,
  164691252373209248997217068835166660696724017109722703229183260012,
  662389923323411153090470125617439186572533952527147526834723026284,
  654035989914158663582888219822604382418716486847001980264705684844,
  392947318673424486549725153965423565495124761319173338197428139372,
  667377926293562001224111392699240293232748172263760905004532954476,
  668461606441256718807683690013646489555552743368450258666094851436,
  470401079456406417896792237787556060820304987862614384563681359212,
  668155202863933895523645158484292989809402153901480761505244575084,
  325257290211859798941544397506131449681720068287865331366627702124,
  156586026864042951114384000920426859814317974171524224261263062380,
  667258311997305665587350873413398926963365455342120002846335563116,
  46345334118816528521502752820796437813512808114140426550594041196,
  391404790812693704685268619698261994691631359853029851017421321580,
  262730138448810115150672914775092404644788374659559979039180060012,
  615677577508968632897433969608123040184024431479137976775919859052,
  224547786307963983400362268157267706399772702366717963914646320492,
  579746876611764562140798789088171244576116034652349664749930542444,
  667280596662460463664461025221090192839501755319125419471079535980,
  531840825216883729384906939057206246140392747189474556538633516396,
  626491690069298107472976585127033314284147647903549803695804970348,
  630726394382454139622123278942825556240377291232679220969634198892,
  629395203691990917916338935916938877631178659787953495806614107500,
  656683282494240071940974147146411611491711163357697896192842790252]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p5 : audit reps8p5 colors8p5 paints := by
  decide +kernel

private def colors8p6 : List ℕ := [
  668018574557614943019926891475473037565614074098770467323567207788,
  286194637727326145071659097242542018075713152733157648949534455148,
  167970094749721091485992676677584678568892821563266445923469161836,
  224058589474119688984365645719720683787002428210104901891604739436,
  333939865114339636741384114891819812821907552480735236198326007148,
  164061019978817929231476838952414185214252538743178215902264227180,
  630904458697118148626242802127601729917683901836725113811425686892,
  104233282078930937092781703452962729484527462071769476786324829548,
  667196003604239805579433933157334648784047789564409402715248391532,
  268239532456371428929056592746512646008119417539899283862833395052,
  334410743195969465302841966137202403955389922468542380572115858796,
  336288411824473916743207302938415706296062705154506671998584616300,
  203707308529873674253745151607160406834323661995839190033857639788,
  667986889562734040350104484412535112223620368611006638595825988972,
  517146673662468281629693654320515444639748299846664415785690985836,
  638795656176154752937328670264421251214638906206863151268185634156,
  639584188772519926052842081022911694275214708110444113115437397356,
  280547716860333069882619001551747811835081833855939069034707416428,
  46734167891409514286503633558448286223740635707331940607130596716,
  560677447409904091273604781569768898409478473193477179680050705772,
  664828120565689504300658978360116048251042527984412001438978209132,
  295495086453445999524217713500071080051124187489017795101443880300,
  261825432485306365564526544406417866537730994300045570239287981420,
  654348290010281890290970990345135319338257805006211380766774064492,
  668423624597196548006646854680729398551362784728733854243674125676,
  300327354692823557778982649712181165761448525245427641380326077804,
  667506081409068696381478477622851441794593185170511209695510721900,
  291799791240323286481260676090991983509546976046280318259874493804,
  145177041002281041289080966967046831649945461756483628104373368172,
  634186951307984123760798637172346894143560901370387830444202128748,
  634072183571775254392617632545746474785729305539265669499109045612,
  347200391441296253022144980577747274288739781104632557993825072492,
  667605727974544196488887376105452018808330760890123000058991015276,
  9973653688549651043475629234140819300985588667604973115666265452,
  109512699214956527872071142652004126870561696003647846999723734380,
  221026184938761203700693672181820884441717132639052349976614401388,
  197349912413806318177786459429816627848730004045857697862496351596,
  668866498968006838981288932986415285469493510506722110306749248876,
  403063035445443539184458310783276114932559400938974566363374876012,
  277851433278432685423656709768830641508810110093549164002692953452,
  277851330112264091161117308196663923604603245183914453819980313964,
  159274380630562817692298764493425494853231493790176392499278116204,
  268645036400285558615433467074861137053449819713597680623155148140,
  292544379092919259257657350254686596300240989002212454055812789612]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p6 : audit reps8p6 colors8p6 paints := by
  decide +kernel

private def colors8p7 : List ℕ := [
  278031782993555258084673237809614619796151106852136520195464295788,
  667284895292809495108975771996223533677411599860221315377826821484,
  562706556427767059042017484709086196901469149267621520182059005292,
  642244274400203660910483636690127698635007104881048801846735926636,
  639406950425526467184538278746100883055048577686442393162991269228,
  267424722944091537844802389247869625565123587178655375133790369132,
  108973858792607968065211540346648797272199386874483799441033459052,
  525530041050475824831771843657416211503747114454114098222935504236,
  629616964255067022655243704737546385454069570120581791452958618988,
  622723282668232663314342721293260008177123988133281461051096233324,
  662747862004303566373976766085413619842974108957482123371441419628,
  662681985005806693734277707148321978917892972813053326808876643692,
  622919577522928981360920426231645549551990860073036571290560296300,
  277765223245269569943306557770694286129644625996400995358599542124,
  348680005791148252293889015397238461934190963514458156334302623084,
  111590645684787531942539494336068559711306687016983113172943762796,
  34607183496537648963921259538240045332487877222194673045718431084,
  389895067006007741093324048986185665778150860195237493601609905516,
  204561143737962097986584629905931661020823331067819050651483960684,
  196377011609601781503404427117284316607879124766683616087857558892,
  610165587452174872592877547278156246847403324893104904153689617772,
  175702003021784902292892476015738650223367957355749000977784305004,
  446916058780716386244445059145995526542683367107678423094367155564,
  103141862877999548136549293209509029012087189006263393392125932908,
  52990220688936045421718778877035939522960797815796499382491542892,
  635576511663857219539923038769039095367140233087198423061537027436,
  24324252340555905114994671161764711179266739083632579318988862828,
  427252203421064774221156479427762798884673941402973857397087794540,
  354231950989641923375110833222492695727516981581177607272300475756,
  567884659484608968880139617720619023483081096764047201340518626668,
  163215072107521723471576350167318062761791688419279965072169956716,
  79735203624078025538126439452914333499700411794457358375456535916,
  668812083613155260237794912083451605474766857404542625909238920556,
  616719574814144286781694314231924788059089310205443414312952919404,
  378405059693972336517641427375554669933909263794852559364667929964,
  166635068908866370354411269016616697465143655892284765514189239660,
  626008429118400634372139248734048088145623321037594398706703660396,
  627386664099747832262692816254407676559644351043728975771504997740,
  382430180700953547729655511454074643974244493700360883728510416236,
  253190665234346244352633342699815261050413980792473080323079599468,
  221804986624467225578365606615915521393174730658353464636787389804,
  626496115032628698271082443933844524255337135798885732356780651884,
  27982835590389723008454576428941154060637939770863473437658248556,
  278262599680852848574139555187965092141004511917989261254284604780]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p7 : audit reps8p7 colors8p7 paints := by
  decide +kernel

private def colors8p8 : List ℕ := [
  224592357485825836539900355275531304858545959469013169566367544684,
  554219996393565971607092663293230724479135861034026236706829104492,
  51569082273292105665693792685030027313070496001741498123374884204,
  218261731702281127208061006282869015911233039622416297716276458860,
  224233060756078224909799707877988850675946337809964689184452048236,
  227387954465684773310924482073841715013752169308408165599971702124,
  390913895518549122462970741184251263474638699725382169292712244588,
  560840043730416161311028868954910216284055538053264486037008938348,
  647225702834960581376765180304743439401903519984651490488084919660,
  588836289711753206321112446508715283110877098188375250604502152556,
  57860646299858695569646283815460115353168921573952378919602419052,
  37250212927461510739922760546370161270011260798228828056296158572,
  447201566860400269916946628909463121401422919736898428213298132332,
  344640130249587140549400416239528436425249052878960096259278042476,
  649113955983005053004161894490101943957187764682489946511530849644,
  164683451812632461175025994260206095022973531768598931015440725356,
  46704065654407710958110139796076720022226786270237969798877345132,
  110195141324423441662514135940660362371054352022818863921099437420,
  446925347296622530771978452441397353810549607069234849173491348844,
  393416627659943811069776781810494586580977819183042683910814365036,
  279025087809216056005403808000697978320047694128422422109931894124,
  667619873206065181140638872973948486591923635216019971397951026540,
  569934210179664380224715339480841235703161095528294905629344920940,
  654514120839134019003368370938063433115259741215875685970174145900,
  173930824112959433021573108563747637331524770454241380447057343852,
  165073372426268899983392983624721042509570144986405314428069410156,
  390303862160141049645925557268493595219387562524793895572654847340,
  254343610654460708064132614691396393487664205596712568248312329580,
  275944730259622283652726552520644367698581604280200081388168082796,
  585914141548445981961214684513543437650325688284121593419058247020,
  121742045512188011308997875529138935279330198264025934890249876844,
  536502848689824956686638719228809068894218471139225266385753470316,
  196497882212551900682545372322450123239843927325857693824631633260,
  643810350471513577532808313830770711119048083747209016781581907308]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color8p8 : audit reps8p8 colors8p8 paints := by
  decide +kernel

private def colors8 := colors8p0 ++ colors8p1 ++ colors8p2 ++ colors8p3 ++ colors8p4 ++ colors8p5 ++ colors8p6 ++ colors8p7 ++ colors8p8
private theorem color8 : audit reps8 colors8 paints :=
  audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (color8p0) color8p1) color8p2) color8p3) color8p4) color8p5) color8p6) color8p7) color8p8

private def colors9p0 : List ℕ := [
  4473631835524313042830015029189152529323794926878491441847137644,
  506542887337022071174681487416955723341756486547841258337400172,
  4050032482686693935856984408162276406204931903213506347833554284,
  4350282596481551582952676774456602817143904556354719513322255724,
  63358905926147255458783611977046300559844193469023401708942700,
  2442978129267275243788502218634580921488293151510918175269909868,
  4315411883319758063483291768713504987579569179163020423243298156,
  363490756639301483524244788403415893537384907962656060153066860,
  799021084912519662909503126924399124857136532755362925265089900,
  4475096993000570958457516811016951876777681733884804977883149676,
  4430277613187076025573945224801115413825858272708938133700408684,
  1951114363602511981939092200701519268926835457380518366505661804,
  4435055304893903643445783782865316567904936073764572340343338348,
  2452991631528432142629101291408878264516851341643473649324324204,
  1734557103046516688047589178287962251472156824393700311806047596,
  1338401152273383565441791916465886097045310787105486583974393196,
  543361358397369485831660303451423678396544647596662280151692652,
  4429760333314443261423228963947717096647297018639359517821302124,
  4470628629175113622130567928690428176451237696894409787841770860,
  53777505310097252637135420760686248734333073227561459992556908,
  4051399450123846561246824674903293024705015958058519209425040748,
  4127778807547923481427947932167360874191075861047408096105002348,
  1923527535578269782441231744114275131935406252887795117874279788,
  4449745038842725484416594886625801789086960835670672580486165868,
  4350977137083684317006486297858147477207469516773366186882168172,
  4383785952456853427033152443163239479601850712821827395222304108,
  4008481316245678885743147711141619179725959854505967129054213484,
  4649660428662040934048051789786872889991829343893272513858041196,
  4316050732513127218813790315562853429268072636221959572006958444,
  4429777597516051256091386338124552303584062368082324901381600620,
  95337548948084473256898339562730706362865241508458466628924780,
  1560722155564082035217099600567694640049646757938423265092236652,
  777925812337847178166698215635415094504647060651509605329073516,
  2896775534473228049565753680447447586955297569134926329174619500,
  1905049996006674380057008366300610918324290451069187469560575340,
  1834691552687008669371931652080625372774173982217925699185210732,
  1139344978866521186199788913093228204205899715916472270322464108,
  1951345834727892870754613762842570420489647218808078195121255788,
  2409224372716596606783441270101592164016603854123433505613739372,
  4317972895821267318343030733479181016785814675301982358805738860,
  375226442479687364503739990653973964755259789008253061570295148,
  4448776428001781844093849976210420600859019406882435792061920620,
  111359210862750969973273581205347572234143828144297569750152556,
  1119094043658821322255820196605587640034641637160188317151065452,
  4413813843034186817176265353868820243284962519258591980243449196,
  4373458799126005055316866479862115168437918881102118456212911468,
  335824311373092552297705235048645745232120760439482930437617004,
  929502965573623240848047074186446282687812492611832698910864748,
  2358105241406690031570125414043382533317081531687757902418081132,
  4639562270727709396228297253028019600509485159770739437165147500,
  2770400011450586330429141628312115570433223620555660056684197228,
  4635567924400167626633327954167093864310187863544300908665435500]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p0 : audit reps9p0 colors9p0 paints := by
  decide +kernel

private def colors9p1 : List ℕ := [
  2081737942007981876503224577469093108311310041311777259124225388,
  4275760124004288953854759497204757359010570634451724672186250604,
  765871439965694297306096825410332410317170807523961786177746284,
  4448619080854845589748282504551234295632582121485334318180529516,
  4404222889902846243037488538196378539529732877089711774933513580,
  904661225514795258344003367864767941381411731114905967666197868,
  4413436259255628575698027175425139814658614703927843586879059308,
  4381053789994588836797966050769365312802675459345578636787643756,
  763315982821570123077355106922972711403098413838834973897979244,
  4417133650649173000340781988874199836986999280578131999343048044,
  944788567619311923068565878115849156863198491267665867976537452,
  3988642960313311266544683748502203358861146364917986889497900396,
  4637873886906087491268122256844001525873987847435060306476856684,
  1910948649348802710257440354289684469885464037300548155983328620,
  1661120581340407848117921864115547554453744075892344571310175596,
  4647156644043265649863032537299513957923360026743335264056046956,
  600141488488223185037723436845075587754064991569430256993236332,
  1962246466073028150911313673758834579350758920402965434698626412,
  1598637582713263973922999837059175825219087292500390491993732460,
  4437089113140873854034819205759705756023238975717752915376010604,
  1157777439473710542475653068006852823864336489687425240712148332,
  4644383826662087313267315891741658683124059861589330434864248172,
  4374391314346354867585042347852904733508655916784118809454245228,
  4487918722200850619868091274177988394467302222240059502717367660,
  4332017229572421840133626308801693696605283411242959338208294252,
  4647795999304466777004254309798203645054843938283878474930517356,
  4408745207443017247840562271137407330758354980632171375735928172,
  4115265577965827533570148492607786548168009789001094118428439916,
  2057278869895316267413073907657785281296860269750075301448971628,
  4273008319892582919998620379772045472911568070586461436634527084,
  4345730294186477369447676518651277020335732048807618917244925292,
  2019532683388207827945699699088431343352045008983279365495518572,
  1318133694430582637976722303646982817884144290449382138483111276,
  3687198631411769961733996145241394017623990499738560451489625452,
  4347534753956371352241857391656256988573593125549672082959037804,
  649487319592373751236197604756441103938799699771694341653329260,
  337411453492427707076715412644058128744408321193645217485485420,
  1163114923301346642916668164103779775169753526380545150560040300,
  4631075696710721507241838585819833053760692750384259374116042092,
  2342419693486903575346796986299820526844411751733238698764203372,
  2091345382849147675712999337081387188212965313547230718500337004,
  2444797187978503184103245010565126336635480538012960798346900844,
  4514430704244476616100463953854378572851238925326097584721818988,
  4440381998738640534486105190265154617922297680951670156093093228,
  4318936316211493359651060182887264236092251048056798652988454252,
  200922554734226326197364455020071428704920593813928772071126380,
  4634036456506265698902130403562966038923454676411745399450170732,
  4643362430648098755126074856060829513985961024142534045142414700,
  4496069117380289531868840227485603500339328510830683754990728556,
  1168761103845345426936592094804893486077840907066000259633706348,
  4541217916354772550628789324772861284416283829604056511556416876,
  1595525141420779791431499184750014011054418291492466545391367532]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p1 : audit reps9p1 colors9p1 paints := by
  decide +kernel

private def colors9p2 : List ℕ := [
  4275314182636440748403892639834522429461731870698261287866791276,
  4630926160637361021154382705888051529256365934967339360175322476,
  4290759974172326954344868043101144028730489199963689827745461612,
  4454921885939293980636083056600230680945385788497981431317329260,
  4390911541406745425202897464161069839141321863815556859580446060,
  409932365013909887439374693543229368953607333035007484901520748,
  3980926768805555321449658049180505271636035135015570338600252780,
  4646377020504582640423849337457248986894401714978680056380978540,
  4633289187276429927256798190319053183004446151602583092257682796,
  4405026597133082866689864994365623991680461682356800232210888044,
  4484543879086257865056659253266519992623959757446822133868590444,
  940477989640886764632476604411003477439332672810591305361585516,
  4544699239062261383424705224257685087873939915997209709168358764,
  1105299251796368212294893659444192786489403254066583165355750764,
  982563358191855250499860855908052967584243081482883302126581100,
  988914697992084703297165863339853969719300776745905841858213228,
  4049078052122621301234194974679297217044789517510534337258911084,
  2343284440804854510035118620236832157027181622183323795459208556,
  4280502163956322237127252724084490822131381225937263659697370476,
  1913805692175352065173464518859711646574014424545131686162658668,
  1157794020746462043013163503188379491996044110210654326400284012,
  552326370509459530639597643591894558099625458776055053983479148,
  2710229312810152518840316889312364869555814546401248934695335276,
  1669269600432486387029609287464498951885520705171208207163782508,
  2318115580847445772271366036160167116150984377632429136542496108,
  2321321807123791816525777678165050736975800512975676103606990188,
  4046285197833689206370834730747358591126791138293148452894864748,
  4009947934262969339854549511883127621155018325783213205188834668,
  766403649021708543285444517295007445258520930650241352150349164,
  4469456650013584792296150893911525710620707631006461800937223532,
  4469524656692779300483376665782300321419373694817082434977854828,
  4651508412535040602489070500470876304859653577601505537367537004,
  4646793423878380207205877576605287454712737403989044571442050412,
  2718662823113234044797001530058297417768567552806071812154258796,
  892694338183264043671701689981370271278914010485745456325391724,
  1540150636066140544962324480742331565061911247653531852452984172,
  4095313081232097017860110427847331845320609853549900747589088620,
  1926510466935287630088516268704547781167143711982119666603324780,
  828506635641053520201443775382019498506515752703063764605138284,
  4345666602272460939621907748944765262320534201357583097345668460,
  4443114963959422127806695360070485784318592137447229541413614956,
  63637208269601014459084641624576633190834426978363706245182828,
  4408944300757077011990480205834701369988925095750786741844899180,
  4441070895039060749677352515922994061260988056384905987716871532,
  4387890508393148594525619746264726927946384333025380456782689644,
  61823968046730493297154864847656685264141563773806684108551532,
  4475274590780057767442435856485854612505475616458567162169718124,
  4648298784173458380095392393971242242505019200722514305237972332,
  4308390885852206577360715964508792939649126344180557894984988012,
  4454912411684961791863307806187918041881785490279017679134717292,
  4630752819333184778829426767908979834894450658878878874467890540,
  3915907834115842210822005352361405508065637297641665521783207276]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p2 : audit reps9p2 colors9p2 paints := by
  decide +kernel

private def colors9p3 : List ℕ := [
  4636195007733835407551422692344514245615568237857651315939013996,
  2874800476997866674485533174078796060061712928088284188234020204,
  4285718081010354886463811414868759498844566626027339579253388652,
  4632358929060432131263402614650281600599104844297268495056696684,
  97384169220788642666623787612979147411309065012229109993764204,
  555690855358086115780544659525173700918786093777713193328375148,
  365796703236118986672921575730281801893533135030644433293210988,
  1644539063219560792673600328022369352294251259590729446224885100,
  1965322510979108320774220157295627694904771178019684484315936108,
  883259101789171852528870479441908408081232826344287219077674348,
  1927922018604002941590726212657108918472727212913565385825514860,
  387269343126852443168607749794195946286534766004646607939761516,
  1533635257046334568607434953944909714283877074880567370339382636,
  4344512512482748122750566232309670923690056871712477592116327788,
  2727796274563688495920375648679771666131627719363219763607696748,
  1934746520294790741524251141775479502615511205382046733379106156,
  4505733443672830421150083976307863775110097200730326834267092332,
  1189798443028136907896745792549950042432466764872600984202311020,
  81161469319282914010666256444312637853290956368722285795538284,
  4381110715759247650509694736009825128228252274756282074285798764,
  79047975966343459432341946208929405786039305532256712174138732,
  589203654765272080251589617019818625819429840506554788149785964,
  1349421903853703040026217826891973210295156255930207017382770028,
  4505617678869107601738180356406405058605115415329808710702527852,
  1951118459063625661693478257916425964810273973202911920688002412,
  1973538623967176492999190192032434280811685224057455644164814188,
  4647339043560798556125422928553385190858571548094718843134997868,
  4635564534914777825946280637892061763878786732470986638326035820,
  1945722931878672252338525888597876873149957090958741833550198124,
  845463901657928696811812138965626351256411641705225297585567084,
  3591334901800918845587925302565906792870180867642713541912360300,
  173892305676517602954930586936838884707139769575522769267127660,
  4339075269646365927250728170002694465805274719156398244987991404,
  1308245823707639448416598087050091954107989668507625786397226348,
  2406103184670480212703197842274599713043249989337912355935548780,
  2334266521198276074540493111663326150947214259400812932449236332,
  4632394955113910740472597864959810288442613214699373277069243756,
  2718985613513128282109656745327920237184456242333845441702327660,
  4345500232347761557564605354316057129040409409349052466468287852,
  500035356721660623280289710698666686765852480234070216658974060,
  2095309355598404025773633256613325120452724913958835863537907052,
  2512193436866917360654935739200057176583878132022855879557707116,
  1212288620132151288745463972378677410905439246702037158334100844,
  4575189186731177345987565253539093901959213312149562751309116780,
  731828059420284351332708259475797944456787868710527139859199340,
  4424088066648661504074575374892990114096290094278393856801961324,
  1258220489942560657126910662867330370327099030727451132311434604,
  4454903277975111152380581959240936350058614069309168262558840172,
  4397481300778241220196092759655358345734534816392131171629725036,
  4371330968586136779630280262560407470899140350143847069979309420,
  378776133837808940838268647799196590243672809987859051753567596,
  2105385273880580835569639650103878070959967033779519848798025068]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p3 : audit reps9p3 colors9p3 paints := by
  decide +kernel

private def colors9p4 : List ℕ := [
  1665203150885383104081883133099520988080299755223666165786670444,
  4356401074428624233716354553884920143306683678254167314145015148,
  4558452426823915407686543118578968462994312920066793460755920236,
  2332227557393962920672934305919506377105280460571919201024669036,
  4414850029488222012167398502612419797935437578844104957329995116,
  1393841275595021316399102140730633525458380853118226377993418092,
  1593174682448990528006862629169928633830881321356528276942681452,
  372706483654548904116441686744346927598078120076491840192050540,
  4415409744085324758225039349349704579169526875600112859792078188,
  1036193787193568152871247333810940760363756348796700420801099116,
  4472571796756861908204924567008739144407002608154917381091423596,
  2903250988462234669956636271945589882166296124362275207494038892,
  4332523324683398329525674373235648250893855369279696820940633452,
  4315566326002200594051018297125543554179562719997498046118425964,
  4384011975633520194837062663539041725679143990680538767489037676,
  169668140168042616082041487883688459532509372351452508484072812,
  4293649474278665967764053150272650159706013817190389796369659244,
  4449443293787231352225067010495123145755353676304179041204499820,
  4437050189631949200324760657790244304192898404191459628820526444,
  78463339962602384834802494710462325993246710418537178204271980,
  3952280376822353599034155555984578929810817064427544923935143276,
  1548953949142042681229292002134261110823189422979295274236441964,
  58760273786802037373489962853786780103095160555544000731346284,
  343469631339436509031625003349265071087697240997822409846355308,
  4461996677960426193044011008633206201878692464991639985049892204,
  4386960614990800321761991787125546158030694792344674845638063468,
  4404968081560315980977137691656439803988251119577907279277127020,
  4338562028246707745692516408556368603921659622986582286899934572,
  2411452883552717748377774937990604707424188970767047757900871020,
  4396952775844878593213973590077078894345585793160450535728936300,
  4389319397500526330011443693330541691605835937069347770325071212,
  1595675079665435987371138941313812862490308731835482044802594156,
  1599174523216957213034504730480858431997211459517826648601589100,
  1987904312249701007593938056512891785982642362360240015445652844,
  4635320625741914307066696936961099726459620002790620695849923948,
  382212616128379872975795333175403542589620132761752308879521132,
  1502179668182631781898375987694113271583773111281573596282287468,
  2086187160324620080007725286134870841094415409647637045925180780,
  4342448131758108121155611996727097776754658047577569514667177324,
  2051686947609903671956775795926041144327084574720142769572345196,
  356242350838425093441058040474069537410839895292239234108814700,
  1159899982173341312475457184623526500105613850516428625062196588,
  4484487539463063421132860910355088331914091442941290719812318572,
  4377853311521560580359192590606908635948971021247983002335376748,
  1616917697793194617018712377047884830349217442857189520919033196,
  1334704286220743895210805672255548558140635841060117912566166892,
  4636886724781759672077160917969290844491496836653059990743217516,
  4321272223993630421385135202890737525740714978111330907156182380,
  386908695173995733365584396753532027978365255656704332491715948,
  750851435293256736882307188519288302183393530184992553894737260,
  4391376420638415514863303004656599470883367217669038623626425708,
  2711715316956012219853403842627982142943063210828865009401263468]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p4 : audit reps9p4 colors9p4 paints := by
  decide +kernel

private def colors9p5 : List ℕ := [
  149945322409290701673704941244445668761330100960094898581730668,
  2714783443343077971851441389430210578003078617640064520050767212,
  4331524108033713555560151713829480969653345666234194975069107564,
  1551183655057253156232132916815615669008360585996190704615355756,
  1611490805092889444407184877177336125703564626863854442650334572,
  766498002806834303321958628012499874442766592284665942993335660,
  983506482702728654311018908728233511295534392959269051464742252,
  4421842437948720457174332817644029796254877754421125807436002668,
  834050775371450757583850974196680192688913270683530633052484972,
  4634490184084995529724464539435943508279081776259077060335039852,
  3960577397476416141688110086768134291309183226750474920874538348,
  4346651126899200926233902734603870038618996861226810819474158956,
  4363100665479711591433284144713144960984113415518520888996984172,
  1169838063717463369345153337590561532278221044266799817581720940,
  4636732489332727560699976534551325792825739730461622889429136748,
  4407973145844643559034028250296108797965294959753992856775226732,
  584296981809358208929543850544474522407877217275312665906705772,
  4374530874905439404374493123804054846471999149690183598470919532,
  4276136054265865040044806972925873075944893374714872580410242412,
  761014271053480833057738345376597154969077765205037440221377900,
  340508027557648667592264544637378773126256614241655684620678508,
  4370934777137333383570790090243085322211868435213506654058902892,
  4337319910598003813166227685980472884130390048209200605518689644,
  892622729195200765910558308073255678311097142621855684301485420,
  3351919833185603525814253421279550528918525864057283284162901356,
  367774996163635544834300628399440085392036283897248879014114668,
  2673450122390024858063791426261981576574652204190322024502588780,
  2836521392351239585977680514877626690265860458121885240690013548,
  751249070349556698520174954593120856480022258490066692999017836,
  4484581510134558501186858740796374682529205915828825582229583212,
  2114306689991640709559403175586428591810252357568069185974367596,
  1650977885476763307555621462320240524047865133798558595899258220,
  2722702868236711335716755265336362848650053080664421939159561580,
  4437143675838218498888784148285101771603324868149986416389322092,
  4528074287282274773572113187116539537080167806609489478259635564,
  944458762295975719557584573567639993013670012570345409561032044,
  813251979382162389980897031168362354050880544884131886050375020,
  1536635931713407202831711900984633305764208285997954615824151916,
  2770474054512988834806468268856774134297232971281574052908037484,
  763721381685988904531070060962627652270708261423220683667469676,
  1225579102215399189069245226880052915791918934582927541585376620,
  2328122496430157808020822439775066462294787148790311075029513580,
  778586163696796352855771732315219819433699374512364831174620524,
  1916077188731490291198779962795053128617029388003394560330364268,
  555249046467151760784540101527953331900984582378724758310417772,
  330153000262092002806976055008736219278589116365157188455167340,
  625937370367521674706255400351546855295061615866885612990428524,
  4520379674892318020402209547943174822886449671426271213532280172,
  2057252241659967633366962429580638058938405325135695642923431276,
  767514912245367107043208434004891280470903394253466226811794796,
  4507894888865598500843946127762667171321752977016505379009656172,
  1941056641092280439708107750713428249513142495977719652312216940]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p5 : audit reps9p5 colors9p5 paints := by
  decide +kernel

private def colors9p6 : List ℕ := [
  4387965194480287434401165934945004749579876713246820243814544748,
  363395779321305969008172768737590160988544631430930361323681132,
  1143875589404159445961155424534825341174371878369953679498868076,
  4012940821669261196872883877448548645248790308056785012100232556,
  3517677262112352990220587640097559095480633965526344523610125676,
  3959843631799258268083886912373404064765537657957396318854903148,
  1548681372512988670513110892992055843589815875313312383984530796,
  1218668086123639106764433063083581445288852977556849026382755180,
  4598175477601897577229589689575248053495555771563867894899340652,
  93322133968455851374177632294863613868475847139744502926079340,
  332217491712438515078791394200438295215018149305043243965674860,
  2736269086665739907984269652407504719727642573158064219334964588,
  1162378071676930663323554860228121776840881757648777013953885548,
  786446031592575708044418939224749784561274666756594475952829804,
  756876369912488936093049878663508989037217301219849981230380396,
  4524014447161325182399216266114929373194522883105866719382795628,
  4388114543065264395072938112225806201725346717900557881009567084,
  4387489935279056442461128892906304356034328612755764596563572076,
  2734627896677389872810521787866087258733135433583237891613062508,
  4644285202529110845980183434738234967803976969411417671837218156,
  1140683395681326330457885947839609905696563023512292130740041068,
  1535036770374736966727094795776648531156126641589014645515810156,
  778759245274569622602157416279341210622188714868185439225574764,
  2211262625526597842418852735437025617917070852355293432812467564,
  2295824604188615719670322906532206074673831576247511343046391148,
  560742668515609057407328252937326091018731233662246363555493228,
  4519093302612223788519193053091915655124511313982554797776893292,
  4500507845296959226150580921934186102842789778504549234081330540,
  2322305040488396835921975266297828686356322999101306563602740588,
  4511505326517751413797427973365252982966577601117942368823735660,
  1361761598923470183062835906383737309568107810929352009155409260,
  387231606950748118888294760580281821817800436081657913396491628,
  4476842182369002461402301507631123592535651625316268142535964012,
  4454903015902413745499074066887423716150941902303622521143752044,
  4448364777832767436842807056857966590226963105569745579501221228,
  4471512122902831721953777655114764660611377311238714156080231788,
  386703388325404493925415765927190912190788745613977638009369964,
  1907541149858808110836745738171946922331139100431392390399980908,
  4383601723238242511962771464534173230266971649418834668315014508,
  1607422079837395651663186562745796029361409661733794131257914732,
  4500831531437050375830147375998328106935446701277360663191418220,
  4127923219520241658360502217792314031063170443542201040904189292,
  1983607279604967038637372992370224282443656655208258235526870380,
  758635363436057010030904140276694828319938295239995919256057196,
  1613171847859801421687415044995255677729998033377832722432849260,
  4018321011604050016764059747937041713570502094942983078873462124,
  331241483990426992816865339312757506236797903372746782355551596,
  2062047215227512342037576356181690338633422412399709779853374828,
  421843194186527619303483485834959395186517996133364804932400492,
  4632699266661479707252414458239945848444518342597041918754747756,
  1170586995468182907412162124176238709286110265822898244241126764,
  1907238218175224088967137417819633289470338641217939433643898220]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p6 : audit reps9p6 colors9p6 paints := by
  decide +kernel

private def colors9p7 : List ℕ := [
  4514672882880393278319279374438785251808038048770553949863867756,
  1558877657457675007909433674450946652853617571592000167876293996,
  4576930526205171759148117364791884776041419352868377011390313836,
  1924322371896157530180521230412918648333550152223675958066476396,
  4386258232998491737701268307908624105842305564360922428737123692,
  4479123961422521511431089067144140274831384290823371281681413484,
  4539157158502578509063807534634390269887278976259770725395133804,
  4394545742950762809452268327046515192656478734701879917714929004,
  4403480490850306033930546386707341585116053637872261969908659564,
  1149542031598628122487390692327396611017589014655499750593852780,
  4476670158517031217180109620171582751156243582955120343734875500,
  203204456028791755560496504373856312638726434855750085506037100,
  4632475693261994304313610040346802624064025355994700331058001260,
  4407235979657587577123645220181785090523320813142482644445492588,
  2331941203215842890585400052376967719484062058391136763478865260,
  779063669074006942633253494663175337250862295543538304853276012,
  4309864401598531147067400497153245851162881448256871471576315244,
  938420886572181225487933530865141564431577589583269841936119148,
  4422043313595248453180722789486400351611801300032325303421171052,
  4338035838199866308479952867595531998122593391629303390320522604,
  2054753703984029195150026313999053078613383755808740617691395436,
  1946291337914023139983906847101998922121301477853288135048623468,
  4650621770302972151664150529641314953303510058822734827070223724,
  4435862178541007109904997041256806053128419528976952668371875180,
  4365012580946738728269141180997549588546354493612775461220316524,
  4111483703527611328643827318024805190540246526968915301606421868,
  2244411726640716034091513781950074300251695595935209139588363628,
  3268845089574236222935814944896598140101479440440312624169153900,
  4435912445900715396935827404290120049697882470409965450083235180,
  79277769960220984539281213232884242566557723082070593486255468,
  2290826146432079345028339421700899126774605594914829796116067692,
  1988390177613856518642382406155890014755116181337174634177557868,
  1152054561323233475113443371660658282703203779884626595553015148,
  1259506259641694490003181001446839655453138267416445631222838636,
  4475129235104882509614224832809394234976299495914312764873045356,
  4414368863954042870591100128603266391577080924045625365296379244,
  145131576299009325291348295549861122261905559666090599687976300,
  831903059243523674803084171481319096279529969354457391669245292,
  3068501385766694190789824209389896742170551261377903693173421420,
  4444159708764226784479510145808697871152489940713935667051689324,
  4500514605199919084952139725306224682892422916333748236106397036,
  1178151580226828647465190326785226484526782107729384552169010540,
  4461990797290242542577047619289775881020263583145760837284459884,
  1558158978083880362490513403890866445880130034819899915062277484,
  4095524030883403496608106113568819025455083793125976499506705772,
  4486412511626747857708157602599638509077268046115171027048265068,
  4649553812714765102301773931730414500924318758975513418121672044,
  571768577369343552098197092312859618581186893492825676853867884,
  2878191751902686395789095669061169534343576247636971359660733804,
  548210669026044820995409823062478414748839043895973349691815276,
  1898074411028006407342431338623525824417748888843895759622960492,
  4278398211697820854212952627072835821259480030292687393159443820]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p7 : audit reps9p7 colors9p7 paints := by
  decide +kernel

private def colors9p8 : List ℕ := [
  4371832389398908119752850193334200994177247682093233714667517292,
  157988900510094925668256566338228521002189031375182488769459564,
  759063484581338783039179165360462204302856159340976314610677100,
  1751125178674249192115924982698411147246088796819998968848643436,
  4492051385439424665157452439184855759214968362884184201144890732,
  1367949660526876438291724704065718916102571911309250095287694700,
  2707060150043655839102631905273114635200122672107379456413857132,
  1926767492074111877578013868116209796000095909553725412336006508,
  1383021554659155800180923965422488282419316510923616493127136620,
  1579390805500278753773059916383537847486190833603921581288519020,
  4461951916111968837256837096959698167624655844383967322306835820,
  4515864462614677723671912167656532779474351832713066738658112876,
  599916290320225918325858883509438217353972428687489569833416044,
  4527912193077009660068478604834620493010551650937630389715137900,
  1921894295441915903928016364252007339299142364073741566621316460,
  4525587867455543715552009128880301849844575624636672982612243820,
  4365110320687877731936435682693849684138474334999154948670551404,
  1665448981967861173619032335464827507501729387573910741752018284,
  1169285434904474636925960241283097990771578835401670161399346540,
  4044841689760150358071082127087074017728498162360790875150808428,
  1651695922364872032454822537224945718862637709698966612291679596,
  1307016480091173266419315302942554237186558946621352249585366380,
  286680983113082013338617527561640024465352101909421846604871020,
  1977924888637042228910789752472238660783169042968975503048373612,
  2312671098356018163561361245876038417390351967177828295632549228,
  1390639283495632555948389168862773529520069495016657299808515436,
  1940835577101646275589684363260357848466550317132895749558564204,
  1932107221781927954834390530565361235426484583261556023972132204,
  1002938045833023564002555124145047993562293422300682416213783916,
  2032807000157726346568966322301569407766645116903465967485777260,
  4278802671605441059837003441080924636583387283732460109611201900,
  1149722251618604812142558042239046789377199780938076699655468396,
  801907896362097264704086261003294164393511706099663917757035884,
  1109402466764577580961339656011219895703538084792752345437500780,
  1549810502382811198022908797784737563011091304745706488061293932,
  577051201302039236159076939517892981817031681481438270396626284,
  2802945061029150929871461469210307781423432208895771391024756076,
  1646368786667266694053071812886971206583975439684863301602309484,
  3113929279478008427046173984787408336648986989889161670917158252,
  4347869048458632705620290338992079528274350857811080649000154476,
  4630985499758314206219035772580685673257253111091153959597176172,
  4295116679778760773442316834643688974807681083774519693145077100,
  517556789085527576824525254221339664669485210859713699958551916,
  1236777687354374203204926857390767607182743893495607810623599980]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color9p8 : audit reps9p8 colors9p8 paints := by
  decide +kernel

private def colors9 := colors9p0 ++ colors9p1 ++ colors9p2 ++ colors9p3 ++ colors9p4 ++ colors9p5 ++ colors9p6 ++ colors9p7 ++ colors9p8
private theorem color9 : audit reps9 colors9 paints :=
  audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (audit_append (color9p0) color9p1) color9p2) color9p3) color9p4) color9p5) color9p6) color9p7) color9p8

private def colors10p0 : List ℕ := [
  27395725429611631359050651015209991776320190450853785552876908,
  5327987416835330903862046718403069626700625431319265756902764,
  8458569909882435921518729072742257152659675377293101539063148,
  13364921072984272545898006425823325745849671006977303525520748,
  30004660077156264792900139681078140481113650073201159531459948,
  10753425131134064812277639312783746066021518644014358331192684,
  31136736220154504943384302539335394593425510927305089876817260,
  32198127125515063654250584777811691703761596867260394249188716,
  19911023699745176366363285827707540760073296612316250465170796,
  31100181976216533649722703517650615762899445034743393279604076,
  5414842856227543862629153316851751945984344531527744874149228,
  17134875172869234130769188458833894429007766886740882280478060,
  2517773952213056906292226974475026848087283768798114457908588,
  30646101199230945867693645081486932932228959597065160079766892,
  2568095733109514359603175725895489498846103624251776927855980,
  5224862302118367544341992121803202875466413433755060028634476,
  2925657273576392976358441569608603726754973131229167245653356,
  10624321484710942121307341439996154392023092671399522313500012,
  18868338162029399300730762092566354176393908464901895272330604,
  1047708892912089152788084577337861872043577849237930734581100,
  5318628474705454377045317796102076548837217886461058682254700,
  32200882317030901708687356347982719065770133820018420099118444,
  28062806230117255093177914140130821913388570284069067978241388,
  32162106319363976639850091111359635109274343252248659274560876,
  13632399776249527102176244958607215295680228701134291202798956,
  30801627287035262837984559254250535353537983095497915653485932,
  6323290693301099973314335992400969818674828144176476477781356,
  3592034316335621294780732856241623826182533960229631916045676,
  3359501397809209091006863532018226273408015818697598592415084,
  16406257237896237236666523180929387957866915197179765162046828,
  30801627287035262837984559254250535353541790232157082243364204,
  32269022970367258447395828866074178004554644826074723776263532,
  4062152308925656384076391180378293508584614764765549427488108,
  10783650127655598825454433774523115757012885079709721478100332,
  4377573067877295792705852919902534863048033467593570966631788,
  27788757008161787254925713461138313068146695402492239417242988,
  30122152125386606022969467069157770218470379584436237207663980,
  30611123507973273900945984811718310273413849149203124742583660,
  32181619354306494941999565850271117993254027309797063227405676,
  5785907207744307088268375437865871158370803619910991696688492,
  417375633139305216845002071969998157218921913264163175331180,
  31265870223439342112844884517827451331297692644903336328099180,
  31037690329552855940732604350306743021857818463003362645046636,
  2473683077972317615767421358409223088578553068045357725578604,
  13527294295591068931727336755082742748514504922883272089597292,
  2602626534730799776161887905347334206608425764769375040894316,
  5301352731735512225579369743861376386616002276999332462654828,
  28749114204549792916888709789143592718274348436243940607063404,
  30120579619852128746170106780220599754637480900857628904453484,
  5307117335319096767964540036444705765182380811189706407343468,
  14965916647565934909001064083298835286926661204199806060000620,
  18864141497873636053442024016845723950187066977404789648586092,
  4310370846720799020388113017864668654510343319298429102650732,
  29936593261400655287657434534460423732540432390307949290780012,
  723309374535392948641880331800288882174565560647526182090092,
  1345402353055149069085948068636531990708919746040755887338860,
  32175544034821052340048547559395644736556904352811755589399916,
  30160047705676030011257565945065390959161176474459182443853164,
  28581376537946382791384812855161574064756946349977606818690412,
  13362572150782318667065618604445912985160530801507031815353708,
  32212386829427993872852556350985851847344989088652753521931628,
  16108462875795913754949907530439413486948221432746075797386604,
  32297872048890180032914307512087625581116856516465680569922924,
  27638915142061835397998936491934644870690157112863772438754668,
  30155722790722001629488356345637171823062322174927039162545516]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color10p0 : audit reps10p0 colors10p0 paints := by
  decide +kernel

private def colors10p1 : List ℕ := [
  32158337074009484100371187052390677599295862379792737485256044,
  31215313667662887841813322843728710455896930521961356310934892,
  30861153001424393043158664505816795522043369863077854525060460,
  27835342743913559328254361497039800363998302810891120798397804,
  31304751936082774198058071278888171993634074231243328681997676,
  10426272575146354985805426616489325165704853213038304263206252,
  14286530737762230577857281515253153271332678246212289677817196,
  17473237112419014240232783609780216665690931127736378510341484,
  5666304343333674154475962339015120439322314357872617347413356,
  32190897686617558368135039930862112742369081803989520095180140,
  27326106617470023376293904075089215430472620298723465597089132,
  31026373226870525042970198881853116234510424654722339997283692,
  13356448213778746707140753690003100000451254482765193729078636,
  16195774420043506632789934407339244293062744879774688880686444,
  8283219710246125172716099858514732654664984118691867918136684,
  31254065053439905934862652308985658286884806722355091071628652,
  5327898293983432734549156815304474686717744851143882608276844,
  30455667416595470254419871201189553380272703226007406055847276,
  10753139987777446340890698345833328830576494846345875653719404,
  32183969761656363531030044729549793624225866716704857469547884,
  425592432083870503265421116203105417901055859793948441376108,
  2583745931799950111848913402883125250074531886735082221532524,
  5212017591733906447782814979503544862762614697708327714747756,
  3970522232351374767317382882054994186247216754477878768104812,
  13485205559129853677795953030225376274915066071023539637253484,
  30799839634521474249466341954567718133362048002694040838272364,
  18815266902815493128245127317197784720015181950303495927952748,
  32214867659862313667464359160323552105881368291052537237009772,
  32161842107305675394608926630239561702583971902601927893775724,
  16272070292318902405132056950265740277952480250046652548445548,
  32303746508900803328277122718143759317031121919904990146393452,
  31320905075407771895531867239700711648929568332818131735868780,
  11303816126672288693887969688990913339197099742516991181518188,
  28383178974928681547031394206236264044412452884048257009644908,
  440739984921398644284012051105112131405350455112780714145132,
  2832036444209792870731053472575584303015744083897353522443628,
  2515377887386645374198116947328963942290703564229475551737196,
  30589619874066931929776705723600607266155309634298767731389804,
  16087882063970147314179673864126607743595054774243415512905068,
  16063669998261808423705569650003112339349001516391688061121900,
  9292079494163317764772394357714687426086258581875434600592748,
  8455492185973610074990980264969400901864800299896221560796524,
  31284467694567763685534003154518279944887758110068289505654124,
  30355711679317508766033665852023231584280877486939434300274028,
  8388742245988079660116578382620902181824670263380599256184172,
  10698507729701181077453011582555334417857091689678033953551724,
  14103975917567138786076258424617694211722434459130276842632556,
  30503007730536495158962125206121349233656356751697204000650604,
  13342094674050522653673100584951909547849829810309295147644268,
  30762511282846973609718949822207546144000278345331614597051756,
  27543174244065619152943641631886652765248513549142024591832428,
  10678421530626236931014025245259513498180418802155122382927212,
  10670924728293847283601805553133432771606890577672812760986988,
  29760308509086040254893974738618756127823448514118182997128556,
  32223906126936334390520113391607985790536325312952441012811116,
  31103328966042067178888728873805668975060701851025773658174828,
  2931554955364624263934240696621035776800520417943724837631340,
  29780068378387395608894340814196727686134965932012903591638380,
  30119730043626084456388781049476327477850276555743545741079916,
  31029853208760866528304678867365757358734628646210809832994156,
  17452871113864796746337027010235317701866717751217905843631468,
  436186011718235880340809838984388752394422153460257034925420,
  21530046825416462449188213179672473435499078226716053068379500,
  25380539443690114905297674785626341011009283552637240064406892,
  30004533050385429581841445301235214790085638509086730662770028]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color10p1 : audit reps10p1 colors10p1 paints := by
  decide +kernel

private def colors10p2 : List ℕ := [
  30120504633540781019886374589078158679324319936471883734381932,
  30004544913740797687985124675800824149491695456555233481389420,
  6776522150007734364057877873466790900514496260690829480097132,
  14341864473125893483598864254572536451209668039238049669641580,
  7961121803539656135953881143520717483418859119504847398565228,
  7039273570418837486225287919367224426247618891261189400884588,
  16268154764800456202692860371267407869632370594568048042898796,
  5282743235436937866766762427767475004619504212422430735267180,
  13716213489520402809190483545313224065811181968969660237673836,
  5405441950657899648807278930744149761280546045532272496276844,
  436191724337244522833416890973033323303914418784302613198188,
  15153330908795660559373181478625440318148225353534725769983340,
  30816070322703299926083155803849416980931898373871240734373228,
  31043343217846212858141467834270194760569115745319536627086700,
  32172823306405156965226158246082132107011865372027959747868012,
  5212017591751750591644351345519321958094719126458860985709932,
  32272385209100298401673073947268323996665358210082455522440556,
  32261002895713941960986708733891426542374691561792453925991788,
  32165360789563043943334538354420103063906098987111654840137068,
  32191439190511098335849756271323230054097880561177313267217772,
  8047694268342742743462412959445724799176658975007967103743340,
  16079697053889787087380630797482184116561666852863701027714412,
  11338640034081646286548856793368269358241904113237016768738668,
  32283267748306759415850818750782507634637311106023143664055660,
  31043586655981504014225709733019815214195676053315764945220972,
  2517708829309963027354402679265243899046902094926136702989676,
  31095520192450620006938901760914627865107354432513842238780780,
  17274376688912054055994948814149909397296401501915178339202412,
  1036351466658096881225732266136722934811039046241720484033900,
  16273121787608637039984989907945607429877134847326508177749356,
  29990778633333779733424783598445075966037055094315269818742124,
  18797469040361276898853484769738691246975029023785849107314028,
  6805531304290062396836838276133838835960161242867669139256684,
  31269226053253894571524177449166293709542931969752226752951660,
  5029070701386237654020854986827560951606964171256298474370412,
  26737792752430502227233480040210997714186696962156835633952108,
  8747219354019792953337205778654013636842673036773452090766700,
  30190296817479978337136703963219692937037104809916857877067116,
  30196925595552255967642681646007037946521951534090388661663084,
  373265835835705952622097447509204926567270865540437846586732,
  32274099892159677041369743827166458357526809128535133760845164,
  29966864062603211668874983461563503948169758539514709392815468,
  30660447312326771181494129325949952848612258379151733019178348,
  16267065083882093630891657211034324778088703792913864849159532,
  19982344560681097317704380909802937375028816219361184079213932,
  5189574327357949956670897736723938860760764104100408149734764,
  8300597216802023132051478668939978444489845088186088955901292,
  29804168828768600863136853748323468176593072187292702161565036,
  31104737318263199685360282018362276329530515201061869739373932,
  2679409383025423856202244855470306581916556871756190816466284,
  30218235895738531697475015634416049514050180313485307857925484,
  3837407633029983523669582970367970295279917731480468957492588,
  12213760918327701537255825654802325224524322422446737344755052,
  30590252341060021718531929436557404578494230396239727007954284,
  7998854683848862438732048040820902343209719120435910706787692,
  21517654847703026779218511762872486278206744765330133095347564,
  8131952110129820135213148016399167571793986486414506865784172,
  30534360576341013471470582317237307939756887771436646853834092,
  30001386582802936987518665955348027358250254311348544511735148,
  30616163709478044322957356207894851363102882333014139158197612,
  29911346835136929950390844784872835480384941276695541126591852,
  9508245015026832625580639175381216402030788498857168697357676,
  21578927553866451034114113678958557400869015430293259405817196,
  29699058030013232512398592305371875129047792287379569496618348,
  6903632189350479865915744103560491583489249985722402847126892]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color10p2 : audit reps10p2 colors10p2 paints := by
  decide +kernel

private def colors10p3 : List ℕ := [
  14341840825679492361114540067348344701677658671240006184269164,
  30032458964649557875334822252616521311554154278555471366124908,
  10696530692161823999729159856369970217148801326326460793550188,
  10547135252297398582111152941228864806792541006263067488351596,
  30405166346448534515061424139434556417913903507685105901303148,
  10791189520250230386443187688988796835788488893130345802429804,
  31029575933854743725649648498397819321807699452988437199385964,
  30026296749497185520883721574467224030896612734787923141784940,
  32166783370792561106888567631493069776278625260111899227125100,
  30005064548585755721885418056121882724429807547533254748599660,
  8493229025503825161520798051889203972762059700791634841892204,
  30823162673030936655388135447864716806144874757135759654581612,
  24514508412450212237875440044129457228951660556865445397591404,
  29911433142003257670233619073637033030475152892085963219334508,
  2563367992031893908031250369861688540086490917155239791228268,
  30843860233884771738875185629485380554822289705401686539695468,
  29684254959731328702520911127375141598178902697830974952895852,
  13566971840801098427285370168371477509295055166630151768044908,
  30449434367547246787512718330898858467902071773434830375417196,
  16095438840120529961208839662193553026007687394249625276577132,
  3492174701970380792459802781954474252567089963062560833729900,
  32283158232972444673626617163832276672137813721985585760761196,
  30910312489406623104913627149251775297350781584959637188048236,
  29996417638873344161717309233009365260665990587900351359022444,
  10819204536326182042866431608051022133531090720379767788205420,
  2924342925150757562293958528467907960479530644379210805474668,
  6335149560041969826789892203163445541041180249996561305367916,
  29966833025061601642640004039246272465370549522457723034989932,
  14480182043437219832601689308890883890607154666829038775760236,
  30028716387774181547295810368026111464662581870793208922699116,
  13159076204442057517590173218019124407718073258825832701162860,
  8017381517768660760162771037996855480600896248356887936693612,
  30251276643669938706753464953652894356008087787075390045746540,
  30973123004664772056131824020731833370298605468974127255450988,
  19256451247766929696172832602057866521607389451962744584336748,
  27230628321738211387761925410017337363462940322514229925836140,
  11758019274655437847614661171763624349144112388652663899485548,
  30935080207268681513267757807558585788619394021339183481419116,
  30405114406719422804956988443148052875154130919475056403608940,
  30083843367036505300586058347735017937288513515509150969034092,
  27525100817062433764804707452588595918736157477433818070447468,
  13388593135276206617996621691696514550452174183900086897800556,
  2590538295959227031697082496036386432964272584091516405609836,
  13375351030879787804142829096685221313611640820328059898754412,
  29755049287690780078871573961276182079538449673836055532205420,
  30963895248904786923796760121704971961260404736817363761821036,
  32235780885796328918748116782009125731346076143564641508586860,
  29761438046558640306536068909176129101250475042975642645493100,
  30213581006389506891994581587356332167883578481624011355518316,
  3613740188862746150922363962271522996637782679224700815340908,
  30685807850800416013252895482452144671191019696696415780402540,
  13489832101817095219515300982639702419709881507622440909206892,
  30692960387832358457307516930442610321701713508565372329850220,
  30605628847016403848027902829824224184162697205023918664775020,
  2555682722925234615982503567561893345338640918067682252485996,
  30894329822446734379847408442762012713733091333756209540691308,
  31590254574906585221406956566970114906813584691684411555247468,
  13263449445665971075732727919219584921545106950162613216802156,
  2525570803649641695739926445108746471319492008789879884150124,
  16080243985192010840434619833521239480474834173186297136215404,
  31284479201302219626978479898379940072765526944343371458344300,
  30805026755893119866232710613789366762336877698973126630372716,
  5633150621349807294232199075190586824165308713292374335092076,
  10625854619288705404113216154562247482019390370394048624915820,
  30251280895046713001850278685465925358268777843308184165217644]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color10p3 : audit reps10p3 colors10p3 paints := by
  decide +kernel

private def colors10p4 : List ℕ := [
  18896888907967584034218768703363053953839276707740562328712556,
  8025866605801548865630193639156994544946394680673297605916012,
  11066662416559952488082604759399714452975192916675520561476972,
  8063810078216627355555786519390359444417856744972295557936492,
  5038729458632905144693414425070123604721241916625959574631788,
  5057596759926247664989749418811089424066227451981966706799980,
  30346056166878658835633128084168270914761682710570869405316460,
  5350099241799670347320887607427706743274019688865124886312300,
  6207916557234439440876278627207663837293728835936430543664492,
  327979657857445458585814960609060621236692424435553742419308,
  30840813389565055028707544996451044163293041617349156834964844,
  18905433611977753622928571470167366830748617963392153703740780,
  27968028747694575095078358290666072481334763834087866322711916,
  9447173862872190734397356494663771090368920409820281319519596,
  13362905939050199594513578793955305436878422777803603184514412,
  5351252638635506248733404125277620410312522529978726106330476,
  12428683459679142585369974918073339400503817613755877738476908,
  30228480619861984089553666920301898804024289075127377125504364,
  8115232001657519916287456556986259776231431633004385768633708,
  30995804994226288931719182714317361944458569971389970958316908,
  31157574931048406537398348011404497616541421026481209702413676,
  31349108255720354260495920525561961195812733218562712683738476,
  16495235188123083142496661633881630419791857195220113816352108,
  16718103983691102027118092669707399855824281268317038031205740,
  24871804472310063609926158616361597425365557336665126522910060,
  968943174728902952433288599983695868474442919968826894120300,
  31062433055828411238311636645582605930741112448274418320078188,
  9281334321618432739146413670197503583914704213040722527188332,
  2594902134454911965707450850958371832516595551841432868025708,
  5355383997502787090725995847167958397376507067395540292269420,
  30171580723585657476542357952866719428451714476547021145437548,
  29741815516614983154025862303142732973297973827139250833651052,
  29948289681796592217095880124754684795641651778051640679789932,
  10774203585270050179914600183944406737889569256533036345652588,
  29917790395569425294690942230700682532110607570631126986585452,
  31212396143549119422768259596698039930725377400262853149914476,
  29919394417458636747582965834737293833719538100032951460623724,
  31204520449259757542976947515034561559091272142865255103264108,
  30486745678097995384278150314806089798363626640364641968780652,
  9211234244369890162454000111669120850380891007324169504093548,
  16495381306271816301690552976135339273248425066015906657531244,
  30247106321553930756549017826583481076705372466907212310967660,
  29669740114311147407300217465857770427117206143275613792564588,
  30346167134966281254864627080440472929216456946382076896933228,
  5289224086251401274630599902954326062562247890136500631565676,
  30486857332036809905679957348452057502892491301965903432578412,
  8076179449452775602409112928479938546061459891149670674396524,
  10665077511443138468568750799546830208910577659021855487227244,
  18571045297845975004687934320263524799855086593077136386225516,
  14031951794038374416108543138314053971750034206362895856235884,
  16249784401415505923341279424910712400102866765168570746598764,
  889207567077340795621515127842205690361376426997675039978860,
  29669162031584018912672031238041371815248203259407404513424748,
  30770766439391739619236278071036350233173946961138785334392172,
  30760662842640887035039823760933505816244345375457744187618668,
  27245337120192398995379939491989988804320009385589840603313516,
  30419740572568905956638629536896334608905626784726340930958700,
  12201982252848082319559544008217194973525207579028368406672748,
  28292182776989057309892940717696988697466043443884978885948780,
  13529548691534851633933942019612931872041271851984020926428524,
  16068647969667174934731464873687719007475819180857494344627564,
  27881274253056122686380533257683592609213749344443977649943916,
  18988263704960406267681136974350626997065997580603580325098860,
  30869284878180283892000513573191293989136143127677509012616556,
  7959450851636092236942328268690822541080087758881727437403500]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color10p4 : audit reps10p4 colors10p4 paints := by
  decide +kernel

private def colors10p5 : List ℕ := [
  31141281943284158468127116070850480826426244498219871832438124,
  31496638148322268604520321705815332711737246514116774839776620,
  21226412386288313233842282854470624196189465485824148860892524,
  28384833699394418376737381886131673990530649836742555430876524,
  21945321509783019056898247552701390571694118054076606375064940,
  558109407000855064125777771009495378813969663156222889358700,
  32209572444794929859475051196210160890314379693256347668510060]

set_option maxHeartbeats 43000000 in
set_option maxRecDepth 16384 in
private theorem color10p5 : audit reps10p5 colors10p5 paints := by
  decide +kernel

private def colors10 := colors10p0 ++ colors10p1 ++ colors10p2 ++ colors10p3 ++ colors10p4 ++ colors10p5
private theorem color10 : audit reps10 colors10 paints :=
  audit_append (audit_append (audit_append (audit_append (audit_append (color10p0) color10p1) color10p2) color10p3) color10p4) color10p5

private theorem ex0 : exhaustive 0 reps0 := initial
private theorem ex1 : exhaustive 1 reps1 := advance ex0 check1
private theorem ex2 : exhaustive 2 reps2 := advance ex1 check2
private theorem ex3 : exhaustive 3 reps3 := advance ex2 check3
private theorem ex4 : exhaustive 4 reps4 := advance ex3 check4
private theorem ex5 : exhaustive 5 reps5 := advance ex4 check5
private theorem ex6 : exhaustive 6 reps6 := advance ex5 check6
private theorem ex7 : exhaustive 7 reps7 := advance ex6 check7
private theorem ex8 : exhaustive 8 reps8 := advance ex7 check8
private theorem ex9 : exhaustive 9 reps9 := advance ex8 check9

end E19Ten

open E19Ten in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H2
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ paintable F
  refine ⟨T, ?_, ?_, ?_⟩
  · intro G hG
    exact ⟨(Finset.mem_filter.mp hG).2.1, (Finset.mem_filter.mp hG).2.2.1⟩
  · intro G hG
    exact (Finset.mem_filter.mp hG).2.2.2
  rintro G hV hD ⟨x, hx, -, hlo, hhi⟩
  have hmem : x ∈ G := hx.1
  obtain ⟨hY, hmin, hmax⟩ := dims hmem hD (key (G.erase x)) hlo hhi
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _⟩
  have hun : ((G.erase x).biUnion id ∪ x).card = 12 := by
    rw [Finset.union_comm, support_after_erasure hmem]
    exact hD.2.2
  have sub : G.erase x ⊆ G := Finset.erase_subset _ _
  have hl : ∀ a ∈ G.erase x, ∀ b ∈ G.erase x, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hV.2.1 a (sub ha) b (sub hb)
  obtain ⟨y, hy, hm, hv⟩ := last_block hmem hV.1 hx.2.1 hV.2.2 hmin
  have hc : paintable (insert x (G.erase x)) := by
    rcases hm with hm | ⟨hm, hr⟩
    · have hcases : (G.erase x).card = 7 ∨ (G.erase x).card = 8 ∨
          (G.erase x).card = 9 ∨ (G.erase x).card = 10 := by omega
      rcases hcases with hr | hr | hr | hr
      · exact solve_family ex6 check7 color7 _ _ _ hy hm hv hl hr hY hun
      · exact solve_family ex7 check8 color8 _ _ _ hy hm hv hl hr hY hun
      · exact solve_family ex8 check9 color9 _ _ _ hy hm hv hl hr hY hun
      · exact solve_family ex9 check10 color10 _ _ _ hy hm hv hl hr hY hun
    · exact solve_family ex6 checkA colorA _ _ _ hy hm hv hl hr hY hun
  rw [Finset.insert_erase hmem] at hc
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hc⟩, Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    exact Finset.map_refl (s := A)
  rw [hid, Finset.image_id]
