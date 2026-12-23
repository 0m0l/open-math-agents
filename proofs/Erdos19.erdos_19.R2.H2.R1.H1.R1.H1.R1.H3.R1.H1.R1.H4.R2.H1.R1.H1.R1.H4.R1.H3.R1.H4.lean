import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1

/-!
# Eleven residual points and ten triples

This proves H4 from the split introduced in PR #284160 by @wqty123.
The incidence count uses E19H1Analytic.deg_eq_sum_vdeg_sub_one from
PR #254230. The relabeling and mask checks adapt arguments developed
in parallel for the eight-, nine-, and ten-point steps.

The erased triple has one private vertex. If q is its maximum number
of neighbors, degree counting gives 6 ≤ q ≤ 8. Equality on the left
forces every triple to have exactly six neighbors. We grow the q
neighbors first, then the disjoint triples. The three final tables
contain 5, 266, and 407 representatives respectively.

All transitions and all color assignments are checked by the Lean
kernel. Completeness uses induction on family size. It does not assume
that the representatives are distinct up to isomorphism.
-/

namespace E19Eleven

open Finset

private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : Fin 13) : ℕ := 2 ^ i.val

private abbrev Vertex := Fin 13
private abbrev Block := Finset Vertex
private abbrev Family := Finset Block
private def root := edge 3584

private def hit (a b : ℕ) : Bool := (a &&& b) % 8192 != 0
private def thin (v : ℕ) : Bool := v &&& (v - 1) == 0

private def stars : List ℕ := [
  515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,
  584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896,
  1027,1029,1030,1033,1034,1036,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,
  1096,1104,1120,1153,1154,1156,1160,1168,1184,1216,1281,1282,1284,1288,1296,1312,1344,1408]

private def ordinary : List ℕ := [
  7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,
  52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,
  133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,
  208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,
  322,324,328,336,352,385,386,388,392,400,416,448]

private def candidates (near : Bool) := if near then stars else ordinary

private def legal (q : ℕ) (L : List ℕ) (a : ℕ) : Bool :=
  let m := (L.filter (hit a)).length
  m ≤ q+1 && (q != 6 || L.length ≤ m+4)

private def fits (q : ℕ) (L : List ℕ) : Bool := L.all (legal q L)

/- An existing block already meeting q others can meet no new block.
At q=6 a block disjoint from four others must meet the new block. -/
private def merge (L : List ℕ) := L.foldr (fun a m => a ||| m) 0

private def blocked (q : ℕ) (L : List ℕ) := merge
  (L.filter fun b => (L.filter (hit b)).length == q+1)

private def pending (L : List ℕ) :=
  L.filter fun b => L.length == (L.filter (hit b)).length + 4

private def accepts (q : ℕ) (L : List ℕ) (s a : ℕ) : Bool :=
  let P := 3584 :: L
  !hit s a && ((L.all fun b => thin (a &&& b)) &&
    ((q != 6 || (pending P).all fun b => hit b a) && legal q (a :: P) a))

private def choices (q k : ℕ) (L : List ℕ) (s : ℕ) : List ℕ :=
  (candidates (decide (k < q))).filter (accepts q L s)

private def point (p : ℕ) (i : Fin 13) : Fin 13 :=
  if i.val < 11 then ⟨((p >>> (4 * i.val)) % 16) % 13, Nat.mod_lt _ (by decide)⟩
  else i

private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0

private abbrev Pages := List (List (List ℕ))

private def lookupRow (R : Pages) (j : ℕ) : Option (List ℕ) :=
  (R[j / 32]?.getD [])[j % 32]?

private def related (L : List ℕ) (R : Pages) (a z : ℕ) : Bool :=
  match lookupRow R (z >>> 44) with
  | none => false
  | some K =>
    let T := (a :: L).map (move z)
    (move z 8191 == 8191) && (move z 3584 == 3584) &&
      (T.all fun x => K.contains x) && (K.all fun x => T.contains x)

private def grows (L : List ℕ) (R : Pages) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: A, z => related L R a (z % 18014398509481984) &&
      grows L R A (z >>> 54)

private def steps (q k : ℕ) (R : Pages) (L : List ℕ) (z : ℕ) : Bool :=
  L.length == k && ((z % 4096 == blocked q (3584 :: L)) &&
    grows L R (choices q k L (z % 4096)) (z >>> 12))

private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i < j)).map (fun j => one i ||| one j)

private def required (L : List ℕ) : List ℕ :=
  L ++ (pairs.filter fun a => !(a &&& 3584 == a || L.any fun b => a &&& b == a))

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


private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 11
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
    ∃ a < 2048, edge a = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by decide, eempty⟩
  | @insert i A _ ih =>
    obtain ⟨a, ha', hA⟩ := ih (Finset.insert_subset_iff.mp ha).2
    have hi := (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ha).1).2
    refine ⟨one i ||| a, ?_, by rw [eadd, hA]⟩
    exact Nat.or_lt_two_pow (n := 11) (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) ha'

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
    (X : Finset (Fin 13)) (hx : edge 3584 ⊆ X) :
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
    · exact hnot X (Finset.mem_insert_self _ _) ((hsub 3584 h).trans hx)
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
  ∃ L ∈ S, ∃ e : Equiv.Perm (Fin 13), (∀ i, 11 ≤ i.val → e i = i) ∧
    root.map e.toEmbedding = root ∧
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

private theorem lookup {L : List ℕ} {R : Pages} {C : List ℕ} {z a : ℕ}
    (h : grows L R C z) (ha : a ∈ C) : ∃ p, related L R a p := by
  induction C generalizing z with
  | nil => simp at ha
  | cons b C ih =>
    simp only [grows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨_, h.1⟩
    exact ih h.2 ht

private theorem entry_mem {α : Type} {L : List α} {i : ℕ} {a : α} (h : L[i]? = some a) :
    a ∈ L := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem _

private theorem row_mem {R : Pages} {j : ℕ} {K : List ℕ} (h : lookupRow R j = some K) :
    K ∈ R.flatten := by
  unfold lookupRow at h
  cases hf : R[j / 32]? with
  | none => rw [hf] at h; simp at h
  | some S =>
    rw [hf] at h
    exact List.mem_flatten.mpr ⟨S, entry_mem hf, entry_mem (L := S) (i := j % 32) h⟩

private theorem expands {S : List (List ℕ)} {R : Pages} {Z : List ℕ} {q k : ℕ}
    (h : audit S Z (steps q k R)) (L : List ℕ) (hl : L ∈ S)
    (a : ℕ) (ha : a ∈ choices q k L (blocked q (3584 :: L))) :
    represented (sys (a :: L)) R.flatten := by
  obtain ⟨z, hz⟩ := audit_sound h L hl
  simp only [steps, Bool.and_eq_true] at hz
  rw [← eq_of_beq hz.2.1] at ha
  obtain ⟨p, hr⟩ := lookup (L := L) (R := R) (z := z >>> 12) hz.2.2 ha
  let M := (a :: L).map (move p)
  unfold related at hr
  split at hr
  · contradiction
  rename_i K hrow
  have hK : K ∈ R.flatten := row_mem hrow
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hinv, hroot⟩, hmk⟩, hkm⟩ := hr
  have hi : Function.Surjective (point p) := by
    intro i
    have he : i ∈ edge (move p 8191) := by
      rw [eq_of_beq hinv, show edge 8191 = univ by decide]
      exact Finset.mem_univ _
    obtain ⟨a, _, ha⟩ := (testmove p 8191 i).mp (emem.mp he)
    exact ⟨a, ha⟩
  let e := Equiv.ofBijective (point p) (Finite.surjective_iff_bijective.mp hi)
  refine ⟨K, hK, e, ?_, ?_, ?_⟩
  · intro i hi
    change point p i = i
    exact if_neg (not_lt.mpr hi)
  · unfold root
    rw [← moved p e (fun _ => rfl) 3584, eq_of_beq hroot]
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

private def score (G : Family) (a : Block) :=
  (G.filter fun b => b ≠ a ∧ (b ∩ a).Nonempty).card

private def linear (G : Family) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1

private def bounded (q : ℕ) (G : Family) : Prop :=
  ∀ a ∈ G, (G.filter fun b => (a ∩ b).Nonempty).card ≤ q + 1 ∧
    (q = 6 → (G.filter fun b => ¬ (a ∩ b).Nonempty).card ≤ 4)

private theorem support_after_erasure {G : Family} {x : Block} (hx : x ∈ G) :
    x ∪ (G.erase x).biUnion id = G.biUnion id := by
  simpa only [Finset.biUnion_insert,id_eq] using
    congrArg (fun S : Family => S.biUnion id) (Finset.insert_erase hx)

private theorem dimensions {G : Family} {x : Block} (hx : x ∈ G)
    (hs : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (hc : ∑ a ∈ G, (a.card.choose 2 - 1) ≤ 23)
    (hd : 6 ≤ G.card ∧ G.card ≤ 11 ∧ (G.biUnion id).card = 12)
    (k : ℕ) (hlo : 3435132700140960636987 ≤ k)
    (hhi : k < 3493355288278943020665)
    (hk : let p := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
          p * 2 ^ 64 ≤ k ∧ k < p * 2 ^ 64 + 2 ^ 64) :
    G.card = 11 ∧ ((G.erase x).biUnion id).card = 11 ∧ ∀ a ∈ G, a.card = 3 := by
  dsimp only at hk
  have hn := Finset.card_erase_of_mem hx
  have h11 : G.card = 11 := by omega
  refine ⟨h11, by omega, ?_⟩
  intro a ha
  have ha3 := (hs a ha).1
  by_contra hne
  have hcost : 5 ≤ a.card.choose 2 - 1 :=
    Nat.sub_le_sub_right (Nat.choose_le_choose 2 (by omega : 4 ≤ a.card)) 1
  have hrest : 20 ≤ ∑ b ∈ G.erase a, (b.card.choose 2 - 1) := by
    calc
      20 = ∑ _b ∈ G.erase a, 2 := by simp [Finset.card_erase_of_mem ha, h11]
      _ ≤ _ := Finset.sum_le_sum fun b hb => Nat.sub_le_sub_right
        (Nat.choose_le_choose 2 (hs b (Finset.mem_of_mem_erase hb)).1) 1
  rw [← Finset.add_sum_erase _ _ ha] at hc
  omega

private def deg (G : Family) (v : Vertex) := (G.filter fun a => v ∈ a).card

private theorem sum_weights (G : Family) (f : Vertex → ℕ) :
    (∑ a ∈ G, ∑ v ∈ a, f v) = ∑ v, deg G v * f v := by
  calc
    _ = ∑ a ∈ G, ∑ v : Vertex, if v ∈ a then f v else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      simp [deg]

private theorem score_id {G : Family} (hl : linear G) {a : Block} (ha : a ∈ G) :
    score G a = ∑ v ∈ a, (deg G v - 1) := by
  have heq : ((G.erase a).filter (fun b => (a ∩ b).Nonempty)).card = score G a := by
    unfold score
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.inter_comm a b]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  exact heq.symm.trans (E19H1Analytic.deg_eq_sum_vdeg_sub_one G hl ha)

private theorem deg_le {G : Family} (hl : linear G)
    (ht : ∀ a ∈ G, a.card = 3) (hs : (G.biUnion id).card = 12)
    (v : Vertex) (hv : v ∈ G.biUnion id) : deg G v ≤ 5 := by
  let N := G.filter fun a => v ∈ a
  have hd : (N : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    obtain ⟨hga, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hgb, hvb⟩ := Finset.mem_filter.mp hb
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨hne, hwa⟩ := Finset.mem_erase.mp hwa
    have hsub : ({w, v} : Block) ⊆ a ∩ b := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_inter.mpr ⟨hwa, Finset.mem_of_mem_erase hwb⟩
      rw [Finset.mem_singleton.mp hu]
      exact Finset.mem_inter.mpr ⟨hva, hvb⟩
    have hle := (Finset.card_le_card hsub).trans (hl a hga b hgb hab)
    simp [hne] at hle
  have hsub : N.biUnion (fun a => a.erase v) ⊆ (G.biUnion id).erase v := by
    intro w hw
    obtain ⟨a, ha, haw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hne, haw⟩ := Finset.mem_erase.mp haw
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr ⟨a, (Finset.mem_filter.mp ha).1, haw⟩⟩
  have hcard : (N.biUnion (fun a => a.erase v)).card = N.card * 2 := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _a ∈ N, 2 := Finset.sum_congr rfl fun a ha => by
        obtain ⟨hga, hva⟩ := Finset.mem_filter.mp ha
        rw [Finset.card_erase_of_mem hva, ht a hga]
      _ = _ := by simp
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_erase_of_mem hv, hs] at hle
  change N.card ≤ 5
  omega

/- The private point contributes an extra nine to the lower estimate for
the degree sum. At a shared point of x the quadratic inequality is tangent
at degree four. Away from x it is exact at degrees two and three. -/
set_option maxHeartbeats 1400000 in
private theorem incidence {G : Family} {x : Block} (hx : x ∈ G)
    (hl : linear G) (ht : ∀ a ∈ G, a.card = 3)
    (hg : G.card = 11) (hs : (G.biUnion id).card = 12)
    (hr : ((G.erase x).biUnion id).card = 11)
    (hm : ∀ a ∈ G, score G a ≤ score G x) :
    6 ≤ score G x ∧ score G x ≤ 8 ∧ (score G x = 6 → ∀ a ∈ G, score G a = 6) := by
  let U := (G.erase x).biUnion id
  let V := G.biUnion id
  let P := x \ U
  have hU : U.card = 11 := hr
  have hV : V.card = 12 := hs
  have hx3 := ht x hx
  have hu : x ∪ U = V := support_after_erasure hx
  have hP : P.card = 1 := by
    have h1 := Finset.card_union_add_card_inter x U
    rw [hu] at h1
    have h2 := Finset.card_sdiff_add_card_inter x U
    change (x \ U).card = 1
    omega
  have hvx : x ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨x, hx, h⟩
  have hprivate (v : Vertex) (hv : v ∈ P) : deg G v = 1 := by
    obtain ⟨hvx, hnu⟩ := Finset.mem_sdiff.mp hv
    have he : G.filter (fun a => v ∈ a) = {x} := by
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hga, hva⟩
        by_contra hne
        exact hnu (Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, hga⟩, hva⟩)
      · rintro rfl
        exact ⟨hx, hvx⟩
    simp [deg, he]
  have hxdeg : (∑ v ∈ x, deg G v) = score G x + 3 := by
    rw [score_id hl hx]
    calc
      _ = ∑ v ∈ x, ((deg G v - 1) + 1) := Finset.sum_congr rfl fun v hv => by
        have hp : 0 < deg G v := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hv⟩⟩
        omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hx3]
  have hupper : score G x ≤ 8 := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hP
    have hpm : p ∈ P := hp.symm ▸ Finset.mem_singleton_self p
    have hpx := (Finset.mem_sdiff.mp hpm).1
    have hs' : ∑ v ∈ x.erase p, deg G v ≤ 10 := by
      calc
        _ ≤ ∑ _v ∈ x.erase p, 5 := Finset.sum_le_sum fun v hv =>
          deg_le hl ht hs v (hvx (Finset.mem_of_mem_erase hv))
        _ = 10 := by simp [Finset.card_erase_of_mem hpx, hx3]
    rw [← Finset.add_sum_erase _ _ hpx, hprivate p hpm] at hxdeg
    omega
  have hd : ∑ v, deg G v = 33 := by
    have h := sum_weights G (fun _ => 1)
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
    rw [← h]
    calc
      _ = ∑ _a ∈ G, 3 := Finset.sum_congr rfl fun a ha => by simp [ht a ha]
      _ = _ := by simp [hg]
  have hq : (∑ a ∈ G, score G a) = ∑ v, deg G v * (deg G v - 1) := by
    rw [← sum_weights G (fun v => deg G v - 1)]
    exact Finset.sum_congr rfl fun a ha => score_id hl ha
  have hnum (t : ℕ) (he : t ≤ 5) :
      4 * t ≤ t * (t - 1) + 6 ∧ 7 * t ≤ t * (t - 1) + 16 := by
    interval_cases t <;> decide
  have he (v : Vertex) :
      4 * deg G v + (if v ∈ x then 3 * deg G v else 0) + (if v ∈ P then 9 else 0) ≤
      deg G v * (deg G v - 1) + (if v ∈ V then 6 else 0) + (if v ∈ x then 10 else 0) := by
    by_cases hv : v ∈ V
    · have h := hnum _ (deg_le hl ht hs v hv)
      by_cases hp : v ∈ P
      · simp [hv, hp, (Finset.mem_sdiff.mp hp).1, hprivate v hp]
      by_cases hxx : v ∈ x <;> simp only [hv,hp,hxx, ↓reduceIte] <;> omega
    have hxx : v ∉ x := fun h => hv (hvx h)
    have hp : v ∉ P := fun h => hxx (Finset.mem_sdiff.mp h).1
    have hzero : deg G v = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun a ha => hv (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mp ha⟩))
    simp [hxx, hp, hv, hzero]
  have lb := Finset.sum_le_sum (s := Finset.univ) (fun v _ => he v)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum, hd, hxdeg, ← hq, Finset.sum_const,
    smul_eq_mul, hP, hV, hx3] at lb
  have ub : ∑ a ∈ G, score G a ≤ 11 * score G x := by
    calc
      _ ≤ ∑ _a ∈ G, score G x := Finset.sum_le_sum hm
      _ = _ := by simp [hg]
  refine ⟨by omega, hupper, ?_⟩
  intro h6 a ha
  have ub' : ∑ b ∈ G.erase a, score G b ≤ 60 := by
    calc
      _ ≤ ∑ _b ∈ G.erase a, 6 := Finset.sum_le_sum fun b hb =>
        (hm b (Finset.mem_of_mem_erase hb)).trans h6.le
      _ = _ := by simp [Finset.card_erase_of_mem ha, hg]
  rw [← Finset.add_sum_erase G (score G) ha] at lb
  have := hm a ha
  omega

private theorem hit_mem (a b : ℕ) : hit a b = true ↔ (edge a ∩ edge b).Nonempty := by
  rw [← einter]
  unfold hit
  generalize a &&& b = v
  change (v % (2 ^ 13) != 0) = true ↔ (edge v).Nonempty
  rw [bne_iff_ne]
  constructor
  · intro hn
    by_contra h
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 13
    · have hz : v.testBit i = false := Bool.eq_false_iff.mpr
        (fun hb => h ⟨⟨i, hi⟩, emem.mpr hb⟩)
      rw [Nat.testBit_mod_two_pow]; simp [hz]
    · rw [Nat.testBit_mod_two_pow]; simp [hi]
  · rintro ⟨i, hi⟩ h
    have ht := congrArg (fun w : ℕ => w.testBit i.val) h
    change (v % (2 ^ 13)).testBit i.val = Nat.testBit 0 i.val at ht
    rw [Nat.testBit_mod_two_pow] at ht
    simp [i.isLt, emem.mp hi] at ht

private theorem count_hit (L : List ℕ) (a : ℕ) (h : (sys L).card = L.length) :
    (L.filter (hit a)).length = ((sys L).filter fun b => (edge a ∩ b).Nonempty).card := by
  induction L with
  | nil => simp [sys]
  | cons b L ih =>
    rw [cons_sys, List.length_cons] at h
    have hsm : (sys L).card ≤ L.length := by
      simpa only [sys, List.length_map] using (L.map edge).toFinset_card_le
    have hn : edge b ∉ sys L := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at h
      omega
    rw [Finset.card_insert_of_notMem hn] at h
    specialize ih (by omega)
    rw [cons_sys, Finset.filter_insert, List.filter_cons]
    by_cases hh : hit a b = true
    · rw [if_pos hh, if_pos ((hit_mem _ _).mp hh), List.length_cons,
        Finset.card_insert_of_notMem (fun h => hn (Finset.mem_filter.mp h).1), ih]
    · rw [if_neg hh, if_neg (mt (hit_mem _ _).mpr hh), ih]

private theorem fits_ok (q : ℕ) (L : List ℕ) (h : (sys L).card = L.length)
    (hb : bounded q (sys L)) : fits q L = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨hc, hd⟩ := hb (edge a) (smem.mpr ⟨a, ha, rfl⟩)
  have hh := Finset.card_filter_add_card_filter_not (s := sys L) (fun b => (edge a ∩ b).Nonempty)
  simp only [legal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
    count_hit L a h]
  refine ⟨hc, or_iff_not_imp_left.mpr ?_⟩
  intro hn
  rw [← h, ← hh]
  exact Nat.add_le_add_left (hd (not_not.mp hn)) _

private theorem bounded_mono {q : ℕ} {G F : Family} (h : bounded q G) (hs : F ⊆ G) :
    bounded q F := by
  intro a ha
  have hb := h a (hs ha)
  exact ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans hb.1,
    fun hq => (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hb.2 hq)⟩

private theorem bounded_map {q : ℕ} {G : Family} (h : bounded q G) (e : Equiv.Perm Vertex) :
    bounded q (G.image (Finset.map e.toEmbedding)) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.filter_image, Finset.card_image_of_injective _ (Finset.map_injective _),
    ← Finset.map_inter, Finset.map_nonempty]
  exact h b hb

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12288 in
private theorem thin_ok : ∀ v : Fin 2048, (sel v.val).length ≤ 1 → thin v.val = true := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12288 in
private theorem candidate_ok : ∀ v : Fin 2048, (sel v.val).length = 3 →
    (sel (v.val &&& 3584)).length ≤ 1 → v.val ∈ candidates (hit v.val 3584) := by
  decide +kernel

private theorem merge_mem (L : List ℕ) (i : Vertex) :
    i ∈ edge (merge L) ↔ ∃ a ∈ L, i ∈ edge a := by
  unfold merge
  induction L with
  | nil => simp [eempty]
  | cons b L ih =>
    rw [List.foldr_cons, emem, Nat.testBit_or, Bool.or_eq_true, ← emem, ← emem, ih]
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact ⟨b, List.mem_cons_self, h⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩
    · rintro ⟨a, ha, h⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl h
      exact Or.inr ⟨a, ha, h⟩

private theorem accepts_of_fits (q : ℕ) (L : List ℕ) (a : ℕ)
    (hn : (L.all fun b => thin (a &&& b)) = true)
    (h : fits q (a :: 3584 :: L) = true) :
    accepts q L (blocked q (3584 :: L)) a = true := by
  let P := 3584 :: L
  have hall : ∀ b ∈ a :: P, legal q (a :: P) b = true := List.all_eq_true.mp h
  have hlegal (b : ℕ) (hb : b ∈ P) :
      ((a :: P).filter (hit b)).length ≤ q+1 ∧
      (q ≠ 6 ∨ (a :: P).length ≤ ((a :: P).filter (hit b)).length + 4) := by
    have h' := hall b (List.mem_cons_of_mem _ hb)
    simpa only [legal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] using h'
  have havoid : hit (blocked q P) a = false := by
    apply Bool.eq_false_iff.mpr
    intro hhit
    obtain ⟨i, hi⟩ := (hit_mem _ _).mp hhit
    obtain ⟨him, hia⟩ := Finset.mem_inter.mp hi
    unfold blocked at him
    obtain ⟨b, hb, hib⟩ := (merge_mem _ _).mp him
    obtain ⟨hb, heq⟩ := List.mem_filter.mp hb
    have hi := (hit_mem b a).mpr ⟨i, Finset.mem_inter.mpr ⟨hib, hia⟩⟩
    have hu := (hlegal b hb).1
    rw [List.filter_cons, if_pos hi, List.length_cons, eq_of_beq heq] at hu
    omega
  have hneed : (q != 6 || (pending P).all fun b => hit b a) = true := by
    by_cases hq : q = 6
    · simp only [hq, bne_self_eq_false, Bool.false_or]
      apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨hb, heq⟩ := List.mem_filter.mp hb
      have hl := (hlegal b hb).2.resolve_left (not_not.mpr hq)
      by_contra hmiss
      rw [List.filter_cons, if_neg hmiss, List.length_cons, eq_of_beq heq] at hl
      omega
    simp [hq]
  have hneg : (!hit (blocked q P) a) = true := by simp [havoid]
  exact (Bool.and_eq_true _ _).mpr ⟨hneg, (Bool.and_eq_true _ _).mpr ⟨hn,
    (Bool.and_eq_true _ _).mpr ⟨hneed, hall a List.mem_cons_self⟩⟩⟩

private theorem maps_twice {F : Finset (Finset (Fin 13))} (e d : Equiv.Perm (Fin 13)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)

private theorem fixed_small (e : Equiv.Perm (Fin 13))
    (he : ∀ i, 11 ≤ i.val → e i = i) {A : Finset (Fin 13)} (hA : A ⊆ smallSet) :
    A.map e.toEmbedding ⊆ smallSet := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hj' := (Finset.mem_filter.mp (hA hj)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (e j).val < 11
  by_contra! h
  have h' : e j = j := e.injective (he _ h)
  rw [h'] at h
  exact (not_lt_of_ge h) hj'

private def nice (q : ℕ) (H : Family) : Prop :=
  (∀ A ∈ H, A.card = 3 ∧ A ⊆ smallSet ∧ (A ∩ root).card ≤ 1) ∧
    linear H ∧ bounded q (insert root H)

private def exhaustive (q k : ℕ) (S : List (List ℕ)) : Prop :=
  ∀ H : Family, nice q H → H.card = k →
    (H.filter fun a => (a ∩ root).Nonempty).card = min q k → represented H S

private theorem initial {q : ℕ} : exhaustive q 0 [[]] := by
  intro H _ hh _
  refine ⟨[], by simp, Equiv.refl _, fun _ _ => rfl, Finset.map_refl, ?_⟩
  simp [Finset.card_eq_zero.mp hh, sys]

private theorem choose_last {H : Family} {k q : ℕ} (hc : H.card = k + 1)
    (hm : (H.filter fun a => (a ∩ root).Nonempty).card = min q (k+1)) :
    ∃ X ∈ H, ((X ∩ root).Nonempty ↔ k < q) ∧
      ((H.erase X).filter fun a => (a ∩ root).Nonempty).card = min q k := by
  by_cases h : k < q
  · obtain ⟨X, hx⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have he : (H.filter fun a => (a ∩ root).Nonempty).card = H.card := by omega
    have ht := Finset.card_filter_eq_iff.mp he X hx
    refine ⟨X, hx, iff_of_true ht h, ?_⟩
    rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, ht⟩)]
    omega
  have hn : ¬ ∀ X ∈ H, (X ∩ root).Nonempty := by
    intro hall
    have he : (H.filter fun a => (a ∩ root).Nonempty).card = H.card :=
      Finset.card_filter_eq_iff.mpr hall
    omega
  push Not at hn
  obtain ⟨X, hx, hn⟩ := hn
  have ht : ¬ (X ∩ root).Nonempty := by simp [hn]
  refine ⟨X, hx, iff_of_false ht h, ?_⟩
  have hn' : X ∉ H.filter (fun a => (a ∩ root).Nonempty) :=
    fun hg => ht (Finset.mem_filter.mp hg).2
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem hn']
  omega

set_option maxHeartbeats 1200000 in
private theorem extend {S : List (List ℕ)} {R : Pages} {Z : List ℕ} {q k : ℕ}
    (test : audit S Z (steps q k R)) (H : Family) (X : Block)
    (hX : X ∈ H) (hx : (X ∩ root).Nonempty ↔ k < q) (reg : nice q H)
    (hc : H.card = k+1) (prev : represented (H.erase X) S) : represented H R.flatten := by
  obtain ⟨L, hL, e, he, hroot, hform⟩ := prev
  obtain ⟨z, hz⟩ := audit_sound test L hL
  simp only [steps, Bool.and_eq_true] at hz
  have hlen : L.length = k := eq_of_beq hz.1
  obtain ⟨hm, hsmall, hint⟩ := reg.1 X hX
  obtain ⟨a, ha, hA⟩ := scode (X.map e.toEmbedding) (fixed_small e he hsmall)
  have hsize : (sel a).length = 3 := by rw [← ecard, hA, Finset.card_map, hm]
  have hpair : edge a ∩ edge 3584 = (X ∩ root).map e.toEmbedding := by
    rw [Finset.map_inter, hroot, hA]
    rfl
  have htag : hit a 3584 = decide (k < q) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hit_mem, hpair, Finset.map_nonempty, hx]
  have ht : H.image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, ← hform, ← Finset.image_insert, Finset.insert_erase hX]
  have hfull : (insert root H).image (Finset.map e.toEmbedding) = sys (a :: 3584 :: L) := by
    rw [Finset.image_insert, hroot, ht, cons_sys a L, cons_sys a (3584 :: L), cons_sys 3584 L,
      Finset.insert_comm]
    rfl
  have hn : root ∉ H := by
    intro hr
    have hp := (reg.1 root hr).2.2
    rw [Finset.inter_self, (reg.1 root hr).1] at hp
    omega
  have hel : a ∈ choices q k L (blocked q (3584 :: L)) := by
    refine List.mem_filter.mpr ⟨?_, accepts_of_fits q L a (List.all_eq_true.mpr ?_) ?_⟩
    · rw [← htag]
      apply candidate_ok ⟨a, ha⟩ hsize
      change (sel (a &&& 3584)).length ≤ 1
      rw [← ecard, einter, hpair, Finset.card_map]
      exact hint
    · intro b hb
      apply thin_ok ⟨a &&& b, Nat.lt_of_le_of_lt Nat.and_le_left ha⟩
      change (sel (a &&& b)).length ≤ 1
      have hB : edge b ∈ sys L := smem.mpr ⟨b, hb, rfl⟩
      rw [← hform] at hB
      obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
      rw [← ecard, einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
      exact reg.2.1 X hX Y (Finset.mem_of_mem_erase hY) (Finset.mem_erase.mp hY).1.symm
    · apply fits_ok
      · rw [← hfull, Finset.card_image_of_injective _ (Finset.map_injective _),
          Finset.card_insert_of_notMem hn, hc, List.length_cons, List.length_cons, hlen]
      · rw [← hfull]
        exact bounded_map reg.2.2 e
  obtain ⟨K, hK, d, hd, hdroot, hKd⟩ := expands test L hL a hel
  refine ⟨K, hK, e.trans d, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Equiv.trans_apply, he i hi, hd i hi]
  · have heq := Finset.map_map e.toEmbedding d.toEmbedding root
    rw [hroot, hdroot] at heq
    exact heq.symm
  rw [maps_twice, ht, hKd]

private theorem advance {S : List (List ℕ)} {R : Pages} {Z : List ℕ} {q k : ℕ}
    (prev : exhaustive q k S) (test : audit S Z (steps q k R)) : exhaustive q (k + 1) R.flatten := by
  intro H reg hc hm
  obtain ⟨X, hX, hx, hm'⟩ := choose_last hc hm
  have hsub : H.erase X ⊆ H := Finset.erase_subset _ _
  have reg' : nice q (H.erase X) :=
    ⟨fun A hA => reg.1 A (hsub hA),
      fun A hA B hB => reg.2.1 A (hsub hA) B (hsub hB),
      bounded_mono reg.2.2 (Finset.insert_subset_insert _ hsub)⟩
  apply extend test H X hX hx reg hc
  exact prev (H.erase X) reg' (by rw [Finset.card_erase_of_mem hX, hc, Nat.add_sub_cancel]) hm'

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
private def nine : Block := univ.filter (fun i => i.val < 9)

private theorem place_nine (U X : Finset (Fin 13))
    (hu : U.card = 9) (hun : (U ∪ X).card = 12) :
    ∃ e : Equiv.Perm (Fin 13), U.map e.toEmbedding = nine ∧
      (U ∪ X).map e.toEmbedding = univ.erase 12 := by
  have hs : nine.card = 9 := by decide
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq U nine (hu.trans hs.symm)
  have hh : (U ∪ X).card < (Finset.univ : Finset (Fin 13)).card := by simp [hun]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  let p := e.trans (Equiv.swap (e y) 12)
  have hpy : p y = 12 := Equiv.swap_apply_left _ _
  refine ⟨p, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hu, hs])
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    have hv' : e v ∈ nine := he ▸ Finset.mem_map_of_mem e.toEmbedding hv
    have hne : e v ≠ e y := fun h => hy (Finset.mem_union_left _ ((e.injective h) ▸ hv))
    have h12 : e v ≠ 12 := fun h => (show (12 : Fin 13) ∉ nine by decide) (h ▸ hv')
    change Equiv.swap (e y) 12 (e v) ∈ nine
    rw [Equiv.swap_apply_of_ne_of_ne hne h12]
    exact hv'
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hun]; decide)
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact hy ((p.injective (h.trans hpy.symm)) ▸ hv)

private theorem place (U x : Block) (hu : U.card = 11) (hx : x.card = 3)
    (hun : (x ∪ U).card = 12) :
    ∃ e : Equiv.Perm Vertex, x.map e.toEmbedding = root ∧ U.map e.toEmbedding ⊆ smallSet := by
  let W := U \ x
  have hw : (W ∪ x).card = 12 := by
    rw [show W ∪ x = x ∪ U by rw [Finset.union_comm, Finset.union_sdiff_self_eq_union]]
    exact hun
  have hd : Disjoint W x := Finset.disjoint_left.mpr fun _ hw h => (Finset.mem_sdiff.mp hw).2 h
  have hc : W.card = 9 := by
    rw [Finset.card_union_of_disjoint hd] at hw
    omega
  obtain ⟨e, he, ht⟩ := place_nine W x hc hw
  have hroot : x.map e.toEmbedding = root := by
    rw [show root = (univ.erase 12) \ nine by decide, ← ht, ← he, ← Finset.map_sdiff,
      Finset.union_sdiff_cancel_left hd]
  obtain ⟨y, hy, hny⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show U.card < (x ∪ U).card by omega)
  have hz : e y ∈ root := by
    rw [← hroot]
    exact Finset.mem_map_of_mem _ ((Finset.mem_union.mp hy).resolve_right hny)
  let d := Equiv.swap (e y) 11
  have h11 : (11 : Vertex) ∈ root := by decide
  have hfix : root.map d.toEmbedding = root := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map])
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
    change Equiv.swap (e y) 11 v ∈ root
    by_cases h : v = e y
    · rw [h, Equiv.swap_apply_left]; exact h11
    by_cases h' : v = 11
    · rw [h', Equiv.swap_apply_right]; exact hz
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact hv
  refine ⟨e.trans d, ?_, ?_⟩
  · have heq := Finset.map_map e.toEmbedding d.toEmbedding x
    rw [hroot, hfix] at heq
    exact heq.symm
  intro i hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
  rw [show smallSet = (univ.erase 12).erase 11 by decide]
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
  · have hy' : (e.trans d) y = 11 := Equiv.swap_apply_left _ _
    intro h
    exact hny (((e.trans d).injective (h.trans hy'.symm)) ▸ hv)
  · have hz12 : (12 : Vertex) ≠ e y :=
      fun h => (show (12 : Vertex) ∉ root by decide) (h.symm ▸ hz)
    have hd12 : d 12 = 12 := Equiv.swap_apply_of_ne_of_ne hz12 (by decide)
    have hv' : e v ∈ univ.erase 12 := by
      rw [← ht]
      apply Finset.mem_map_of_mem
      rw [show W ∪ x = x ∪ U by rw [Finset.union_comm, Finset.union_sdiff_self_eq_union]]
      exact Finset.mem_union_right _ hv
    intro h
    exact (Finset.mem_erase.mp hv').1 (d.injective (h.trans hd12.symm))

private theorem count_score (G : Family) (a : Block) :
    ((G.erase a).filter fun b => (a ∩ b).Nonempty).card = score G a := by
  unfold score
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.inter_comm a b]
  exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

private theorem bounded_score {G : Family} {q : ℕ} (hc : G.card = 11)
    (ht : ∀ a ∈ G, a.card = 3) (hm : ∀ a ∈ G, score G a ≤ q)
    (he : q = 6 → ∀ a ∈ G, score G a = 6) : bounded q G := by
  intro a ha
  have haa : (a ∩ a).Nonempty := by
    rw [Finset.inter_self]
    exact Finset.card_pos.mp (by rw [ht a ha]; decide)
  have hs := count_score G a
  rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, haa⟩)] at hs
  have hpos : 0 < (G.filter fun b => (a ∩ b).Nonempty).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, haa⟩⟩
  have hh := hm a ha
  refine ⟨by omega, ?_⟩
  intro h6
  have he' := he h6 a ha
  have hle : (G.filter fun b => (a ∩ b).Nonempty).card +
      (G.filter fun b => ¬ (a ∩ b).Nonempty).card = G.card :=
    Finset.card_filter_add_card_filter_not (fun b => (a ∩ b).Nonempty)
  omega

set_option maxHeartbeats 1300000 in
private theorem solve_family {q : ℕ} {S : List (List ℕ)} {Z : List ℕ}
    (ex : exhaustive q 10 S) (colors : audit S Z paints)
    {G : Family} {x : Block} (hx : x ∈ G) (hl : linear G)
    (ht : ∀ a ∈ G, a.card = 3) (hg : G.card = 11)
    (hs : (G.biUnion id).card = 12) (hr : ((G.erase x).biUnion id).card = 11)
    (hb : bounded q G) (hsq : score G x = q) (hq : q ≤ 10) : paintable G := by
  let F := G.erase x
  obtain ⟨e, he, hu⟩ := place (F.biUnion id) x hr (ht x hx)
    (by rw [support_after_erasure hx]; exact hs)
  let H := F.image (Finset.map e.toEmbedding)
  have hfull : G.image (Finset.map e.toEmbedding) = insert root H := by
    change G.image _ = insert root (F.image _)
    rw [← he, ← Finset.image_insert, Finset.insert_erase hx]
  have hH : nice q H := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
      have ham := Finset.mem_erase.mp ha
      refine ⟨(Finset.card_map _).trans (ht a ham.2), ?_, ?_⟩
      · exact Finset.Subset.trans (Finset.map_subset_map.mpr
          (fun v hv => Finset.mem_biUnion.mpr ⟨a, ha, hv⟩)) hu
      rw [← he, ← Finset.map_inter, Finset.card_map]
      exact hl a ham.2 x hx ham.1
    · intro A ha B hb hne
      obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hmb, rfl⟩ := Finset.mem_image.mp hb
      rw [← Finset.map_inter, Finset.card_map]
      exact hl a (Finset.mem_of_mem_erase hma) b (Finset.mem_of_mem_erase hmb)
        (fun h => hne (congrArg (Finset.map e.toEmbedding) h))
    · rw [← hfull]
      exact bounded_map hb e
  have hsize : H.card = 10 := by
    unfold H F
    rw [Finset.card_image_of_injective _ (Finset.map_injective _),
      Finset.card_erase_of_mem hx, hg]
  have hstars : (H.filter fun a => (a ∩ root).Nonempty).card = min q 10 := by
    unfold H F
    rw [min_eq_left hq, ← hsq, ← count_score, ← he, Finset.filter_image,
      Finset.card_image_of_injective _ (Finset.map_injective _)]
    simp only [← Finset.map_inter, Finset.map_nonempty, Finset.inter_comm _ x]
  obtain ⟨L, hL, d, -, hd, hLd⟩ := ex H hH hsize hstars
  obtain ⟨t, ht⟩ := audit_sound colors L hL
  apply pullback e
  rw [hfull]
  apply pullback d
  rw [Finset.image_insert, hd, hLd]
  exact cover_of_paints L t ht _ (Finset.Subset.refl _)

private def r6_0p0 : List (List ℕ) := [
  []]

private def b6_0 : Pages := [r6_0p0]
private def r6_0 := r6_0p0

private def r6_1p0 : List (List ℕ) := [
  [1408]]

private def b6_1 : Pages := [r6_1p0]
private def r6_1 := r6_1p0

private def r6_2p0 : List (List ℕ) := [
  [608,1408],
  [704,1408],
  [1120,1408]]

private def b6_2 : Pages := [r6_2p0]
private def r6_2 := r6_2p0

private def r6_3p0 : List (List ℕ) := [
  [536,1120,1408],
  [1072,832,1408],
  [1120,704,1408],
  [1048,1312,1216]]

private def b6_3 : Pages := [r6_3p0]
private def r6_3 := r6_3p0

private def r6_4p0 : List (List ℕ) := [
  [518,648,1072,1344],
  [524,1072,704,1408],
  [536,1120,704,1408],
  [518,1048,1312,1216],
  [1036,1296,672,1216],
  [584,656,1184,1344],
  [560,1184,704,1344],
  [1048,1120,704,1408],
  [608,1184,1344,896],
  [1030,1288,1168,1120]]

private def b6_4 : Pages := [r6_4p0]
private def r6_4 := r6_4p0

private def r6_5p0 : List (List ℕ) := [
  [515,1036,1296,672,1216],
  [1030,1288,560,1120,704],
  [1030,584,1104,1184,896],
  [518,1048,1120,704,1408],
  [1036,592,1184,1344,896],
  [1048,608,1184,1344,896],
  [548,1064,1104,704,1408],
  [1027,1284,1160,592,1120],
  [1030,1288,1072,608,1216],
  [1048,592,672,1312,1216]]

private def b6_5 : Pages := [r6_5p0]
private def r6_5 := r6_5p0

private def r6_6p0 : List (List ℕ) := [
  [515,548,1064,1104,704,1408],
  [515,1036,560,1184,704,1344],
  [1027,1284,552,1104,1184,704],
  [522,1060,1048,656,608,1344],
  [1030,1160,560,1104,1312,832],
  [529,1042,1060,1096,800,704],
  [530,548,1096,1296,1184,704],
  [518,1048,592,672,1312,1216],
  [1027,548,1064,1104,704,1408],
  [1030,1048,592,672,1312,1216],
  [518,1048,608,1184,1344,896],
  [524,1064,592,1296,672,1216],
  [524,1160,560,1104,1312,832],
  [1034,1060,536,1296,608,1216],
  [536,1064,1168,608,1344,896]]

private def b6_6 : Pages := [r6_6p0]
private def r6_6 := r6_6p0

private def r6_7p0 : List (List ℕ) := [
  [7,521,546,1060,1104,704,1408],
  [7,521,578,1156,1104,1312,896],
  [7,521,1090,1156,592,1312,896],
  [7,577,1090,644,1048,800,1408],
  [7,521,1154,532,1060,1344,896],
  [7,521,642,1044,772,1184,1344],
  [7,521,1154,1044,772,672,1344],
  [7,641,1154,524,1284,1072,832],
  [7,521,530,1058,1092,772,1408],
  [7,521,1154,1044,644,800,1344],
  [7,641,1282,524,1156,1072,832],
  [7,641,770,524,1156,1072,1344],
  [7,769,522,1042,548,1284,1216],
  [259,517,1058,648,1168,608,1344],
  [259,1057,578,1036,560,1216,896],
  [259,545,578,1036,1072,1216,896],
  [259,577,518,1034,1072,1216,896],
  [7,521,1042,580,1184,1344,896],
  [7,521,1042,548,1156,1344,896],
  [7,521,642,1044,772,1120,1408],
  [7,521,1154,532,1284,1120,896],
  [7,521,530,1282,1060,772,1216],
  [259,517,578,1154,1288,656,1120],
  [7,521,642,1156,772,1072,1344],
  [7,521,1154,644,1284,1072,832],
  [7,521,578,1156,1072,1344,896],
  [259,577,1090,642,524,1072,1408],
  [259,1029,546,1288,1104,1184,704],
  [259,1029,1058,1288,592,672,1216],
  [7,1033,578,1156,1072,1344,896],
  [259,1029,1042,578,1288,672,1216],
  [7,1033,642,1044,772,1120,1408]]

private def r6_7p1 : List (List ℕ) := [
  [7,578,1036,644,1168,800,1344],
  [7,546,524,1060,1104,704,1408],
  [14,578,1156,536,1096,1312,896],
  [259,518,1090,1288,592,1184,896],
  [14,642,532,1156,1064,776,1344],
  [262,530,1092,1160,1072,800,704],
  [262,546,1036,644,1168,1120,832],
  [7,577,1090,644,1160,784,1312],
  [259,545,1154,644,1064,1104,832],
  [529,385,1042,1060,1096,800,704],
  [259,577,518,1034,1104,1184,896],
  [259,577,518,1034,656,1184,1344],
  [259,577,518,1034,1104,672,1408],
  [259,641,518,1042,776,1312,1216],
  [515,1041,385,772,648,1312,1216],
  [14,546,580,1160,1072,1344,896],
  [7,578,524,1044,1184,1344,896],
  [262,546,524,1044,1184,704,1344],
  [7,578,524,1156,1104,1312,896],
  [7,578,1036,644,784,1312,1216],
  [14,578,1156,536,1288,1120,896],
  [7,522,1042,548,1156,1344,896],
  [14,642,532,1060,1096,776,1408],
  [7,578,1036,644,1104,800,1408],
  [14,578,644,1048,776,1120,1408],
  [259,518,1090,1288,656,1184,832],
  [14,642,532,1284,1064,776,1216],
  [262,522,1042,548,1156,1344,896],
  [7,578,644,1284,1096,784,1184],
  [7,578,1092,644,1160,784,1312],
  [14,578,644,1096,776,1168,1312],
  [14,578,1156,1096,776,656,1312]]

private def r6_7p2 : List (List ℕ) := [
  [262,546,1060,580,648,1168,1344],
  [7,522,1282,580,1156,656,1120],
  [14,642,532,1060,1160,776,1344],
  [14,546,1060,584,1168,1344,896],
  [14,578,1092,536,1160,1312,896],
  [262,546,580,1156,648,1104,1312],
  [7,522,1044,580,1184,1344,896],
  [7,578,524,1156,1072,1344,896],
  [14,530,1092,1064,648,832,1408],
  [259,518,1090,776,1072,704,1408],
  [262,522,1044,580,1312,1216,896],
  [7,522,580,1156,1104,1312,896],
  [7,578,1092,644,1048,800,1408],
  [14,530,1092,584,1160,1312,896],
  [7,522,1154,644,1284,1072,832],
  [14,530,1060,644,1160,776,1344],
  [14,642,532,1284,1160,776,1120],
  [7,578,1156,772,1048,672,1344],
  [14,530,1092,648,1288,1184,832],
  [262,522,1044,592,672,1312,1216],
  [14,578,644,1096,776,1072,1408],
  [7,1033,546,1060,1104,704,1408],
  [7,1033,578,1156,1104,1312,896],
  [7,1033,1090,1156,592,1312,896],
  [7,577,1090,1156,1048,1312,896],
  [7,1033,1154,532,1060,1344,896],
  [7,1033,642,1044,772,1184,1344],
  [7,1033,1154,1044,772,672,1344],
  [7,641,1154,1036,772,1072,1344],
  [7,1033,530,1058,1092,772,1408],
  [7,1033,1154,1044,644,800,1344],
  [7,641,1282,1036,772,1072,1216]]

private def r6_7p3 : List (List ℕ) := [
  [7,1153,1282,1036,644,1072,832],
  [7,1281,522,1042,1060,772,1216],
  [259,1029,1058,648,1168,608,1344],
  [259,545,1090,1036,1072,704,1408],
  [259,1057,1090,1036,560,704,1408],
  [259,1089,518,1034,1072,704,1408],
  [7,1034,1044,580,1184,1344,896],
  [7,1090,1036,644,1072,832,1408],
  [14,1042,1092,1064,648,832,1408],
  [259,1030,578,1288,1072,1216,896],
  [262,1034,1044,580,1312,1216,896],
  [262,1034,1044,592,672,1312,1216],
  [7,522,580,1156,1072,1344,896],
  [262,522,548,1092,1296,1184,704],
  [131,578,1282,524,1072,1216,896],
  [262,522,580,1156,1072,1344,896],
  [14,548,1048,584,1184,1344,896],
  [262,524,1060,1296,672,1216,832],
  [14,548,1064,584,1168,1344,896],
  [14,532,1156,584,1288,1120,896],
  [28,580,1064,648,1104,784,1408],
  [14,548,584,1160,1104,1312,896],
  [262,548,1092,584,1168,1312,896],
  [28,580,1096,648,1168,784,1312],
  [14,548,584,1160,1296,1120,896],
  [14,532,1092,584,1160,1312,896],
  [28,580,1064,648,1168,784,1344],
  [268,532,1092,584,1160,1312,896],
  [28,548,1096,1072,656,832,1408],
  [268,532,584,1160,1104,672,1312],
  [14,548,584,1160,1072,1344,896],
  [14,532,1284,552,1096,1184,704]]

private def r6_7p4 : List (List ℕ) := [
  [134,532,1060,584,1168,672,1344],
  [268,548,584,1160,1072,1344,896],
  [140,532,1284,552,1096,1184,704],
  [268,532,552,1096,1296,1184,704],
  [7,1090,1036,644,1168,1312,832],
  [7,1058,1036,548,1104,704,1408],
  [14,1090,1156,1048,584,1312,896],
  [259,1030,578,1288,1104,1184,896],
  [14,1154,1044,644,1064,776,1344],
  [262,1042,1092,1160,560,1312,704],
  [262,1058,1036,644,1168,608,1344],
  [268,536,1064,1296,672,1216,832],
  [140,536,1288,1072,672,1216,832],
  [280,552,1160,1072,592,1344,896]]

private def b6_7 : Pages := [r6_7p0,r6_7p1,r6_7p2,r6_7p3,r6_7p4]
private def r6_7 := r6_7p0 ++ (r6_7p1 ++ (r6_7p2 ++ (r6_7p3 ++ (r6_7p4))))

private def r6_8p0 : List (List ℕ) := [
  [11,21,577,518,1096,1168,1312,896],
  [11,21,577,1030,1096,656,800,1408],
  [7,25,545,530,1044,1160,1344,896],
  [7,25,641,522,1156,1072,784,1344],
  [7,25,641,1034,1156,560,1296,832],
  [7,25,545,522,1036,1104,784,1408],
  [7,25,545,642,1156,1288,1104,784],
  [7,25,641,546,1156,1288,1104,784],
  [7,25,641,1058,1156,776,592,1296],
  [7,265,529,546,1060,1096,704,1408],
  [7,265,545,530,1060,1096,704,1408],
  [7,265,545,1042,1060,584,1216,896],
  [11,21,577,1030,648,1168,800,1344],
  [7,265,545,770,1092,1160,1072,704],
  [11,21,577,1030,1160,784,672,1344],
  [11,21,545,578,1092,1160,1296,896],
  [7,25,577,546,1156,1096,1296,896],
  [7,25,577,1058,1156,648,784,1344],
  [7,25,641,1034,1044,560,832,1408],
  [7,25,545,530,1156,1288,1104,896],
  [7,25,641,1042,1060,776,592,1408],
  [7,25,641,522,1044,784,1184,1344],
  [7,25,545,1042,644,1160,784,1344],
  [7,25,641,1042,548,1160,784,1344],
  [7,25,545,1042,772,1160,656,1344],
  [7,25,641,1042,548,1288,784,1216],
  [7,25,545,522,1044,1096,784,1408],
  [7,25,641,522,1284,1072,784,1216],
  [7,25,641,1034,1284,560,1168,832],
  [7,25,545,642,1284,1160,1104,784],
  [7,25,641,546,1284,1160,1104,784],
  [7,25,641,1058,1284,776,592,1168]]

private def r6_8p1 : List (List ℕ) := [
  [7,25,545,522,1284,1096,1168,784],
  [7,25,769,1034,1060,584,656,1296],
  [7,265,545,1282,580,648,1072,1216],
  [11,21,577,1030,648,784,1184,1344],
  [7,25,577,1058,644,1096,784,1408],
  [7,25,577,1058,644,1160,784,1344],
  [7,25,641,1034,532,1072,832,1408],
  [7,25,545,1042,1156,1288,592,896],
  [7,25,641,530,1060,776,1104,1408],
  [7,25,641,1034,532,1296,1184,832],
  [7,25,545,1042,1156,648,784,1344],
  [7,25,641,530,1060,1160,1296,832],
  [7,25,545,1042,1284,1160,656,832],
  [7,25,641,530,1060,776,1296,1216],
  [7,25,545,1034,1044,584,784,1408],
  [7,25,641,1034,772,560,1296,1216],
  [7,25,641,1034,772,560,1168,1344],
  [7,25,545,1154,1284,648,1104,784],
  [7,25,641,1058,772,1160,592,1296],
  [7,25,641,1058,772,1288,592,1168],
  [7,25,545,1034,1284,584,1168,784],
  [7,25,769,522,1060,1096,656,1296],
  [7,25,577,1058,772,648,1168,1344],
  [7,25,641,530,1044,1064,832,1408],
  [7,25,641,530,1156,1064,1296,832],
  [7,25,641,1042,1156,552,784,1344],
  [7,25,641,1154,772,1064,592,1296],
  [7,25,641,1154,1284,552,1104,784],
  [7,25,641,770,1284,1064,592,1168],
  [7,25,641,1034,772,560,1104,1408],
  [7,265,529,1057,770,1092,1160,704],
  [7,25,641,1042,772,1064,592,1408]]

private def r6_8p2 : List (List ℕ) := [
  [7,25,641,530,772,1064,1104,1408],
  [7,25,545,1089,522,1044,784,1408],
  [11,21,545,1042,524,1096,784,1408],
  [515,21,42,1060,536,1104,800,1408],
  [11,21,545,1042,1036,584,784,1408],
  [515,21,42,1060,1048,592,800,1408],
  [35,529,1042,28,548,1096,1312,896],
  [19,13,545,1034,1284,776,592,1168],
  [7,25,545,1089,530,1156,776,1296],
  [515,37,26,1044,1288,784,608,1184],
  [21,1057,42,530,580,1288,1168,800],
  [21,545,42,530,1092,776,1168,1312],
  [11,21,769,1030,552,1096,656,1296],
  [7,25,545,1089,522,1284,1168,784],
  [19,13,545,522,1284,1096,1168,784],
  [19,13,769,1034,1060,584,656,1296],
  [515,37,26,532,1288,1104,1184,800],
  [19,13,545,1034,1284,584,1168,784],
  [19,13,769,522,1060,1096,656,1296],
  [515,37,26,1044,1288,592,1184,800],
  [35,529,1042,28,580,1288,1184,800],
  [7,25,545,1042,1156,776,656,1344],
  [7,25,641,1042,1284,552,784,1216],
  [37,529,26,1058,580,1288,1168,800],
  [7,25,545,1042,1156,1288,656,832],
  [7,25,641,530,772,1064,1296,1216],
  [37,529,26,546,1092,776,1168,1312],
  [7,25,545,1034,1284,776,592,1168],
  [7,25,545,1089,530,772,1160,1296],
  [7,25,641,1034,532,1168,800,1344],
  [7,25,641,530,1284,1064,1168,832],
  [7,25,641,530,772,1064,1168,1344]]

private def r6_8p3 : List (List ℕ) := [
  [19,13,769,522,1060,1288,592,1168],
  [7,25,641,530,1060,1288,1168,832],
  [7,25,641,530,1060,776,1168,1344],
  [7,25,769,522,1060,1288,592,1168],
  [7,265,545,770,1036,1104,1184,704],
  [11,21,545,1030,584,1168,1344,896],
  [11,21,577,518,1064,1168,1344,896],
  [11,21,577,1030,552,1168,1344,896],
  [7,25,545,1034,1044,656,832,1408],
  [7,25,545,1034,532,1168,1344,896],
  [7,25,545,530,1092,1160,1296,896],
  [7,25,545,1042,1092,648,784,1408],
  [7,25,545,1034,1156,592,1296,896],
  [7,25,641,522,1060,1104,784,1408],
  [7,25,545,1034,644,1104,784,1408],
  [7,25,641,1034,548,1104,784,1408],
  [7,25,545,522,1092,1288,1168,784],
  [7,25,545,1034,1092,776,656,1296],
  [7,25,545,1034,1156,656,1296,832],
  [7,25,641,522,1060,1168,784,1344],
  [7,25,545,1034,644,1168,784,1344],
  [7,25,641,1034,548,1168,784,1344],
  [7,25,545,1090,644,1288,1168,784],
  [7,25,545,1090,1156,776,656,1296],
  [7,25,641,546,1092,1288,1168,784],
  [7,25,545,530,1156,1096,1296,896],
  [7,25,545,1042,644,1096,784,1408],
  [11,21,545,1030,584,1288,1168,784],
  [19,517,1034,268,560,1168,1344,896],
  [19,13,545,522,1092,1288,1168,784],
  [19,13,545,1034,1092,776,656,1296],
  [515,37,26,532,1096,1296,1184,800]]

private def r6_8p4 : List (List ℕ) := [
  [515,37,26,1044,1096,784,672,1312],
  [7,25,641,1042,1060,584,784,1408],
  [11,529,546,276,1092,648,1288,1168],
  [7,25,641,1042,548,1096,784,1408],
  [11,529,1058,276,580,648,1288,1168],
  [7,25,545,642,1284,1096,1168,784],
  [7,25,641,1058,1284,584,1168,784],
  [7,25,641,546,1284,1096,1168,784],
  [7,265,545,1034,1284,1104,1184,704],
  [11,21,577,1030,1064,1168,1344,896],
  [11,21,1057,1030,584,1168,1344,896],
  [7,25,641,1034,1060,1104,784,1408],
  [7,25,1057,1034,644,1104,784,1408],
  [19,14,578,1044,1160,656,800,1344],
  [19,14,578,1044,648,784,1312,1216],
  [19,14,578,1156,776,1072,656,1344],
  [7,265,522,580,1284,1160,656,1120],
  [19,13,522,1156,1288,1072,656,832],
  [19,13,522,644,1160,1072,784,1344],
  [11,22,642,1036,776,560,1168,1344],
  [7,265,578,1044,644,552,1096,1408],
  [11,22,642,1284,1064,776,592,1168],
  [19,14,578,532,1160,1104,1312,896],
  [11,22,642,524,1160,1072,784,1344],
  [7,265,578,532,1092,1064,648,1408],
  [11,22,642,1284,552,1160,1104,784],
  [11,262,546,1092,536,1064,704,1408],
  [14,50,578,548,1160,1296,1120,896],
  [14,50,578,1060,776,1168,672,1344],
  [38,26,642,532,1064,1168,800,1344],
  [38,26,642,1044,1288,784,608,1184],
  [22,546,1092,296,648,592,1296,1184]]

private def r6_8p5 : List (List ℕ) := [
  [38,26,642,532,1288,1168,1120,800],
  [14,50,642,532,1064,1168,800,1344],
  [14,50,642,532,1288,1168,1120,800],
  [14,50,642,1044,1288,784,608,1184],
  [14,50,578,1060,1160,784,672,1344],
  [22,546,580,296,1160,656,1296,1120],
  [7,25,577,1090,644,1160,784,1312],
  [11,21,577,1090,644,1160,1296,800],
  [19,13,577,1090,644,1160,784,1312],
  [7,25,577,1090,644,1160,1296,800],
  [11,21,577,1090,644,1160,784,1312],
  [19,13,577,1090,644,1160,1296,800],
  [7,265,545,578,1092,1160,1072,896],
  [7,25,641,530,1044,1160,800,1344],
  [7,25,641,530,1044,776,1184,1344],
  [7,25,641,530,1044,1288,1184,832],
  [7,25,641,530,1156,776,1072,1344],
  [7,25,641,1042,1156,1288,560,832],
  [7,25,641,530,1156,1288,1072,832],
  [7,25,641,1042,1156,776,560,1344],
  [7,25,641,1154,772,1288,560,1104],
  [7,25,641,1154,1284,776,560,1104],
  [7,25,641,770,1284,1160,560,1104],
  [7,25,769,522,1036,560,1104,1408],
  [7,25,769,522,1284,1064,592,1168],
  [7,25,769,1034,1284,552,592,1168],
  [7,265,545,578,1156,1096,1072,896],
  [259,13,545,578,1092,1160,1072,896],
  [7,25,641,1042,1284,1160,560,832],
  [7,25,641,1042,1284,776,560,1216],
  [7,25,641,530,1284,776,1072,1216],
  [7,25,641,530,1284,1160,1072,832]]

private def r6_8p6 : List (List ℕ) := [
  [259,13,641,1030,532,552,1288,1216],
  [7,25,641,1042,772,1160,560,1344],
  [7,25,641,1042,772,1288,560,1216],
  [7,25,769,522,1044,1096,560,1408],
  [7,25,641,530,772,1160,1072,1344],
  [7,25,641,530,772,1288,1072,1216],
  [259,13,641,518,1044,1064,776,1216],
  [259,13,529,1153,546,1060,1096,832],
  [35,529,1042,28,548,776,1120,1408],
  [7,25,545,1089,530,772,1288,1168],
  [21,545,42,530,772,1288,1104,1184],
  [11,529,642,276,1156,552,1288,1104],
  [7,265,641,522,1044,772,1064,1216],
  [19,13,769,522,1044,1096,560,1408],
  [19,13,769,522,1284,1064,592,1168],
  [261,521,518,26,1060,1096,1168,784],
  [261,521,1030,26,548,1096,1168,784],
  [7,265,529,1153,546,1060,1096,832],
  [265,641,134,522,1036,592,1120,1408],
  [7,25,545,1089,530,1044,776,1408],
  [35,529,1042,28,548,1288,1120,896],
  [521,273,14,642,1156,1288,560,1104],
  [19,13,769,1034,1284,552,592,1168],
  [11,529,1042,524,52,1096,672,1312],
  [7,265,529,1153,546,1092,1064,832],
  [7,25,545,1089,530,1284,776,1168],
  [11,529,1154,276,644,552,1288,1104],
  [7,265,641,1034,532,1284,552,1216],
  [11,529,1058,524,52,1096,1296,672],
  [7,265,529,1057,522,1092,772,1160],
  [7,265,529,1057,522,580,1284,1160],
  [19,14,578,532,1160,1072,1344,896]]

private def r6_8p7 : List (List ℕ) := [
  [19,14,578,1044,1160,560,1344,896],
  [19,14,578,532,1160,1296,1120,896],
  [19,14,578,1044,1160,784,672,1344],
  [14,50,578,548,1160,1104,1312,896],
  [14,50,578,1060,1160,656,800,1344],
  [14,50,642,1044,1064,592,800,1408],
  [19,14,578,1044,648,784,1120,1408],
  [19,14,578,1044,648,784,1184,1344],
  [14,50,578,1060,648,1104,800,1408],
  [14,50,578,1060,648,1168,800,1344],
  [14,50,642,532,1064,1104,800,1408],
  [14,50,642,532,1064,1296,800,1216],
  [19,14,578,644,1288,1168,784,1120],
  [19,14,578,1156,776,1104,656,1312],
  [19,14,578,1156,1288,1104,656,800],
  [14,50,578,644,1288,1104,1184,800],
  [14,50,578,644,1288,1168,1120,800],
  [14,50,578,1156,1288,656,1120,800],
  [14,50,642,532,1288,1104,1184,800],
  [14,50,642,1044,1288,592,1184,800],
  [19,14,578,532,1048,1184,1344,896],
  [11,21,530,524,1064,1168,1344,896],
  [11,21,530,1036,552,1168,1344,896],
  [19,13,522,1156,1288,560,1104,896],
  [7,26,546,1090,532,1160,1296,896],
  [19,13,522,644,1064,1104,784,1408],
  [11,22,642,524,1064,1104,784,1408],
  [19,13,522,1156,1064,592,1296,896],
  [11,22,642,1036,552,1104,784,1408],
  [7,25,522,548,1092,1288,1168,784],
  [19,13,522,644,1064,1168,784,1344],
  [11,22,642,524,1064,1168,784,1344]]

private def r6_8p8 : List (List ℕ) := [
  [19,13,522,1156,1064,656,1296,832],
  [11,22,642,1036,552,1168,784,1344],
  [11,21,642,1284,552,1096,1168,784],
  [11,22,642,1284,552,1096,1168,784],
  [7,26,546,1090,644,1288,1168,784],
  [14,50,578,548,1064,1168,1344,896],
  [19,14,546,1090,532,1160,1296,896],
  [70,546,1060,56,584,1168,1344,896],
  [11,22,642,1036,776,560,1104,1408],
  [22,42,642,1060,536,1104,800,1408],
  [22,42,642,1060,1048,592,800,1408],
  [13,518,274,1156,648,1288,560,1104],
  [22,546,1092,536,104,1168,1312,832],
  [11,22,642,1284,1160,776,560,1104],
  [11,262,530,1058,580,1096,648,1408],
  [38,26,642,532,1288,1104,1184,800],
  [38,26,642,1044,1288,592,1184,800],
  [530,290,28,580,1160,1296,1120,672],
  [19,14,578,532,1096,1168,1312,896],
  [19,14,578,1092,1160,560,1296,896],
  [19,13,522,644,1288,1072,784,1216],
  [11,22,642,524,1288,1072,784,1216],
  [7,265,578,532,1156,1064,648,1344],
  [11,22,642,1156,552,1288,1104,784],
  [7,25,522,548,1284,1096,1168,784],
  [19,14,578,644,1160,1072,784,1344],
  [7,265,522,580,1284,1096,656,1184],
  [19,13,522,1156,1288,1072,784,704],
  [7,25,522,1060,772,1288,592,1168],
  [14,50,578,548,1096,1168,1312,896],
  [11,22,642,1036,776,560,1296,1216],
  [38,26,642,532,1064,1296,800,1216]]

private def r6_8p9 : List (List ℕ) := [
  [38,26,642,1044,1160,784,608,1312],
  [22,546,1092,296,584,656,1296,1184],
  [25,38,522,1044,1096,784,672,1312],
  [22,546,1092,536,104,1296,1184,832],
  [7,25,522,1060,772,1096,656,1296],
  [25,38,522,1036,592,1296,1184,800],
  [11,22,546,1090,524,1288,1168,784],
  [25,38,522,532,1096,1296,1184,800],
  [14,50,642,532,1048,1120,800,1408],
  [22,546,1060,536,104,1296,1216,832],
  [14,274,546,1090,532,648,1288,1168],
  [22,546,580,1048,104,784,1184,1344],
  [19,14,578,1044,1096,656,800,1408],
  [19,14,578,1092,648,1072,784,1408],
  [7,265,578,1044,644,552,1160,1344],
  [11,22,642,1156,1064,776,592,1296],
  [14,50,578,1060,1096,656,800,1408],
  [38,26,642,532,1160,1296,1120,800],
  [22,546,580,296,1096,656,1296,1184],
  [14,50,642,532,1160,1296,1120,800],
  [14,50,642,1044,1160,784,608,1312],
  [19,14,578,1092,648,1168,784,1312],
  [19,14,578,1092,1160,656,1296,800],
  [19,14,578,644,1160,1104,784,1312],
  [14,50,578,1092,1160,784,672,1312],
  [14,50,578,1092,648,1296,1184,800],
  [14,50,578,644,1160,1296,1120,800],
  [14,50,642,532,1048,1184,800,1344],
  [19,14,546,1044,1096,656,832,1408],
  [7,265,770,1044,580,1064,648,1216],
  [19,13,522,1060,1160,592,1296,896],
  [11,22,546,1036,648,1104,784,1408]]

private def r6_8p10 : List (List ℕ) := [
  [11,21,518,1064,648,1168,784,1344],
  [19,13,522,1060,1160,656,1296,832],
  [11,22,546,1036,648,1168,784,1344],
  [11,21,546,1156,1096,776,656,1296],
  [11,22,546,1156,1096,776,656,1296],
  [19,14,578,532,1064,1168,1344,896],
  [19,13,546,1156,1096,776,656,1296],
  [11,22,642,1060,584,1288,1168,784],
  [14,50,578,1044,552,1184,1344,896],
  [14,274,546,1044,584,1288,656,1216],
  [22,770,1060,1048,296,592,672,1216],
  [11,22,546,1156,648,1288,1104,784],
  [11,22,642,1060,1160,776,592,1296],
  [22,42,642,1036,592,1296,1184,800],
  [38,26,578,1044,1160,784,672,1312],
  [38,26,642,532,1096,1296,1184,800],
  [518,74,52,1064,1168,800,704,1344],
  [262,26,546,1036,584,656,1296,1216],
  [19,14,546,1092,1160,592,1296,896],
  [19,14,578,1060,648,1104,784,1408],
  [14,50,578,1044,648,1120,800,1408],
  [14,50,578,1044,1160,784,672,1312],
  [14,50,642,532,1096,1296,1184,800],
  [19,14,578,1060,648,1168,784,1344],
  [14,50,578,1044,648,1184,800,1344],
  [11,21,577,1030,1096,1168,1312,896],
  [7,25,641,1034,1156,1072,784,1344],
  [7,25,1057,642,1156,1288,1104,784],
  [7,25,641,1058,1156,1288,1104,784],
  [7,265,1041,546,1060,1096,704,1408],
  [7,265,545,1042,1060,1096,704,1408],
  [7,265,545,1282,1092,1160,1072,704]]

private def r6_8p11 : List (List ℕ) := [
  [7,25,1057,578,1156,1096,1296,896],
  [7,25,577,1058,1156,1096,1296,896],
  [7,25,1057,530,1156,1288,1104,896],
  [7,25,641,1034,1284,1072,784,1216],
  [7,25,1057,642,1284,1160,1104,784],
  [7,25,641,1058,1284,1160,1104,784],
  [7,25,1057,522,1284,1096,1168,784],
  [7,25,1057,1154,1284,648,1104,784],
  [7,25,641,1154,1284,1064,1104,784],
  [19,13,1057,522,1284,1096,1168,784],
  [1027,37,26,532,1288,1104,1184,800],
  [7,265,641,1282,524,1044,1064,1216],
  [11,21,1057,770,1284,536,1096,1168],
  [11,21,769,1058,1284,536,1096,1168],
  [1027,21,42,772,1288,560,1104,1184],
  [7,25,1057,522,532,1092,1160,1296],
  [11,1029,530,52,552,1096,1168,1312],
  [7,265,1282,1044,580,1064,648,1216],
  [7,265,530,580,1156,1096,648,1312],
  [11,22,546,1092,648,1288,1168,784],
  [14,274,546,1284,584,1160,1104,656],
  [518,274,140,1288,560,1104,1184,704],
  [14,274,532,552,1288,1104,1184,704],
  [13,22,580,1064,648,1104,784,1408],
  [38,26,532,1096,1168,608,1312,896],
  [22,44,580,1048,656,1120,800,1408],
  [13,22,580,1064,648,1168,784,1344],
  [38,26,532,1096,1168,672,1312,832],
  [22,44,580,1048,656,1184,800,1344],
  [14,50,532,1096,648,1296,1184,800],
  [14,50,532,648,1288,1168,1120,800],
  [26,524,292,1096,656,1296,608,1184]]

private def r6_8p12 : List (List ℕ) := [
  [13,22,580,1096,648,1168,784,1312],
  [14,274,548,1064,648,592,1168,1344],
  [22,44,580,1160,1104,784,672,1312],
  [14,274,548,584,1160,1072,656,1344],
  [22,44,580,1160,656,1296,1120,800],
  [7,266,546,580,1156,1096,648,1072],
  [14,274,548,584,1160,1104,656,1312],
  [22,44,580,1096,656,1296,1184,800],
  [14,50,532,648,1288,1104,1184,800],
  [7,138,530,1282,548,1092,1064,584],
  [26,524,292,1288,592,1168,1120,672],
  [7,265,1090,524,1044,1064,704,1408],
  [7,265,1090,1044,644,1064,584,1408],
  [7,25,1282,524,1060,1096,1168,784],
  [7,265,1090,1044,580,1064,648,1408],
  [7,265,522,1042,1060,772,1096,1408]]

private def b6_8 : Pages := [r6_8p0,r6_8p1,r6_8p2,r6_8p3,r6_8p4,r6_8p5,r6_8p6,r6_8p7,r6_8p8,r6_8p9,r6_8p10,r6_8p11,r6_8p12]
private def r6_8 := r6_8p0 ++ (r6_8p1 ++ (r6_8p2 ++ (r6_8p3 ++ (r6_8p4 ++ (r6_8p5 ++ (r6_8p6 ++ (r6_8p7 ++ (r6_8p8 ++ (r6_8p9 ++ (r6_8p10 ++ (r6_8p11 ++ (r6_8p12))))))))))))

private def r6_9p0 : List (List ℕ) := [
  [19,37,521,14,578,1092,1168,1312,896],
  [19,37,521,14,578,1156,1104,1312,896],
  [11,21,1089,38,578,644,1048,800,1408],
  [19,13,641,38,522,1156,1296,1120,800],
  [19,13,641,38,522,1284,1168,1120,800],
  [11,21,1153,38,642,772,1048,608,1312],
  [19,37,521,14,1090,1156,592,1312,896],
  [11,21,577,38,1090,644,1048,800,1408],
  [19,13,1153,38,522,644,1296,1120,800],
  [19,13,1153,38,522,1284,656,1120,800],
  [11,21,641,38,1154,772,1048,608,1312],
  [7,41,81,641,546,1060,1096,1296,832],
  [19,13,641,38,578,1284,1064,1168,800],
  [19,13,1153,38,578,1284,1064,656,800],
  [11,21,577,38,1282,644,1064,1168,800],
  [11,21,577,38,1282,1156,1064,656,800],
  [35,21,521,14,1090,1156,592,1312,896],
  [35,21,521,14,578,1156,1104,1312,896],
  [11,21,641,38,578,1092,1048,800,1408],
  [19,13,1281,38,522,1156,656,1120,800],
  [19,13,1281,38,522,644,1168,1120,800],
  [11,21,769,38,642,1156,1048,608,1312],
  [7,265,1057,274,578,1036,560,1216,896],
  [19,37,521,14,1090,1156,784,1312,704],
  [11,21,641,38,1090,772,1048,608,1408],
  [19,13,1153,38,522,1284,560,1120,896],
  [11,21,577,38,1154,1284,552,1072,896],
  [11,21,577,38,642,1156,1064,1296,800],
  [11,21,577,38,642,1284,1064,1168,800],
  [11,21,577,38,1154,644,1064,1296,800],
  [11,21,577,38,1154,1284,1064,656,800],
  [11,21,641,38,578,1156,1064,1296,800]]

private def r6_9p1 : List (List ℕ) := [
  [11,21,641,38,578,1284,1064,1168,800],
  [19,13,641,38,578,1156,1064,1296,800],
  [11,21,1153,38,578,1284,552,1072,896],
  [19,13,1281,38,578,1156,1064,656,800],
  [7,521,81,42,1282,548,1072,1216,832],
  [7,73,49,641,546,1092,1064,1296,832],
  [7,521,49,74,1282,548,1104,1184,832],
  [7,41,81,641,546,1284,1096,1072,832],
  [7,41,641,82,1282,548,1096,1072,832],
  [7,73,641,50,1282,548,1064,1104,832],
  [7,265,545,274,578,1036,1072,1216,896],
  [11,21,641,38,578,772,1048,1120,1408],
  [19,13,1153,38,522,1284,1072,608,896],
  [11,21,1153,38,578,644,1064,1296,800],
  [11,21,1153,38,578,1284,1064,656,800],
  [19,13,1153,38,578,644,1064,1296,800],
  [11,21,1153,38,578,1284,1064,560,896],
  [19,13,1281,38,578,644,1064,1168,800],
  [7,521,81,42,1282,1060,560,1216,832],
  [7,73,49,641,1058,1092,552,1296,832],
  [7,521,49,74,1282,1060,1104,672,832],
  [7,41,81,641,1058,1284,1096,560,832],
  [7,41,641,82,1282,1060,1096,560,832],
  [7,73,641,50,1282,1060,552,1104,832],
  [11,21,1281,38,578,1156,1064,656,800],
  [11,21,1281,38,578,644,1064,1168,800],
  [7,521,81,42,1282,1092,1072,672,832],
  [7,521,81,42,1282,1092,560,1184,832],
  [35,21,521,14,1282,580,1156,1072,800],
  [35,21,521,14,1042,580,1184,1344,896],
  [19,13,641,38,522,1044,1120,800,1408],
  [19,37,521,14,578,1156,1072,1344,896]]

private def r6_9p2 : List (List ℕ) := [
  [19,13,1089,38,522,644,1072,800,1408],
  [19,13,1089,38,522,1156,560,1312,896],
  [19,13,1089,38,522,1156,784,672,1312],
  [19,13,1089,38,522,644,1296,1184,800],
  [11,21,577,38,642,1284,1048,1184,800],
  [19,13,641,38,522,1092,1072,800,1408],
  [19,13,641,38,522,1092,1296,1184,800],
  [11,21,1153,38,578,772,1048,672,1312],
  [19,13,1153,38,522,1092,560,1312,896],
  [19,13,1153,38,522,1092,784,672,1312],
  [11,21,641,38,578,1284,1048,1184,800],
  [7,41,1041,522,82,548,1312,1216,832],
  [7,41,529,1034,82,548,1312,1216,832],
  [7,521,49,74,1154,548,1104,1312,832],
  [7,41,81,641,1034,580,1072,800,1344],
  [7,521,49,74,1154,1060,592,800,1344],
  [7,41,81,641,1034,1092,560,1312,832],
  [7,41,81,641,546,1092,1048,1312,832],
  [19,37,14,1282,644,536,1168,1120,800],
  [19,37,14,642,1284,536,1168,1120,800],
  [11,21,577,38,1090,644,1160,784,1312],
  [35,13,577,22,1090,644,1160,784,1312],
  [19,37,577,14,1090,644,1160,784,1312],
  [7,265,545,274,578,1060,1096,1168,896],
  [11,21,1153,38,770,644,1064,1296,608],
  [11,21,769,38,1154,644,552,1296,1120],
  [11,37,577,22,1090,644,1160,784,1312],
  [19,13,577,38,1090,644,1160,784,1312],
  [19,13,577,38,642,1284,776,1168,1120],
  [11,21,641,38,770,1156,1064,1296,608],
  [11,21,769,38,642,1156,1064,1296,608],
  [35,21,577,14,1090,644,1160,784,1312]]

private def r6_9p3 : List (List ℕ) := [
  [7,265,577,274,546,1060,1096,1168,896],
  [19,13,577,38,642,1284,776,1104,1184],
  [11,21,641,38,1154,772,552,1296,1120],
  [11,21,1153,38,642,772,1064,1296,608],
  [11,21,1153,38,770,644,552,1296,1120],
  [11,21,769,38,1154,644,1064,1296,608],
  [11,261,545,274,1154,644,1064,1104,832],
  [11,21,641,38,770,1156,552,1296,1120],
  [11,21,769,38,642,1156,552,1296,1120],
  [11,21,641,38,1154,772,1064,1296,608],
  [11,21,1153,38,642,772,552,1296,1120],
  [7,41,769,82,1282,548,584,1072,1216],
  [7,41,1281,82,770,548,584,1072,1216],
  [7,41,1281,82,770,1060,584,560,1216],
  [7,41,769,82,1282,1060,584,560,1216],
  [11,261,545,274,1154,644,1096,1072,832],
  [259,133,529,1090,1060,1048,392,800,704],
  [7,273,641,266,546,1090,532,1048,1408],
  [7,273,641,266,546,1090,1044,536,1408],
  [19,37,14,642,1284,536,1104,1184,800],
  [19,37,14,1282,644,536,1104,1184,800],
  [19,37,73,546,532,1048,1312,1216,832],
  [19,37,73,546,1044,536,1312,1216,832],
  [19,69,41,546,532,1096,1168,1312,832],
  [19,37,73,1090,532,552,1168,1312,832],
  [19,37,14,642,1156,536,1296,1120,800],
  [19,37,14,1154,644,536,1296,1120,800],
  [19,37,14,578,1156,1048,784,672,1312],
  [35,21,14,578,1156,1048,784,672,1312]]

private def b6_9 : Pages := [r6_9p0,r6_9p1,r6_9p2,r6_9p3]
private def r6_9 := r6_9p0 ++ (r6_9p1 ++ (r6_9p2 ++ (r6_9p3)))

private def r6_10p0 : List (List ℕ) := [
  [7,265,545,274,578,28,1060,1096,1168,896],
  [11,21,577,50,642,44,772,1096,1168,1312],
  [7,265,545,26,578,276,1092,1160,1072,896],
  [7,265,577,274,546,28,1060,1096,1168,896],
  [7,529,385,266,1090,140,1060,1048,800,704]]

private def b6_10 : Pages := [r6_10p0]
private def r6_10 := r6_10p0

private def r7_0p0 : List (List ℕ) := [
  []]

private def b7_0 : Pages := [r7_0p0]
private def r7_0 := r7_0p0

private def r7_1p0 : List (List ℕ) := [
  [1408]]

private def b7_1 : Pages := [r7_1p0]
private def r7_1 := r7_1p0

private def r7_2p0 : List (List ℕ) := [
  [608,1408],
  [704,1408],
  [1120,1408]]

private def b7_2 : Pages := [r7_2p0]
private def r7_2 := r7_2p0

private def r7_3p0 : List (List ℕ) := [
  [536,1120,1408],
  [1072,832,1408],
  [1120,704,1408],
  [1048,1312,1216]]

private def b7_3 : Pages := [r7_3p0]
private def r7_3 := r7_3p0

private def r7_4p0 : List (List ℕ) := [
  [518,648,1072,1344],
  [524,1072,704,1408],
  [536,1120,704,1408],
  [518,1048,1312,1216],
  [1036,1296,672,1216],
  [584,656,1184,1344],
  [560,1184,704,1344],
  [1048,1120,704,1408],
  [608,1184,1344,896],
  [1030,1288,1168,1120]]

private def b7_4 : Pages := [r7_4p0]
private def r7_4 := r7_4p0

private def r7_5p0 : List (List ℕ) := [
  [515,1036,1296,672,1216],
  [1030,1288,560,1120,704],
  [1030,584,1104,1184,896],
  [518,1048,1120,704,1408],
  [1036,592,1184,1344,896],
  [1048,608,1184,1344,896],
  [548,1064,1104,704,1408],
  [1027,1284,1160,592,1120],
  [1030,1288,1072,608,1216],
  [1048,592,672,1312,1216]]

private def b7_5 : Pages := [r7_5p0]
private def r7_5 := r7_5p0

private def r7_6p0 : List (List ℕ) := [
  [515,548,1064,1104,704,1408],
  [515,1036,560,1184,704,1344],
  [1027,1284,552,1104,1184,704],
  [522,1060,1048,656,608,1344],
  [1030,1160,560,1104,1312,832],
  [529,1042,1060,1096,800,704],
  [530,548,1096,1296,1184,704],
  [518,1048,592,672,1312,1216],
  [1027,548,1064,1104,704,1408],
  [1030,1048,592,672,1312,1216],
  [518,1048,608,1184,1344,896],
  [524,1064,592,1296,672,1216],
  [524,1160,560,1104,1312,832],
  [1034,1060,536,1296,608,1216],
  [536,1064,1168,608,1344,896]]

private def b7_6 : Pages := [r7_6p0]
private def r7_6 := r7_6p0

private def r7_7p0 : List (List ℕ) := [
  [1027,532,1064,1104,672,832,1408],
  [1027,532,1048,608,1184,1344,896],
  [521,1042,1092,1160,560,1312,704],
  [1030,524,1160,560,1104,1312,832],
  [521,1034,1044,592,672,1312,1216],
  [1030,532,552,1288,1104,1184,704],
  [1030,536,1064,1168,608,1344,896]]

private def b7_7 : Pages := [r7_7p0]
private def r7_7 := r7_7p0

private def r7_8p0 : List (List ℕ) := [
  [7,1033,530,1060,1104,672,832,1408],
  [7,1033,1058,532,1092,672,832,1408],
  [7,1033,546,1044,580,1184,1344,896],
  [7,1033,530,1154,1060,580,1344,896],
  [7,1033,546,1060,580,1168,1344,896],
  [7,1033,1058,580,1156,656,800,1344],
  [7,545,1090,1060,644,1048,832,1408],
  [7,1033,1042,578,644,1284,800,1216],
  [7,577,1034,642,1092,772,1072,1408],
  [7,1033,546,580,1156,1104,1312,896],
  [7,1033,1058,548,1092,656,832,1408],
  [7,545,1090,580,1156,1048,1312,896],
  [7,1033,530,1154,580,1284,1120,896],
  [7,1089,522,1154,580,1284,1072,896],
  [7,1033,578,1282,1092,644,784,1184],
  [7,577,1090,642,1156,772,1048,1312],
  [7,1089,578,1154,644,1284,1048,800],
  [7,1033,546,580,1156,1296,1120,896],
  [7,1033,1058,580,1156,784,672,1344],
  [7,545,1090,644,1284,1048,1184,832],
  [7,1033,530,1090,580,1156,1312,896],
  [7,1089,522,1154,644,1284,1072,832],
  [7,1033,1042,578,1092,644,800,1408],
  [7,577,1034,642,1156,772,1072,1344],
  [7,521,1153,1042,770,644,1284,1120],
  [7,1033,530,1044,608,1184,1344,896],
  [7,1033,546,580,1156,1072,1344,896],
  [7,1033,1058,580,1156,560,1344,896],
  [7,545,1058,580,1156,1048,1344,896],
  [7,1033,530,1058,580,1156,1344,896],
  [259,1029,546,1090,648,1168,1312,832],
  [259,545,578,1154,1036,1072,1344,896]]

private def r7_8p1 : List (List ℕ) := [
  [259,1057,578,1154,1036,560,1344,896],
  [259,517,1033,578,1154,1072,1344,896],
  [7,529,1058,1092,1160,1296,672,832],
  [7,1057,1090,524,1156,1296,672,832],
  [7,545,1090,1036,644,1168,1312,832],
  [7,1089,522,1282,1044,644,1184,832],
  [7,545,1090,1036,580,1168,1312,896],
  [7,1057,1090,1036,548,656,832,1408],
  [7,1089,522,1154,1044,580,1312,896],
  [7,545,1090,1036,644,1296,1184,832],
  [7,1089,522,1154,1044,644,1312,832],
  [7,577,1034,642,1044,772,1184,1344],
  [7,521,1153,1042,642,1060,772,1344],
  [7,1089,1034,578,1044,644,800,1408],
  [7,545,1090,1060,644,1160,1296,832],
  [7,529,1058,1044,548,1096,704,1408],
  [7,1057,1090,548,1156,648,1296,832],
  [7,577,1034,642,1092,772,1168,1312],
  [7,1089,1034,642,580,1284,784,1184],
  [7,1089,1034,578,644,1284,784,1184],
  [259,521,1042,1092,1160,560,1312,704],
  [259,1033,1058,580,536,1296,672,1216],
  [259,1041,518,1090,1160,560,1312,704],
  [259,1041,1030,578,648,560,1312,1216],
  [259,1041,578,1154,644,1096,560,1312],
  [7,1042,1036,532,608,1184,1344,896],
  [7,1042,548,1092,1160,656,1312,832],
  [7,1034,546,580,1156,1072,1344,896],
  [14,1058,1044,548,584,1160,1344,896],
  [131,522,1042,1060,1160,656,608,1344],
  [262,1042,548,1092,1160,656,1312,832],
  [262,1034,642,548,1092,1168,1312,832]]

private def r7_8p2 : List (List ℕ) := [
  [131,1030,524,1160,560,1104,1312,832],
  [262,1034,548,1092,536,1296,1184,704],
  [7,529,1042,1060,1096,672,832,1408],
  [7,545,1058,1036,580,1168,1344,896],
  [7,545,1090,1036,644,1072,832,1408],
  [7,1057,1090,1036,644,560,832,1408],
  [7,1089,522,1042,1060,644,832,1408],
  [259,545,1030,578,1288,1072,1216,896],
  [259,1057,1030,578,1288,560,1216,896],
  [259,517,1033,1042,578,1312,1216,896],
  [7,545,1058,580,1156,1096,1296,896],
  [7,545,1090,580,1156,1064,1296,896],
  [7,1057,1090,548,1156,584,1296,896],
  [7,1089,522,1042,580,1156,1312,896],
  [7,577,1034,642,1156,772,1104,1312],
  [7,1089,1034,642,1156,772,592,1312],
  [7,1089,1034,642,580,1156,784,1312],
  [7,521,1041,1058,642,1156,772,1344],
  [7,545,1090,644,1284,1064,1168,832],
  [7,1057,1090,644,1284,552,1168,832],
  [7,1089,522,1042,644,1284,1184,832],
  [259,521,1042,1036,592,672,1312,1216],
  [259,1033,1042,524,592,672,1312,1216],
  [259,1041,518,1034,592,672,1312,1216],
  [7,1057,1090,548,1156,776,1296,704],
  [7,1042,1036,548,592,1184,1344,896],
  [259,1030,530,1288,1104,1184,800,704],
  [7,1042,532,1060,1096,672,832,1408],
  [7,1034,578,548,1156,1072,1344,896],
  [14,1058,1044,580,552,1160,1344,896],
  [7,1042,548,1092,1064,656,832,1408],
  [259,530,1090,1044,1064,800,704,1408]]

private def r7_8p3 : List (List ℕ) := [
  [14,1058,548,1156,584,1288,1104,896],
  [7,1042,548,1092,1160,592,1312,896],
  [7,1034,546,1060,580,1168,1344,896],
  [7,1034,546,580,1156,1296,1120,896],
  [14,1058,1044,580,648,1288,800,1216],
  [14,1042,578,1060,644,1096,776,1408],
  [7,546,1154,1060,580,1096,1296,896],
  [14,1058,580,1284,1096,648,1168,800],
  [14,1042,578,1092,644,1160,776,1312],
  [7,1042,548,1092,1160,784,1312,704],
  [14,1058,1044,580,1096,648,800,1408],
  [14,1058,548,1092,584,1160,1296,896],
  [259,1030,532,552,1288,1104,1184,704],
  [14,1042,1060,536,1096,672,832,1408],
  [14,1042,1060,584,1160,656,800,1344],
  [7,1034,532,1060,1104,672,832,1408],
  [7,546,1154,1060,580,1048,1344,896],
  [14,1042,548,1156,1064,584,1344,896],
  [259,530,1090,1036,1072,800,704,1408],
  [262,1034,532,1092,1072,800,704,1408],
  [262,546,1154,1060,580,1048,1344,896]]

private def b7_8 : Pages := [r7_8p0,r7_8p1,r7_8p2,r7_8p3]
private def r7_8 := r7_8p0 ++ (r7_8p1 ++ (r7_8p2 ++ (r7_8p3)))

private def r7_9p0 : List (List ℕ) := [
  [7,25,1057,1034,532,1104,672,832,1408],
  [7,25,545,1034,1044,592,1184,1344,896],
  [7,25,1057,522,1044,1160,592,1344,896],
  [7,1033,530,1060,56,1168,608,1344,896],
  [7,25,545,1034,1092,1072,656,832,1408],
  [7,25,1057,1034,580,1104,656,800,1408],
  [7,25,1057,1034,580,648,1104,784,1408],
  [7,25,577,1034,1060,648,1104,784,1408],
  [7,1033,1042,580,56,656,1120,800,1408],
  [7,25,545,1034,1092,592,1168,1312,896],
  [7,25,1057,1034,580,560,1168,1344,896],
  [7,25,1057,522,1092,1160,592,1296,896],
  [7,25,1089,522,1060,1160,592,1296,896],
  [7,1033,530,1092,56,1168,608,1312,896],
  [7,25,1057,578,1156,1096,776,656,1296],
  [7,25,577,1058,1156,1096,776,656,1296],
  [7,25,1089,1058,644,584,1288,1168,784],
  [7,1033,578,1156,56,1104,784,672,1312],
  [7,25,545,1034,1092,656,1296,1184,832],
  [7,25,1057,1034,580,656,1296,800,1216],
  [7,25,1057,522,1092,1160,656,1296,832],
  [7,25,1089,522,1060,1160,656,1296,832],
  [7,1033,530,1092,56,1168,672,1312,832],
  [7,25,1057,1034,580,648,1168,784,1344],
  [7,25,577,1034,1060,648,1168,784,1344],
  [7,1033,1042,580,56,656,1184,800,1344],
  [7,521,1042,1092,56,1160,784,672,1312],
  [19,13,1057,522,1044,1160,592,1344,896],
  [1027,37,26,532,1064,1168,608,1344,896],
  [11,21,1089,1030,552,1160,592,1296,896],
  [19,13,1057,522,1092,1160,592,1296,896],
  [19,13,1089,522,1060,1160,592,1296,896]]

private def r7_9p1 : List (List ℕ) := [
  [1027,37,26,532,1096,1168,608,1312,896],
  [11,21,1089,1030,552,1160,656,1296,832],
  [19,13,1057,522,1092,1160,656,1296,832],
  [19,13,1089,522,1060,1160,656,1296,832],
  [1027,37,26,532,1096,1168,672,1312,832],
  [7,25,1057,1034,580,1156,776,656,1296],
  [11,1029,1042,52,584,1160,784,672,1312],
  [11,1041,1090,524,52,1160,784,672,1312],
  [7,25,1057,577,1034,532,1168,1344,896],
  [11,21,577,1030,536,1064,1168,1344,896],
  [19,13,1057,1034,580,536,1168,1344,896],
  [19,13,577,1034,1060,536,1168,1344,896],
  [1027,37,26,1044,584,560,1184,1344,896],
  [7,25,1057,522,532,1092,1160,1296,896],
  [11,1029,530,52,552,1096,1168,1312,896],
  [11,529,1090,1036,52,552,1168,1312,896],
  [11,21,577,1030,1064,648,1104,784,1408],
  [7,25,1057,577,1034,644,1168,784,1344],
  [19,13,1057,1034,580,648,1104,784,1408],
  [19,13,577,1034,1060,648,1104,784,1408],
  [1027,37,26,1044,584,656,1120,800,1408],
  [7,25,1057,642,524,1092,1288,1168,784],
  [7,25,641,1058,524,1092,1288,1168,784],
  [11,1029,642,52,536,1096,1296,1184,800],
  [11,1089,642,1036,52,536,1296,1184,800],
  [11,21,577,1030,1064,648,1168,784,1344],
  [7,25,1057,577,1034,644,1104,784,1408],
  [19,13,1057,1034,580,648,1168,784,1344],
  [19,13,577,1034,1060,648,1168,784,1344],
  [1027,37,26,1044,584,656,1184,800,1344],
  [7,25,1057,522,1092,644,1288,1168,784],
  [7,25,1057,641,522,1092,1288,1168,784]]

private def r7_9p2 : List (List ℕ) := [
  [11,1029,530,52,1096,648,1296,1184,800],
  [11,529,1090,1036,52,648,1296,1184,800],
  [7,25,1057,522,532,1156,1288,1104,896],
  [11,1029,530,52,552,1160,1296,1120,896],
  [7,25,1057,1034,524,1156,592,1296,896],
  [11,1029,1042,52,536,1160,608,1312,896],
  [11,529,1058,52,1092,552,1160,1296,896],
  [11,21,1057,641,1030,584,1288,1168,784],
  [7,25,1057,522,644,1284,1160,1104,784],
  [19,13,1057,641,522,1092,1288,1168,784],
  [11,1029,530,52,648,1288,1168,1120,800],
  [7,25,1057,1034,644,1284,776,592,1168],
  [11,1029,1042,52,648,1288,784,608,1184],
  [11,529,1058,52,1092,648,1288,1168,800],
  [11,21,577,1030,536,1096,1168,1312,896],
  [11,21,1057,578,1156,536,1096,1296,896],
  [11,21,577,1058,1156,536,1096,1296,896],
  [1027,21,42,580,1160,560,1104,1312,896],
  [7,25,1057,642,524,1156,1288,1104,784],
  [7,25,641,1058,524,1156,1288,1104,784],
  [11,1029,642,52,536,1160,1296,1120,800],
  [11,21,577,1030,1096,648,1168,784,1312],
  [11,21,1057,578,1156,1096,776,656,1296],
  [11,21,577,1058,1156,1096,776,656,1296],
  [1027,21,42,580,1160,1104,784,672,1312],
  [11,21,1089,1030,536,1160,1296,672,832],
  [11,21,1057,578,1156,536,1288,1104,896],
  [11,21,1089,1058,644,536,1160,1296,832],
  [1027,21,42,580,1160,560,1296,1120,896],
  [7,25,1057,1034,532,1284,648,1168,832],
  [11,1029,1042,52,552,1288,656,1184,832],
  [11,1041,1090,52,644,552,1160,784,1312]]

private def r7_9p3 : List (List ℕ) := [
  [11,21,1089,1030,584,1160,656,1296,800],
  [11,21,1057,578,1156,648,1288,1104,784],
  [11,21,1089,1058,644,1160,776,592,1296],
  [1027,21,42,580,1160,656,1296,1120,800],
  [11,21,577,1058,1156,536,1288,1104,896],
  [11,21,1089,1058,644,536,1288,1168,832],
  [7,25,641,1034,532,1156,776,1296,1120],
  [11,1041,642,52,1092,552,1160,784,1312],
  [11,21,577,1058,1156,648,1288,1104,784],
  [11,21,1089,1058,644,584,1288,1168,784],
  [7,25,1057,1034,524,1156,656,1296,832],
  [11,1029,1042,52,536,1160,672,1312,832],
  [7,25,1057,642,524,1284,1096,1168,784],
  [11,1029,642,52,536,1288,1104,1184,800],
  [11,1041,642,52,1092,536,1288,1184,800],
  [11,21,1057,641,1030,536,1160,1296,832],
  [7,25,1057,1034,532,1156,648,1296,832],
  [11,1029,1042,52,552,1160,656,1312,832],
  [7,25,1057,642,524,1284,1160,1104,784],
  [11,21,1057,641,1090,772,536,1288,1168],
  [11,1029,642,52,536,1288,1168,1120,800],
  [11,1041,642,52,1092,552,1288,784,1184],
  [7,25,641,1034,524,1284,1168,784,1120],
  [7,25,641,1058,524,1284,1096,1168,784],
  [11,1041,1090,52,644,536,1288,1184,800],
  [7,25,641,1034,532,1284,776,1168,1120],
  [7,25,641,1058,524,1284,1160,1104,784],
  [11,21,1057,641,1090,772,536,1160,1296],
  [11,1041,1090,52,644,552,1288,784,1184],
  [7,25,545,1034,1060,592,1168,1344,896],
  [7,25,1057,1034,548,592,1168,1344,896],
  [7,25,1057,522,1036,592,1168,1344,896]]

private def r7_9p4 : List (List ℕ) := [
  [7,1033,530,1044,56,608,1184,1344,896],
  [7,265,1041,546,1060,584,1160,1344,896],
  [7,265,545,1042,1060,584,1160,1344,896],
  [7,265,1057,1042,548,584,1160,1344,896],
  [7,1033,546,1060,280,592,1168,1344,896],
  [7,521,1034,1060,280,592,1168,1344,896],
  [7,265,545,1282,524,1092,1160,1072,704],
  [11,21,1057,578,1092,536,1160,1296,896],
  [11,21,577,1058,1092,536,1160,1296,896],
  [1027,21,42,580,1096,560,1168,1312,896],
  [7,25,1057,522,532,1156,1096,1296,896],
  [11,1029,530,52,552,1160,1104,1312,896],
  [7,265,545,1282,580,1156,1096,648,1072],
  [11,21,1057,578,1092,648,1288,1168,784],
  [11,21,577,1058,1092,648,1288,1168,784],
  [1027,21,42,580,1096,656,1296,1184,800],
  [7,25,1057,522,644,1284,1096,1168,784],
  [11,1029,530,52,648,1288,1104,1184,800],
  [7,265,1057,1282,524,1092,1160,560,704],
  [11,21,1089,1058,580,536,1160,1296,896],
  [7,25,1057,1034,532,1156,584,1296,896],
  [11,1029,1042,52,552,1160,592,1312,896],
  [7,265,1057,1282,580,1156,1096,648,560],
  [11,21,1089,1058,580,648,1288,1168,784],
  [7,25,1057,1034,644,1284,584,1168,784],
  [11,1029,1042,52,648,1288,592,1184,800],
  [11,529,1042,52,1092,552,1160,1312,896],
  [11,529,1042,52,1092,648,1288,1184,800],
  [7,265,529,1057,1282,524,1092,1160,704],
  [7,265,529,1057,1282,580,1156,1096,648],
  [7,25,1057,530,1092,1160,1296,672,832],
  [7,25,1057,530,1092,1160,1296,800,704]]

private def r7_9p5 : List (List ℕ) := [
  [7,25,545,1042,1156,1096,592,1312,896],
  [7,25,1057,1042,580,1160,656,800,1344],
  [7,25,1089,522,1044,1288,656,1184,832],
  [7,529,1058,1156,56,1096,1296,608,896],
  [7,25,545,1042,1092,1160,784,1312,704],
  [7,25,1057,1042,580,1160,784,672,1344],
  [7,25,1089,522,1044,1160,656,1312,832],
  [7,529,1058,1092,56,1160,1296,800,704],
  [7,25,577,1034,1044,648,784,1184,1344],
  [7,1041,1058,580,56,1160,656,800,1344],
  [7,521,1042,1060,56,1160,656,800,1344],
  [7,25,1089,522,1156,1288,1072,592,896],
  [7,25,1089,522,1156,1288,1072,656,832],
  [7,25,577,1034,1156,776,1072,656,1344],
  [7,25,1089,1034,644,776,1072,592,1408],
  [7,521,1042,1156,56,1288,784,1120,672],
  [7,25,545,1090,1156,1288,1072,592,896],
  [7,25,1057,578,1156,1288,1104,656,800],
  [7,25,1057,578,1156,1288,560,1104,896],
  [7,25,577,1034,1156,776,1104,656,1312],
  [7,25,1089,1034,644,776,592,1168,1312],
  [7,1041,578,1156,56,1288,784,1120,672],
  [7,25,577,1154,1284,1064,648,1104,784],
  [7,25,1089,642,1284,1064,584,1168,784],
  [7,25,1089,642,1284,1064,776,592,1168],
  [7,25,1057,530,1092,1160,1296,608,896],
  [19,13,1089,522,1044,1160,656,1312,832],
  [19,13,1089,1034,1156,776,560,1296,704],
  [37,529,26,1058,1092,1160,1296,800,704],
  [19,13,1089,522,1044,1288,656,1184,832],
  [19,13,1089,1034,1156,648,560,1296,832],
  [37,529,26,1058,1092,1160,1296,608,896]]

private def r7_9p6 : List (List ℕ) := [
  [11,1041,1058,524,52,1160,656,800,1344],
  [11,1041,1058,52,1156,584,1288,656,800],
  [19,13,1089,522,1156,1288,1072,656,832],
  [19,13,1089,522,1156,1288,1072,592,896],
  [7,25,1153,1034,548,1284,776,1104,656],
  [11,1041,1154,524,52,1288,784,1120,672],
  [7,25,545,1042,1092,1160,592,1312,896],
  [7,25,1057,1042,1156,584,656,800,1344],
  [7,25,1057,577,530,1156,1096,1296,896],
  [37,529,26,1058,1156,1096,1296,608,896],
  [11,21,577,1042,1036,648,784,1184,1344],
  [19,13,577,1034,1156,776,1072,656,1344],
  [7,25,1057,577,1042,644,1096,784,1408],
  [21,1057,42,1042,580,1160,656,800,1344],
  [7,25,1057,641,522,1044,1288,784,1216],
  [11,529,1058,1036,52,776,1168,672,1344],
  [11,529,1058,52,1156,1096,648,1296,800],
  [19,13,577,1034,1156,536,1072,1344,896],
  [19,13,1089,1034,644,536,1072,832,1408],
  [7,25,1153,522,532,1060,1288,1104,896],
  [11,529,1154,1036,52,552,1296,1120,896],
  [7,25,641,1034,532,1060,776,1104,1408],
  [11,1041,642,1036,52,552,784,1120,1408],
  [7,521,1042,548,1092,56,1288,784,1184],
  [19,13,577,1034,1156,776,1104,656,1312],
  [19,13,1089,1034,644,776,592,1168,1312],
  [11,21,577,1282,1156,1064,648,1104,784],
  [11,21,1089,642,1284,1064,776,592,1168],
  [7,25,1057,577,642,1284,1096,1168,784],
  [37,1041,26,578,1156,1288,656,1120,800],
  [7,25,641,1282,524,1060,1096,1168,784],
  [7,25,1153,770,524,1060,1096,656,1296]]

private def r7_9p7 : List (List ℕ) := [
  [11,641,1282,1036,52,536,1104,1184,800],
  [7,25,1057,577,530,1092,1160,1296,896],
  [7,25,1089,1034,1156,648,560,1296,832],
  [7,529,1058,1092,56,1160,1296,608,896],
  [19,13,1057,641,522,1044,1288,784,1216],
  [11,529,1058,1036,52,648,1168,800,1344],
  [19,13,1057,641,1034,1156,776,592,1296],
  [11,529,1154,1036,52,776,1296,1120,672],
  [11,1041,1154,1036,52,776,656,608,1312],
  [7,25,1153,1034,524,1092,560,1296,896],
  [11,529,1058,52,1156,552,1096,1296,896],
  [517,25,38,1034,1284,776,560,1104,1184],
  [37,1033,1030,26,532,776,1168,608,1312],
  [7,25,1057,1042,1156,584,560,1344,896],
  [19,13,1089,522,1044,1160,592,1312,896],
  [7,265,545,1034,524,1284,1104,1184,704],
  [21,1057,42,1042,580,1160,560,1344,896],
  [11,529,1058,1036,52,552,1168,1344,896],
  [19,13,577,1034,1156,648,1072,784,1344],
  [19,13,1089,1034,644,584,1072,784,1408],
  [7,25,1153,522,1060,644,1288,1104,784],
  [7,25,1057,641,522,1156,1288,1104,784],
  [11,529,1154,1036,52,648,1296,1120,800],
  [7,25,641,1034,524,1060,1104,784,1408],
  [11,1041,642,1036,52,536,1120,800,1408],
  [7,521,1042,532,1092,56,1288,1184,800],
  [19,13,577,1034,1156,648,1104,784,1312],
  [19,13,1089,1034,644,584,1168,784,1312],
  [11,21,577,1154,1284,1064,648,1104,784],
  [11,21,1089,642,1284,1064,584,1168,784],
  [7,25,1057,577,642,1092,1288,1168,784],
  [37,1041,26,578,1284,1160,656,1120,800]]

private def r7_9p8 : List (List ℕ) := [
  [7,25,641,1034,524,1060,1168,784,1344],
  [11,1041,642,1036,52,536,1184,800,1344],
  [11,1041,642,52,1284,536,1096,1184,800],
  [7,25,1057,1042,580,1160,560,1344,896],
  [7,265,1057,1034,524,1284,592,672,1216],
  [11,21,1089,1042,1036,584,656,800,1408],
  [19,13,1089,1034,644,776,1072,592,1408],
  [7,25,1057,577,1042,1092,648,784,1408],
  [21,1057,42,1042,580,1160,784,672,1344],
  [11,1041,1058,1036,52,536,672,832,1408],
  [11,1041,1058,52,644,536,1096,800,1408],
  [19,13,1089,1034,1156,584,560,1296,896],
  [11,1041,1154,1036,52,536,608,1312,896],
  [7,25,1153,1034,1092,644,776,560,1296],
  [7,25,1057,641,1034,1156,776,592,1296],
  [11,1041,1154,1036,52,648,784,608,1312],
  [7,1033,1042,524,1156,56,784,608,1312],
  [19,13,1089,1034,1156,584,656,1296,800],
  [19,13,1089,1034,1156,648,592,1296,800],
  [19,13,1089,642,1284,1064,584,1168,784],
  [19,13,1089,642,1284,1064,776,592,1168],
  [7,25,1057,577,1090,1284,648,1168,784],
  [35,1041,578,28,1156,1288,656,1120,800],
  [7,25,1153,1034,524,1060,656,1296,832],
  [11,1041,1154,1036,52,536,672,1312,832],
  [11,1041,1282,52,644,536,1096,1184,800],
  [7,25,1089,522,1044,1160,592,1312,896],
  [7,25,1089,1034,1156,584,560,1296,896],
  [7,25,1153,522,1060,772,1288,1104,656],
  [19,13,1057,641,522,1156,1288,1104,784],
  [7,25,1153,1034,1092,772,648,560,1296],
  [11,529,1058,52,1156,1096,776,1296,672]]

private def r7_9p9 : List (List ℕ) := [
  [517,41,22,1034,1284,536,1104,1184,800],
  [21,1033,1030,42,524,592,1296,1184,800],
  [7,25,1057,1042,1156,584,784,672,1344],
  [19,13,1089,522,1156,1288,1072,784,704],
  [7,25,1057,577,530,1156,1288,1104,896],
  [7,25,1057,577,1042,644,1288,784,1216],
  [7,25,1057,641,522,1044,1160,784,1344],
  [19,13,577,1034,1156,536,1104,1312,896],
  [19,13,1089,1034,644,536,1168,1312,832],
  [11,21,577,1154,1284,536,1064,1104,896],
  [11,21,1089,642,1284,536,1064,1168,832],
  [37,1041,26,578,1156,1288,560,1120,896],
  [7,25,641,1034,532,1060,776,1168,1344],
  [11,1041,642,1036,52,552,784,1184,1344],
  [11,1041,642,52,1284,552,1096,784,1184],
  [7,25,1057,641,522,1284,1160,1104,784],
  [7,25,641,1282,524,1060,1160,1104,784],
  [7,25,1153,770,524,1060,1288,1104,656],
  [11,641,1282,1036,52,536,1168,1120,800],
  [7,25,1089,522,1156,1288,1072,784,704],
  [7,25,1089,1034,1156,776,560,1296,704],
  [19,13,1057,641,522,1044,1160,784,1344],
  [19,13,1057,641,1034,1284,776,592,1168],
  [19,13,1057,641,522,1284,1160,1104,784],
  [7,25,577,1034,1156,648,1072,784,1344],
  [7,25,1057,577,1042,1284,648,784,1216],
  [7,1041,1058,1156,56,584,656,800,1344],
  [11,1041,1154,524,52,1288,656,1120,800],
  [19,13,1057,641,1034,772,536,1104,1408],
  [7,25,1057,769,522,532,1092,1288,1168],
  [7,25,641,1034,532,1156,776,1072,1344],
  [7,25,641,1034,524,1156,1072,784,1344]]

private def r7_9p10 : List (List ℕ) := [
  [19,13,1057,641,1034,772,536,1296,1216],
  [11,1041,1058,52,644,536,1160,800,1344],
  [7,25,641,1282,524,1156,1064,1104,784],
  [11,21,1057,641,770,1156,536,1096,1296],
  [11,1041,1282,52,644,552,1160,784,1120],
  [11,1041,1282,52,644,536,1160,1120,800],
  [7,25,769,522,1058,532,1092,1160,1296],
  [1029,41,22,770,524,1096,560,1168,1312],
  [1029,41,22,770,548,536,1096,1168,1312],
  [7,25,1057,641,1034,1284,776,592,1168],
  [7,521,1042,1156,56,1288,656,1120,800],
  [7,1033,1042,1156,56,648,784,608,1312],
  [7,25,1057,769,1034,524,1156,592,1296],
  [7,25,1089,1034,1044,584,656,800,1408],
  [7,25,1089,1034,644,584,1072,784,1408],
  [7,265,1041,577,1034,524,1284,672,1216],
  [7,25,1153,1034,532,1284,648,1072,832],
  [7,25,1153,1034,524,1284,1072,656,832],
  [19,13,1057,641,1034,1156,536,1296,832],
  [11,1041,1058,52,1156,536,1288,672,832],
  [7,25,1153,770,524,1284,1064,1104,656],
  [19,13,1057,641,770,1156,536,1096,1296],
  [11,1041,642,52,1284,552,1160,784,1120],
  [11,1041,642,52,1284,536,1160,1120,800],
  [21,1033,1030,42,524,560,1104,1312,896],
  [21,1033,1030,42,548,536,1104,1312,896],
  [1029,25,38,770,524,1096,560,1168,1312],
  [7,25,1153,1034,548,1284,648,1104,784],
  [7,25,1057,1154,1284,584,1104,656,800],
  [19,13,1089,642,1284,536,1064,1168,832],
  [259,13,529,1090,1060,1048,552,704,1408],
  [259,13,1041,1090,548,536,1064,704,1408]]

private def r7_9p11 : List (List ℕ) := [
  [19,1033,546,268,1092,536,1072,704,1408],
  [7,25,1057,578,1284,1160,1104,656,800],
  [19,13,1089,1034,1156,536,1296,800,704],
  [7,25,577,1034,1156,648,1104,784,1312],
  [7,1041,1154,1284,56,584,656,1120,800],
  [11,1041,1282,52,644,552,1096,784,1184],
  [7,25,1089,1034,1156,648,592,1296,800],
  [7,1041,578,1156,56,1288,656,1120,800],
  [11,1041,1154,1036,52,552,656,1312,832],
  [7,25,1089,1034,644,584,1168,784,1312],
  [7,25,1089,1034,1156,584,656,1296,800],
  [7,25,1153,1034,532,1060,648,1296,832],
  [7,137,1034,524,1156,560,1104,1312,832],
  [19,13,1034,1060,552,592,1168,1344,896],
  [11,22,1058,1036,552,592,1168,1344,896],
  [7,25,1034,524,1060,592,1168,1344,896],
  [11,1042,1036,52,536,608,1184,1344,896],
  [7,265,1058,1044,548,584,1160,1344,896],
  [7,266,1058,1044,548,584,1160,1344,896],
  [7,266,1042,546,1060,584,1160,1344,896],
  [11,1058,1036,276,552,592,1168,1344,896],
  [7,1034,524,1060,280,592,1168,1344,896],
  [7,265,1042,524,1092,1160,560,1312,704],
  [11,22,1058,1092,536,1160,1296,608,896],
  [7,25,1034,532,1156,584,1296,1120,896],
  [11,1042,52,1092,552,1160,592,1312,896],
  [7,25,1090,524,1156,1288,1072,592,896],
  [7,26,1090,524,1156,1288,1072,592,896],
  [7,265,1042,580,1156,1096,648,560,1312],
  [11,22,1058,1092,648,1288,1168,784,608],
  [7,25,1034,580,1156,776,1104,656,1312],
  [11,1042,52,1092,648,1288,592,1184,800]]

private def r7_9p12 : List (List ℕ) := [
  [7,25,1090,644,1284,1064,584,1168,784],
  [7,26,1090,644,1284,1064,584,1168,784],
  [7,25,1034,1060,552,592,1168,1344,896],
  [11,22,1058,578,1092,536,1160,1296,896],
  [25,38,1034,1092,584,560,1168,1312,896],
  [7,265,1042,770,524,1092,1160,1312,704],
  [13,1030,50,532,552,1160,1104,1312,896],
  [11,22,1058,578,1092,648,1288,1168,784],
  [25,38,1034,1092,584,656,1296,1184,800],
  [7,265,1042,770,580,1156,1096,648,1312],
  [13,1030,50,532,648,1288,1104,1184,800],
  [7,26,1058,1036,552,592,1168,1344,896],
  [14,50,1090,1044,552,1160,592,1312,896],
  [22,1034,524,1284,296,560,1104,1184,704],
  [14,50,1090,1044,648,1288,592,1184,800],
  [22,1034,524,1284,296,592,1168,1120,672],
  [131,261,1034,548,1092,536,1168,1312,832],
  [7,266,1042,1060,584,1160,560,1344,896],
  [7,1034,1060,280,552,592,1168,1344,896],
  [7,25,1057,530,1044,1096,672,832,1408],
  [7,25,545,1042,1060,1096,656,832,1408],
  [7,25,1057,1042,548,1096,656,832,1408],
  [7,529,1042,1060,56,1096,672,832,1408],
  [7,25,1089,522,1036,1072,656,832,1408],
  [7,25,577,1034,1092,648,1072,784,1408],
  [7,25,1089,1034,580,648,1072,784,1408],
  [7,521,1034,1044,56,656,1120,800,1408],
  [7,25,545,1058,1092,1160,592,1296,896],
  [7,25,1057,546,1092,1160,592,1296,896],
  [7,25,1057,578,1092,1160,560,1296,896],
  [7,25,1089,522,1036,592,1168,1312,896],
  [7,529,1042,1092,56,1160,608,1312,896]]

private def r7_9p13 : List (List ℕ) := [
  [7,25,577,1090,1156,1064,776,656,1296],
  [7,25,1089,578,1156,1064,776,656,1296],
  [7,25,1089,642,1156,1064,776,592,1296],
  [7,521,1034,1156,56,1104,784,672,1312],
  [7,25,545,1058,1156,1096,592,1296,896],
  [7,25,1057,546,1156,1096,592,1296,896],
  [7,25,1057,578,1092,1160,656,1296,800],
  [7,25,1089,522,1036,656,1296,1184,832],
  [7,529,1042,1156,56,1096,608,1312,896],
  [7,25,577,1034,1092,648,1168,784,1312],
  [7,25,1089,1034,580,648,1168,784,1312],
  [7,1041,578,1092,56,1160,784,672,1312],
  [7,521,1034,1044,56,656,1184,800,1344],
  [7,25,545,1042,1092,1064,656,832,1408],
  [7,25,1057,1042,1092,552,656,832,1408],
  [7,25,1057,577,530,1044,1160,1344,896],
  [35,529,1042,28,1060,1096,672,832,1408],
  [19,13,577,1034,1092,536,1168,1312,896],
  [19,13,1089,1034,580,536,1168,1312,896],
  [11,21,577,1090,1156,536,1064,1296,896],
  [11,21,1089,578,1156,536,1064,1296,896],
  [37,1041,26,578,1156,1096,560,1312,896],
  [11,529,1042,1036,52,552,1184,1344,896],
  [11,529,1042,52,1156,552,1096,1312,896],
  [19,13,577,1034,1092,648,1072,784,1408],
  [19,13,1089,1034,580,648,1072,784,1408],
  [7,25,1057,641,522,1036,1104,784,1408],
  [11,529,1042,1036,52,648,1120,800,1408],
  [7,25,641,1154,524,1060,1288,1104,784],
  [7,25,1153,642,524,1060,1288,1104,784],
  [11,641,1154,1036,52,536,1296,1120,800],
  [7,521,1034,532,1092,56,1296,1184,800]]

private def r7_9p14 : List (List ℕ) := [
  [19,13,577,1034,1092,648,1168,784,1312],
  [19,13,1089,1034,580,648,1168,784,1312],
  [11,21,577,1090,1156,1064,776,656,1296],
  [11,21,1089,578,1156,1064,776,656,1296],
  [7,25,1057,577,642,1156,1288,1104,784],
  [37,1041,26,578,1156,1096,784,672,1312],
  [7,25,1057,641,522,1036,1168,784,1344],
  [11,529,1042,1036,52,648,1184,800,1344],
  [11,529,1042,52,1156,1096,776,672,1312],
  [7,25,1057,1042,1092,584,656,800,1408],
  [19,13,1089,522,1044,1064,656,832,1408],
  [7,265,545,1034,580,1284,648,1072,1216],
  [7,25,1057,577,1042,644,1160,784,1344],
  [21,1057,42,1042,580,1096,656,800,1408],
  [7,25,1057,641,522,1044,1096,784,1408],
  [11,529,1058,1036,52,648,1104,800,1408],
  [19,13,577,1034,1156,536,1296,1120,896],
  [19,13,1089,1034,644,536,1296,1184,832],
  [11,21,577,1154,1092,536,1064,1296,896],
  [11,21,1089,642,1156,536,1064,1296,832],
  [37,1041,26,578,1092,1160,560,1312,896],
  [7,25,1153,522,532,1060,1096,1296,896],
  [11,529,1154,1036,52,552,1104,1312,896],
  [7,25,641,1034,532,1060,776,1296,1216],
  [11,1041,642,1036,52,552,784,1312,1216],
  [11,1041,642,52,1156,552,1096,784,1312],
  [7,521,1042,548,1092,56,1160,784,1312],
  [19,13,577,1034,1156,776,656,1296,1120],
  [19,13,1089,1034,644,776,592,1296,1184],
  [11,21,577,1154,1092,1064,776,656,1296],
  [11,21,1089,642,1156,1064,776,592,1296],
  [7,25,1057,577,642,1284,1160,1104,784]]

private def r7_9p15 : List (List ℕ) := [
  [37,1041,26,578,1092,1160,784,672,1312],
  [7,25,1153,522,1060,772,1096,656,1296],
  [7,25,1057,641,522,1284,1096,1168,784],
  [11,529,1154,1036,52,776,1104,672,1312],
  [7,25,1057,1042,580,1096,656,800,1408],
  [11,21,1089,1042,1036,552,656,832,1408],
  [7,265,1057,1034,580,1284,648,560,1216],
  [7,25,1057,577,1042,1156,648,784,1344],
  [7,25,1057,641,1034,1044,584,784,1408],
  [11,1041,1058,1036,52,648,592,800,1408],
  [19,13,1089,1034,1156,536,1296,608,896],
  [19,13,1089,1034,1156,536,1296,672,832],
  [19,13,1089,578,1156,536,1064,1296,896],
  [19,13,1089,642,1156,536,1064,1296,832],
  [35,1041,578,28,1092,1160,560,1312,896],
  [7,25,1153,1034,532,1092,552,1296,896],
  [11,1041,1154,1036,52,552,592,1312,896],
  [7,25,1153,1034,532,1060,776,1296,704],
  [11,1041,1154,1036,52,552,784,1312,704],
  [11,1041,1154,52,644,552,1096,784,1312],
  [7,1033,1042,548,1156,56,584,784,1312],
  [19,13,1089,1034,1156,776,656,1296,608],
  [19,13,1089,1034,1156,776,592,1296,672],
  [19,13,1089,578,1156,1064,776,656,1296],
  [19,13,1089,642,1156,1064,776,592,1296],
  [7,25,1057,577,1154,1284,648,1104,784],
  [35,1041,578,28,1092,1160,784,672,1312],
  [7,25,1153,1034,1092,772,552,656,1296],
  [7,25,1057,641,1034,1284,584,1168,784],
  [11,1041,1154,1036,52,776,592,672,1312],
  [7,25,1089,522,1044,1064,656,832,1408],
  [7,25,1089,1034,1044,552,656,832,1408]]

private def r7_9p16 : List (List ℕ) := [
  [19,13,1057,641,522,1044,1096,784,1408],
  [11,21,1057,641,1042,1036,584,784,1408],
  [7,265,529,1057,1034,580,1284,648,1216],
  [7,25,1153,522,532,1284,1064,1104,896],
  [7,25,1153,1034,532,1284,552,1104,896],
  [11,529,1042,52,1156,552,1288,1120,896],
  [7,25,1153,1034,524,1284,560,1104,896],
  [19,13,545,1089,1034,1156,536,1296,896],
  [11,529,1058,52,1156,552,1288,1104,896],
  [11,1041,1058,52,1156,536,1288,608,896],
  [7,25,545,1089,1034,532,1156,776,1296],
  [517,41,22,1034,1092,776,560,1168,1312],
  [21,1033,1030,42,580,776,560,1168,1312],
  [37,1033,1030,26,532,776,1296,608,1184],
  [7,25,1153,522,644,1284,1064,1104,784],
  [19,13,1057,641,522,1284,1096,1168,784],
  [7,25,1153,1034,644,1284,552,1104,784],
  [19,13,1057,641,1034,1284,584,1168,784],
  [11,529,1042,52,1156,648,1288,1120,800],
  [7,25,1153,1034,644,1284,776,560,1104],
  [19,13,545,1089,1034,1156,776,656,1296],
  [11,529,1058,52,1156,648,1288,1104,800],
  [11,1041,1058,52,1156,648,1288,592,800],
  [259,13,545,1030,580,648,1288,1072,1216],
  [259,1033,1058,28,548,584,656,1296,1216],
  [261,1033,518,26,1060,584,656,1296,1216],
  [7,25,641,1034,524,1284,1072,784,1216],
  [7,25,641,1034,532,1284,776,1072,1216],
  [11,1041,1058,52,644,536,1288,800,1216],
  [7,25,641,1154,524,1284,1064,1104,784],
  [11,1041,1154,52,644,536,1288,1120,800],
  [11,1041,1154,52,644,552,1288,784,1120]]

private def r7_9p17 : List (List ℕ) := [
  [517,41,22,1034,1092,536,1296,1184,800],
  [517,25,38,1034,1092,776,560,1168,1312],
  [19,13,1057,641,1034,772,536,1168,1344],
  [11,21,1057,641,770,1284,536,1096,1168],
  [7,25,1057,769,522,532,1092,1160,1296],
  [259,13,1057,1030,580,648,1288,560,1216],
  [259,1033,546,28,1060,584,656,1296,1216],
  [261,1033,1030,26,548,584,656,1296,1216],
  [7,25,1153,1034,524,1284,1072,784,704],
  [7,25,1153,1034,532,1284,776,1072,704],
  [11,1041,1058,52,1156,536,1288,800,704],
  [7,25,1153,642,524,1284,1064,1104,784],
  [11,1041,642,52,1156,536,1288,1120,800],
  [11,1041,642,52,1156,552,1288,784,1120],
  [37,1033,1030,26,532,584,1296,1184,800],
  [37,1033,1030,26,580,776,560,1168,1312],
  [19,13,1057,641,1034,1284,536,1168,832],
  [19,13,1057,641,770,1284,536,1096,1168],
  [7,25,1057,769,1034,532,1156,584,1296],
  [259,13,529,1057,1030,580,648,1288,1216],
  [259,517,1034,28,1060,584,656,1296,1216],
  [259,1029,1034,28,548,584,656,1296,1216],
  [7,521,1034,532,1284,56,1104,1184,800],
  [7,25,545,1089,1034,524,1284,1168,784],
  [7,521,1042,532,1284,56,1096,1184,800],
  [7,1033,1042,524,1284,56,592,1184,800],
  [7,25,545,1089,1034,532,1284,776,1168],
  [7,521,1042,548,1284,56,1096,784,1184],
  [7,1033,1042,548,1284,56,584,784,1184],
  [7,1033,1042,524,1284,56,784,608,1184],
  [7,25,1057,769,522,532,1284,1096,1168],
  [7,25,1057,769,1034,532,1284,584,1168]]

private def r7_9p18 : List (List ℕ) := [
  [7,25,1057,769,1034,524,1284,592,1168],
  [7,25,545,1090,1156,1064,592,1296,896],
  [7,25,1057,1090,1156,552,592,1296,896],
  [35,529,1042,28,1092,1160,608,1312,896],
  [7,25,1057,1090,1156,584,560,1296,896],
  [19,13,1089,522,1156,1064,592,1296,896],
  [7,25,1057,578,1156,1096,560,1296,896],
  [19,13,1089,1034,1156,552,592,1296,896],
  [7,25,1089,522,1156,1064,592,1296,896],
  [7,25,1089,1034,1156,552,592,1296,896],
  [7,25,577,1034,1156,776,656,1296,1120],
  [7,1041,1090,1156,56,584,784,672,1312],
  [11,1041,1154,524,52,1096,784,672,1312],
  [7,25,1089,1034,1156,776,656,1296,608],
  [7,1041,578,1156,56,1096,784,672,1312],
  [11,1041,1154,1036,52,584,784,672,1312],
  [7,25,1089,1034,644,776,592,1296,1184],
  [7,25,1089,1034,1156,776,592,1296,672],
  [7,25,1153,1034,548,1092,776,656,1296],
  [7,25,545,1089,1034,1156,776,656,1296],
  [7,521,1042,1156,56,1096,784,672,1312],
  [7,1033,1042,1156,56,584,784,672,1312],
  [7,25,1057,1090,1156,584,656,1296,800],
  [19,13,1089,522,1156,1064,656,1296,832],
  [7,25,1057,578,1156,1096,656,1296,800],
  [19,13,1089,1034,1156,552,656,1296,832],
  [7,25,1089,522,1156,1064,656,1296,832],
  [7,25,1089,1034,1156,552,656,1296,832],
  [7,265,1034,532,1284,552,1104,1184,704],
  [19,13,1034,1060,536,1104,672,832,1408],
  [11,22,1058,1036,536,1104,672,832,1408],
  [7,25,1034,532,1060,584,1168,1344,896]]

private def r7_9p19 : List (List ℕ) := [
  [11,1042,1036,52,552,592,1184,1344,896],
  [19,13,1034,1060,584,560,1168,1344,896],
  [11,22,1058,1036,584,560,1168,1344,896],
  [7,25,1090,524,1060,1160,592,1296,896],
  [7,26,1090,524,1060,1160,592,1296,896],
  [11,1090,1036,52,536,1168,608,1312,896],
  [19,13,1034,1060,584,1104,656,800,1408],
  [11,22,1058,1036,584,1104,656,800,1408],
  [7,25,1034,1060,580,648,1104,784,1408],
  [7,26,1058,578,1036,648,1104,784,1408],
  [11,1042,1036,52,584,656,1120,800,1408],
  [7,25,1090,1060,644,584,1288,1168,784],
  [7,26,1090,1060,644,584,1288,1168,784],
  [7,26,1058,578,1156,1096,776,656,1296],
  [11,1090,1036,52,648,592,1296,1184,800],
  [19,13,1034,1060,584,656,1296,800,1216],
  [11,22,1058,1036,584,656,1296,800,1216],
  [7,25,1034,1060,644,584,1104,784,1408],
  [7,26,1058,578,1036,648,1168,784,1344],
  [11,1042,1036,52,648,592,1120,800,1408],
  [7,25,1090,524,1060,1160,656,1296,832],
  [7,26,1090,524,1060,1160,656,1296,832],
  [11,1090,1036,52,536,1168,672,1312,832],
  [7,1034,532,1092,56,648,1296,1184,800],
  [259,13,1030,532,552,1288,1104,1184,704],
  [7,25,1034,524,1156,1072,592,1344,896],
  [7,25,1034,532,1156,584,1072,1344,896],
  [25,38,1034,1044,552,592,1184,1344,896],
  [11,22,1058,578,1036,536,1168,1344,896],
  [259,13,518,1042,1092,1160,776,1312,704],
  [13,1030,50,532,552,1096,1168,1312,896],
  [7,25,1034,1092,644,584,1072,784,1408]]

private def r7_9p20 : List (List ℕ) := [
  [7,25,1034,1092,644,776,1072,592,1408],
  [11,22,1058,578,1036,648,1104,784,1408],
  [25,38,1034,1044,584,656,1120,800,1408],
  [11,21,518,1058,1156,1096,776,656,1296],
  [7,26,1058,642,524,1092,1288,1168,784],
  [13,1030,50,644,536,1096,1296,1184,800],
  [13,1030,50,532,1096,648,1296,1184,800],
  [11,22,1058,578,1036,648,1168,784,1344],
  [11,21,1058,1092,552,1160,656,1296,832],
  [11,22,1058,1092,552,1160,656,1296,832],
  [7,25,1034,524,1092,592,1168,1312,896],
  [11,1042,52,1092,536,1160,672,1312,832],
  [7,25,1090,580,1156,1064,776,656,1296],
  [7,26,1090,580,1156,1064,776,656,1296],
  [7,1034,524,1156,56,1104,784,672,1312],
  [7,265,1042,532,1092,552,1160,1312,704],
  [11,22,1058,1092,552,1160,592,1296,896],
  [7,25,1034,524,1156,592,1296,1120,896],
  [11,1042,52,1092,536,1160,608,1312,896],
  [7,25,1034,1060,584,560,1168,1344,896],
  [7,25,1090,524,1156,1064,592,1296,896],
  [25,38,1034,1092,552,592,1168,1312,896],
  [7,265,522,1042,1092,772,1160,1312,704],
  [13,1030,50,548,536,1160,1104,1312,896],
  [7,25,1034,580,1156,648,1104,784,1312],
  [7,25,1090,644,1284,1064,776,592,1168],
  [11,22,1058,578,1156,648,1288,1104,784],
  [25,38,1034,1092,648,592,1296,1184,800],
  [19,13,518,1058,1156,1096,776,656,1296],
  [7,26,1058,642,524,1284,1096,1168,784],
  [13,1030,50,644,536,1288,1104,1184,800],
  [7,26,1058,1036,584,560,1168,1344,896]]

private def r7_9p21 : List (List ℕ) := [
  [7,26,1090,524,1156,1064,592,1296,896],
  [14,50,1090,1044,536,1160,608,1312,896],
  [22,1034,548,1284,536,296,1104,1184,704],
  [7,26,1090,644,1284,1064,776,592,1168],
  [11,22,1058,578,1156,1096,776,656,1296],
  [11,1042,52,1092,648,1288,784,608,1184],
  [14,50,1090,1044,648,1288,784,608,1184],
  [13,1030,50,532,648,1288,1168,1120,800],
  [14,50,1090,642,1044,536,1288,1184,800],
  [74,1042,1036,52,552,656,1312,1216,832],
  [7,265,1042,548,1092,536,1160,1312,704],
  [11,22,1058,1092,584,1160,560,1296,896],
  [19,13,1058,1092,552,1160,656,1296,832],
  [11,22,1058,1092,584,1160,656,1296,800],
  [7,25,1034,1092,772,648,592,1168,1312],
  [11,1042,52,1092,584,1160,784,672,1312],
  [7,25,1090,524,1156,1064,656,1296,832],
  [7,26,1090,524,1156,1064,656,1296,832],
  [7,1034,532,1156,56,776,1104,672,1312],
  [259,13,1042,532,1092,552,1160,1312,704],
  [7,26,1058,1092,552,1160,592,1296,896],
  [7,265,1042,524,1092,1160,592,672,1312],
  [11,22,1058,1092,536,1160,1296,672,832],
  [7,25,1034,532,1092,584,1168,1312,896],
  [11,1042,52,1092,552,1160,656,1312,832],
  [7,25,1090,524,1284,1160,1072,656,832],
  [7,26,1090,524,1284,1160,1072,656,832],
  [7,1034,532,1156,56,648,1296,1120,800],
  [11,22,1058,1092,648,1288,592,1168,800],
  [7,25,1034,1060,584,1104,656,800,1408],
  [7,25,1034,532,1156,584,1104,1312,896],
  [11,22,1058,578,1156,536,1096,1296,896]]

private def r7_9p22 : List (List ℕ) := [
  [25,38,1034,1092,648,560,1168,1312,832],
  [7,265,1090,770,1044,580,1064,648,1408],
  [7,26,1058,642,524,1156,1288,1104,784],
  [13,1030,50,644,536,1160,1296,1120,800],
  [25,38,1034,1092,648,1168,784,608,1312],
  [7,25,1034,1060,584,656,1296,800,1216],
  [25,38,1034,1092,552,656,1296,1184,832],
  [7,25,1090,524,1156,1288,1072,656,832],
  [11,22,1058,578,1156,536,1288,1104,896],
  [25,38,1034,1092,648,560,1296,1184,832],
  [7,265,1090,770,1044,644,1064,584,1408],
  [7,26,1058,642,524,1284,1160,1104,784],
  [13,1030,50,644,536,1288,1168,1120,800],
  [7,26,1058,1036,584,656,1296,800,1216],
  [14,50,1090,1044,536,1160,672,1312,832],
  [7,26,1090,524,1156,1288,1072,656,832],
  [14,50,1090,1044,552,1160,656,1312,832],
  [14,50,1090,642,1044,552,1288,784,1184],
  [22,1034,580,1284,296,648,560,1168,1120],
  [7,1034,1044,56,584,656,1120,800,1408],
  [14,1042,1060,536,1160,112,800,704,1344],
  [7,1034,532,1156,56,776,1296,1120,672],
  [14,50,1090,642,1044,552,1160,784,1312],
  [14,1042,1060,584,1160,112,656,800,1344],
  [7,25,1058,1092,552,1160,656,1296,832],
  [7,26,1058,1092,584,1160,656,1296,800],
  [7,1034,1092,56,648,592,1296,1184,800],
  [7,265,1042,524,1092,1160,656,608,1312],
  [11,22,1058,1092,536,1160,1296,800,704],
  [11,1042,52,1092,552,1288,656,1184,832],
  [11,22,1058,1092,648,1288,560,1168,832],
  [7,26,1058,1036,584,1104,656,800,1408]]

private def r7_9p23 : List (List ℕ) := [
  [14,50,1090,1044,552,1288,656,1184,832],
  [22,1034,580,1284,296,648,560,1104,1184],
  [14,50,1090,1044,584,1160,784,672,1312],
  [7,26,1058,1092,552,1160,656,1296,832],
  [7,265,1282,524,1044,1064,592,672,1216],
  [11,21,1030,552,1160,1072,592,1344,896],
  [7,25,1058,524,1092,1160,592,1296,896],
  [7,26,1058,524,1092,1160,592,1296,896],
  [11,1030,52,536,1096,1168,608,1312,896],
  [7,25,1058,580,1156,1096,776,656,1296],
  [7,26,1058,580,1156,1096,776,656,1296],
  [11,1030,52,584,1160,1104,784,672,1312],
  [7,265,1282,532,1092,552,1160,1072,704],
  [7,25,1058,524,1156,1096,592,1296,896],
  [7,26,1058,524,1156,1096,592,1296,896],
  [11,1030,52,536,1160,1104,608,1312,896]]

private def b7_9 : Pages := [r7_9p0,r7_9p1,r7_9p2,r7_9p3,r7_9p4,r7_9p5,r7_9p6,r7_9p7,r7_9p8,r7_9p9,r7_9p10,r7_9p11,r7_9p12,r7_9p13,r7_9p14,r7_9p15,r7_9p16,r7_9p17,r7_9p18,r7_9p19,r7_9p20,r7_9p21,r7_9p22,r7_9p23]
private def r7_9 := r7_9p0 ++ (r7_9p1 ++ (r7_9p2 ++ (r7_9p3 ++ (r7_9p4 ++ (r7_9p5 ++ (r7_9p6 ++ (r7_9p7 ++ (r7_9p8 ++ (r7_9p9 ++ (r7_9p10 ++ (r7_9p11 ++ (r7_9p12 ++ (r7_9p13 ++ (r7_9p14 ++ (r7_9p15 ++ (r7_9p16 ++ (r7_9p17 ++ (r7_9p18 ++ (r7_9p19 ++ (r7_9p20 ++ (r7_9p21 ++ (r7_9p22 ++ (r7_9p23)))))))))))))))))))))))

private def r7_10p0 : List (List ℕ) := [
  [11,37,529,22,1090,1036,1168,608,1312,896],
  [11,37,529,22,1090,1036,1168,672,1312,832],
  [7,25,545,1034,98,1044,592,1184,1344,896],
  [19,13,545,1030,98,1048,592,1184,1344,896],
  [7,25,97,641,1034,1044,560,1312,1216,832],
  [7,25,641,1034,98,1044,560,1312,1216,832],
  [19,13,641,1030,98,1048,560,1312,1216,832],
  [7,25,545,1034,98,1044,656,1312,1216,832],
  [19,13,545,1030,98,1048,656,1312,1216,832],
  [7,25,545,1034,98,1092,592,1168,1312,896],
  [7,25,545,1034,98,1092,656,1296,1184,832],
  [19,13,545,1030,98,1096,592,1168,1312,896],
  [19,13,545,1030,98,1096,656,1296,1184,832],
  [11,21,577,38,1154,1036,560,1104,1312,896],
  [7,25,97,641,1034,1060,592,1168,800,1344],
  [7,25,641,1034,98,1060,592,1168,800,1344],
  [19,13,641,1030,98,1064,592,1168,800,1344],
  [11,21,577,38,1154,1036,1104,784,672,1312],
  [11,21,577,38,1154,1036,560,1296,1120,896],
  [11,21,577,38,1154,1036,656,1296,1120,800],
  [7,25,641,1034,98,1060,560,1296,1216,832],
  [7,25,641,1034,98,1060,592,1296,800,1216],
  [7,25,97,641,1034,1060,560,1296,1216,832],
  [7,25,97,641,1034,1060,592,1296,800,1216],
  [19,13,641,1030,98,1064,560,1296,1216,832],
  [19,13,641,1030,98,1064,592,1296,800,1216],
  [19,1029,41,70,546,1048,592,1184,1344,896],
  [19,1029,41,70,546,1048,656,1312,1216,832],
  [19,1029,41,70,546,1096,592,1168,1312,896],
  [19,1029,41,70,546,1096,656,1296,1184,832],
  [19,13,545,38,1034,1092,644,1168,784,1312],
  [19,37,73,641,1030,1048,560,1312,1216,832]]

private def r7_10p1 : List (List ℕ) := [
  [19,1029,73,38,642,1048,560,1312,1216,832],
  [19,1029,73,38,642,1064,560,1296,1216,832],
  [19,1029,41,70,642,1048,560,1312,1216,832],
  [19,69,41,641,1030,1048,560,1312,1216,832],
  [19,1029,73,38,642,1064,1168,784,608,1344],
  [19,13,641,38,1034,1092,772,560,1168,1312],
  [19,37,73,641,1030,1048,784,608,1184,1344],
  [19,1029,41,70,642,1048,784,608,1312,1216],
  [19,1029,73,38,642,1064,592,1168,800,1344],
  [19,13,641,38,1034,1092,772,560,1296,1184],
  [19,1029,41,70,642,1048,784,608,1184,1344],
  [19,37,73,641,1030,1048,784,608,1312,1216],
  [19,1029,73,38,642,1064,592,1296,800,1216],
  [11,21,577,38,1090,1036,560,1168,1312,896],
  [7,25,545,1034,98,1060,592,1168,1344,896],
  [19,13,545,1030,98,1064,592,1168,1344,896],
  [11,21,577,38,1090,1036,656,1296,1184,800],
  [7,25,545,1034,98,1060,656,1296,1216,832],
  [19,13,545,1030,98,1064,656,1296,1216,832],
  [11,37,529,22,1090,1156,1064,1296,800,704],
  [7,25,1153,530,98,1060,1096,1296,800,704],
  [11,37,529,22,1154,1092,1064,1296,608,896],
  [7,25,545,98,1154,1044,1096,592,1312,896],
  [19,13,545,98,1154,1044,1096,656,1312,832],
  [7,25,97,641,1042,1092,1064,560,832,1408],
  [7,25,545,1042,1156,1096,592,224,1312,896],
  [11,21,577,38,1154,1284,1048,784,1120,672],
  [7,25,97,641,1042,1284,1064,560,1216,832],
  [7,25,641,98,1282,1044,1064,560,1216,832],
  [11,37,577,22,1154,1284,1048,784,1120,672],
  [7,25,1281,98,642,1044,1064,560,1216,832],
  [19,13,545,98,1154,1044,1096,784,1312,704]]

private def r7_10p2 : List (List ℕ) := [
  [7,49,577,1058,1156,1048,200,656,800,1344],
  [7,25,545,98,1154,1044,1096,784,1312,704],
  [11,21,577,38,1154,1284,1048,560,1120,896],
  [7,25,97,641,1042,1060,1288,592,800,1216],
  [19,13,641,98,1282,1044,1064,592,800,1216],
  [7,25,97,641,1042,1284,1064,592,800,1216],
  [7,25,641,98,1282,1044,1064,592,800,1216],
  [11,37,577,22,1154,1284,1048,560,1120,896],
  [7,25,1281,98,642,1044,1064,592,800,1216],
  [7,25,97,641,1058,1092,1288,560,1168,832],
  [7,25,97,769,1034,1044,552,592,1184,1344],
  [19,13,641,98,1282,1060,1096,560,1168,832],
  [7,49,769,1090,1156,1048,200,592,672,1312],
  [11,37,529,22,1154,1092,644,1064,1296,800],
  [11,21,641,38,1282,1092,772,1048,560,1184],
  [7,25,97,641,1058,1284,1096,560,1168,832],
  [7,25,1281,98,642,1060,1096,560,1168,832],
  [7,41,81,769,1034,1044,584,560,1184,1344],
  [7,49,769,1042,1092,1064,200,656,608,1408],
  [11,37,641,22,1282,1092,772,1048,560,1184],
  [7,25,641,98,1282,1060,1096,560,1168,832],
  [11,37,529,22,1090,1156,1064,1296,608,896],
  [7,25,1153,530,98,1060,1096,1296,672,832],
  [19,69,545,42,1154,1044,1096,656,1312,832],
  [19,69,545,42,1154,1044,1096,592,1312,896],
  [19,97,641,1058,140,1044,1096,560,832,1408],
  [19,13,545,98,1154,1044,1096,592,1312,896],
  [7,25,545,98,1154,1044,1096,656,1312,832],
  [7,25,97,641,1042,1060,1096,560,832,1408],
  [7,25,545,1042,1092,1160,592,224,1312,896],
  [11,21,577,38,1154,1284,1048,656,1120,800],
  [7,25,97,641,1042,1060,1288,560,1216,832]]

private def r7_10p3 : List (List ℕ) := [
  [19,13,641,98,1282,1044,1064,560,1216,832],
  [11,21,1281,38,1154,580,1048,656,1120,800],
  [19,13,1281,98,642,1044,1064,560,1216,832],
  [19,13,545,38,1154,1092,644,1048,784,1312],
  [19,69,545,42,1154,1044,1096,784,1312,704],
  [19,97,641,1090,140,1044,1064,560,832,1408],
  [19,37,73,641,1058,1044,1288,592,800,1216],
  [11,21,97,769,1042,1036,552,592,1184,1344],
  [19,37,73,641,1058,1092,1048,560,832,1408],
  [19,37,577,1058,1156,1048,200,656,800,1344],
  [19,13,641,38,1282,1092,772,1048,560,1184],
  [35,69,25,641,1042,1060,1288,592,800,1216],
  [19,37,641,74,1282,1044,1064,592,800,1216],
  [11,21,97,769,1058,1036,584,560,1168,1344],
  [35,21,769,1042,1092,1064,200,656,608,1408],
  [19,13,641,38,1282,1092,772,1064,560,1168],
  [19,69,641,42,1282,1060,1096,560,1168,832],
  [19,97,769,1154,140,1044,1064,560,704,1344],
  [35,21,577,1042,1156,1064,200,560,1344,896],
  [19,69,41,641,1058,1044,1288,560,1216,832],
  [19,37,641,74,1282,1044,1064,560,1216,832],
  [19,69,641,42,1282,1060,1048,560,1216,832],
  [11,21,97,769,1058,1036,584,560,1296,1216],
  [11,21,97,769,1090,1060,552,1160,592,1296],
  [19,97,769,1058,140,1044,1096,592,672,1408],
  [19,37,769,1154,1092,1048,200,592,672,1312],
  [7,49,577,1042,1156,1064,200,656,800,1344],
  [19,37,577,1154,1044,1064,200,656,800,1344],
  [11,21,1153,38,1282,580,1048,656,1120,800],
  [11,37,273,577,1042,1156,536,1288,1120,672],
  [19,37,641,74,1282,1092,1064,1168,784,608],
  [19,13,545,38,1154,1092,772,1048,656,1312]]

private def r7_10p4 : List (List ℕ) := [
  [7,25,545,98,1154,770,1044,1096,592,1312],
  [19,69,41,641,1058,1044,1288,592,800,1216],
  [19,37,641,74,1282,1044,1064,784,608,1216],
  [11,21,97,769,1058,1036,552,592,1168,1344],
  [35,21,769,1042,1092,1064,200,592,672,1408],
  [19,69,641,42,1282,1060,1048,784,608,1216],
  [19,37,577,74,1154,770,1044,1064,560,1344],
  [11,21,97,769,1058,1036,552,592,1296,1216],
  [11,21,97,769,1058,1092,552,1160,592,1296],
  [19,97,769,1058,140,1044,1096,560,704,1408],
  [19,37,769,1090,1156,1048,200,592,672,1312],
  [11,37,577,22,1154,1284,1048,656,1120,800],
  [19,13,1281,38,642,1092,772,1048,560,1184],
  [19,69,641,42,1282,1060,1048,592,800,1216],
  [19,13,1281,38,642,1092,772,1064,560,1168],
  [19,37,641,74,1282,1092,1064,560,1168,832],
  [19,97,769,1154,140,1044,1064,592,672,1344],
  [19,97,769,1154,140,1060,1096,560,1296,704],
  [11,21,1153,38,1282,580,1048,560,1120,896],
  [19,13,1281,98,642,1044,1064,592,800,1216],
  [11,37,529,22,1154,1092,772,1064,1296,672],
  [19,13,545,98,1154,770,1044,1096,592,1312],
  [7,25,97,641,1090,1284,1064,560,1168,832],
  [7,25,1281,98,642,1092,1064,560,1168,832],
  [7,41,81,769,1034,1044,536,608,1184,1344],
  [7,49,769,1042,1092,1064,200,592,672,1408],
  [19,13,1281,98,642,1060,1096,560,1168,832],
  [49,193,769,14,1042,1060,1096,592,672,1408],
  [7,25,641,98,1282,1092,1064,560,1168,832],
  [7,137,273,1034,524,1156,560,1104,1312,832],
  [11,21,97,1058,1036,552,592,1168,1344,896],
  [11,21,97,1058,1036,552,656,1296,1216,832]]

private def r7_10p5 : List (List ℕ) := [
  [259,21,41,1030,524,1288,560,1104,1184,704],
  [259,21,41,1030,524,1288,592,1168,1120,672],
  [11,37,529,22,1090,1156,1048,608,1312,896],
  [7,25,1153,530,98,1044,1064,800,704,1344],
  [11,37,529,22,1154,1092,1048,608,1312,896],
  [11,21,577,38,1090,1156,1048,560,1312,896],
  [19,13,545,98,1154,1044,1064,592,1344,896],
  [7,25,97,641,1042,1156,1064,592,800,1344],
  [7,25,641,98,1154,1044,1064,592,800,1344],
  [7,25,545,1042,1060,1096,656,224,832,1408],
  [11,21,577,38,1090,1156,1048,784,672,1312],
  [19,13,545,98,1154,1044,1064,784,704,1344],
  [11,37,577,22,1090,1156,1048,560,1312,896],
  [7,25,1153,98,642,1044,1064,592,800,1344],
  [11,37,577,22,1090,1156,1048,784,672,1312],
  [19,13,545,98,1154,1060,1096,592,1296,896],
  [7,49,577,1090,1156,1048,200,784,672,1312],
  [19,13,545,98,1154,1060,1096,656,1296,832],
  [7,25,545,98,1154,1060,1096,592,1296,896],
  [11,37,529,22,1154,1092,772,1048,672,1312],
  [7,25,545,98,1154,1060,1096,656,1296,832],
  [11,21,641,38,1154,1092,772,1048,560,1312],
  [7,25,97,641,1058,1156,1096,560,1296,832],
  [7,25,1153,98,642,1060,1096,560,1296,832],
  [19,13,545,98,1154,770,1044,1064,592,1344],
  [7,49,577,1042,1092,1064,200,656,800,1408],
  [7,25,97,641,1090,1156,1064,560,1296,832],
  [7,25,1153,98,642,1092,1064,560,1296,832],
  [7,49,577,1058,1092,1048,200,656,800,1408],
  [11,37,641,22,1154,1092,772,1048,560,1312],
  [7,25,641,98,1154,1060,1096,560,1296,832],
  [7,25,641,98,1154,1092,1064,560,1296,832]]

private def r7_10p6 : List (List ℕ) := [
  [19,13,545,98,1154,770,1060,1096,592,1296],
  [7,25,545,1058,1092,1160,592,1296,224,896],
  [7,25,545,1058,1156,1096,592,1296,224,896],
  [11,21,577,38,1154,1092,1048,560,1312,896],
  [7,25,545,98,1154,1044,1064,592,1344,896],
  [7,25,97,641,1042,1060,1160,592,800,1344],
  [19,13,641,98,1154,1044,1064,592,800,1344],
  [7,25,545,1042,1092,1064,656,224,832,1408],
  [11,21,577,38,1154,1092,1048,784,672,1312],
  [7,25,545,98,1154,1044,1064,784,704,1344],
  [11,21,1089,38,1154,580,1048,560,1312,896],
  [19,13,1153,98,642,1044,1064,592,800,1344],
  [11,21,1089,38,1154,580,1048,784,672,1312],
  [19,13,545,38,1154,1092,772,1064,656,1296],
  [19,69,545,42,1154,1060,1096,592,1296,896],
  [19,97,641,1154,140,1044,1064,592,800,1344],
  [19,69,545,42,1154,1060,1096,656,1296,832],
  [35,69,25,641,1042,1060,1160,592,800,1344],
  [19,69,641,42,1154,1060,1048,592,800,1344],
  [19,37,577,1090,1156,1048,200,560,1312,896],
  [19,37,641,74,1154,1044,1064,592,800,1344],
  [19,37,577,1090,1044,1064,200,656,800,1408],
  [19,13,641,38,1154,1092,772,1048,560,1312],
  [7,25,545,98,1154,770,1044,1064,592,1344],
  [19,69,41,641,1058,1044,1160,592,800,1344],
  [19,37,641,74,1154,1044,1064,784,608,1344],
  [19,37,577,1058,1092,1048,200,656,800,1408],
  [19,13,1153,38,642,1092,772,1048,560,1312],
  [19,69,641,42,1154,1060,1048,784,608,1344],
  [7,25,545,98,1154,770,1060,1096,592,1296],
  [19,37,577,74,1154,770,1092,1064,560,1296],
  [19,37,577,1090,1156,1048,200,784,672,1312]]

private def r7_10p7 : List (List ℕ) := [
  [11,21,1153,38,1090,580,1048,560,1312,896],
  [11,21,1153,38,1090,580,1048,784,672,1312],
  [19,69,545,42,1154,1060,1048,592,1344,896],
  [19,69,545,42,1154,1060,1048,784,704,1344],
  [19,37,73,641,1058,1044,1160,592,800,1344],
  [19,13,641,38,1154,1092,772,1064,560,1296],
  [19,37,641,74,1154,1092,1064,560,1296,832],
  [19,69,641,42,1154,1060,1096,560,1296,832],
  [7,25,545,98,1154,770,1092,1064,592,1296],
  [19,37,577,1154,1092,1048,200,560,1312,896],
  [19,37,577,1154,1092,1048,200,784,672,1312],
  [11,37,577,22,1154,1092,1048,560,1312,896],
  [11,37,577,22,1154,1092,1048,784,672,1312],
  [19,13,1153,38,642,1092,772,1064,560,1296],
  [7,25,545,98,1154,1092,1064,592,1296,896],
  [7,25,545,98,1154,1092,1064,656,1296,832],
  [19,37,577,74,1154,770,1092,1048,560,1312],
  [7,25,97,641,1058,1092,1160,560,1296,832],
  [19,13,1153,98,642,1060,1096,560,1296,832],
  [19,97,641,1154,140,1060,1096,560,1296,832],
  [19,13,641,98,1154,1060,1096,560,1296,832],
  [7,25,545,1090,1156,1064,592,1296,224,896],
  [7,265,49,1034,532,1284,552,1104,1184,704],
  [11,21,97,1042,1036,552,656,1312,1216,832],
  [11,21,97,1058,1036,536,1168,800,704,1344],
  [11,21,97,1058,1036,584,560,1168,1344,896],
  [11,21,97,1058,1036,584,656,1296,800,1216],
  [11,21,97,1058,1036,648,560,1296,1216,832],
  [11,21,97,1058,1036,648,592,1168,800,1344],
  [11,21,97,1058,1036,648,592,1296,800,1216],
  [259,13,49,1030,532,552,1288,1104,1184,704],
  [7,25,97,1034,1044,552,656,1312,1216,832]]

private def r7_10p8 : List (List ℕ) := [
  [7,265,49,1042,532,1092,552,1160,1312,704],
  [11,21,97,1058,1092,552,1160,656,1296,832],
  [7,265,49,1042,548,1092,536,1160,1312,704],
  [11,21,97,1090,1060,552,1160,656,1296,832],
  [7,265,49,1042,524,1092,1160,592,672,1312],
  [7,265,49,1042,524,1092,1160,656,608,1312],
  [259,21,41,1030,548,536,1288,1104,1184,704],
  [7,73,49,1034,1044,552,656,1312,1216,832],
  [259,21,41,1030,580,648,1288,560,1104,1184],
  [259,21,41,1030,580,648,1288,560,1168,1120]]

private def b7_10 : Pages := [r7_10p0,r7_10p1,r7_10p2,r7_10p3,r7_10p4,r7_10p5,r7_10p6,r7_10p7,r7_10p8]
private def r7_10 := r7_10p0 ++ (r7_10p1 ++ (r7_10p2 ++ (r7_10p3 ++ (r7_10p4 ++ (r7_10p5 ++ (r7_10p6 ++ (r7_10p7 ++ (r7_10p8))))))))

private def r8_0p0 : List (List ℕ) := [
  []]

private def b8_0 : Pages := [r8_0p0]
private def r8_0 := r8_0p0

private def r8_1p0 : List (List ℕ) := [
  [1408]]

private def b8_1 : Pages := [r8_1p0]
private def r8_1 := r8_1p0

private def r8_2p0 : List (List ℕ) := [
  [608,1408],
  [704,1408],
  [1120,1408]]

private def b8_2 : Pages := [r8_2p0]
private def r8_2 := r8_2p0

private def r8_3p0 : List (List ℕ) := [
  [536,1120,1408],
  [1072,832,1408],
  [1120,704,1408],
  [1048,1312,1216]]

private def b8_3 : Pages := [r8_3p0]
private def r8_3 := r8_3p0

private def r8_4p0 : List (List ℕ) := [
  [518,648,1072,1344],
  [524,1072,704,1408],
  [536,1120,704,1408],
  [518,1048,1312,1216],
  [1036,1296,672,1216],
  [584,656,1184,1344],
  [560,1184,704,1344],
  [1048,1120,704,1408],
  [608,1184,1344,896],
  [1030,1288,1168,1120]]

private def b8_4 : Pages := [r8_4p0]
private def r8_4 := r8_4p0

private def r8_5p0 : List (List ℕ) := [
  [515,1036,1296,672,1216],
  [1030,1288,560,1120,704],
  [1030,584,1104,1184,896],
  [518,1048,1120,704,1408],
  [1036,592,1184,1344,896],
  [1048,608,1184,1344,896],
  [548,1064,1104,704,1408],
  [1027,1284,1160,592,1120],
  [1030,1288,1072,608,1216],
  [1048,592,672,1312,1216]]

private def b8_5 : Pages := [r8_5p0]
private def r8_5 := r8_5p0

private def r8_6p0 : List (List ℕ) := [
  [515,548,1064,1104,704,1408],
  [515,1036,560,1184,704,1344],
  [1027,1284,552,1104,1184,704],
  [522,1060,1048,656,608,1344],
  [1030,1160,560,1104,1312,832],
  [529,1042,1060,1096,800,704],
  [530,548,1096,1296,1184,704],
  [518,1048,592,672,1312,1216],
  [1027,548,1064,1104,704,1408],
  [1030,1048,592,672,1312,1216],
  [518,1048,608,1184,1344,896],
  [524,1064,592,1296,672,1216],
  [524,1160,560,1104,1312,832],
  [1034,1060,536,1296,608,1216],
  [536,1064,1168,608,1344,896]]

private def b8_6 : Pages := [r8_6p0]
private def r8_6 := r8_6p0

private def r8_7p0 : List (List ℕ) := [
  [1027,532,1064,1104,672,832,1408],
  [1027,532,1048,608,1184,1344,896],
  [521,1042,1092,1160,560,1312,704],
  [1030,524,1160,560,1104,1312,832],
  [521,1034,1044,592,672,1312,1216],
  [1030,532,552,1288,1104,1184,704],
  [1030,536,1064,1168,608,1344,896]]

private def b8_7 : Pages := [r8_7p0]
private def r8_7 := r8_7p0

private def r8_8p0 : List (List ℕ) := [
  [515,1034,532,1284,552,1104,1184,704],
  [515,1034,524,1156,560,1104,1312,832],
  [518,1034,1284,776,560,1104,1184,704],
  [515,1154,524,1044,1096,560,1312,832],
  [518,1034,1060,536,1168,608,1344,896]]

private def b8_8 : Pages := [r8_8p0]
private def r8_8 := r8_8p0

private def r8_9p0 : List (List ℕ) := [
  [7,529,1034,546,1044,580,1184,1344,896],
  [7,529,1042,578,548,1156,1064,1344,896],
  [7,529,1034,546,580,1156,1104,1312,896],
  [7,1033,545,530,1090,1060,644,832,1408],
  [7,529,546,1154,580,1284,1064,1104,896],
  [7,521,1057,546,1154,580,1284,1104,896],
  [7,529,1034,546,1060,580,1168,1344,896],
  [7,529,1042,546,580,1156,1288,1120,896],
  [7,529,546,1154,1060,580,1288,1104,896],
  [7,521,1057,546,1090,580,1156,1296,896],
  [7,529,1034,546,580,1156,1296,1120,896],
  [259,517,1041,578,1154,1288,656,1120,800],
  [7,529,1042,546,1060,580,1160,1344,896],
  [7,521,1153,546,1282,1060,580,1104,896],
  [7,529,546,1154,1060,580,1096,1296,896],
  [259,1041,545,530,1090,580,1160,1312,896],
  [7,521,1042,1036,548,592,1184,1344,896],
  [7,1033,530,1060,580,552,1168,1344,896],
  [259,517,530,1058,1092,648,1288,1168,608],
  [7,529,1034,546,580,1156,1072,1344,896],
  [259,517,1041,546,1090,1288,784,1184,704],
  [7,529,1042,546,580,1156,1064,1344,896],
  [259,521,530,1058,1092,1160,1296,800,704],
  [259,517,1089,530,1058,1160,1296,800,704],
  [131,521,1041,1058,578,548,1160,656,1344],
  [131,517,1030,522,1160,560,1104,1312,832],
  [259,517,530,1058,1092,584,1288,1168,672],
  [67,518,1154,1092,536,1064,1296,800,704],
  [131,518,1282,1060,584,1160,1104,656,800],
  [134,522,1282,532,1060,1160,1104,608,896],
  [7,529,546,1154,1060,580,1048,1344,896],
  [259,517,1033,530,1058,1296,672,1216,832]]

private def r8_9p1 : List (List ℕ) := [
  [259,521,530,1090,1036,1072,800,704,1408],
  [131,517,1281,522,1042,1096,560,1184,704],
  [259,521,1057,1034,530,580,1296,800,1216],
  [259,517,522,1042,1284,1096,560,1184,704],
  [259,518,1034,1284,552,1104,784,1184,704],
  [259,1030,530,524,1288,1104,1184,800,704],
  [131,518,1282,1060,552,1160,1104,656,832],
  [262,1034,530,524,1060,1296,672,1216,832],
  [262,522,1042,580,1156,1288,656,1120,800]]

private def b8_9 : Pages := [r8_9p0,r8_9p1]
private def r8_9 := r8_9p0 ++ (r8_9p1)

private def r8_10p0 : List (List ℕ) := [
  [7,25,545,1034,524,1092,1072,656,832,1408],
  [19,13,545,1089,522,1060,1048,656,832,1408],
  [11,517,530,1282,1036,276,552,1104,1184,704],
  [7,25,545,1034,532,1092,648,1072,832,1408],
  [7,25,545,1089,1034,524,1044,656,832,1408],
  [37,1033,518,26,1044,584,560,1184,1344,896],
  [7,25,577,522,1058,532,1092,1160,1296,896],
  [517,25,38,1090,1036,648,1072,784,608,1408],
  [7,521,1034,530,548,1092,56,1168,1312,896],
  [7,25,545,1034,1092,644,584,1072,784,1408],
  [19,13,545,1089,522,1060,1160,656,1296,832],
  [7,25,545,1089,1034,524,1156,592,1296,896],
  [37,521,1030,26,532,1096,1168,608,1312,896],
  [11,21,577,518,1090,1156,1064,776,656,1296],
  [7,25,545,1089,1154,1036,644,776,592,1296],
  [517,41,22,1090,1156,1048,776,592,672,1312],
  [7,521,1034,530,1092,644,56,1296,1184,800],
  [7,25,545,1034,1092,644,776,1072,592,1408],
  [19,13,545,1089,522,1060,1160,592,1296,896],
  [7,25,545,1089,1034,524,1156,656,1296,832],
  [37,521,1030,26,532,1160,1104,608,1312,896],
  [11,21,577,518,1058,1156,1096,776,656,1296],
  [7,25,1089,641,578,524,1060,1288,1168,784],
  [517,25,38,1090,1036,648,1168,784,608,1312],
  [7,521,530,1090,1036,644,56,1296,1184,800],
  [7,25,545,1090,524,1156,1064,592,1296,896],
  [19,13,545,1089,1058,644,536,1160,1296,832],
  [7,25,577,1153,522,1036,532,1296,1120,896],
  [517,41,22,1090,1036,536,1168,608,1312,896],
  [7,25,577,522,1058,532,1156,1288,1104,896],
  [7,521,1034,546,532,1156,56,1104,1312,896],
  [7,25,545,1090,1036,644,584,1072,784,1408]]

private def r8_10p1 : List (List ℕ) := [
  [11,21,545,1089,1058,644,536,1160,1296,832],
  [517,25,38,1090,1036,648,1072,592,800,1408],
  [19,13,577,518,1034,1060,648,1104,784,1408],
  [7,25,1089,641,578,524,1044,1064,784,1408],
  [7,521,530,1058,1036,644,56,1104,800,1408],
  [19,13,577,518,1090,1156,1048,648,784,1312],
  [13,577,50,1154,532,1092,1064,648,1296,800],
  [7,521,1034,530,1060,772,56,1168,672,1344],
  [7,641,522,1042,548,1156,56,1096,784,1312],
  [7,25,545,1090,644,1284,1064,776,592,1168],
  [19,13,545,1089,1058,644,584,1288,1168,784],
  [11,21,545,1089,1058,644,584,1288,1168,784],
  [7,25,1089,641,522,1036,772,592,1296,1184],
  [517,25,38,1090,1036,648,592,1296,1184,800],
  [11,21,577,518,1058,1156,648,1288,1104,784],
  [7,25,1089,641,578,524,1284,1064,1168,784],
  [7,521,1034,642,532,1284,56,1104,1184,800],
  [11,21,545,1089,1042,524,1064,656,832,1408],
  [7,25,545,1034,524,1092,656,1296,1184,832],
  [19,13,545,1089,522,1156,1048,784,1312,704],
  [7,25,577,1153,522,532,1060,1096,1296,896],
  [7,25,545,1034,532,1060,584,1168,1344,896],
  [7,25,545,1034,1044,580,648,784,1312,1216],
  [7,25,545,1089,1034,532,1156,648,1296,832],
  [517,41,22,1034,1156,584,560,1104,1312,896],
  [7,25,577,522,1058,1044,772,1160,656,1344],
  [517,25,38,1090,1036,648,560,1168,1312,832],
  [7,521,530,1090,1060,644,56,1160,1296,800],
  [19,13,577,518,1034,1092,648,1072,784,1408],
  [7,25,545,1089,1154,524,1044,1288,656,832],
  [517,49,14,1090,1156,536,1064,1296,608,896],
  [7,641,522,1042,548,1092,56,1160,784,1312]]

private def r8_10p2 : List (List ℕ) := [
  [7,25,545,1034,580,1156,648,1104,784,1312],
  [19,13,545,1089,522,1156,1288,1072,784,704],
  [7,25,545,1089,1034,644,1284,776,592,1168],
  [7,25,577,1153,522,1060,772,1096,656,1296],
  [11,517,546,1282,276,1092,584,1160,1072,656],
  [11,21,577,518,1154,1092,1064,776,656,1296],
  [7,25,545,1089,1154,1036,772,648,592,1296],
  [517,41,22,1090,1156,1048,584,784,672,1312],
  [7,25,545,1089,522,1044,1064,656,832,1408],
  [7,521,1042,1036,548,56,592,1184,1344,896],
  [7,25,577,1153,522,532,1284,1096,1072,896],
  [7,25,1089,641,522,1036,772,1072,592,1408],
  [7,1033,530,524,1156,56,1104,608,1312,896],
  [7,25,545,1089,1034,532,1284,648,1168,832],
  [7,25,545,1089,1034,1044,644,776,592,1408],
  [7,521,1042,548,1156,56,1288,592,1120,896],
  [11,21,545,1153,1030,530,524,1096,1296,896],
  [7,521,1034,530,1044,644,56,1120,800,1408],
  [7,521,1042,546,532,1156,56,1288,1120,896],
  [7,25,545,1153,522,1090,1044,644,1288,784],
  [7,521,530,1154,1060,644,56,1288,1104,800],
  [7,521,1034,642,532,1156,56,1296,1120,800],
  [515,13,1041,1030,50,580,552,1160,784,1312],
  [7,25,545,1089,1034,580,1156,776,656,1296],
  [7,25,577,1153,522,644,1284,1096,1072,784],
  [7,25,577,1153,522,1092,772,1288,1072,656],
  [7,521,1042,580,1156,56,1096,784,672,1312],
  [19,13,545,1153,518,1034,1092,776,656,1296],
  [7,521,1034,530,644,1284,56,1168,1120,800],
  [7,521,530,1058,644,1284,56,1160,1104,800],
  [19,13,545,1089,522,1156,1064,656,1296,832],
  [7,25,545,1090,524,1060,1160,592,1296,896]]

private def r8_10p3 : List (List ℕ) := [
  [7,25,545,1090,1036,644,584,1168,784,1312],
  [11,21,545,1089,642,1284,536,1064,1168,832],
  [7,25,577,1153,522,1044,772,1096,656,1312],
  [19,13,577,518,1034,1060,648,1168,784,1344],
  [7,25,1089,641,770,524,1044,1064,592,1408],
  [11,21,577,518,1090,1156,1048,648,784,1312],
  [11,545,1042,578,524,276,1060,1160,656,1344],
  [7,641,522,1042,548,1284,56,1096,784,1184],
  [7,25,545,1090,1036,644,776,592,1168,1312],
  [11,21,1057,577,546,1156,536,1096,1296,896],
  [7,25,1089,641,522,1044,772,1288,592,1184],
  [517,41,22,1090,1156,1048,648,784,608,1312],
  [7,25,577,522,1058,1044,644,1160,784,1344],
  [7,521,530,1282,1060,644,56,1160,1104,800],
  [19,13,577,518,1034,1092,648,1168,784,1312],
  [7,25,1089,641,770,524,1044,1288,592,1184],
  [37,1089,26,642,1036,532,584,1296,1184,800],
  [7,641,530,1058,524,1284,56,1096,1168,800],
  [7,25,545,1089,522,1156,1064,656,1296,832],
  [7,25,545,1089,522,1060,1160,656,1296,832],
  [7,521,1090,1036,532,56,1168,608,1312,896],
  [7,25,1089,641,522,1044,580,1288,784,1184],
  [7,25,545,1089,1154,1036,772,584,656,1296],
  [7,25,1089,641,578,524,1156,1288,1072,784],
  [7,521,1090,1044,644,56,1288,784,608,1184],
  [11,21,641,1281,1030,530,524,1064,1168,832],
  [7,521,1034,530,1044,644,56,1184,800,1344],
  [7,641,1034,530,524,1284,56,1104,1184,800],
  [7,25,545,1153,522,1090,1044,772,1288,656],
  [7,521,530,1090,1060,644,56,1288,1168,800],
  [515,1029,25,38,1042,580,552,1160,784,1312],
  [7,25,577,1153,522,1044,644,1096,784,1312]]

private def r8_10p4 : List (List ℕ) := [
  [7,25,577,1153,770,524,1092,1288,1072,656],
  [7,521,1090,1044,644,56,1288,592,1184,800],
  [7,521,1034,530,1060,644,56,1168,800,1344],
  [19,13,1153,769,518,1034,1060,648,592,1296],
  [7,521,530,1090,1044,644,56,1288,1184,800],
  [11,517,1041,546,1282,276,1092,1160,776,656],
  [7,25,545,1034,524,1044,592,1184,1344,896],
  [7,25,545,1034,532,1156,584,1104,1312,896],
  [7,25,545,1089,1034,1044,580,648,784,1408],
  [517,25,38,1034,1156,584,560,1104,1312,896],
  [11,21,577,1030,530,524,1064,1168,1344,896],
  [517,41,22,1090,1036,536,1072,672,832,1408],
  [7,521,1042,546,532,1092,56,1160,1312,896],
  [7,25,545,1034,1060,644,584,1104,784,1408],
  [11,21,577,518,1154,1284,1064,648,1104,784],
  [7,25,545,1089,1154,1036,580,776,656,1296],
  [517,41,22,1090,1156,1048,776,656,608,1312],
  [7,641,1034,530,524,1092,56,1296,1184,800],
  [7,25,545,1034,1092,772,648,592,1168,1312],
  [19,13,545,1089,522,1156,1064,592,1296,896],
  [7,25,577,1153,522,1060,644,1288,1104,784],
  [11,517,546,1282,276,1092,1064,648,592,1168],
  [517,41,22,1090,1036,536,1168,672,1312,832],
  [7,25,545,1090,524,1156,1064,656,1296,832],
  [19,13,545,1089,642,1284,536,1064,1168,832],
  [7,25,577,1153,522,1036,532,1104,1312,896],
  [7,25,545,1090,524,1156,1288,1072,656,832],
  [19,13,1057,577,546,1156,536,1096,1296,896],
  [517,25,38,1090,1036,648,560,1296,1184,832],
  [7,25,545,1090,1036,580,648,1072,784,1408],
  [11,545,530,1058,1036,276,580,648,1168,1344],
  [19,13,577,518,1034,1156,776,1104,656,1312]]

private def r8_10p5 : List (List ℕ) := [
  [7,25,1089,641,578,524,1044,1160,784,1312],
  [37,641,26,1090,1036,532,584,1296,1184,800],
  [7,521,530,1058,1036,644,56,1168,800,1344],
  [7,25,577,1153,770,524,1284,1096,1072,656],
  [11,21,577,518,1282,1156,1064,648,1104,784],
  [7,25,1089,641,578,524,1284,1160,1072,784],
  [7,521,1034,642,532,1284,56,1168,1120,800],
  [7,25,545,1090,524,1044,1288,656,1184,832],
  [517,49,14,1090,1156,536,1064,1296,672,832],
  [7,25,545,1090,524,1060,1160,656,1296,832],
  [11,21,577,1030,530,524,1096,1168,1312,896],
  [37,577,26,1154,1036,532,552,1104,1312,896],
  [7,25,545,1090,1036,580,648,1168,784,1312],
  [11,21,577,518,1042,1036,648,784,1184,1344],
  [21,577,42,1154,1036,548,536,1104,1312,896],
  [7,521,530,1058,1044,644,56,1160,800,1344],
  [7,641,522,1058,1036,532,56,1168,800,1344],
  [19,13,577,518,1034,1156,776,1072,656,1344],
  [7,521,530,1282,1044,644,56,1160,1120,800],
  [7,641,1034,530,524,1284,56,1168,1120,800],
  [7,25,545,1089,522,1156,1064,592,1296,896],
  [7,25,545,1089,522,1156,1288,1072,784,704],
  [7,521,1090,1036,532,56,1168,672,1312,832],
  [7,25,545,1089,1154,524,1044,1288,592,896],
  [7,521,1090,532,1060,56,1160,1296,672,832],
  [7,521,1034,530,1044,548,56,1184,1344,896],
  [7,641,522,1058,1036,532,56,1104,800,1408],
  [7,521,1090,1044,580,56,1160,784,672,1312],
  [11,21,545,1153,518,1042,1036,648,784,1344],
  [7,521,530,1058,1044,772,56,1160,672,1344],
  [7,641,1034,530,524,1156,56,1296,1120,800],
  [19,517,1033,1030,546,44,536,1104,1312,896]]

private def r8_10p6 : List (List ℕ) := [
  [19,13,545,1153,518,1034,1284,648,1104,784],
  [7,521,530,1058,1092,644,56,1288,1168,800],
  [35,1029,521,518,1042,28,1096,784,672,1312],
  [7,265,529,1057,522,580,1284,1160,1104,672],
  [7,25,545,1034,524,1092,592,1168,1312,896],
  [19,13,1057,577,522,1156,1048,560,1344,896],
  [7,25,577,1153,522,532,1060,1288,1104,896],
  [7,25,545,1034,532,1092,584,1168,1312,896],
  [7,25,545,1034,1044,580,648,784,1120,1408],
  [7,25,545,1034,1060,580,648,1104,784,1408],
  [19,13,545,1089,522,1156,1288,1072,656,832],
  [7,25,577,1153,770,524,1060,1096,656,1296],
  [259,13,529,1057,518,1092,648,1288,1168,608],
  [7,25,1089,641,522,1036,580,1072,784,1408],
  [7,25,577,1153,522,532,1092,1288,1072,896],
  [7,1033,530,524,1092,56,1168,608,1312,896],
  [259,13,577,1153,518,1042,1092,648,1288,800],
  [7,521,1042,548,1092,56,1160,592,1312,896],
  [7,25,545,1090,524,1044,1064,656,832,1408],
  [7,25,545,1090,524,1284,1160,1072,656,832],
  [7,25,545,1090,580,1156,1064,776,656,1296],
  [7,265,529,1057,578,548,1092,1048,648,1408],
  [7,25,577,1153,522,1036,644,1104,784,1312],
  [7,25,545,1089,522,1156,1288,1072,656,832],
  [7,25,545,1089,522,1060,1160,592,1296,896],
  [7,521,1090,532,1060,56,1160,1296,608,896],
  [7,25,577,1153,770,524,1092,1064,656,1296],
  [7,521,1090,1036,644,56,592,1296,1184,800],
  [7,265,577,1153,522,1042,644,1284,1096,800],
  [7,521,1090,1044,644,56,1160,784,608,1312],
  [7,25,545,1090,524,1044,1160,592,1312,896],
  [7,25,545,1090,1036,772,648,592,1168,1312]]

private def r8_10p7 : List (List ℕ) := [
  [7,25,545,1090,1060,644,584,1288,1168,784],
  [7,265,529,1057,578,1044,644,552,1096,1408],
  [259,13,529,1057,578,548,1092,1048,648,1408],
  [7,25,545,1089,1058,644,584,1288,1168,784],
  [7,1089,642,1036,532,56,584,1296,1184,800],
  [7,265,529,1057,522,580,1284,1096,1168,672],
  [7,25,545,1034,524,1060,592,1168,1344,896],
  [19,13,545,1089,522,1156,1048,656,1312,832],
  [7,25,545,1034,532,1092,648,1296,1184,832],
  [7,25,545,1089,1034,1044,644,584,784,1408],
  [517,25,38,1034,1092,584,560,1168,1312,896],
  [7,25,577,522,1058,532,1156,1096,1296,896],
  [517,25,38,1090,1036,584,1072,656,800,1408],
  [7,25,545,1034,1044,580,648,784,1184,1344],
  [7,25,545,1089,1034,532,1156,584,1296,896],
  [7,25,577,522,1058,1044,644,1096,784,1408],
  [517,25,38,1090,1036,584,560,1168,1312,896],
  [19,13,577,518,1034,1156,648,1072,784,1344],
  [7,25,545,1089,1154,524,1044,1288,784,704],
  [517,49,14,1090,1284,536,1064,1168,672,832],
  [7,521,530,1058,1092,644,56,1160,1296,800],
  [7,641,522,1042,548,1092,56,1288,784,1184],
  [7,25,545,1034,580,1156,776,1104,656,1312],
  [19,13,545,1089,522,1156,1288,1072,592,896],
  [7,25,545,1089,1034,644,1284,584,1168,784],
  [7,25,577,1153,522,1060,772,1288,1104,656],
  [11,517,546,1282,276,1060,584,1160,1104,656],
  [11,21,577,518,1058,1092,648,1288,1168,784],
  [7,25,577,1153,770,524,1060,1288,1104,656],
  [517,25,38,1090,1036,584,656,1296,1184,800],
  [259,13,529,1057,518,1092,584,1288,1168,672],
  [7,25,577,1153,522,1036,532,1072,1344,896]]

private def r8_10p8 : List (List ℕ) := [
  [259,517,1030,522,28,1288,560,1104,1184,704],
  [7,521,1042,548,1156,56,1096,592,1312,896],
  [7,521,1034,530,548,1156,56,1104,1312,896],
  [7,521,1034,530,1060,644,56,1104,800,1408],
  [19,13,545,1153,518,1034,1284,776,1104,656],
  [7,521,530,1154,1044,644,56,1288,1120,800],
  [261,521,1041,518,26,1282,1060,1160,656,832],
  [7,25,577,1153,522,1092,644,1288,1072,784],
  [259,517,546,1090,28,1156,648,1288,1072,592],
  [11,261,577,1153,518,1282,1044,1096,648,800],
  [7,521,1034,530,644,1284,56,1104,1184,800],
  [7,25,545,1090,524,1156,1288,1072,592,896],
  [11,21,545,1089,578,1060,536,1160,1296,896],
  [7,25,545,1090,1036,644,776,1072,592,1408],
  [19,13,577,518,1034,1156,648,1104,784,1312],
  [7,25,1089,641,578,524,1044,1288,784,1184],
  [37,577,26,1154,524,1044,1288,784,1120,672],
  [7,521,530,1058,1036,772,56,1168,672,1344],
  [7,641,530,1058,524,1156,56,1096,1296,800],
  [7,25,545,1090,644,1284,1064,584,1168,784],
  [7,265,1041,545,530,580,1156,1096,648,1312],
  [11,21,545,1089,642,1284,1064,584,1168,784],
  [7,25,577,1153,522,1036,772,1104,656,1312],
  [7,25,577,1153,770,524,1284,1064,1104,656],
  [7,25,545,1090,524,1044,1160,656,1312,832],
  [7,265,545,522,1282,1036,772,1104,1184,704],
  [259,529,518,1034,140,1284,776,1104,608,1184],
  [259,517,522,1042,28,1092,1288,784,1184,704],
  [259,577,518,1034,28,1284,776,1072,656,1216],
  [7,265,529,1058,1044,548,584,1160,1344,896],
  [259,577,518,1034,28,1284,776,1104,656,1184],
  [7,25,545,1089,522,1156,1288,1072,592,896]]

private def r8_10p9 : List (List ℕ) := [
  [7,521,1090,532,1060,56,1288,1168,672,832],
  [7,265,529,1089,522,1282,1036,772,1184,704],
  [7,521,1058,1036,548,280,592,1168,1344,896],
  [515,1029,265,22,1282,772,536,1064,1168,704],
  [515,1029,265,134,1282,772,536,1096,1184,704],
  [7,265,1057,577,522,1282,1036,772,560,1216],
  [259,13,529,1057,578,1044,548,1096,648,1408],
  [131,261,1033,529,522,548,1092,1168,1312,832],
  [259,545,518,1034,28,1156,648,1072,592,1344],
  [11,261,518,1282,1044,552,1096,784,1184,704],
  [259,133,522,1042,548,1092,1288,784,1184,704],
  [7,138,530,1282,1044,772,552,1096,1184,704],
  [131,518,1042,268,1156,552,1096,656,1312,832],
  [7,137,522,1154,1036,644,560,1104,1312,832],
  [131,518,1282,268,1156,536,1064,1104,608,896],
  [7,265,1090,770,1036,532,552,1072,704,1408],
  [7,265,522,1042,1060,772,1096,592,672,1408],
  [7,266,530,1058,524,1284,1096,1168,672,832],
  [7,522,1042,548,1156,56,1096,592,1312,896],
  [7,265,1090,770,532,1060,1048,552,704,1408],
  [7,26,546,1090,524,1156,1288,1072,592,896],
  [7,522,1282,548,1092,280,1160,1072,592,896],
  [7,265,530,1058,580,1156,1048,552,1344,896],
  [7,26,546,1282,580,1156,1064,776,1104,656],
  [22,266,546,1090,524,1284,1160,1072,592,896],
  [262,522,1042,548,1156,152,1096,592,1312,896],
  [14,274,546,1154,532,1284,1048,776,1120,704],
  [518,1034,274,140,1284,776,1072,656,608,1216],
  [518,138,1282,324,1156,536,1064,1104,608,896],
  [7,25,545,1058,524,1044,1160,592,1344,896],
  [7,25,545,1058,524,1156,1096,592,1296,896],
  [11,21,545,1089,642,1156,536,1064,1296,832]]

private def r8_10p10 : List (List ℕ) := [
  [7,25,577,1153,522,532,1092,1064,1296,896],
  [7,265,545,522,1282,1092,772,1160,1072,704],
  [21,577,42,1090,1036,548,536,1168,1312,896],
  [7,521,1042,546,532,1156,56,1096,1312,896],
  [7,25,545,1058,1036,644,584,1104,784,1408],
  [19,13,545,1089,642,1156,536,1064,1296,832],
  [7,25,1089,641,522,1044,580,1064,784,1408],
  [7,265,545,1034,770,580,1284,648,1072,1216],
  [7,521,530,1058,1044,644,56,1096,800,1408],
  [7,265,545,1090,770,1036,580,648,1072,1408],
  [7,545,522,1090,1044,580,280,1160,656,1312],
  [7,521,530,1154,1060,644,56,1096,1296,800],
  [7,641,522,1058,1036,532,56,1296,800,1216],
  [7,25,545,1058,580,1156,1096,776,656,1296],
  [7,265,529,1057,578,1044,644,552,1160,1344],
  [7,265,529,1057,578,548,1156,1048,648,1344],
  [7,25,577,1153,522,1092,772,1064,656,1296],
  [7,25,577,1153,522,644,1284,1064,1104,784],
  [19,13,577,518,1034,1284,648,1168,784,1120],
  [37,577,26,1090,524,1044,1288,656,1184,800],
  [7,521,530,1282,1044,644,56,1096,1184,800],
  [7,25,545,1089,522,1036,1072,656,832,1408],
  [259,517,522,1042,28,1284,1096,560,1184,704],
  [7,521,1034,532,1156,56,1104,608,1312,896],
  [7,265,529,1057,522,1282,1092,772,1160,704],
  [7,25,577,1153,522,532,1284,1064,1104,896],
  [7,25,1089,641,522,1044,772,1064,592,1408],
  [7,265,529,1153,1058,770,1036,548,584,1344],
  [515,1029,273,14,1282,644,1160,776,560,1104],
  [259,517,546,1090,28,1284,584,1160,1072,656],
  [11,261,529,1057,518,1282,1092,584,1160,896],
  [7,521,530,1058,644,1284,56,1096,1168,800]]

private def r8_10p11 : List (List ℕ) := [
  [7,25,545,1058,524,1092,1160,592,1296,896],
  [7,25,545,1058,1036,580,648,1104,784,1408],
  [7,265,545,1090,770,1036,644,584,1072,1408],
  [7,545,522,1154,1044,580,280,1096,656,1312],
  [7,521,530,1282,1060,644,56,1096,1168,800],
  [7,25,577,1153,770,524,1044,1096,656,1312],
  [7,265,529,1153,1058,770,1036,580,552,1344],
  [11,261,577,1153,518,1282,1092,536,1064,896],
  [259,13,529,1057,518,1284,584,1160,1104,672],
  [7,521,1034,532,1092,56,1168,608,1312,896],
  [7,521,1041,530,1282,1036,772,280,608,1216],
  [259,13,529,1057,578,548,1156,1048,648,1344],
  [259,545,518,1034,28,1156,584,1104,656,1312],
  [7,265,522,1282,1044,772,1064,592,672,1216],
  [259,13,518,1042,1060,584,1288,784,672,1216],
  [259,518,1034,28,1284,552,1104,784,1184,704],
  [19,13,1030,522,548,1096,1072,656,832,1408],
  [11,21,518,1058,1156,552,1096,592,1296,896],
  [7,26,546,1090,524,1060,1160,592,1296,896],
  [7,1034,530,524,1092,56,1168,608,1312,896],
  [7,265,530,1058,1044,580,552,1160,1344,896],
  [7,26,1058,578,548,1156,1096,776,656,1296],
  [259,518,1058,28,1284,552,1160,1104,656,832],
  [11,261,518,1282,1044,584,1160,656,1120,800],
  [7,265,1042,770,532,1092,552,1160,1312,704],
  [7,1034,530,524,1156,56,1104,608,1312,896],
  [7,26,546,1090,524,1060,1160,656,1296,832],
  [259,518,1058,28,1092,648,1288,592,1168,800],
  [7,265,522,1042,548,1284,1096,784,1184,704],
  [7,26,546,1090,524,1044,1064,656,832,1408],
  [7,265,522,1042,1060,772,1096,560,704,1408],
  [7,522,1042,548,1092,56,1160,592,1312,896]]

private def r8_10p12 : List (List ℕ) := [
  [7,265,1042,770,548,1092,536,1160,1312,704],
  [19,13,518,1058,1156,552,1096,592,1296,896],
  [7,26,546,1090,524,1156,1064,592,1296,896],
  [7,26,546,1090,524,1284,1160,1072,656,832],
  [7,1042,578,524,1156,56,1096,784,672,1312],
  [7,522,1042,580,1156,56,1096,784,672,1312],
  [7,26,546,1090,524,1156,1064,656,1296,832],
  [7,265,522,1042,1060,772,1096,656,608,1408],
  [7,266,530,1058,524,1284,1096,1168,608,896],
  [7,522,1042,548,1156,56,1288,592,1120,896],
  [7,26,546,1090,524,1156,1288,1072,656,832],
  [259,518,1058,28,1156,648,1288,560,1104,832],
  [7,265,530,1154,1060,580,1048,552,1344,896],
  [7,266,1042,546,580,1156,536,1096,1312,896],
  [22,1034,770,548,1284,536,296,1104,1184,704],
  [22,42,578,1154,1036,548,536,1104,1312,896],
  [262,26,546,1090,524,1060,1160,656,1296,832],
  [22,1034,770,580,1284,296,648,560,1104,1184],
  [38,26,1090,642,1036,532,584,1296,1184,800],
  [518,1034,290,28,1284,584,1168,784,1120,672],
  [22,1034,770,580,1284,296,648,560,1168,1120],
  [14,274,546,1090,532,1060,648,1288,1168,832],
  [262,522,1042,548,1156,152,1064,592,1344,896]]

private def b8_10 : Pages := [r8_10p0,r8_10p1,r8_10p2,r8_10p3,r8_10p4,r8_10p5,r8_10p6,r8_10p7,r8_10p8,r8_10p9,r8_10p10,r8_10p11,r8_10p12]
private def r8_10 := r8_10p0 ++ (r8_10p1 ++ (r8_10p2 ++ (r8_10p3 ++ (r8_10p4 ++ (r8_10p5 ++ (r8_10p6 ++ (r8_10p7 ++ (r8_10p8 ++ (r8_10p9 ++ (r8_10p10 ++ (r8_10p11 ++ (r8_10p12))))))))))))

private def z6_0p0 : List ℕ := [
  6724916297182618346423790048784617149775011752773033611833166175575417914388055227350444531612197512317626067638581856757909388460387189429792502680740231226701173107011454948432480982850140900647132779545774782962848703687020387576074794061945796385519920166668304845076472988866645164567658206252471110068968448418335576931410814172373477050007892563242756523864145132049142829637792160925203809453879662610458177050476206433112204697739013432731698527552074704931008379471814403874622882955544885594017138140069139522045171465730452007366735379654781356758670984140690742458733399094455515750294298357223998775131703111553368956348639499575684276653882326400444845729331373328896780495439488694743266769840709243356752871356266400342208181323574793220658430560003651920025230375812544436858059306513824717495943038285551544677585854203973993801029296366881800814879045304953443311418218769460762440886651872678960775917805910384213654881546658629356279104415884450144666253125797509598013804672687814334795272738831205518002084964331331865989126042869060207355405402415926945178547620662026173910564396734318338762866424241604610107528861202787839203243678794263326720]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_0p0 : audit r6_0p0 z6_0p0 (steps 6 0 b6_1) := by
  decide +kernel

private def z6_0 := z6_0p0
private theorem c6_0 : audit r6_0 z6_0 (steps 6 0 b6_1) :=
  c6_0p0

private def z6_1p0 : List ℕ := [
  219791647044038702501070122552437715661908884818907829722046873627345029406986120306191044201587289932225290678828999298665198550125123460671271809650332033217637869350071055909072759362041846579346673296271869054205486549408164362071466548892245746952849506388908274861778719566330694227804572457034919900795641159902390869011272886013423289113142255706969923083226565113468642603292572524582594457728650593245249266196613248487557468762360662101241138028046695828014857754650242481455464213809843271812715605425975344403651560208203328576717976671129058680210103118371801153947867504984689574822267839949519661740399671248273591313867329717568611506719297633741426731105372698888913494084014212338020792882494521401188540425576378637982975643245853993803616493498432685913910250140581559278160143743159134263922615687130083019291076572436197469189464448733870746868167306029573040027588851764088609995355475968]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_1p0 : audit r6_1p0 z6_1p0 (steps 6 1 b6_2) := by
  decide +kernel

private def z6_1 := z6_1p0
private theorem c6_1 : audit r6_1 z6_1 (steps 6 1 b6_2) :=
  c6_1p0

private def z6_2p0 : List ℕ := [
  1115159161293403051793451804334428187040638632956921302904166657089307098493299602030439279901809468267110330864792653046107674755561499638044385146482028046047323767214626618975485310562673237519171467218293468769572890848113550855552254354984617108239728523257488403381221574752590209469564078720172887163708679841520563404814997045715746083960939455416214406921921536624629781422698933471790860438375274902366738062530650747127005031110289475887067270072340616404850312621564880381310453125703284170052000488694829550032605235699051690415569892890772403301525876763733504986156541073803568456962228716920383584631211524736567951398644744372674252800,
  579875101460659114280223137865877397361608729023458120126563087598122474911641116285358649881204711231044347076180174713892901899734076406275941677576280102351067606978451646069581900576664563656055755885749797643481541994903076490452583733885411077358955376416668614481985344591615844936190687682519064595791970696957512265569698654716875895440532583958003297777023947502778964961687138423637113004740968221392265794787108598999109348208174627648869328704149180548534389662816776488003282818897750639246827232870552782536242409977187963255672016993830588121274557426473522580572013516878258814929324437542588565460308744075578274564368870801589807433579485916027055687913484295946240,
  258847423252496569701049504301627654707954680422113955403020873415683581513301226989467153983845575626570114386726178199276175659341824028317830198371540633920980971475972346184100998787901283309510511390976739287877788771296490739708486309550715714343927764446180882148831546641329035462025468135820422631957922238213634813664567434176684056169572631183560263052659067836501006980499507105434635087308591783679039358351514248208990501432134895869469119344792587939563140367813208367304899664820404418793630426308000915779928226767301380782722826509919802304808635418149391573400963606371896724434015562499572665401174584497442741825601727026436263584332400701121634133636414590920427865164623744607431074926253322240]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_2p0 : audit r6_2p0 z6_2p0 (steps 6 2 b6_3) := by
  decide +kernel

private def z6_2 := z6_2p0
private theorem c6_2 : audit r6_2 z6_2 (steps 6 2 b6_3) :=
  c6_2p0

private def z6_3p0 : List ℕ := [
  2679179793640695883820927885822041785830820925692660920405829440081726609997639923508155855091119537358118210038121716219129615717374254285054465111275237676607269266381383743251960907250930226283743799342707890778929184516307913815053053088373985615047631685823551931692803693111349061607073240525283922155605971646156232617818142936358623794373418471862019753046389527775177705946489738865958422372139338905494461589508098310815808877944775324297733476352,
  1428876631316380665836741470127333190793857700226950094241590966151923898512047392799027441669564515231907036066377098531848257905898332142451576114868476566859275067730095093458110471456449035671031200195663351316006486627625162107728319175147802982929982853584487282757792273517520284029185515641983372968205109228627599923153042837749344024269764027402673194866903884555720265597561015786884695034237689726400941648413492885669294506986313320578147161889304449479082921515379331925483520,
  25741122193752592376517158797709080119050580084973688563764158971977281469821952000875474445347976197749198747207605746202622505215032744976409684427238593286259731459116491135916036124980790637322287288428257537730572061968911710860522575496039791088700289750985973115619825176325388384662845722199238760828874952547037395536988489655807559617739350557749822922151758789497928619314396045674377914006353295998786059847352359643801636151527906841978710685852535158837868835481782114503941205291876667895808,
  61579602235165225582589435504095093985864395440501228248514573952258279780434690956228765692637006568676130654263963490855642400080369758228912341662456329082609591442585501375594181825072538299980543621401122855474222720058755074348279338550995584129443026088027939859145917883008275125666693468010557522678951760886303626721329015616503200736301557435589606357951719100622513754067414741771668889866430141921924581851053369594553371924106899608891235633271430144039797507236596743361865646613163650257212930454533430232529076076579919945371825386759561319289112567648503314012029718528]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_3p0 : audit r6_3p0 z6_3p0 (steps 6 3 b6_4) := by
  decide +kernel

private def z6_3 := z6_3p0
private theorem c6_3 : audit r6_3 z6_3 (steps 6 3 b6_4) :=
  c6_3p0

private def z6_4p0 : List ℕ := [
  817825307213259608060810885124211442967622838408503555178652437857333578901801549567113682866261875640201874608644381235448377957027789777644306095354633001465897919619737833113637402391071693632856087233064820767592001246792270239468051165506494963812964392960,
  744287424115241924079559331059637776356007520146838281883923407280250920339298762304130350096665896257987782907400358038265642417357699667163865929749019800235097900006672138022408430133785865620821836553569351641675085494371092703545794184983343199680884559450933729356402730582422554830643200,
  19162609681551566640545338287347483760752155789089333393039932354991834286533170000704348796403890741326566934312515808137498438617579691711259121263577239913257051779319500305111461255145580706149579300662214783242020608605446838897565863755709841568531008279669464694266707421504084734046331647672123262111744,
  397017708917321223214884378778640779131740249920236240914013851462552473979787388775245650616199637050038259333808998218485330559153092233227709961277304182985551982236405797907502321383307738246219899663077555374565529893957381321245459494047459356825498635668656262652259763685347870934417470802432465020812424073133488623616,
  145654344725879641568711376408957448742841831494113460110287678591915254091668834329198802800379938019978800410914717654351200221320256220034730585278444170923046692723934638598884209746191956071200589492113107783329057711678053215529375767604362454190342626964216128016231693804444640568540653185415811240288174168950404941322490397667225316034986877514743808,
  500582899811361654986808435045250321358720326390304894877222447555579448797213783160444892256533473444439204264659267624972223638893935911488990068904268156459315372481072801498449784622760839259077327445945707006350451289909990450360104512607877351995126914546762322725617220679053110756389080144267392253660838342531699838976,
  500647774405640372508762309017810795266601301826388470995127732644874445393508909120276808849867412410021905998094662008369149223180444499493292976252068946629340154770409868173344585797762722429347341330793920249106107632984800784020619699221313269644974009251350609311427943081862467285399135880970368062524643456677010677760,
  2623800867628386574512791350207088324428600661676085015237320548540964685370186703076399638937494955263735102438694496351540765656641967418605047237823151898158960352910683386661727432287252954496243945014301055214387433014410146088001937614402541892687924837004483474495562199187290614500366144014839090377848601335335917258587898046240151780327025678132652971349689172627456,
  293387913345153622674759301586990763204526049897042367972320761418017111234313952072959525508304449696670002208636700453313536015116919691807719850451650180854320290047303651849911478520322989368808159707778159385791908017098031869877413203747893047779981645960859301803956783571202272530190292702996835588722891117467080601600,
  524184798493150480156263547569959973013877280763216267417631042642485290243085126155304328864455569852867938788661290394836330388219133034780077507073925011883082068599931915942227702650367904781020578440559693095075309531803450186709753079152366422167868453188610040418020979706045624888085863104029951442342944601649268776753244246992518507579205788178987908356750164757845808620021917414418134614555263299108704021266997932199798223827615712926536486492261778104919916818775145716083516957523679175194896051733441953792]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_4p0 : audit r6_4p0 z6_4p0 (steps 6 4 b6_5) := by
  decide +kernel

private def z6_4 := z6_4p0
private theorem c6_4 : audit r6_4 z6_4 (steps 6 4 b6_5) :=
  c6_4p0

private def z6_5p0 : List ℕ := [
  38326500964177173326982234102986575971645480907888541977957623668845627290366900015791678196229635726083062354767129879536784002444675995996064609695978743130030080,
  1209055951834981574391772122253680645690484830399691093051721353637893190324401650385922591959944589778695247340736277532877973989720898725854703704205172118835046651237780890660864,
  45140023409940551666540451438626666437199272477648241224481932537259331791775329599970130623682119066957611923432106709363546120055140205441202888010274315265716084263174683936943442127458170830848,
  2246501604737526193948190976842843881832559975384381377606942459218741364654803917318347549738375195937420831300768996024279181217602200795338780959162537953401713049569573798420480,
  45140032333951143075560251511020105485083928466404824652092850062809769729543733532827374027187376780112652685267929942737911814960237670134070462042041766687636978806100305045024598285884145598464,
  21781542753989285907065673891876326602486273452013964724383482365994727144436769732471014927291972351699673066939391794892628474878200795241033715804490180971714950559151469248162234709462030094336,
  1149820412270342832334420888181355226442441992965763574018207725336418688457025774158394521699567049820020328701995685124312269923865727547892099005193968115983498998876733338008138128546058784017783272000653950976,
  1382994847685154407130505274845804791177819178387109336251259039154215174209822997340874011688782539213132739845066428688940179737245110281036754260135162284545225667141615004327275736123878018541206949389722317535008800589691901167725680530001612429510331996173878747264408513607528850855845888,
  27788686891651417595137108739682986378091999396419242529314510159668540801706628799793138743540885290605523114628498948430479810240310657977690188320828845326286009906540526266741567482416186675959019810228511757042306542164749354741946826809124277439429608094199119228556481141800874019354481679397159225860096,
  813193631997594270123191668808420237435051296953463575171057689697953342432462004779742347900208569889210452694697207406213445534636042987355382142724008228620360587343791930230463105765007747648718590471521308672]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_5p0 : audit r6_5p0 z6_5p0 (steps 6 5 b6_6) := by
  decide +kernel

private def z6_5 := z6_5p0
private theorem c6_5 : audit r6_5 z6_5 (steps 6 5 b6_6) :=
  c6_5p0

private def z6_6p0 : List ℕ := [
  16046418990867840002895485740128826751446374587985166082885063053045902841948269415170320188780437400474389274742995088547370900837213244462711849534306355128105153525654536015908096539735709641034321300819946851442589634504845543368182253572426424765118732723454688009349419147349739893477851502384454986149787038272610813165415388333588906163579310290509021706313248812811464098471776594943060033869265513103741433864296520539271177597948425836615096593855071297640731014773931044312435442213355676913560856273414140714023769290979724151552320052364575486941684664201490804876399038999450836195302416916972741913291065755855723148157339898637482273216321750899577810344182222565991281927011450920176167694493944934871229236377751040,
  33950355297027065790191019380385181374939260137141073001432554127711568148200419260851468948251954780675863231521113234616669916604174500370907599269310403431558370794748057100399535067978793293465074072761330475442061680091158254798692753904606093378762011999427722606639316718332390787588846960827410315905899115735427070359704657396887966561225729047018810813037090705367378824822405958484968920669267519589522239040417947649951327008161464263220928144201460421412344523592866241597952790210141059791187048980072095957799965794691704448348168876337751200247829327337488218043524417778937505087077200915272839267977822427995093817864927154434128042329003852554957146863732757026405964907039870042491423839359104708064854151720537600,
  1640476709361013711538053107818064220261842212613004215152138653106479369825589807643729645451668112047157105985339573371863264205421251157737549004624148410067486299860216509981805554065537259749483994401328440212381404328762709367683044912367996458131501744600307764101626692948735922936891200861001924367133938804937535393440,
  23224686367894330878617595219312583853344520615119770286635083139787020504512042957694586916014539568581260592334841453280066190253059763507503586136332815874958720847237958403721429336334879719618203447263079804190058723205869421609761334167279026879015073104743509877321694166127690415875412717969551800140900457603991843234819319590770409441631897532477686667295499090721669516558011162361829103643476190333546656614801296076291916137339317544226871132142907340957156952692679472716222973162032259461386400494479447249790098601696401095849000249528828949552713830488363489209333168847342124044459079648372805559748506089967293563581027534129453010432,
  3952,
  54321682265038776998770957798299528830573603492391139564034942282840944452329835810747138687575144436409905108388538133282024690744298963132751709276956620937058774374765940846981274739214646542718334871985624275136254513643440668886068309741875017931668645895741577990557439953210542321442354231491897231236778601313663080903935948915484470782593319348872791305016605594079276027364856453022560311676418095839647731580451333710574606988020827299780745608349510615481596169619831681725806124304741736972842738543824869507254523915181142034871543947979908855542785861309408478431139456944441567498520874509740227520355460727027222555824823661816734024619329030262334640804693368852258653179665480100349730893604094417135097278640430592,
  42018403454546489487142392939898714928476084342429828266934278009475601771594438520073703702945991931365004159496848953758344187615177328388149668301847588036162232499692337990134977343733456438920504124545568878195553604286161039068901487319137243104528163258992280822657257141201454712189380613677868650371608224479742974776754167543582633750704594169309911953680609471611759416202102466519783371205110638603914985850990889619467248353909666424373490202238664479829415684802557988615873002911292726927805768814134074947615205429946251386501666045495790871982182792641396017600075744775774025332344150308399770741250471337220018713544388403206767578624,
  974575429105295441721795287854389879704178189105127491561897328959248983414182660390587806451870205622517085104647947346041595634322834584187194229041205596428214414375819232108435568353031481994319963889129896470993018107465356184042702157563232979923826877132241283262803084952637168444971980191123664940775732437646729915942406367842506124390381501755262751861620197870267159353283990950866311076143861930340279087993347825327412849454784782367635752533441173976782990725622060383793656771030985761588639537576156221894764572326017691774597775196884246933346303546291037603533251090599565900482276406719654531845223395485934834974526013957451483116237337320494272000,
  124356193873273933706122416440767728396954484176418525972063744450564851291608162974523303583892720817455899426890954934328210348104927416887001962491456659014437764120752743278675559102441884349460134249237744857651604544684781753258941353153406731282306763695827629149571374927423757969789723093873219606907215682170090365523745837840591592874759292419311137648079149674624863952077407596411249798822756163670653284130999889469288018349988752033472875249025958166966964764837545780090142094314379642304397073077954255955292266754765397543451330610007445731671314339361477321583243960907693509291772452694253903425352297230308479244534185096313519660741107778470921207818699394700450406366618131245904178627975433921295037648457633280,
  2858514633672130096745143700029897984520434525142692326244281064476935625260500062252146916717724355094850355569204172402440002660364262813469799733249442566176728362644598449326701514042021413753126148236966888305913997726230439433055413705182912,
  24309073990211072534106948732690427855511861527633575079858264804717571415914095391425165252136241438270512975433784294251873233381011483151290713838680299207242060842246303016877360256157156754924548191827154792068454805089822819358284301994327747322151890310662763211133501819842425813803846258733757380536932238008986257301897744902117005394109977093707796431633190218648098449508077124055060944975724757915533913529822339497298044874281419146159652646914121636118344455302745586703112601940284883704259233207941517129897581573787703763724172923955210806683106720685082685501204407545355887480026390071820773705611643776718932974726837246500799456352273702641329526133918741235305984,
  253576540973858710995729242762381728440837056961786738798348916129293454979278377251790911052749415500178291533114075765103221513413208656749210663195617804056588749308382394522351524279507021865544203407724929673133070225278336774056230657048774170673442641343034929019607875063540161049156685956890704897484666934442430893707628535847345547011743483344645623966582633769285716187014007016725643547897031601018026792906477181522103565641487297060572216559625489320881511729900085495268220703314937434683593489487064057051996882606518887483393125985568053924343486161836704685632926206830304683878314774864467459015974400,
  268057522326843815414716178423879482625855603007250595864360797076692518491800551336408357393624472488217445644004102911699538038862106793276787172278046741403752445106547690620761885485374744708424930503776319137518690032447113694526196283221545397506317437024324152603936332745235831076439041989456831449493629809156979046374892768040233154050380832227798522867675281662192646384630644306583062706362279550957711871807466048461184464974804108637050605582315501508431103764989224093562053085974039674155955740052193191842606155419288097222263241630110761490770709289892534535978592964850682658542964741823688341356289536,
  90383963638700633751767840665200337154535243345999004144331214725089925115909497865667475151935367405529269052863525221101157443193005126946892235260146477130324290739446602432918855904599082413022726024756321710767958623380702167248870884188906316518969510805994365186059828573272281069392678535935384978562674434761213643968689305789729773111457652317959189157150426073270170960599726785880183175589659293121849203000028771205446890041227494257869800331646162572074276443996424450998014213230197299415206598150834732947408901435369027607354265023348119634292075958658346689037986042940933475728645150523785723138848056168591837097045474039610710625792,
  1466517504472284219357108879366293768521661600164090228214981396328165075069351881699383031840987770011217383815559350169305921247860420543655162118820590802004400917966596557413985966384112155443779689915667126162934326973211299352997972866095615243737448981732535842806772788731638878698067699139070516600514780512467754962733796341574376237581606369431802614374275593393611891157653021104092964789043533330210677748702167775154496054482238761236394186519457277850153922048]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_6p0 : audit r6_6p0 z6_6p0 (steps 6 6 b6_7) := by
  decide +kernel

private def z6_6 := z6_6p0
private theorem c6_6 : audit r6_6 z6_6 (steps 6 6 b6_7) :=
  c6_6p0

private def z6_7p0 : List ℕ := [
  8029634548824422868185170130664606482718856505033503239916358435070885885311481022478891005648712038373903144998101013685669906614521003035834419473210123644143116704411887374442885697914148732413044198406541121694107591754125881605446556837286415683537807892931099879503704131097260791933984562413292522279733089833991990047437388698470063616,
  10178606404085305593924338451166520607028617300272890162326335242179735007687647533378289750695158412477313310927029380172485651426271875286124829566755206364818184532461609484533420526727597890005216321202363327876247932321155076611479535930398651778872905587794956121397445183843164899339664333427157786655751669144341056984528968614901256451335574656354645353865714602094080,
  16236820284059165853372480701966532573774158229292611996076763934086946706999092966697722479053550481310933160556760933981631937003094560533738186936563975988393042818530608560818855875308829363928101484527351376981841614903035615659104469433340201467765331407978362957467925705333640964535015337811879011147627059383148683452071246584512921435046865618669913386813131398852096,
  9685613058673957987565069235251332624461623383824346235499319084756022226097058750069117975648481112807489237493686880709252200980031204794104700823904227374881569833898062972881783707261177799681487010383405688865483969557947133066505942865541033402343101631906361345745575064569332356392095232,
  15788430343280014833398034570205945118602429724705713377711932069272482578319332648399898396494756172168214064206850858531673276912688783007461209694561777594162998772366787984155693973382509835191298708152408097902669713787978063857854042990654688463417567080473081944453414227262410676851401643103065340211476347971884390229387186539836094845827231853325804956114087059165972435240702701215668142167957317653100395376501487191105643634225416474231053038493428208765068604047046571158683136,
  132907334638410078954721950683575541496279623805595354529237442132901179550437724861787880712155103174898703652318153428955192390365215462389154663761793612615067928913298340283056627942877750267857730908174278418837115923368787716,
  137366891689124319579550322540402765018525628494113122541089804335619839726693645389636377291574713829170018447008347473532927961988141926556655882515209057802146875036514216667572857726321852562730381680216750206922806454921477892,
  395262779655464249437451111552370748297254443678735194220713042398744882771673995868251821568055254828117951192514827462451544269951934975689004294232506697424004127304994265352060592577794531331844,
  74005757416254716030335645831061133780391799053901649593567260983568374594153067351799602489896668591348447322464641849198021983245976080620569431812,
  6199512521774923790930284758136055789817620470333022471318847479422998022306323467780364051918311213422141895714313468628541893861801173720594434326636200450023171916421661122485502365572877937704494933055113281156,
  348539128257357996872334582682230641778641158606787161774393904918146651688209849652741542633142248990503458863890705719852207124653744836991826549935175676960233233645903944761193705469526203895428,
  353484813886860457267375781867995952535972371765817460827561255621350594799365445908608365457464450567843519373686763425807626544843936434664457018312926275279559979505971567357443571676198247534212,
  3223490110885012087515404838587573747492735990536495495125828858694898967326534723134580391251502737292207240378496458583239448268548,
  30170399280907199058461004192503730613365871889425682959279997053709106366589902596766681796455017801912636821165896791250712468769532394462424335790011246932219035494013890950972151341280579915884776652919668779871344166841327977619341373675347006705141517879022031155055225699328373518511307827037963390470476666899356824251248303205938747634172871003468074997752942119890432,
  15114142187257455125910118993955857541316383273603652401367013373598767628922917516173939836302032740347116814084785974881768772215365543187377770253382212378060898216571668195348649519719930348207657090368361194146341590852722799399576949536356646903889309576533213119116625859562618209726303744,
  15273809412020232719705940271480586260360818943921291663417834621671620834272174390349723188821958724708317431774460990757115425816915813402223834415416092027738868598032427535747826931168842763549719104183892182710733166226336909150803272593219099086465105741442304037418579096435260856774888960,
  527451372338560297830613517526556376010296644175367880189732404312003130833733326433368507055526144459940887861390575875975006215454344684900049709129790599980513875130220412917895998510484530067972622294377703163077581740771544452145487456306935903456383457784156509299686658103236263840636827312070374213032240813290054513608079064231009109565627169608752286391544803709978816701145311088128,
  2028909625792019210345368645752792167448724130752976728221019394520333614253054655086493631127056140055717714702454838726387107103341598994129730951087015658176015287326218646464272711924646440567202272509632568419078549031906079720267062552467540124485642502375790550908379247299859261677968070905316892244137938229675652346304643825403777741807287297730813440,
  10823500717154337595511492435381205143324789576434014872257013073993272542674503531703746277841422614617437160326731882690046651805111066232991581552221811363259136558380514957454555451347966161565732585872082091652,
  610444585025708905565152559086745193092026888973646087430057115105446312648909290635216117710273901959270351460636296409279184106473329617932821966679212761852158020804896047398987163220191909789444,
  619514716973541829919155931293939446549464261264983773013079170989507685683008643195258736082395276855973030293670767141760888233137075118127792142998311018180320174776335130898052110581733127110404,
  47880084159168871900088163188097308273707069885921832570682458967814,
  18263774759970839796409496141318973513478892381485523647398519498414747007383237957182722594596720322,
  18408752143812749158179385905272604291927700199387551473057107533002918950979140015298543792802512772,
  18537445362726983983055135602812566020119963387740801848695890776704088215842805260249333475949166468,
  21491632162902251594984565485646571006494284229769793810819816494501564688354829521377103294110026727148664219074106793298680517736671085582603167974606234620394469843694401902290549498298850074622506916746364662098273681801556163223799539742854108033714835108602793447228610803909757919331102208,
  5350217838922962145313189915188947922296628429485818595699613637692341680301766697948926616499119519829685176387938187502967242100418,
  112411144503821584320965577982351354207477437108558904522943788305946528949269875208523796678676021517905129520384056622955246851228028619993318956704,
  179991339866811904195847047915769570,
  178695780845367442056748771424874436,
  182587470592569689504590754041040594,
  181291924482452980849715373169196948]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_7p0 : audit r6_7p0 z6_7p0 (steps 6 7 b6_8) := by
  decide +kernel

private def z6_7p1 : List ℕ := [
  2154601970503406892250205407492738853605452410160489981935666411275309007969529236170741614274332188403209889218767411704799513985135100048681505036799936944666644100,
  39851110062349696038806520506419385089094468744799168124037533361699587989987731246436132781310359882901103099991371850371927611453667781248427253309173446484567199183365000837271076,
  2283330450278501532442236126919172380731091067179442101932185050919882244301304052748801700717258973618375734487811040096839684931776065542247395300406400769327173192,
  4034,
  3827081621048934722006591007939508059207528209256332,
  151829840745877575738259819317096280187609486730484488389890137369450014106195579526179714865647953237382533954758782069270705695171937599721237452757065166413323808974274858383109165892259726442895297990237596229458130678377441572224786860694470490860895148373896450697445871872641235401429877194155944845387742290262944949575710097321372028416,
  2312953190083337307730591394514566711061581315701410834877925779438637275830614058651837411074266700871209705690477647933394107707888465680634685050305978502067850884,
  3120893000091614888636920191130711587881790948757656160587569144997399275187058600678754516804983353371029593862037568269165581042567679572580799318536586134767797355870069766928803767247617134053651669897422067042822010020352308106530241588746675211069521990560492295310985130011878737742243865724263832287670415641708328145783415906560479616942488301722471936,
  1067669707162249257418338504454636725800513398155003656345605883368050534862379123870575241768659063946048200230709417586866048443702929451005732884059488984290267593523786504329709540955099888211685718054651879307904914682050782967349911896023848373906060050716242276550928279029964573846999471135787053908087182187970831772654359979904934147635752220825234897121452992596012629124285888400896,
  1084040277257848020282059430647822102265812866177198377899940943534618110726387141099587797214756998467101786195374926843371998650016812358661647970449153533792501182163832923895676519867214822430777263283911124359230641737469000378936594637156382254264292360546212189852256921390451506259198209740842808864291512022108161251197772877889621834462387406483614240929241131471679795549129069891072,
  2139391260538930090390612060791052075655559240097043648953806355243789306438348307313245470384953099853613602913584744549729667504512712523225449001035344557308087163917782559303425345718983397508349823304337434364959404940952565379883738071607040555294302701104959074380203034023961711944504373837890691200716085769944670470534677478884323831951241732485791896220123492311002483181198754460775055292608376473386392528640237221898735729273691364476499905028865592997709090304,
  118726367937008040327301313610611233260661410219268575566128819877833007380262868874465908286214290843649911929641536077388225785696988955605011163762434473555890796807180986593530706477164801436012521564974019949111164733210777278656968607554178182826771229458706753365785669499714204983536452693972829786356731883578357962225261041880134459847397785689037121087162632306712054985630870350759595257084877953644336748028155300475515292120075794724207740587520,
  2221602389927607146316492337834120400667476823878921250612796302239359931034382970023961278216540119013336401742200467731176913988736457155063652701123178683934048649977278515243649054966058170365961457577116377255095210880593179897506210541740679896803722059140705128383812891075062671111905372348815955612760096611372900884711927765836286817403222762623193055804715697618486565738601689719169691985423971253287613389400482069034052765103617706309364946647491895965013773824,
  394290683987150721981865783177031454545665878218502936073662192060217356834007615595604486853359283622928598547367443260724849391871301978156660407744059576422787675902746440205465121629754906247593869309160515126337531451231392348756728566552976047163763812303256260949648801446996427484116782026398164039648495847197329357728137324584657295528561120617516449813183964892282685700960300760965879189027409540060446495706582528,
  3969,
  227382755262097979538221311665716609315849385900288504586866106702289439264004330642076339638477137717173431991150525311384591188417608772390045073712121620710405105466560661773421479534235235116608193606982172397070857431623445810931601114654244073892814743684909665843883155338644537621511902316810252296153320241628605080549426712439382216192,
  749742337267329846253545697992577838355911043892128737440009031101995212964013812414958672201629489518287077947493843731297990029842279951776335262906662037827991849455433105147225358549779843697768622253651027970339782954792485529840919959274223050518297244677000219829266299012103215873470183357050772523126272,
  82271117020347067665823787207490606846229215488695557308437298730316924476657340524416459054615043172327061492886034618294711521669182283313542705611669448548330463649181556351595573826172990015994809325820945358733560319922647937093603889284155045914139736868184106849264966075243695315794692057238566567894708289304323421661386155064753259365835055751587046648018372394028544,
  4040546579329948776967175324072184363531597744043913656765588848023926320114693543099863980081768497759049056068515637504911401884256830682131942426215342927895400068,
  227492062737649862673696465449909325733001762047438318508239388039698831145203572383818579082981100489536446120812332969875589908026951343673891163780,
  4198921991951371990943995392889511598251901369061270962876299544063841882207369910591549362520889051975212805665180292714125872923410514026779127108258794380149722888,
  12891934197273417196918694440262557250215407269638358096122066868572894608662318025639692165814590978221099352630939112038796923833988,
  239433481557674300551981630135886701145662163727054130191731138352919484598358994558570527261999355081778336523391367623739986284605860984563129454344,
  4213304869040407537247123095908783401225890035628849279735577033385451572883740176643656216226748785078020188185626111931221547737399128691016801167827921875406753412,
  4314094185091677822339783323090743546772944708525000500856889563020939348449545829922254515729091316592239473056143871500911464456073450072820700167918611989381844744,
  6258990824889426664763584609210739358971990081998658,
  113173718266715908266261788296860797572689588071422327074306331315980,
  3974,
  1947694175901082059979278381812677961854726467067639784228538971861235980461875990404,
  2046338066406391096591270363794771214185318925230966818928989100576428677546691858116,
  114437465799576141469185917127273910300839383319792416751489973817160,
  114858714966250370262745641632597486634648056968328740810724911157064]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_7p1 : audit r6_7p1 z6_7p1 (steps 6 7 b6_8) := by
  decide +kernel

private def z6_7p2 : List ℕ := [
  109357067019213056808412320238449592013870769131258939655093620903524,
  19503214735307902660,
  102642506783920076126701330268481808801730659785281706421358059130760,
  907940035527940777749385778910331099226035339550440404622813683742275278431888668631341518107971838347724121153065205444901828387108944898422490137718170944550279252298923412048593035376724572869904998384729160905182790156698943354735765362186873730907946629573016199574751033807768454453865679366239587025423872,
  237881633646844094979099023988315639083717831149694257187396106328897163015527581910169152873512730353051663945052026010557913656253184148276594675336,
  5602857942559179737857149286309371278640151180414660,
  259458759271124678145954631642587203271551700364957282213564483604756046799596917989557715242451593286322271092398120827079981195276405064858813402692,
  14535943203950514985495452997501950007679795353889234739059928300834499824182575822206279948826470556728531628070581422366453611433604,
  4846759012083151967158891096739509027601856067776072791050867103776008236169919933048194344694513437849039261064225750506457263091198121513987869272544913529022713480,
  4034,
  24331056974471958468,
  139712030203953494850676164516535482746000858648067459908339532631748,
  45475849140768355989715898109933156652366111743618918976996040322005641730482205897484272747828809412,
  140529845968930640559084558701018289213747622673934330652664802840264,
  3974,
  24619340995839987596,
  444800991350273861302518660940763020,
  135499845462383790715168151498015337823084862386410103868671177854852,
  141818680132124035739311121634353511530839759710470472122197838401416,
  319789963924704550639624216205395031188565341858893320966735590516805383020118687730496524578207993776613465226014385990371969919506604873595652084982078521582692489671436281665575332143805973496904143687284488067464223758802906990799826650854427840886182353365771987579105822553392385361044971269937175368446041786096093435862839419344852684288,
  435714417165667460707414129963503432,
  5019506719975729422384215679753707517332277827883103226747597916449636512895827821113320597391117192825579111597357693341696676219339099490913823433633686919853383204,
  286630467274836023630721947922659473598693639759822467637628160405708890386934516071807107470231315723254186279509140318310496513658326259397214350980,
  466867010112045361269132274297933510,
  151928256039069274754380462311916078362717428996414887146566149410502,
  8480486158557784037556154162941839451045305172299430,
  1722363858580792379903305571823288660995321494909694171220031024186973524526069989921872306056090824144330887048369279772742419941962729381726214142799322055417356587083949237297684503122678013509140,
  8574016526916161218238013139356610180432509177892502,
  154034398504476393642530719731868886627543784270824786685372328513166,
  8620778207743955091582368198472474087174075723222630,
  25051686487053242006,
  452589435028091504089118734530318094]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_7p2 : audit r6_7p2 z6_7p2 (steps 6 7 b6_8) := by
  decide +kernel

private def z6_7p3 : List ℕ := [
  3983,
  3895,
  25195816332711628642,
  455185588702585817900471777636847554,
  4067,
  4043,
  26636948349898526548,
  4046,
  4076,
  4046,
  4084,
  4084,
  156561996776766119720439614099478181172862021372164347667081594998468,
  2827508083927440445823379832283480967847982656798587239596354165710467016228813737572,
  4034,
  4036,
  16931540655833970998243901702316929494931087688804041330940289958440204228561053890605653753850680557901669401066663984165100789501512,
  8971543929807605696387807505907506301883020971413348,
  162880831190518309645112561883354070097193380447365485733574527225448,
  4044,
  4056,
  163723335549884433156677826292948151176633856904218245220021829701320,
  4068,
  4056,
  8948166680080138111713474856443974723574080682921672,
  27501573648804810444,
  3992,
  4044,
  52849810264736450640535650840922228833159955170979086416833838730869316378614647559038885665171316400,
  52029524615156334242297109604485861879860516748878393555811670350661752595372866884302494478383455944,
  165408332170974280941217856167439127099753835605187580411175476137672,
  166251119797214626919531425073676093200241505056573105146790420090472]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_7p3 : audit r6_7p3 z6_7p3 (steps 6 7 b6_8) := by
  decide +kernel

private def z6_7p4 : List ℕ := [
  3764,
  4040,
  3820,
  53533251284282260336634090979789099873217738001093996829888213803772440659536121904444269504803905128,
  9298919606482192088154901996361540765249299168693838,
  517493147383928551585722719906369070,
  3806,
  9345677913451809789686926558989675280415203405270798,
  3774,
  3958,
  3950,
  3960,
  4088,
  4088]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_7p4 : audit r6_7p4 z6_7p4 (steps 6 7 b6_8) := by
  decide +kernel

private def z6_7 := z6_7p0 ++ (z6_7p1 ++ (z6_7p2 ++ (z6_7p3 ++ (z6_7p4))))
private theorem c6_7 : audit r6_7 z6_7 (steps 6 7 b6_8) :=
  audit_append c6_7p0 (audit_append c6_7p1 (audit_append c6_7p2 (audit_append c6_7p3 (c6_7p4))))

private def z6_8p0 : List ℕ := [
  765935876303203422507660667538255976912979973998622397288083227019130660177353565144986378817445441,
  1457461679182598099181159123523127281548098359650842427086177186682359780875952789740273491941469761,
  840350446376783382,
  624178759444148113,
  259668664603848593,
  3871,
  88499108313575248890999768335614577664251233461348912878879001971247239440413761296,
  19032648963715122833767414934740881,
  20254664142335135620744391285743505,
  694743527416136304791423999264111302924471119122308434958332456636148565760649144067092730136053293738741899280506127147642422103552,
  5333339574531309112867829599817546668873365105140726895287673757217,
  5729906172845719653477203971339357392110550982140080377783872855585,
  2961194596916381599554556994699271763097594343855401151520995077408033074198799666651890179597610561,
  412968575738111966233990597605647549569211240029729,
  10785494726064392658855907777352479123456731740022140130840010763841,
  24503683102636578889331712892234274336458850401731150355114818202416388202050760973152146089853993894271585385263620735656463264693019155086767623680,
  255442034002796133088030428089977049568669407988616896446889064784705799855905451585,
  14997691119320293756558546807458219624331165795279124916180865003073,
  2637535380598955669,
  5558589781570760545684535299675086681107247474187754433362814628163519251522241354501904963746405906,
  54003979782756707519149953480072851,
  3989,
  48888317606906129223557225424035602,
  1993273046181552019,
  2353544523696774802,
  2065330640219479955,
  3871,
  1488869887899283345,
  50109444950420817502806825328914065,
  102598366596157152262861949300513543982682739722922568599483163388677429233896280002054621191620264449523097496723216,
  38503762183220727233390306274848657,
  949459477804272680065288550389184569129760974974609]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p0 : audit r6_8p0 z6_8p0 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p1 : List ℕ := [
  3867,
  3867,
  388214391755819824094459014439347336386354032418337,
  18789228892874739292194175629905919113297191521546006964610302946881,
  361237097423719403336317753616339568666813464929905600311382395166843177616604864065,
  20895179452759496539018323119866043473298986340295774489803005111873,
  3646341697129946773,
  7472434165755896085750179791997569839187677194833287982018300327252168716812929221134391284978687506,
  72177018787628604218990129221742227,
  3989,
  67061356611778026932220279107297042,
  2133166109606748051,
  3362350840227765906,
  2205223703644675987,
  3871,
  1412590169210695569,
  68282483955292714562951532670824081,
  137075122018002323487450493573274746127772003907062992514367640762925984439442038358816604665094241466184788619566864,
  35831554717939619659257384880250769,
  1276835844566394931146765523650218511555411889630865,
  3867,
  3867,
  24265172784774080713628218727191151261867829393759000802823590129217,
  3735,
  2421396485741686675,
  3434424926923337619,
  73475706942246285185214056736239505,
  74849840192893686869464924192518033,
  42321628685427892003612520865607313,
  25107778812683167973999580204412285605868084425515572496485799112321,
  78741494194344650480386088839949873,
  3502243834916777619]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p1 : audit r6_8p1 z6_8p1 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p2 : List ℕ := [
  2493437518385786515,
  3965,
  3866764792069033758,
  3900,
  2857958475538042654,
  3900,
  3895,
  15138324887616588249052938664939274,
  3963,
  68359374963820846661772537189568276,
  3938822793789194035,
  2925794352607543091,
  4366948367981551377,
  3961,
  3722649603993177882,
  3867,
  77445894538792345053269788729741108,
  2713843287462186778,
  3867,
  76147820324158637137330848116444980,
  3891,
  77445062416656737069857393443282578,
  3578540114999193491,
  4010880387827121971,
  76146988202023030090667175323049618,
  2565511673817542547,
  2997851946645471027,
  3867,
  3963,
  3733,
  908170518270783123,
  980228112308711059]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p2 : audit r6_8p2 z6_8p2 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p3 : List ℕ := [
  3851,
  1052285706363412115,
  1124343300401340051,
  3867,
  26395695064294501139229212222018587559086515576355222124506042609185,
  3046010832285035013283906151733213970628496814432429882288318201480775864035816134241078741027192134742551570318449388878153880178176,
  30162667143943606554759666456552333781942523616357243259251764239937,
  31451097212326110954548928133380361633468531126285358989721115569729,
  5447781548078206612,
  5524061266766794388,
  1839438687622703302654384325722471110337742395154194,
  1886206740017292198633050669636805909174386363211538,
  588898797703082018900968908469407092301450708281573030271161297086247004365721382672,
  4659404025568112529,
  604075898423595526425028871268008318162381877945583100509421426664651940484534771472,
  4727239494955380625,
  3867,
  3867,
  5087527465145020304,
  4875576807681896337,
  5303700247258804112,
  4799297088993308561,
  96917103079907722165599628947365776,
  93022880436006601516259350738378640,
  89128657792158607485629231366680465,
  106003602853011870253690808011333394,
  106003581813151428045104765435387666,
  5884377425131015960,
  32268910999923901129812611732148400250912826946147549646696223883152,
  5812319831092104986,
  5668204643016249114,
  5740262640714977076]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p3 : audit r6_8p3 z6_8p3 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p4 : List ℕ := [
  5596147452639121204,
  3987,
  3993,
  3987,
  3993,
  95618734003432088851820363567341456,
  5163790815713308561,
  5375741473176432529,
  4014,
  4054,
  4087,
  4058,
  4091,
  5952166091671277270,
  3926,
  5956371655211224786,
  4046,
  3994,
  3994,
  3998,
  107299501702707327365361105207627468,
  3994,
  6028446841152015958,
  3998,
  108521498312226751303980553091485388,
  3994,
  108521493747587308957972568413965866,
  3686,
  3814,
  4030,
  4022,
  4082]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p4 : audit r6_8p4 z6_8p4 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p5 : List ℕ := [
  4022,
  4030,
  4022,
  4022,
  3814,
  4082,
  12257010177749587533160670210668884422281399049982382300382568864381237106849141746688336990988934721,
  12940526029274118192099057784096788591918991585218493358665610898718440694787829248250183061996637761,
  13616033884944238211115488117492317613994861117668472988616325181154892316042994770801978866063707713,
  13897448221336846567502651204088152751995499547263249907398731493972307310492121394748845184479403585,
  14307557732263500720717375278612848015132827895307292784285283186402381021900603664308579559297584705,
  14572956077036805981148310363653556219499845816746940365797250945220798565127739958040827872613043777,
  39033164815295037933897538254839395596446909070174278710958284148257,
  3735,
  3735,
  3735,
  139752941703958046922386417291304595,
  140974956882578059484746362227203731,
  142273031097211766896282144575004307,
  143647164347859167139381131272724115,
  15119768246486832159203097407434281967028917968056414224277083734665481552604502717913310143556103809,
  14709658735590017430971803600106479616809346727920477481251314633952161241973970764029125962684706433,
  44064190146291169742244890496256471830470043359128887759393270017665,
  3871,
  3867,
  3867,
  38190557232221808234251622521596795420601108634704622265264021450273,
  35663062231808636800310130937907906138041170685527032775017206132257,
  6456621751882423955,
  6388769789820739219,
  7253460918275874451,
  7321312880337559187]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p5 : audit r6_8p5 z6_8p5 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p6 : List ℕ := [
  3983,
  6821131846722723475,
  6749057760010378899,
  3871,
  7541707787102002835,
  7469633700389658259,
  3983,
  147539445903327699386565168384188049,
  3639,
  3707,
  142349605197583540851685970950766131,
  139675925973294662452405388964806425,
  3983,
  3871,
  8190207496548388619,
  3871,
  3871,
  3729,
  3983,
  3711,
  3639,
  3849,
  8262265090586316555,
  3615,
  148763976579375418100547566084038289,
  3707,
  140974000187928369431595607085039385,
  3983,
  3647,
  3903,
  3903,
  8334289850365709910]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p6 : audit r6_8p6 z6_8p6 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p7 : List ℕ := [
  8402124288960826966,
  3926,
  3926,
  3942,
  3942,
  4030,
  3926,
  3926,
  3942,
  3942,
  4030,
  4030,
  4050,
  8406329852500774610,
  8330049103020035794,
  4066,
  3938,
  3938,
  4022,
  4022,
  3678,
  8478422618043649694,
  8550480212081577630,
  156552415900881922669818215088066314,
  3966,
  155330401969232294046964454125670170,
  3998,
  156628495986070926165443241206550298,
  3998,
  3866,
  3994,
  3998]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p7 : audit r6_8p7 z6_8p7 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p8 : List ℕ := [
  3994,
  3998,
  151359862715600061126724930175569808,
  3986,
  4090,
  3694,
  3958,
  3950,
  3982,
  4030,
  4030,
  3982,
  3966,
  3978,
  3834,
  4022,
  4022,
  4082,
  8766635414593277654,
  8762461668737421138,
  8694626178178420506,
  3998,
  51224714032767581698271951612724695134009387662653369529319778553484,
  3994,
  3870,
  3922,
  3918,
  8618346459238174490,
  3854,
  3942,
  3998,
  4030]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p8 : audit r6_8p8 z6_8p8 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p9 : List ℕ := [
  4022,
  4018,
  3902,
  3966,
  3870,
  3902,
  3966,
  3902,
  4030,
  3966,
  4094,
  3966,
  8834470883980545750,
  8838741387426008914,
  51670645767801628557709816673494463700435962522429821713750397423244,
  3994,
  3942,
  4022,
  4018,
  4022,
  4022,
  4050,
  4050,
  3922,
  4066,
  4066,
  3938,
  4030,
  8910750602669133460,
  3788,
  3994,
  3996]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p9 : audit r6_8p9 z6_8p9 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p10 : List ℕ := [
  3992,
  3994,
  3996,
  8910802005138673560,
  3992,
  8978586072039689942,
  8982859599176601496,
  3994,
  3818,
  4060,
  3836,
  3992,
  3994,
  4018,
  4020,
  4022,
  4072,
  4062,
  8982856575502847824,
  8906576856813277010,
  3938,
  4022,
  4022,
  4050,
  4066,
  3806,
  3774,
  4093,
  4060,
  4093,
  4076,
  4046]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p10 : audit r6_8p10 z6_8p10 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p11 : List ℕ := [
  4093,
  4060,
  4093,
  3902,
  4093,
  4060,
  4093,
  4087,
  4054,
  4093,
  4091,
  3902,
  4093,
  4060,
  4091,
  4093,
  4093,
  4094,
  3788,
  3992,
  3800,
  3824,
  3964,
  4060,
  4084,
  4092,
  4060,
  4020,
  4092,
  4028,
  4028,
  4092]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p11 : audit r6_8p11 z6_8p11 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8p12 : List ℕ := [
  4060,
  3832,
  4084,
  3832,
  4084,
  3822,
  3800,
  4084,
  4028,
  3966,
  4092,
  4094,
  4094,
  4094,
  4094,
  4094]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_8p12 : audit r6_8p12 z6_8p12 (steps 6 8 b6_9) := by
  decide +kernel

private def z6_8 := z6_8p0 ++ (z6_8p1 ++ (z6_8p2 ++ (z6_8p3 ++ (z6_8p4 ++ (z6_8p5 ++ (z6_8p6 ++ (z6_8p7 ++ (z6_8p8 ++ (z6_8p9 ++ (z6_8p10 ++ (z6_8p11 ++ (z6_8p12))))))))))))
private theorem c6_8 : audit r6_8 z6_8 (steps 6 8 b6_9) :=
  audit_append c6_8p0 (audit_append c6_8p1 (audit_append c6_8p2 (audit_append c6_8p3 (audit_append c6_8p4 (audit_append c6_8p5 (audit_append c6_8p6 (audit_append c6_8p7 (audit_append c6_8p8 (audit_append c6_8p9 (audit_append c6_8p10 (audit_append c6_8p11 (c6_8p12))))))))))))

private def z6_9p0 : List ℕ := [
  3663,
  3791,
  3783,
  4015,
  4015,
  4007,
  3791,
  3783,
  4015,
  4015,
  4007,
  4095,
  4015,
  4015,
  4014,
  4014,
  3791,
  3791,
  3783,
  4015,
  4015,
  4007,
  4067,
  3791,
  4039,
  4031,
  4030,
  4014,
  4014,
  4014,
  4014,
  4015]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_9p0 : audit r6_9p0 z6_9p0 (steps 6 9 b6_10) := by
  decide +kernel

private def z6_9p1 : List ℕ := [
  4015,
  4015,
  4031,
  4015,
  3967,
  4095,
  3967,
  4091,
  3966,
  3966,
  4067,
  4039,
  4031,
  4015,
  4015,
  4015,
  4031,
  4015,
  3967,
  4095,
  3967,
  4091,
  3966,
  3966,
  4015,
  4015,
  3967,
  3967,
  4095,
  3679,
  4031,
  3791]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_9p1 : audit r6_9p1 z6_9p1 (steps 6 9 b6_10) := by
  decide +kernel

private def z6_9p2 : List ℕ := [
  4030,
  4030,
  4014,
  4014,
  4006,
  4031,
  4015,
  4007,
  4031,
  4015,
  4007,
  3967,
  3967,
  3965,
  4093,
  3965,
  4093,
  4095,
  4030,
  4030,
  43477267836317383,
  119774702758796999,
  119759236348710599,
  47718140051787747,
  4015,
  4015,
  187591424835923655,
  115518540731276999,
  191814562963591111,
  4015,
  4015,
  259633522766065351]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_9p2 : audit r6_9p2 z6_9p2 (steps 6 9 b6_10) := by
  decide +kernel

private def z6_9p3 : List ℕ := [
  263890922165571555,
  115535033184509895,
  4015,
  4015,
  4015,
  4015,
  43424616889266147,
  4015,
  4015,
  4015,
  4015,
  3967,
  3967,
  3967,
  3967,
  335947343397457891,
  331616303561318385,
  4095,
  4095,
  4030,
  4030,
  3966,
  3966,
  3966,
  3966,
  4030,
  4030,
  4028,
  4028]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_9p3 : audit r6_9p3 z6_9p3 (steps 6 9 b6_10) := by
  decide +kernel

private def z6_9 := z6_9p0 ++ (z6_9p1 ++ (z6_9p2 ++ (z6_9p3)))
private theorem c6_9 : audit r6_9 z6_9 (steps 6 9 b6_10) :=
  audit_append c6_9p0 (audit_append c6_9p1 (audit_append c6_9p2 (c6_9p3)))

private def z6_10p0 : List ℕ := [
  212089398829850753824439046296707496248304144872840692036972,
  74085290770923795624442656669434635251589800582245522404716,
  215479328076206209223151182397507444010122199609059738187116,
  79412285462967943123679219352666055310061340726789271254380,
  135970634829239628754930149830727710799054289993331313014124]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c6_10p0 : audit r6_10p0 z6_10p0 paints := by
  decide +kernel

private def z6_10 := z6_10p0
private theorem c6_10 : audit r6_10 z6_10 paints :=
  c6_10p0

private def z7_0p0 : List ℕ := [
  6724916297182618346423790048784617149775011752773033611833166175575417914388055227350444531612197512317626067638581856757909388460387189429792502680740231226701173107011454948432480982850140900647132779545774782962848703687020387576074794061945796385519920166668304845076472988866645164567658206252471110068968448418335576931410814172373477050007892563242756523864145132049142829637792160925203809453879662610458177050476206433112204697739013432731698527552074704931008379471814403874622882955544885594017138140069139522045171465730452007366735379654781356758670984140690742458733399094455515750294298357223998775131703111553368956348639499575684276653882326400444845729331373328896780495439488694743266769840709243356752871356266400342208181323574793220658430560003651920025230375812544436858059306513824717495943038285551544677585854203973993801029296366881800814879045304953443311418218769460762440886651872678960775917805910384213654881546658629356279104415884450144666253125797509598013804672687814334795272738831205518002084964331331865989126042869060207355405402415926945178547620662026173910564396734318338762866424241604610107528861202787839203243678794263326720]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_0p0 : audit r7_0p0 z7_0p0 (steps 7 0 b7_1) := by
  decide +kernel

private def z7_0 := z7_0p0
private theorem c7_0 : audit r7_0 z7_0 (steps 7 0 b7_1) :=
  c7_0p0

private def z7_1p0 : List ℕ := [
  219791647044038702501070122552437715661908884818907829722046873627345029406986120306191044201587289932225290678828999298665198550125123460671271809650332033217637869350071055909072759362041846579346673296271869054205486549408164362071466548892245746952849506388908274861778719566330694227804572457034919900795641159902390869011272886013423289113142255706969923083226565113468642603292572524582594457728650593245249266196613248487557468762360662101241138028046695828014857754650242481455464213809843271812715605425975344403651560208203328576717976671129058680210103118371801153947867504984689574822267839949519661740399671248273591313867329717568611506719297633741426731105372698888913494084014212338020792882494521401188540425576378637982975643245853993803616493498432685913910250140581559278160143743159134263922615687130083019291076572436197469189464448733870746868167306029573040027588851764088609995355475968]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_1p0 : audit r7_1p0 z7_1p0 (steps 7 1 b7_2) := by
  decide +kernel

private def z7_1 := z7_1p0
private theorem c7_1 : audit r7_1 z7_1 (steps 7 1 b7_2) :=
  c7_1p0

private def z7_2p0 : List ℕ := [
  1115159161293403051793451804334428187040638632956921302904166657089307098493299602030439279901809468267110330864792653046107674755561499638044385146482028046047323767214626618975485310562673237519171467218293468769572890848113550855552254354984617108239728523257488403381221574752590209469564078720172887163708679841520563404814997045715746083960939455416214406921921536624629781422698933471790860438375274902366738062530650747127005031110289475887067270072340616404850312621564880381310453125703284170052000488694829550032605235699051690415569892890772403301525876763733504986156541073803568456962228716920383584631211524736567951398644744372674252800,
  579875101460659114280223137865877397361608729023458120126563087598122474911641116285358649881204711231044347076180174713892901899734076406275941677576280102351067606978451646069581900576664563656055755885749797643481541994903076490452583733885411077358955376416668614481985344591615844936190687682519064595791970696957512265569698654716875895440532583958003297777023947502778964961687138423637113004740968221392265794787108598999109348208174627648869328704149180548534389662816776488003282818897750639246827232870552782536242409977187963255672016993830588121274557426473522580572013516878258814929324437542588565460308744075578274564368870801589807433579485916027055687913484295946240,
  258847423252496569701049504301627654707954680422113955403020873415683581513301226989467153983845575626570114386726178199276175659341824028317830198371540633920980971475972346184100998787901283309510511390976739287877788771296490739708486309550715714343927764446180882148831546641329035462025468135820422631957922238213634813664567434176684056169572631183560263052659067836501006980499507105434635087308591783679039358351514248208990501432134895869469119344792587939563140367813208367304899664820404418793630426308000915779928226767301380782722826509919802304808635418149391573400963606371896724434015562499572665401174584497442741825601727026436263584332400701121634133636414590920427865164623744607431074926253322240]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_2p0 : audit r7_2p0 z7_2p0 (steps 7 2 b7_3) := by
  decide +kernel

private def z7_2 := z7_2p0
private theorem c7_2 : audit r7_2 z7_2 (steps 7 2 b7_3) :=
  c7_2p0

private def z7_3p0 : List ℕ := [
  2679179793640695883820927885822041785830820925692660920405829440081726609997639923508155855091119537358118210038121716219129615717374254285054465111275237676607269266381383743251960907250930226283743799342707890778929184516307913815053053088373985615047631685823551931692803693111349061607073240525283922155605971646156232617818142936358623794373418471862019753046389527775177705946489738865958422372139338905494461589508098310815808877944775324297733476352,
  1428876631316380665836741470127333190793857700226950094241590966151923898512047392799027441669564515231907036066377098531848257905898332142451576114868476566859275067730095093458110471456449035671031200195663351316006486627625162107728319175147802982929982853584487282757792273517520284029185515641983372968205109228627599923153042837749344024269764027402673194866903884555720265597561015786884695034237689726400941648413492885669294506986313320578147161889304449479082921515379331925483520,
  25741122193752592376517158797709080119050580084973688563764158971977281469821952000875474445347976197749198747207605746202622505215032744976409684427238593286259731459116491135916036124980790637322287288428257537730572061968911710860522575496039791088700289750985973115619825176325388384662845722199238760828874952547037395536988489655807559617739350557749822922151758789497928619314396045674377914006353295998786059847352359643801636151527906841978710685852535158837868835481782114503941205291876667895808,
  61579602235165225582589435504095093985864395440501228248514573952258279780434690956228765692637006568676130654263963490855642400080369758228912341662456329082609591442585501375594181825072538299980543621401122855474222720058755074348279338550995584129443026088027939859145917883008275125666693468010557522678951760886303626721329015616503200736301557435589606357951719100622513754067414741771668889866430141921924581851053369594553371924106899608891235633271430144039797507236596743361865646613163650257212930454533430232529076076579919945371825386759561319289112567648503314012029718528]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_3p0 : audit r7_3p0 z7_3p0 (steps 7 3 b7_4) := by
  decide +kernel

private def z7_3 := z7_3p0
private theorem c7_3 : audit r7_3 z7_3 (steps 7 3 b7_4) :=
  c7_3p0

private def z7_4p0 : List ℕ := [
  817825307213259608060810885124211442967622838408503555178652437857333578901801549567113682866261875640201874608644381235448377957027789777644306095354633001465897919619737833113637402391071693632856087233064820767592001246792270239468051165506494963812964392960,
  744287424115241924079559331059637776356007520146838281883923407280250920339298762304130350096665896257987782907400358038265642417357699667163865929749019800235097900006672138022408430133785865620821836553569351641675085494371092703545794184983343199680884559450933729356402730582422554830643200,
  19162609681551566640545338287347483760752155789089333393039932354991834286533170000704348796403890741326566934312515808137498438617579691711259121263577239913257051779319500305111461255145580706149579300662214783242020608605446838897565863755709841568531008279669464694266707421504084734046331647672123262111744,
  397017708917321223214884378778640779131740249920236240914013851462552473979787388775245650616199637050038259333808998218485330559153092233227709961277304182985551982236405797907502321383307738246219899663077555374565529893957381321245459494047459356825498635668656262652259763685347870934417470802432465020812424073133488623616,
  145654344725879641568711376408957448742841831494113460110287678591915254091668834329198802800379938019978800410914717654351200221320256220034730585278444170923046692723934638598884209746191956071200589492113107783329057711678053215529375767604362454190342626964216128016231693804444640568540653185415811240288174168950404941322490397667225316034986877514743808,
  500582899811361654986808435045250321358720326390304894877222447555579448797213783160444892256533473444439204264659267624972223638893935911488990068904268156459315372481072801498449784622760839259077327445945707006350451289909990450360104512607877351995126914546762322725617220679053110756389080144267392253660838342531699838976,
  500647774405640372508762309017810795266601301826388470995127732644874445393508909120276808849867412410021905998094662008369149223180444499493292976252068946629340154770409868173344585797762722429347341330793920249106107632984800784020619699221313269644974009251350609311427943081862467285399135880970368062524643456677010677760,
  2623800867628386574512791350207088324428600661676085015237320548540964685370186703076399638937494955263735102438694496351540765656641967418605047237823151898158960352910683386661727432287252954496243945014301055214387433014410146088001937614402541892687924837004483474495562199187290614500366144014839090377848601335335917258587898046240151780327025678132652971349689172627456,
  293387913345153622674759301586990763204526049897042367972320761418017111234313952072959525508304449696670002208636700453313536015116919691807719850451650180854320290047303651849911478520322989368808159707778159385791908017098031869877413203747893047779981645960859301803956783571202272530190292702996835588722891117467080601600,
  524184798493150480156263547569959973013877280763216267417631042642485290243085126155304328864455569852867938788661290394836330388219133034780077507073925011883082068599931915942227702650367904781020578440559693095075309531803450186709753079152366422167868453188610040418020979706045624888085863104029951442342944601649268776753244246992518507579205788178987908356750164757845808620021917414418134614555263299108704021266997932199798223827615712926536486492261778104919916818775145716083516957523679175194896051733441953792]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_4p0 : audit r7_4p0 z7_4p0 (steps 7 4 b7_5) := by
  decide +kernel

private def z7_4 := z7_4p0
private theorem c7_4 : audit r7_4 z7_4 (steps 7 4 b7_5) :=
  c7_4p0

private def z7_5p0 : List ℕ := [
  38326500964177173326982234102986575971645480907888541977957623668845627290366900015791678196229635726083062354767129879536784002444675995996064609695978743130030080,
  1209055951834981574391772122253680645690484830399691093051721353637893190324401650385922591959944589778695247340736277532877973989720898725854703704205172118835046651237780890660864,
  45140023409940551666540451438626666437199272477648241224481932537259331791775329599970130623682119066957611923432106709363546120055140205441202888010274315265716084263174683936943442127458170830848,
  2246501604737526193948190976842843881832559975384381377606942459218741364654803917318347549738375195937420831300768996024279181217602200795338780959162537953401713049569573798420480,
  45140032333951143075560251511020105485083928466404824652092850062809769729543733532827374027187376780112652685267929942737911814960237670134070462042041766687636978806100305045024598285884145598464,
  21781542753989285907065673891876326602486273452013964724383482365994727144436769732471014927291972351699673066939391794892628474878200795241033715804490180971714950559151469248162234709462030094336,
  1149820412270342832334420888181355226442441992965763574018207725336418688457025774158394521699567049820020328701995685124312269923865727547892099005193968115983498998876733338008138128546058784017783272000653950976,
  1382994847685154407130505274845804791177819178387109336251259039154215174209822997340874011688782539213132739845066428688940179737245110281036754260135162284545225667141615004327275736123878018541206949389722317535008800589691901167725680530001612429510331996173878747264408513607528850855845888,
  27788686891651417595137108739682986378091999396419242529314510159668540801706628799793138743540885290605523114628498948430479810240310657977690188320828845326286009906540526266741567482416186675959019810228511757042306542164749354741946826809124277439429608094199119228556481141800874019354481679397159225860096,
  813193631997594270123191668808420237435051296953463575171057689697953342432462004779742347900208569889210452694697207406213445534636042987355382142724008228620360587343791930230463105765007747648718590471521308672]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_5p0 : audit r7_5p0 z7_5p0 (steps 7 5 b7_6) := by
  decide +kernel

private def z7_5 := z7_5p0
private theorem c7_5 : audit r7_5 z7_5 (steps 7 5 b7_6) :=
  c7_5p0

private def z7_6p0 : List ℕ := [
  20202161711641669245339279056415953094786222909510217647405313119141249634098282496,
  278446015612144374275252756631232042520288129812059938769132912640,
  29344889094021158682967991066606521011218006471053231909073209718176635637863876311244769491170463723098676447509445888355802890240,
  500601513938462927025463915238709594866464191113098123552520674305757986842031411547963546709073920,
  162463413455129457571154378484029476152976419907989438391903662132849278584838961613243088955312511550176266594574031775345493155840,
  637273669952504862748010372959835311189952839141165547728269279286432239677056681136833487225364480,
  773805557617480169209165784879430649167953110604559957072232362388829655619535106689506741841895424,
  35379508122378632631332588254415321818140321379610149003051997797231644213209214976,
  1328016885256623201973527298192769848626171203876024224495299809973943180388254711723650409055633571305249959068591104846669352280356889849923526656,
  5323464191848969720203695599948295457668325468640697474730980315910051898818871703251870354319275417050378715837789066147710035842362083915148230656,
  700209720949147003752566310004672455846640837361096113792952053760,
  774043606015288706207578397324466335823582491943669879498821588625927853981055314240015787915018240,
  500637388117001087506482062192598703782616466726080894205586688234237659108333828947076336204185600,
  81509273921945063750763910077293444762979603078854533074814327179631121688163070087415438680448283436535781901936731787119893446466926757936169279717715091947454464,
  910746899013815846091977310547417365894895813332568414304459906708054927774705015429482234345820160]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_6p0 : audit r7_6p0 z7_6p0 (steps 7 6 b7_7) := by
  decide +kernel

private def z7_6 := z7_6p0
private theorem c7_6 : audit r7_6 z7_6 (steps 7 6 b7_7) :=
  c7_6p0

private def z7_7p0 : List ℕ := [
  16552260667750781920968253655193349634693706938529741054786954854255542209877505839221713293597308068959675010906168527938409892375511387825685467864621558599737841198910674005191384029445114167266100532459458998105388178242533159562275152473452682398980980648811934163380989884072953068860234966305590972415695720770718061642635042118173464089107015010672593324652191289458433520483987871155856484595094584597353125815623088146695284256618186719001463184479738114512319982164554204750545438601185047996995168858590655876183159713647416568722846017783905101355219260502741127694266123717199795353184076278203913345415403974878341094963743294144946310656,
  22594014593590743223723285585415910655944209498375866820381730167051947996336763571082140192523430596015334040901159230028831739677676032685116482129044863031345680468455222785564010779725798151850060359046741292988746065426095087821847914268349472414725544854308438344388362951511030214725535539176959284361824974904960139848726437172402086765908743093650427397328027079175184865069307808076800103961015231296316987378227524717181480444865643423272966753736432122435212238660933824922594874162103288239844316756483975266105895331138503177575691956313136731489615418806257585276722416611946885545989311742659902021493969740150059109502802752460972822016,
  34674216510483631066159571146577794435203218318614238088447226933761384036366004096369979680391468147978397586089419338229375284215291064650074159790240774622495662466864577032818481669535361751430198636323941873013968671984598061829025104295934223463781612272468506846288232962496855781271713766921274951217952660258770131634505754034833756766947869469417247268109218055873689149208097008574821202864469254750518810001686931567252417263552443083978896641718557870115810987894198988190388668648780101001480292433916476585940633150617210902520171280814292197500684237365332757232881285650285343849962192414591658911764224242116806944350327592828092354048,
  757662075307191411928607067193692730523520953584916797506939542813401852779539726825152269126894355865330801810798487641815154326705416372198753267950246254607880212679988232000969931224845379288706803052431962027663854788740210878233064842248121167778540729287418537120014888716376397260110700344801869716897463446310265989609772080374068873457988437016651875625132637456301600066930229816069226442861560890494572712051164932945698237637955693141681614816180000640546754218549525146030035836833759382664909615860049953503406531005934592021119556487637702765281568336443629499846847867136031894097337199582250163973697319347613695766503789276457919678814304337471278592,
  54138957246218333621635422592230354685180951896621070732727773160209220226666886846275361622210096672718688629375982320566130624235272812107568859091489249639474191239452558400642354091850211391523365388349799182881455030267819929655054520496304183174267972562008898737488117680554747561956511842302498254332111684107054255494476614907659332363657426107337965971512000153404894569725622028402365617312230421941734252860664230706731914844910878528422633795751394199395349578803848081945281070180531483497511669317727957933513933618927674407775465499514477384962901942340244858738640485418980890657707521480047613715886983588675643669234674918051893284352,
  1253381924378634477425053686278665498694118456816537070145401909230446017246652698487774985217102047009730533529698361409827964806910514637760466965476777075987786524923705886684413262427613219986269641737440469205174835087050017547380699289874454741568626271947696816868182104418765627120622324725722105492657283587479848835781440563454706986000101124830136075224044261728412190773315717079928405423231820874185962373269243455326088935120205576880862845080287583764369167203502605384868674726248194756419587722413002777575079249419093382212857021310154041626230559067076699513541659469482002856048556742103478737345241978842424186837087290410249327050453913514144763392,
  1410589463220758410792951184652698989752648960463666133512954188076595936520688746282680006147081533888464533319549744063174987556436317077898320121550273084647102587897586323824296450942589045987996029103075833886876872443295164658715628928864155764450862531360036962825476059915870243628648150866188139773188883886610699626308069951459336946687377971483746812601011601528600571312416683782952531239632390303621903666582982962609596601939485812082098794278259372632338635265172039030244166455123369866350564680465447203223853119416822391141855226168804190914697801817069291144801491965888501187611576391048688841887267151809151358358107387109411677950978730702092176896]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_7p0 : audit r7_7p0 z7_7p0 (steps 7 7 b7_8) := by
  decide +kernel

private def z7_7 := z7_7p0
private theorem c7_7 : audit r7_7 z7_7 (steps 7 7 b7_8) :=
  c7_7p0

private def z7_8p0 : List ℕ := [
  850507888169270211166798688394524280971760015096190646264660614990633166141159907844622714850195728902978408314302343666942964971257831490258265838827404986995801678356251367504466226060431105288560591604570413823514425535426701162904336977768950399035484776801406870923765484511156420463617121947246200369008118050740674615406256358548956163838436044943106600832558213221013709663941956314932648058071396938453532307306705633362883054280192,
  60132036669710019540851238538336623529401075371664728722957138612184539649735236422307404936903740272017338262678090704587832806072650029872994784946262532768504741801280047461452204719620691671843801600236312005952380046004993604,
  679741898529471009841293947238506307424828707252488993617517020357781299417363852320411348954739848572082768122617955622470959179819295725314521062189441307578206125381906004423466424271359501689047267653651345375070947963766558136519172196058431203266749554020447009341170391746340250027534688170103726384322630045158045991081130956722230665804895499826757624848984000451772435378043394049287812395670698587569969245846084026946712052697787131969521207973324683856681385472,
  2121091850384591878531264463431518707614788231509903039096005185109008867403323933617398106304248947835675346797202656225213818693406190128337154385941718157636179291247557985404131645440508251484248263170327159825367630827482008502858571820842626,
  7461943934530013699753113293517628572874926812118702533328306093842076439569979784731505487137889591585283462197239667171768225067609170395308626702789688420113582063530539872091820480801977341774880496960908836388,
  151099478937583131863393465692377895525237277637547041380587738950354926756185823771563016407197869933474737584265252460947112268591354381941005630374079834985142821614007139803181109331088702611980755025026537210819244593732664964,
  8892660933093336849162612903655826348590884388590422492629592754544579820589857826848485251482665968693610606284326069832602745051238590906811519710813978540805272534237377770699349175038466633736032460213233716772,
  3213604340121750562896661220104935198743169668396434767711545923753989583912542731286812095047039149151469801099837320494206231018935468792090593732243844947303546642736056177719606192045156940355185318887406439805640838739790989092406111569460996,
  189002426829368264210627605610866215911280111024485631403132554476876723888610952269470776237729877985183831231682297467818793020086710461483610265994944669126334736876827394071182305907740425361182066423673543048680648388678716996,
  9229350566585253662529535670955166792982226554590797144065942682681081721032349271112624296596750009247607585234639468791623073151964868919920837574724852157625599517508568553806039520664538617378713114260644314756,
  10155133505872944116139941222810575668188319114210173744484848858198986688439658476416710108655943818439963774002349570214259847104731526233044091137295619315123774439745913496692289643927780535663135606269332700740,
  9313512739834223841055325697510507516161474868461196359733618274738490877177998998748043740178728658195620291646998573436469945523324671691633129984782135181587737167200206752588487547747490870912721179643268308612,
  19656421041201187670269963061935489032286825561463269825309325856646,
  20077670090179758925329445519224828808655511686937620685579251552134,
  23447536994892514324697416377935057824972367818908346754048618336070,
  23025805345554334415975865281987232588226470279629125480652160044742,
  23868816165137988002101319237348278207751686525012812172084287573894,
  9818485787558671509356344115173126471257882115590287095449581370183137058832507755860880201496359434804794295633946015637885763312935920490921328936501754541017910158069334725758248928357008761961188189963844337284,
  6451999036308255200231324747926300342123443218599858903684414113034372799817649627423541130604674292797305085165632801987034236868363203365935935471633260738921199992447025860491498596824456167912074894926921350788,
  9902705750386638209700009484146546764621306374839376443940351076876372357296976094119580238575016530086403585526782658171495387683828482432133109098789047355830652455172371973650074996466632141045654102673549434628,
  27238393829835697956864057268594679993718594711886916365584840199878,
  27660058674033221249070130367175964241635002176864416494429743026054,
  3253794117834318595748874510596215608164307714434387313214275457278640460899929719006139014477275138389044388092444794201390353813740677683847417610357354480056185919288993259218450456968432411739331911596944408132,
  8051039240481358134758287206274363516749291207153415715166560218017055388287815786772101432277800752597446673571356990286179487691834483175598652604411589192921213987403350873658972266199082022094260617207288630916,
  11231437305982126035838897690328410163019523721106152095508401766277,
  236691455684064341437389315813501923936494551770714179501390835596361541253266191778601598957016588549890757057867410465708215577204304000156124177153298309179515371374580305433127585339256702087960092160674780609020050629151515925765661794822816404708207993658059992766436866304561993818204782755670393884936244546313643499973551179520172008593330729023452211137475560085240632909276618017501154525903034227871446700319055360,
  12259189071617659874589181857339816285247806623831004830418520355488319733916086103784968495099627600556295620731670902013653778176402052649956562540454916556556166122128341896868102084058088244528301309817685819012,
  12932486467015851720891542101909495985479700351196873423582113926281820035508807306902144633348099667386542651085701473272254528364166946834576140000582849190790420002682184404867410077654564549610150233082096008836,
  727241090386336202643494111888973050180487009225275728775547146745139136657230252058814509894365819080052084446153838376083942022545508827577720790799759944001714361103979369485051102135435403595396,
  236002464544055649974839198580557033960313363970145617861125326023303632821228578819076730424337571645982251444240650692268331634347637030435961078031621422988472189135389723849367781163734964715569113635191223072014311033913151108,
  172205371613593574918200752167128930,
  169609261483170282478623791185596354]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_8p0 : audit r7_8p0 z7_8p0 (steps 7 8 b7_9) := by
  decide +kernel

private def z7_8p1 : List ℕ := [
  170907335697803989457814009305829314,
  173503483909390599974384881650384834,
  5890732302121526583167602982910365547856996513480542323861270574775145489591934552137732996879032193924770839504035299659821082159295961218091113930464984087661447725236342486318429470744580645462021512808242492293022584009900172015592644587279676417572185725600600108219550963288499069831234590868386243876187608708790258135434073293225874408385894153731011478491668832455290300587734752120570211882175713727581248469915224595278370376261120,
  299680726713852379237830235552047927285969703486487062192835380482844622798653496643030286023338671101168470210042059814499613770657167239488706529660494060643047144129478121119965611108879029526115336507527475737325390554537856644,
  2325743152985065241270091793265006809931283247350576397350160913684771049363263120972127126704815958948957295583038056363231591223198883564194890505813766556854712237090174277065658457247263747242751978587472385601137168947893572714270297874179126137957565983337431027431842834698883622181027276458195460343416977931091553555710573506306887039194971257522797043841743888162227749352436681964605236681274198982324679604076587703910405588711976101895644140414969208519029624320,
  6463761571452633369635514382588594529127927263070241766678365289047834479259097368000243696053143452306894379929192040445563076667612461538184506849371041344322493870963548793360606200700973315444274666638695887708265346962731349777253679199620866,
  148643263741473595580747599400451245776684146331027891946903025218822666572768603272190519835766318312841175977136090884582257412252743174875149106453852448999273519793533280616100641906849105711154220117887516146652665781779238683311547197933904066749441376581024181370788046985722470095241505529856982400981762139034552068209527448096060527141790921687612514314751605630493588142482730229129405206923097629087475262121422417738489845162356105172888783621632,
  161860512134616221133123548163257898023438275374722724766589830844647904020173308012508883810758853533700789326252363023406723285800883723993348232934679341691281192204289458199957246375003540107622488027062109199956991881258936418726059208762245738649345229006931881935630474276566883743317464563837713855953135693536520055503388667441268492034126755077452350493411515607692358813210465049283894837725787272058952990384360434194314479584862801752704854199808,
  439164768529672899497037953146508943452318359508724395910801196519699443156171234346284197985471511311807782678455477494260453280072727805817672348868539897096741979679656506503130708940446712073779813935990388459478074318869696130,
  3174624622820059733677629002385981571049724055469804195729754550055798137025419035334085517604140485916386137668902728615022888195335753314080485557438605736413723789289698137181018407901638102673749816489128379678472046291928907621955318751961951900893914532405567385191286401868023758289143096359938822506264305930450682549728710605205319997292635937268729151797392347667496693974371574378635022552420069699000990376847411985753054205636185916581582183272369266597520674304,
  316357427012012900140958099890582387109060196746198230436771801921417026154169956271399578947653665707965162764106919306527795235867200414499194942588917306790493055020801001886415399812510565442028452329785829350405192310707129986,
  1104133213985082949487316892854903392949687249054864975657524906253501564815259136907636859255655761826198640912127303004210129937884927386784955647945290081793581229592788306171813276999090809872039754113996118305755904339956181047904668107354017755755385455792493907903414621100390993640007376307904625914429870117591087198701763232334746793108999728534999158169083574067446232743521784768027190095525855560053089545981749201680759575658093781004373456156259233239337592531468881233474696675332389343530496,
  7446962059376949526150045369943794216237254116392390462859527881099288518326462497795090315437978085683624171191008380140012774644613829368122424823814646818997288403591226842491482930332576959802608907711582595555380268104320281284353475943349889,
  44134740984140875466823470332326755047364771887126275281822212687068762636690435271816561704481736649069000321229789429616327096910817216219083890916743715481153912739412407824044864509221113713227407807631103488014515286908849634298352481837861268389857085833195706601564482191036094803163296528752605909823610452819296743536318095569171375568865281086098690696815771483092955239168557461543482722077899365483738898216401114338138120066292036454982847834808362027523386347990278672323120640,
  28670786136101703839026706497675607304067952917481649733764201074503034025324812957588133726136413725399237221287009193376931643607114719542058611937906674465704096895796193443467291373595100063790183356403422531108,
  28923237805370542072467069503196519617792805169146748833293079005538103293163802930259314518049122627156321181822754778420215929954350868350553927276977148265242513837745542913734933842632533937794987465469767781908,
  493745466563013805119208888639902743229032636714005995442866827036698302790726434095208369052593313610653689311838387601832258194997307203051846836748671598140612832144747870951743445828431614389042319645826782341892849352174669444,
  525583754086772368757679239470921475759312822359525263677805013743198299923630516159182771831708640466441066092516441890337533092806233859317061348927785593406155017616155682294492671598827850240139116964848612748066340536806739524,
  8976482760177826057098978656712967856027093061047112130440823956231930058056435101418943472325557474988475148613571070004062639975152345763120701291907517291568733336789193387058067825544537148746299859443899632146917263236108962245425710615432964,
  496778761075497575365534732264914187113382523192798279656783072416130458269592078419518621105966447336627641096041255278336456402965960466732601008802941716936687341162117490440596916513276291963448844154280159670153765915638042372,
  11537040518903147278742714679987825818145759740160959020875997400123914764683488483100453450168418596633065300326057452366661746671143466775422847207301607385531673681739963563097793689400034534139920467598704078741265994994587807857619031858338270883799486506451694794594853122466444231823363304964219275768473747623615085049695255463992857628876939853926289227508913087077516101937587735107984103435755249839845539109887736069876066118802944,
  11568940740487294483084287943942927084009985645777384588210092007761283020424501656331108407648998676096241643106759439399423936199377712114852521759890666200120690347939339650770785167741883373789304480596832415560458610152436959047366055985183638887407820153069859981065124811000218285004082003592202359878223773254459731514703210512855492027416726248204141990045166139132761412460475317708330102144339763682309891171966160109691873503747584,
  527098427559150670122011870990344029151220800834151571859830421962678221064432264143670768696525986160162365808432385189382732827849664452583154732326079035217107222455194316378906446098026277972862808731117335012233625751507963458,
  2967567724797876189380138652359324057453827013871319495070850249751675676832348107423369723647392881272282453106737329251194931018803620733500820076868141061528512635373017661492817109936946609316184684292256357027417663568271174776844099679692008491578555559215886298627166288826916119555363681032295501601969828997158787617950306186231982179857625686633846745126808488896273593724394902037836317006021085168785920069425997092032604997058576694038139644533131647814611504640,
  510421073867892021327510252539427544419271058021813126376382749427326150610602281202613765645964442566971877163726640324310674471038277896077571913038954415829904156121123312237057108474051654085861264424225388676344772684879761026,
  11919906851902323402310751548604450151837451055468899597754697062036120482878378218189889192263146440524191106772644001461658775915838933314674179824544823632816573050157956114735713288807420912047141393832467926666815537263171681948336865873950173876599502649484839083258529472931397505388907679195630322982971585859639481425356446508177624392076755727554373982610620005017205361338151282843429355072701257529795094234821797642471238608686592,
  32458084060463452466583224933630843887510751316033709906463304385178307042510909523996249298965706519390376345531082607133807388131490058424017942637024633749311783673741306156786235450938811863636400037580012326468,
  598358523767445753673824738904649800752871142583559153191977598777829118205457823911591091646597003021474950366968211770259747232874398760829872772726767174331235943516207548473065305457258840884285567681681603213647992209746890372,
  605939153856753485377636385257092796467352000054997516415721919219371208746385028647732302459378092827681188844526959278419774284324594198951450654245534951975497802413548184559989209197668330103869431128802584820944523244539547272,
  8644151456267312430624024590856520269199420052147866,
  8667573354519643820332440493376953469965613728337764,
  8737725433095576463399024809049171735598835895963492]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_8p1 : audit r7_8p1 z7_8p1 (steps 7 8 b7_9) := by
  decide +kernel

private def z7_8p2 : List ℕ := [
  711270492922126018813991856333787946363033724179686711093541665653043648116287649199713090219563254300616367957571328019545582513520746319904283538695312067872031720515533751334391914472472412133924756736326312248967247519212019632313662385332720725026750477260953496740995197637329148588371039047267698158532859302145738588913819645296970247674775725702258255024216813995178751428020110529898170430939114569235444387774795264,
  604421499283957456643781769806731293228326738846380869201651780568012292042008110063187112411570437149940427289485213043523101331742919678635635810042161386522898111567738550402399895907488711019633946572931039386975756223265181252,
  759081442864376943096681584525579435260198313834120910892464357499299817896648213088410188279011911472959985836687048273385465517576171268597135906127929673124274193132215254750060470424510772506454315804410763882416257864534779409912199696035867647210461378857502226208141165574761000246773755317333825055186206454866937242462803557629442188882913188240458653717442962382912490861383263059671576432100651424195030936604253696,
  262426583337652702612859755648176054464451521104780339615646440293907212682412271961023039207034199908471884593171144543776616279711317035906708706189882740724696223439847414334693735580573857989945166964960270830453674260447065110267633046609881082874013591863635769379348549643207172523736615619714538514526869462491633123662817050345316809933494276020670429907779680483484953189096314567901888468388610684372747535091403250145241165520208468973524183354880,
  5006966952223216848459149404854782047884926926519369022368826897938442205799769163624727671134361181008997610804460526244765221675988556306286006335392986753961320188120750723623611081685677338828534416026440381715464102047950597875318083149059110717007335110907933613514733844718858039205673127428095566147783659845564165630807408201269290227846187523689281835780744386316252513638597226546715755336355415781650932717156429229054017637953125819208494603461693472323257175552,
  5276124491439190711905441690673627703849310485976252597531004186009672884526904628577381233991842151209509790570922943754818877417386430720677006379953113022262694581778048891037685517505895473697789596948272974224068642132440198981494487180692735946031166523926482546594168185252946805484804626977565386683155637868152943781253681629959428039138655101141427169728189786823357024083548726425944575176873004138493966889326571763022456051416815865139580586932046267574437219840,
  1796185777964964097440792967633632675467866038199462898117066253958490113084940209792872369489795998699372436705223989477513972844295192787188993884736322390165892464685958225758975561435318670723183213510850213200828889645889881714515725977465794110322283662155736822040980351805758673309388335440220900463991415496697440947382866601845023439763889588114737935442341521407837838223551899560328142609858995806777154713515911042149474584456577042818912260948460491137843121994453770763282087330203717532323328,
  1843216101151710189941623163324761883801911870389587287462004361634403037572626681495527760689111214760681127148850582962215313937934292114238950062523750362840685698265655004888448092531947043392124407082080012323150795090078693789538965676214180988176204325094367745332493945961813220200012345254375828371756161332521011885355953187412726113787542396453015473209435188840294141800720450688479932883254365591211068091691760833805434342470819724070494599210487204718952763051857622079815144156244144605498880,
  1890248894010659693958899284987966190092857623763162811729781384436979272599782797732519835229368227437955992006241138652490282014452422281647508243167335196226065416021653206061121491214079558955472973703697828507625405802604166789239396551614194403063741873950789861257484462211258920778586788868801247140723940291918359814586754853672194948613654832601973760279548147899180266056231824195126366492035229867099337139730569016182881472236451912863616749596214739807885460278904348813116846566641321282506240,
  628683849086657527565823456755790065347394607632779322193499343442728857937161150122388471253931229560899018128041217853152960224907700863532430672910062475369092468426433177111968127073024574071940926928457466736983024487371933510277559946807419804520546930467769916878098888388967278629507038604385414017066451625335319780402419648641122153993079327738701485332247542820338730768114512836254954500638788045166287856136898192542147986418335734577457108499041256244200757133859021680367619192137568770676257236447997891330342982931016859136,
  2647408084923243015041593453232568012441722135076573970071354617960970531082289288722522018398256174558921532700087309980760467174506954621460220424834126391270742358814653445241145511724516687154820,
  47859788607881370644918385969423528086380106898868670955072704872684042002716634066155314523271605820818220266213468310576807192801077469888145531882224444873348411636922342519673019364626957650331180692715547594372,
  47943950782306144490218799356622518377844510657417345067175551042121654919485403506791864212478286096821004662209075321741497662955391222233069225407543612108705552105637387686862887684652330000287567333856842550916,
  847003992497011156444139864604670135927573262221589416816876768604183832018874438535457687718326217604436690843162276555294464101551401173408047754892712248523594799117969897501791531554895039928435130107308464480267737792648515204,
  44072470070492215151788532927084381936895330321414554536698620920298098881469737339258485198403192258483970700768284254161396321446858494669095425051154104519361184811315776981983653090066770671742571379689458437764,
  44156632244897398383399431651718767336749447111253651865251919495243374811520738478646982191322376140036118443808143875179189982582085272203080909595218745218988047136660545655590700920607499853580023172096634064516,
  44240814966726813066693575006797501717837238669061927794990366134547657187291670084205299151262707315209385672908036932693626362224523588427725336131499514847771013527086177904382592937566596316171053698900211994244,
  759067293665107189219662715138118153851139702359160541067068563910549820641511631181569058411191147937040525549969323469103836474822882267746843108390286678952005228728196316064189531630028761686866605117300264489529817342410768004,
  48112332920734689081068011248884471158223912202319400608684895757315639226326525788107118483735632294131986189103570091743569468533409223051559617437170490478316422745267063455467696188101524336141481784527588364036,
  48196495095159462991776718392778766193259004270714048051648567639823037547274563682397451627499296499580023771094744566298413342939940665975262359599079907587324320208232962332496167260918431995339689655015642959620,
  848521142808270728347364124906545013672623605293522778418675583687964501572260940082407285401626039207080485442762340477186968889193432816737261094093407988360747172539740448287446672972832644005258102262989886286739802867024203524,
  18905991190119612440873331633967277657233722429941953714065478182381594429431894283358877780700403354352687104220988181202971810613410049189310736918456329348958063023864125281445986138958403647740924184592141653644094693837025707452773163520286735193053528465238387287246751848619327968003041404050806108580272790215134481105893412714216063025505969019074772030835806415871301597401905209074058117247707899737601724018144732200607093563133440,
  18937891409475527874475628669324113302604189838189182529746855883992801680408688239495680898979153769984055178152577070470983340561353293413445691085139130567126483057279871499765664973498997564240498801091140479265509415852046611195299961192802468425716399634697642110449063247128475112307575130210929049747237547210195550079315647978052428425086923089491698790512877999861328502879071518962882102597452590343910121208061846815546029940739584,
  6156049343204749367137591431597991651946973603060388642838222509469875301652640561265360629757785938785916846932264173853914045912724728885314390649316149976678253053514776215383681365963822057405084364189079756102000701555136396938426077996086533660337568215926181529854304665775703454436752750562117141232127134954717742048464287729803564936517150850008712675481213466278637551918679766922984232820321837418421313815647904505024492347671997689827510371967179440396159946240,
  48280599480005240408698040286462224099768726392247810705239684917033113143867985563105316166402615823906900787771629599203613185240211053382562281370519182827128492204412183983160065851130122287079464824341432307332,
  362992662763445541256796797487329800046917108708893048085924080705229616453077064601701558685929423773774282747481108112558766938737765717247564913627098634405091991953483805944430459457988063191426140397025299906463985141897765451982811099185542925532243320884946722919903311593929079747882182287390776937743856695864500198991870489803484431018040628465056307814637050800397543975486743399086393372476071818425524185183947548331577425943746294900217400593920,
  120222016205976012540025503747987217286805599498012638396687903840727688371352192349854206565288709755650461583452869768643600678303714272803864379988404109023121129022419909366784734764030031861968634048053058997741262381842568688858637650209482791188003894185353960588516786406618688165473260910419397352756909265225647678476000201404069883491239123410457693229997860643806768768462848209140108247639096872890686855769607702934222409815550781877127761752828427428599830480646672933293526528,
  55434384485685720323493346793947249734991742231931065622733484566196072600634669996575472316875244048848800143667511453152206616080587660456093725249073000214364794911466568887692283213646460916759874762982863998500,
  1016810665832871232079480145024805078691066308794482228026305549192246140724769925730602413737411331223347331411088875198889873571769240876269899091466492456082644232225019933438495956566802443144332624849033785196604582987632414340,
  18617673267196498410445876587951439338730213586415571515547294568597702258962108250802401841008931659196583294903044350035851976143534834910540187194701371636516417764488436882421686292225242207644568119148416622475642721144040833744684726602501768,
  58127574132256051220434116914137328577675485617126664550543156252201538203679824534601135872907705435583159402112506118644296462813508600227350872537187958970426289954128676633417964892079455065894808318348527472196,
  268614165581400028912584107099856187351513410949251798375877236101058]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_8p2 : audit r7_8p2 z7_8p2 (steps 7 8 b7_9) := by
  decide +kernel

private def z7_8p3 : List ℕ := [
  269035927620240439761496132778481802101591399718027519899345792077708,
  57033463391857301048101231633890425959523289264070299450299738289710607726225251420723510380365210895646545108585850882416085660942873886052546527869484463806481030713488493270569839237970873251100713978751147380292,
  59642490798380019577680319251061188719901225755266700903018645086380947558184402101511391062252426149720290729376025276420478816507899998416552718295123561459868368715741263089228156353755673881203366211995081838116,
  1086552685443862044607252234928577337341074462597253413574877633568386540535192675988398132174104904680912677975879329987017377599273941752508122353321343659802087374300991759994081303886413060645161707595716950921490062376293305988,
  19737478331416446952645163831849094308919080348349548733110355950487876601428854641698653489323030556322442232287423125519260450416839872758054621266252854838854791293880434310296949192640478588661568935618160468876837927930406988652168801491685128,
  19874013476687032817761647837093499051494338217884369931598604001819087578688354500826902560671807648337070628477936488218674932531366310147911846940543613408212337282499328182990722097454450400028768638725507382538518282309201717318606176413486664,
  271141664983251499803753995478337954614155087359490133740410474073766,
  271984545240497106258633810269571664504890810716499767275425701629772,
  266086574516498132237172423342505924490085047853744110824265060781772,
  56865114643647906852996331067275672918284087221902504710506687032104845071346884661760182369730342285577991983958594657426101582746485677357299828582804261038087985719902040167453552324102166539957430620563099946564,
  1119906808572550264196037490188925350188948886323606871844230348040297655696659688892924695853531562809830269190982989357527512497768365825497039738188820481126202128280090362236555356063551071694806163037361670106493184552777879112,
  272405408742132662369722622286096048786898511735278497126798639304396,
  1292095819415447240074392237470842791044133930088573964030405053774620438638860606109964637370048584553876762137938387738327384453683420554630060877268681595336512677001954878585731822245458445851561433207877976650680145521257539597677505472032906882112843755099809093637015818384589349339684021317489386355131273002996974094458190421983813056159313557994938970339597693066351130878686970517456753473607440371901160638027730432,
  1098682107335453984253560418885617160854317296041488638978294092667346087739060964644917768134619173333149293658726687460615601978861572096454566556364497651690219363953633565671361716164743854344523838898412865522365315677085109832,
  1028939713599073236261071296880885824366220045161752339061559625154350429242797484909248419776565255374862077224894299115464200765943950592375561302671004786594834555994760774206345263005316522762545106990811714856143017462490861192,
  63261466707189700536758284637069800370025944578462474465998098720126362461199087993442214216872981634416267795149100896829364306638290383710556425878106576134869182951264623220205376302804359527101490773341465808420,
  314108966712164621276832174152390155977148991495148902029630469574310,
  314951567889547528245291962800464024920177540840994670792467107876524,
  312845328742473585409937489918410168043373464941512941271947754540994,
  313687929944964516196058785134618913300337721120581982646452603654084,
  4070]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_8p3 : audit r7_8p3 z7_8p3 (steps 7 8 b7_9) := by
  decide +kernel

private def z7_8 := z7_8p0 ++ (z7_8p1 ++ (z7_8p2 ++ (z7_8p3)))
private theorem c7_8 : audit r7_8 z7_8 (steps 7 8 b7_9) :=
  audit_append c7_8p0 (audit_append c7_8p1 (audit_append c7_8p2 (c7_8p3)))

private def z7_9p0 : List ℕ := [
  2156758189721985160846823276093041,
  21330645824971986524961863191471156924429462438106456320661983946156279805163994073123146572781482884418313193066004,
  13839090418173282348109785253027484,
  16435239073528787827333663133019828,
  134025228266640132120084827701214252079875260035969931198964197923309089859638070832,
  25521775984745570177333720577678961,
  28117925348209230651298186019348058,
  30714073777495460288633806003506778,
  33310222432814441214591738969271922,
  60732647617849124813444570440718801577161987546069659468007574129337975616057332275523537418737551791776734968483472,
  1272627978303643313,
  191833182669119384,
  4057,
  263890789257457584,
  408002872154791768,
  335945278116925272,
  4057,
  480060474968256368,
  63196400305563511340927145441795484599628290358369745491910249324175071784477719061074568535324865868199288875716368,
  984463572849598257,
  552104660184342424,
  4057,
  624162266772680624,
  1128512842086096538,
  1056455248049213082,
  1200570448673451698,
  4026,
  35907004374324341648087590993202844,
  38502500722868490451511728634080952,
  4057,
  37205394263668064453692873910529944,
  4057]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p0 : audit r7_9p0 z7_9p0 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p1 : List ℕ := [
  1921215452161257392,
  4057,
  38503765583911199924149067820576664,
  4057,
  1993256553524768688,
  3998,
  4026,
  4025,
  2209376765204442865,
  255443885352421099967259735822457958783339943273420395658326388071468329326214127256,
  2497642308599746202,
  2569699902637674138,
  2641722329435082420,
  263890703694700444,
  191833057828814776,
  4028,
  100134657926379257329670772450370665285063799813274337303565877813255453830978536765392346889200169287663759589969488,
  3002009268829499121,
  55378117598327999762353723735739994,
  56675874905147352818536896303140442,
  57973632510910213330851071532338804,
  480063485808484252,
  335948224718376860,
  408005839942598584,
  4028,
  109985159475477877542850043372221342498929703499217306366679284018471334928292310598153837536636010829210252270046864,
  2713778892677787249,
  2857930278789385882,
  2785855092833848986,
  2929952705586794164,
  624178673884340120,
  4025]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p1 : audit r7_9p1 z7_9p1 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p2 : List ℕ := [
  552121028018454448,
  4028,
  840351455998123932,
  696236216094310328,
  3998,
  4026,
  4026,
  4025,
  16436500231007255954611456769531788,
  4025,
  768293810132238232,
  3998,
  4026,
  4026,
  3800,
  52782543578109934022523915412189016,
  2785903467069312856,
  2857961078251335536,
  21628797085008612264006744633515916,
  1056524164845997964,
  1128581776295346072,
  3800,
  47590246719575106682223795234680664,
  2569730684703870808,
  2497673108061695856,
  4057,
  57974840436644762011342381931048792,
  4057,
  3074133860365119344,
  3998,
  4026,
  4025]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p2 : audit r7_9p2 z7_9p2 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p3 : List ℕ := [
  4057,
  43696024075673986104941111063621464,
  4057,
  2353557924012371824,
  3146191437258952536,
  4057,
  3998,
  4025,
  2281500308803817304,
  4057,
  3998,
  4026,
  1777100178491187100,
  1488869750511517624,
  4025,
  4025,
  3998,
  4026,
  33311465016711974716430737525972876,
  4025,
  1560927340522913688,
  4025,
  3998,
  1632984917401079708,
  4025,
  3998,
  1705042511187349388,
  4025,
  4025,
  6925621858805824937395517527080877248878689863387802659240680481122093277254452823862495197694987920,
  63165910800591269979061406346190513,
  64463984788887854392413103866257052]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p3 : audit r7_9p3 z7_9p3 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p4 : List ℕ := [
  65762059229609652892446763626016436,
  4040,
  4040,
  4073,
  4048,
  4058,
  3788,
  3290309863452716952,
  3992,
  4016,
  3434424841363529620,
  3362367195497643944,
  3788,
  3506482645566500760,
  3992,
  4016,
  3650597623477313428,
  3578539977611427752,
  3821,
  4057,
  3998,
  4026,
  3821,
  4057,
  3998,
  4026,
  4026,
  4026,
  3821,
  3821,
  68359451861738704440556936928173873,
  3866769464405008177]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p4 : audit r7_9p4 z7_9p4 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p5 : List ℕ := [
  2691119860556832169500920653675897128037816725030082376774398632167800141191469878879144387862415290931842078293980486069123393195538,
  81339542928968653703408423167794739,
  3933,
  83936321402016218021977992468827954,
  3134745107774972455743650129953029438452977708168205616757020346940401033311928641876552386257780993987702882270730319447162950454802,
  94320285075305723495310604370124339,
  3805,
  4010885679228849970,
  96916434665159633158028269188156958,
  99512246384371243496625030125731379,
  3774,
  85234379214565470386103042610044745,
  3938824980264918857,
  66060766259930497356056920675483695410457919902828428097903565985941784590008784921708357217056404270918171112583559655491850977234843666779166936586,
  109896582301032181059528406597836363,
  4154997500653211418,
  11573529404585087132574426042868165285311603442330406199402186614591449767920574059476229751796076080,
  104704878792393087266442766791482993,
  4227055304559304305,
  106002597650820196023667803060047450,
  3803,
  107300691672190086504749929676684913,
  188789700299017876367266100831159872980965512358795796723829232136291094442435807805007634958867016323842695174884944,
  91723543296195701747987630183685841,
  4371103543002668753,
  112493975159284741733024353016094513,
  3805,
  3931,
  6316728688442543922,
  3933,
  3931,
  116388197585561506265650926291455794]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p5 : audit r7_9p5 z7_9p5 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p6 : List ℕ := [
  3771,
  3899,
  115090125678198217412462211010408265,
  113792051463564508199487608506560329,
  3983,
  116388153093445898739335486021582617,
  4288177604351054743186949351207477096371108433026595124641587018477555139193863752596390307032875188671785133859685765263930948783634,
  128070214655215420976310822854921779,
  7181416724522086257,
  131965088161165990015930451357798194,
  134560586889537135554579778761788958,
  88437459868595530912756909340209071737733271489197898667363328740116130748961668549681058418379306013256876475986871617166039792123612005144674373130,
  8046040851484454515,
  147541329035837680793180839738551859,
  4029,
  3774,
  148840028420221457926850574390857522,
  885293565280344434697187572867381857850882677511387457309363238688653645759829380634,
  8478421582954569307,
  6532901384994430877,
  7613763049277689660,
  915649590024824874441436485296199020832612105098667818041731940593570745433972739614,
  8766635071834693181,
  6749068549559619390,
  154031700109025030647577135878901338,
  3803,
  5397255075439164910819624842954879709441525042641369838664743484382131549637256996220239629277950877217565550605577585683669470686800,
  151435274004341683242103435051413201,
  7685752881297764081,
  156627551432114118455334841588137585,
  862529737503027590945887537747570792206724486937417523377173237091415753261964267164,
  6965230456547581853]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p6 : audit r7_9p6 z7_9p6 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p7 : List ℕ := [
  7973983949274812092,
  3953,
  3931,
  159224625850771220581228320643026738,
  4029,
  3774,
  4027,
  8910798573746130716,
  3901,
  3999,
  160522697589863676118672769216089914,
  8838738780151287614,
  3903,
  8982808132280585779,
  3805,
  9054915268264922894,
  9126905792845524531,
  3774,
  106019147703975200135877797268931069121069689089464404152054188177700710411874131969900239630181679115935192637805249688887064326190287765833832926730,
  9631343087561416267,
  72253691460256659950917406662074249,
  4025,
  148840009851421922607902958292176668,
  18818830504832945241773590588000836336528128809482996521261220266598179843240542860695734193448226318,
  9991614174505999901,
  74849738765300582700624618044198686,
  176098961757798048645293597076360794,
  3803,
  341472474310046491790514860115764745362404068317058918774725122098154800153076359748796893951590567727611952076172880,
  169608313009213577347886786838277841,
  3825,
  178695110186496564944382149778226801]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p7 : audit r7_9p7 z7_9p7 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p8 : List ℕ := [
  170906088880601154809997105215770270,
  3773,
  172204472966797680938365620180762297,
  10063672042848460339,
  3887,
  3679,
  183887446277945586390993864041369163,
  10279826266660220531,
  187781629689482597148077605492305459,
  3647,
  10495999663323364923,
  3931,
  3901,
  3995,
  4027,
  3901,
  3903,
  3931,
  3931,
  3359384081470423244077696924411517977024180241051345,
  164416016141611811908911688770924241,
  10135711078587313905,
  3406151780080240895800540592373079314285213724454513,
  3999,
  3901,
  187781046548397612114061404987735737,
  3805,
  3931,
  82638285177326313190365766258532233,
  5596152679392882601,
  3995,
  137157340681779696777978771571674930]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p8 : audit r7_9p8 z7_9p8 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p9 : List ℕ := [
  4659397287357910814,
  3871,
  191675851172267062956632605962997299,
  130667016253802697848095502708518729,
  9199011834117500529,
  3699,
  3773,
  9343145632603442778,
  3803,
  1075005471641708568081599305798038873984558805261220452977219584720788438887001239128,
  141050680287272025967429809330990809,
  9415136169014869617,
  142348456158659603573655315784339102,
  3773,
  143646840244856129702023830749331129,
  9271020710675881657,
  19775752696448082613788553397793093654007931409805040534148371656314913229870665624343669113490513548,
  89128359140351947915594717066174349,
  9559251014082694812,
  118984308795041855087640445442858825,
  3931,
  3773,
  3771,
  174800622624938122944976980978708137,
  122801667910473975303401604445450141511225440830341431290275143543169424600005450926584055987518443746747753385985674013773775228142797537153710755338,
  3699,
  202060782614551528665015702849207859,
  131965043741585928351846528202063641,
  3771,
  10784294987941027645,
  155328881314995433910423051370172062,
  177396142959234984624211978308750990]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p9 : audit r7_9p9 z7_9p9 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p10 : List ℕ := [
  4027,
  3771,
  19912455867224451196369431404484134999417546384476871926996470761289834210925000092798233619604709004,
  5668193780756393913,
  156627265324653098463037365186215609,
  178694526973426121000381155304816281,
  65572553980410950996346639272607394172412414848263333276372141543198,
  5956433987857563453,
  11072523164550446909,
  3771,
  121580452582017519584119798280425242,
  3899,
  3903,
  3679,
  11288632570390126155,
  3935,
  3999,
  3983,
  4027,
  3899,
  98214878647321368449365915237097357,
  6028481750946033593,
  157925339693479081086842291277020857,
  179992601269716554519365924951178905,
  3903,
  3903,
  5524089446636470077,
  3983,
  3616613351042439437760044793025180161784633217982065,
  146243294049087735911585273921679065,
  21415990907759058856457724719367084723889688572674709981231265715826885017933535768588460343770025496,
  161818278525844198374643088662470201]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p10 : audit r7_9p10 z7_9p10 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p11 : List ℕ := [
  173501283244953514187254751751581241,
  196868148031386279690405738999455345,
  3931,
  198165866889813388447696745965686362,
  3639991332512411064309899675264184472585383157317233,
  147540745894752698713525998815559353,
  3931,
  199463960911183278928778872582323825,
  3901,
  3803,
  3931,
  3999,
  204657265288516100268344585993916046,
  207252800937446359017155642919095962,
  3774,
  207252148321244366062691914846637726,
  3774,
  11360759228007518152,
  4074,
  4090,
  4060,
  4062,
  3788,
  4026,
  3998,
  4026,
  11432817775027031948,
  4046,
  3788,
  4026,
  3806,
  4026]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p11 : audit r7_9p11 z7_9p11 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p12 : List ℕ := [
  11504875369316618132,
  4054,
  209848611254169357371025703680675482,
  4090,
  4026,
  11576845237305348046,
  4030,
  4090,
  4026,
  11648902831343275982,
  4030,
  3774,
  4094,
  4094,
  4094,
  4094,
  3940,
  4058,
  4058,
  3850448950771244234341224481824372395785499901435445,
  422738583950740765782637976255757761702622919267358868123104121601006929877270165750554057489704296872956800758124050,
  4084289233650180293700050257139583736046306201902643,
  4154435603333958832114364207627416705227816728399414,
  4224587677852961320336894222511509462735517539901005,
  8369558256609203692337214006719039277395187887789907045676457376661367138149295376513119709287261048485725840289671515407626873802250,
  4481811965940894450721428420454785208005363966877259,
  4551963959680624747142121578217660238917414799150622,
  476917505000470324128506580733079092065971324230903022951337614469523725573247386241719399302099410110461266883710736,
  238407173978754317489496343582875441,
  3889,
  3805,
  241003301372694761206960784710766386]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p12 : audit r7_9p12 z7_9p12 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p13 : List ℕ := [
  435052873132980736510095091601170088348120422195781269688479870568214792664932408255790077777076292384583562336341776,
  218936023321837289314752004292091729,
  3921,
  220234092894179247048215039995744042,
  479380130387744979215977191038276343556271638157173918071749559769869112752342291289624415896305605891930626655981328,
  243599470837289145478311717725282097,
  3889,
  3933,
  244897524016595882288643534770868018,
  3738,
  3803,
  3889,
  3774,
  496617345570055495883001631432742195736772767201158166350814735280255210465239265076299308700620698065914332997422610,
  4785810019569352686518970568835515454043711492787763,
  14819454691052629621,
  4879340415450086719783713356002223201788309437287990,
  3738,
  3803,
  1606209431822600427792561682044447626756587808086075415461995669624092196327348252440,
  276051308495106428359172949898440537,
  3889,
  3774,
  277349376906897307992787290009308986,
  9700439709787194898814816886038698905675830160383285327309873356473163409162970275620811350487911601693506005896066621154292971802122,
  5159960142239310735406809054847443045992808831979083,
  15972376956203179709,
  5230106407393769403335476487177556740643464326286878,
  1575855208221998385547042546173128560010101276207046987482055613743996132860545212172,
  257878304148343282116338472326274957,
  3868,
  259176277170751420605590168548871966]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p13 : audit r7_9p13 z7_9p13 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p14 : List ℕ := [
  3738,
  3803,
  550796266334889523160556710564551423487685165349790137924429253678249723242293212842580373452222448535884083307228944,
  282541679568274963255124040499605329,
  3697,
  3889,
  3773,
  3774,
  283839726935388587083798082030341938,
  292925381107122377348366793809530419,
  295521847301064630681485761674485333,
  296818298958065228470537038535397134,
  16548836947959950963,
  300713510574822529750898921254891059,
  16765010490620387005,
  304608044097376870234903253313719854,
  15612156313903173402,
  3931,
  1773157539748249028249692697852628187531042592846153377137822345758916762192279777048,
  11937220117211918169,
  15684212821012266801,
  12009278531876954005,
  15756271175563546412,
  12081336052900630302,
  3901,
  12153393668124852025,
  12225445700468674358,
  15107752056142827290,
  3931,
  577885145594910729122733423921720939458826676956962753696188250137694708769815341353704400861826953606480709209304848,
  12297508087401557841,
  15467973037393981041]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p14 : audit r7_9p14 z7_9p14 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p15 : List ℕ := [
  15323924850822627121,
  12369566502066593681,
  15540031391975612089,
  15395982037159644972,
  307204197468074338440504009388400179,
  3679,
  3887,
  17125297700263374451,
  3775,
  3647,
  3931,
  3931,
  300714738370818315941067591261368153,
  12441623275477413721,
  15900385603142823729,
  3999,
  3901,
  3999,
  3901,
  12513681638314491705,
  3903,
  3931,
  3931,
  5393810751682761149543195516436557879129794807869265,
  12585738463553269585,
  15828261007583620721,
  15179809662763544369,
  3995,
  3771,
  3901,
  311098104138392769863387258571202133,
  3679]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p15 : audit r7_9p15 z7_9p15 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p16 : List ℕ := [
  17341488765871333045,
  3775,
  3887,
  12657796878218305429,
  3999,
  304608914369527900264051046750555962,
  3983,
  3931,
  290330098008557119962136539569524522,
  3899,
  3935,
  12729848850397990714,
  3903,
  3871,
  230618745645568908241589879661666181,
  289031153512704333006433315397316273,
  3983,
  3771,
  5463962346796054260438940277204454857370345898446618,
  3983,
  3931,
  274753207432952637220660238657720106,
  3899,
  313693224134543282988676075779854094,
  314991615271704097885085008525274905,
  316289689022223626927846469279952665,
  13450430339621261070,
  13162199963217891102,
  3899,
  1849043021217744249699252641900053722994953285061683628461688149822434127235294174988,
  13522487954845482777,
  13234257574667239225]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p16 : audit r7_9p16 z7_9p16 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p17 : List ℕ := [
  13594538948060974874,
  13378366173748596538,
  3771,
  13090125966662971065,
  13306310779268505405,
  3887,
  317587763700971511843465444765740825,
  3871,
  3983,
  3999,
  3899,
  317589718026027272748857950086373261,
  13810718330997194521,
  13738660732932734777,
  3871,
  3903,
  3771,
  13666586718966394553,
  3903,
  3887,
  318885520698685784363343249532849946,
  3871,
  318887691116437488735547725462048542,
  3935,
  252685906170118435679150362847285014,
  3871,
  3935,
  13954827953352412982,
  3903,
  3871,
  13882771531571928893,
  3903]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p17 : audit r7_9p17 z7_9p17 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p18 : List ℕ := [
  3903,
  604974025138752388950384657139667778908435651667207141853375898624222610235776741093488389884281516887846152163233552,
  5674419385202528764945130595052526203054688852713265,
  5697803407490297833029943416525463283358910649601842,
  14747464034096783153,
  270859031434243051960928060675469137,
  14459233657945071409,
  3931,
  14531291303840325457,
  3931,
  14243060927687692058,
  14675406504465547057,
  269560910492758868506297623162928945,
  3931,
  14315118534275907377,
  3901,
  3931,
  3931,
  3995,
  3931,
  14387175858065510194,
  3899,
  14603348846020927281,
  268262883004975638002546593642852177,
  14098945687755431729,
  3931,
  14171003333650685777,
  3931,
  5791305329250036251407674397889807832805940867960590,
  17917967445315948122,
  3710,
  325376901852911701169001763787837086]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p18 : audit r7_9p18 z7_9p18 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p19 : List ℕ := [
  3774,
  326675628683747401030598115942600346,
  3774,
  17773867388696072092,
  4062,
  4028,
  18206230806816493146,
  3710,
  329271143065913411315232347895434842,
  3710,
  3710,
  17845943644654276504,
  4058,
  3962,
  4028,
  329272371324233671899452909724765978,
  3902,
  327973050282179114911205294745914970,
  3838,
  3710,
  17845927224993189788,
  4062,
  4028,
  4030,
  5978377538828391835322339773547147892843645195325198,
  334463421355347650023331048370278030,
  337059569780081592158156625205595806,
  3774,
  3838,
  18350259076870574030,
  4030,
  334463104360812939032869027375550030]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p19 : audit r7_9p19 z7_9p19 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p20 : List ℕ := [
  337059252794613824742746728983236174,
  3710,
  3710,
  18422387835548143510,
  4030,
  4030,
  4022,
  3838,
  18566519807799267224,
  4026,
  3806,
  4026,
  17918001238692204436,
  4054,
  4014,
  18494462213761339084,
  4026,
  3998,
  4026,
  342252519109747314675609198036848282,
  17990058832730132380,
  4026,
  18926719829173997518,
  4030,
  3806,
  18062116426768060308,
  3962,
  4026,
  18998848587851566998,
  4030,
  4030,
  3774]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p20 : audit r7_9p20 z7_9p20 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p21 : List ℕ := [
  4062,
  4094,
  4094,
  4054,
  3962,
  4026,
  4094,
  3998,
  4094,
  4094,
  18638577401837194956,
  4026,
  18710634995874140056,
  4026,
  3806,
  4026,
  18134157528131571612,
  4062,
  4030,
  18350347016594329292,
  4026,
  18782692589913050828,
  4026,
  3806,
  4026,
  18206215121917841292,
  4046,
  3998,
  4026,
  19070903166255042138,
  3806,
  3962]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p21 : audit r7_9p21 z7_9p21 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p22 : List ℕ := [
  4026,
  19070870201586421698,
  4030,
  3998,
  4026,
  344848923787293740117284949592182554,
  4026,
  18278272715955769228,
  3962,
  4026,
  19142926764832198594,
  4030,
  3998,
  3902,
  4094,
  4046,
  4094,
  4094,
  4094,
  3710,
  4094,
  3998,
  4094,
  4094,
  18422387981590531992,
  4026,
  4026,
  18854750183950978764,
  4026,
  4026,
  4026,
  3710]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p22 : audit r7_9p22 z7_9p22 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9p23 : List ℕ := [
  4094,
  4094,
  4094,
  4026,
  3644,
  3768,
  4060,
  4060,
  4088,
  4060,
  4060,
  4088,
  3788,
  4060,
  4060,
  4088]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_9p23 : audit r7_9p23 z7_9p23 (steps 7 9 b7_10) := by
  decide +kernel

private def z7_9 := z7_9p0 ++ (z7_9p1 ++ (z7_9p2 ++ (z7_9p3 ++ (z7_9p4 ++ (z7_9p5 ++ (z7_9p6 ++ (z7_9p7 ++ (z7_9p8 ++ (z7_9p9 ++ (z7_9p10 ++ (z7_9p11 ++ (z7_9p12 ++ (z7_9p13 ++ (z7_9p14 ++ (z7_9p15 ++ (z7_9p16 ++ (z7_9p17 ++ (z7_9p18 ++ (z7_9p19 ++ (z7_9p20 ++ (z7_9p21 ++ (z7_9p22 ++ (z7_9p23)))))))))))))))))))))))
private theorem c7_9 : audit r7_9 z7_9 (steps 7 9 b7_10) :=
  audit_append c7_9p0 (audit_append c7_9p1 (audit_append c7_9p2 (audit_append c7_9p3 (audit_append c7_9p4 (audit_append c7_9p5 (audit_append c7_9p6 (audit_append c7_9p7 (audit_append c7_9p8 (audit_append c7_9p9 (audit_append c7_9p10 (audit_append c7_9p11 (audit_append c7_9p12 (audit_append c7_9p13 (audit_append c7_9p14 (audit_append c7_9p15 (audit_append c7_9p16 (audit_append c7_9p17 (audit_append c7_9p18 (audit_append c7_9p19 (audit_append c7_9p20 (audit_append c7_9p21 (audit_append c7_9p22 (c7_9p23)))))))))))))))))))))))

private def z7_10p0 : List ℕ := [
  78551577228109710440183870144987727414214407737684724086124,
  212067605271638434198391808837238153193421264080835631183212,
  74675643029516276668305821022749959841028271002826840012140,
  217032978426824676629443503325060048135535964007199047218540,
  37928774823952719810864980791337146644694899156048344315244,
  61253237609936600324496829131895812991611396820093745558892,
  93231366417470686430205682007075396703993182780013827388780,
  187528964030647697179646159312220588609200488310912772273516,
  23368960374048099211148525217981832215750704769098237932908,
  36641414856718238453202689737361890818908739355656838772076,
  224006433791031069274508134887520967724108056294094653945196,
  208159378156905945838431297894383299719714420347963545810284,
  93235955959561705838600238056655801824407302553025329821036,
  199629192159570470623016559781080021572957252588099169219948,
  80109191639185857798506714704786933486408428141104922948972,
  98983935380134107841369249858566986175161188177917601707372,
  223492922382564648259954327874776800475899150935466847303020,
  209569301079456251551743469685967105549772086098529341994348,
  112090874999388178220874853197690992774686013880139277727084,
  208143609876173600715766840898337718695658980096810278516076,
  72881840290836606895477543337251053841491500835540322547052,
  208034981341810895888872659224487137233748904721299336394092,
  19507624678570852790586530630721473087183280977260716029292,
  212432137514921461990468039870388388368297946420611621123436,
  92974463637575557960199209710771860606617342996591469720940,
  217207294440747159687346772949798865011960468868123363964268,
  223989163834065654940515926758985459448829668197482810373484,
  17471426263120013900680322650414297188699039098047472399724,
  207739699462564365382688372630524884955199909624258298180972,
  74223919571487731982177503426046767397090554947183569597804,
  38261598343236791188042222342544900077465352561953753331052,
  208898955394223319272104488692179821137125553440986229437804]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p0 : audit r7_10p0 z7_10p0 paints := by
  decide +kernel

private def z7_10p1 : List ℕ := [
  223631727908125693974415607089925565274142302193544093037932,
  95867750612688906020271913563861852495489171996833670296940,
  218324218605948365684956435241037940016766721420811240797548,
  190213916824403661943763267125456090828417921236261206291820,
  99424874707776606239235800298080164179473529819144915842412,
  174338143209392364646549030459133128603924129288168565175660,
  208771225306344854605137071013420390420597832054833897338220,
  53529966120039375564619209714203070702446761701755306440044,
  212670092162789785942730607242786934317048529797192298067308,
  36646575581567843263417820782586348143818267949399716722028,
  212042295217369965242678917744412220986316141650644264875372,
  40796784649849418719404994975004819687030202266533659211116,
  214184317024805955488729101814197828514659534709734123566444,
  211281096391918643100157387582503172404738679774959635330412,
  34132332149410256819140543640980735777173663495168689239404,
  130559616605376684769723685624291935232754884078010204222828,
  99190302817380718864079525503533021218322272848170284021100,
  209655959102552844921199869162995911530526540726915095655788,
  54127939384780822603830886568636947320994277879299391157612,
  221936796450940238692762445344162048389014384735718100235628,
  4977364670159683896975935137998070309189757423840820786540,
  209219852032372010611678041689180270157587850469032797730156,
  111829519323930442618602620668951628039647122380446292047212,
  93253238822314925093738233357159714412396686224762931574124,
  211263951808226412834452195342538077435400266233197164819820,
  112255581245025909968339491790889156140441687975018529355116,
  61242426988182406205440337132636198188173675809042210813292,
  71399734500793911479245033869066759703499363943929775715692,
  61275869252421666275748208206920877997626272887003415377260,
  209707810195514331413552957173332763279380095806661725058412,
  71505937769899451432540270132995881630936800674555161802092,
  193394549532609574842319491524305262002103680257723355428204]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p1 : audit r7_10p1 z7_10p1 paints := by
  decide +kernel

private def z7_10p2 : List ℕ := [
  208261486235698145805274703975719207746164925427396703483244,
  209197086890066197294469484597220815930530515774008407684460,
  189483497947587121101719768360832970581786480708878357820780,
  220717325747038005269386848135572184180414441590614330766700,
  79368118308090390613120052124560855207841231399419789505900,
  210807745120319068226261837386125457214059120807485790549356,
  210830648548037566620369900848045610690925533835325776655724,
  208081993044832187455687436190921319765537699994726055081324,
  213015830203764793462754501860216247925078107156175420978540,
  93023924463991760637436447733894224272033581594520499058028,
  208120213632069247844434921560843306254946777761149239489900,
  208474003839192751944122939704398859185113745797934419342700,
  219092161180751051752495519665115306565525405598491302753644,
  76950876051500277331472213035771898786286920358770728826220,
  208132762957453754844051785344761087583562434934531890673004,
  78443020752595721551310306768634008800045799664732011820396,
  19253591258817945088059029440641541605766787626404244419948,
  209477594823256691225954984481451759698600535605915671131500,
  131287711957554329752319816622416825899163393762104381863276,
  189353957956930859141815161078167787728059259859859665646956,
  170524803784279036970431506554029489813843322549489525126508,
  15001305368025447515428336387198693430456786471328111457644,
  80396975669045001056895811807609400733952032317718690329964,
  94824886547444588636685210876564356224133862464960230913388,
  18689742930758401214713613685503954110759851729409273558380,
  212107779894632660118531473542163778388183347573438987171180,
  137068466287450010225879842228033315013246754023505205720428,
  209986031545969627895332755023276158772371112761633320793452,
  18637457902605566990050361272669980125753642918981342655852,
  95979481623241369740381124069087472733132573371016298689900,
  210537550880833056304638039094434910124549054508597615850860,
  152293444077253954838170311761107278763369443050345112335724]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p2 : audit r7_10p2 z7_10p2 paints := by
  decide +kernel

private def z7_10p3 : List ℕ := [
  211585953324641631734539677430063475661585065232440593544556,
  77131885789788922839532487229909398592444109544577003484524,
  207893045268227998683437938696766406385189510191394985932140,
  217649772326978721651460691913531490675885465362628430591340,
  210485172297862459412200556867404939609525715252454228817260,
  61312839804558013845740624220546025898090408079461951796588,
  80176801540937860374079989357681252488780358824422802257260,
  134414611198929523464613176890544500542092727088637336679788,
  212312468613771635668607925806636297262719619229025322202476,
  210794788712987209792774104283339354432949582902297571947884,
  208867924343210986742215824396429871874236069949250080666988,
  81661583850615752874558626826414988209915303094043099854188,
  94192798758150596422804947002107008175487154014808927171948,
  16281539662808932469239226871070461110133680294690001057132,
  39878188239186637803967702995760367545994875055846155154796,
  208988939233832491348279847183004928618484500008788002927980,
  209847309384076576540818381037939104083658038363858967262572,
  209681875372227349808807168901284678048736082596550226539884,
  223778334188483701205091528857718606387661563114202100200812,
  223829130616300373019711001956293798558778030683609268811116,
  209915285834846793069391351757038377506512522463468324713836,
  3078031259095030815805038336966449514122946005199283352940,
  35832112323691061729862761372012339632437791060116127937900,
  213628286898610806695780124051698962120106727981021745968492,
  95877229207333115721184309297986244066926155823277316830572,
  209976786107119594108461110061536365596005418571241756620140,
  211328984919006466003653633051098926988349415739307729941868,
  61208119700619469615638189145026041741777946643841549137260,
  112447596661476355210164247746225409388841734169528611173740,
  194868933802418001182098420476815577127922973620265382901100,
  93284444470342600660028664827814051054697539378919478457708,
  209731705197322534224825132113679060074539689752091557688684]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p3 : audit r7_10p3 z7_10p3 paints := by
  decide +kernel

private def z7_10p4 : List ℕ := [
  114759499119805080559082958321430084870411632103757953430892,
  206633689901698224257930323047621261842660954848127372555628,
  209905122625020800191613834637098833125702114857774445557100,
  35123122541636985636446084657176101049007258266208303904108,
  93585502313290117643245951409415453333991343879378884687212,
  211473392536244173664608603198844223356314025378696948151660,
  208183614222815777461668594767400912841761578108700515431788,
  3326838497863495013426403986056487258477813904686688564588,
  23860363850448448790016359445338202038972419279342030091628,
  145136669640611286528032778040838176339929245879059173143916,
  223758465602301914115013698672249019733887890203445957555564,
  35069435835098285319753467986118490197624847752184860570988,
  213616608807500757423818979702095258238979318948617415095660,
  208987242238496294548241628252626589717865071822815469827436,
  213649370249574395424229509406951664299405756387687245084012,
  208026369855869586914501399253396854151696856574604898792812,
  170338861097394324385391488404082620940218053555754267112812,
  173179258835095944035517033292596690427213990504924599612780,
  23711990415489525032341090791996208153976737211192374523244,
  132922342693643211185955866387993118431270089210325658039660,
  78519555627107294528423737150074036159346525905632988296556,
  208965347729489161094404237125182381244130018033591280006508,
  81757957738251978900198885736398372979129183232477291672940,
  219405102036802428416333395657535429791555306119804763305324,
  43107657994490623907916189659220225906007442590570671568236,
  190399603531999831316254512752736515647940129246207836747116,
  219916432378430416051796602412643576752904216832075765708140,
  212079859203792262187192879987045578151102292636719274325356,
  173620012366543406823002867168459166555335752427107703911788,
  59630540199429315306384342353292189362821719912800356988268,
  38327380694911940068395916443668071832696177495613567202668,
  17864337484448276470640085238008241631768237537509076956524]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p4 : audit r7_10p4 z7_10p4 paints := by
  decide +kernel

private def z7_10p5 : List ℕ := [
  217027467709947544043260789053425606236605625394245450659180,
  28429989508187353149464637914344962926701846009086539003244,
  99054919851581536869822981961593589830132821235066554086764,
  99313043930735635554488130383318388833216130402460425319788,
  97745002186036277609708948596438428650277654789219169400172,
  17454049700667059960998625079958274659097599285037779187052,
  208016430198809742187376317426579133205744019174521706444140,
  22546263822199988977739337947530649866938662775835838969196,
  58108639643450415467760657732764224669341093499341196031340,
  209552533842430882054039592595137550764901088322794072896876,
  210495263125227467169335710352754799974480604715272666674540,
  80107581041033881931848921766420824927119023541890623272300,
  207755043708220024291546549199377429728229689966210172384620,
  223499522336013245484286090646278402344107716388770257106284,
  95904343962016121180280383570110614039656781566325639935340,
  109028783035543094086218320772122580849743267208563149043052,
  151774515537430986715091385230448703942149219583835107030380,
  99020282315413933595526819783274184812017006696536103253356,
  211197901114745826977515310644725968480350347159920574264684,
  20344275374336449859416971635221310207264085495301664470380,
  208024052877637729749279681503591656618872390882857631675756,
  111688562949790643868964605483055896026252284263588885755244,
  80178630736197022681236617172763455770662308595090064209260,
  36511340385793116983506575257390003420990807621435732587884,
  114700316529614505573460801125165165062076082095145773495660,
  191759402248591526486061152476866519276064891359473124046188,
  35198738647813544794557937085384375134291214919582431901036,
  6054486399339986510294948340640170306745785118374178387308,
  211621083517370089681239378723797704194603623183490303718764,
  17985479553992861534654380999867499209095275038914818930028,
  212113697749550285169306109891677177543091454013976966133100,
  222235490106992586764174711710287400199208475553242872083820]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p5 : audit r7_10p5 z7_10p5 paints := by
  decide +kernel

private def z7_10p6 : List ℕ := [
  208965464820388748306368699245168012627740971147388257105260,
  189380991093290087362680355591197611724241982280914148586860,
  223987751163712048434784742894375924866653351539316041250156,
  165674394492359712776125015320159503990093514501097571284332,
  58003394191443731066469889044305115838393431581091817125228,
  80103013558120152383317199900977445718738279774127844554092,
  3062588590344781462579813657839740753170269707538642302316,
  12568803198190804168965508368760848317753787302720791442796,
  58080955868612725776667662127960202053428650909535501612396,
  200493705966865772636560010564898090240116922880972628489580,
  109109772258576661535291089118274455741219230213297736054124,
  207786515868033907190420229749652066327104161448361202611564,
  223603762802282444810999258582786245021676891128196951242092,
  2809540485927501510042987807653535040333663793395316618604,
  134455528196332501371740128115706582936187149644427541935468,
  74549004626811902987432075990479554651267020318164759934316,
  17803321166095041595574273888701369779531608101796144018796,
  220437999707531523906969835378827915287037389064886622680428,
  174535560770809459058089277076438713732349802323008238187884,
  208380774790507355302801962822357616520754268089020812424556,
  58125517748591800114547164207217614811191316888299891389804,
  206794118629157811065699680267051888702546141600295765734764,
  210408791490822961919931810496480947701521080635700275901804,
  4699737330243617746379001572026445795568591632880955618668,
  211981185251578033963837759885577366251292985917191890990444,
  36209427103351533088713785478862735723431561505139521811820,
  208449304021489526266331123631473851343040597701654333945196,
  37989153890730240567173114144816620032694014221966105179500,
  112243957927163250452440262050641079347709282682575907517804,
  212078718640451736352657156603672301053196003793098192516460,
  208183658773638167367170242545209945930631220772374942905708,
  14141733904069705326361649282026572596416635117544810542444]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p6 : audit r7_10p6 z7_10p6 paints := by
  decide +kernel

private def z7_10p7 : List ℕ := [
  24187998086028983032919770743930719711382699865294615934316,
  96255360637743570211551176546457005598182934131311008085356,
  223384381049397723802976973138989579499364732719946343970156,
  223697174171446082887060358937559384662621563076910530753900,
  18669689115172158902446301911162900668147237004638361023852,
  73961847307878290777891770226001761844709618472285360682348,
  16461013413012004729115434667948283451141106017201609831788,
  209230760052582909714066213633807801654166821032519240840556,
  39299626286222626798787039514480552400630017314672520000876,
  206077071901263931806527271101118931827424283415584089896300,
  210737463578949543578777323806362870698839913349872432772460,
  210771720927371850933908272141626955702744307755854624257388,
  191724676080404425984898555338810116183471576826581367977324,
  81463930586676966386399998929805817047198226373461358212460,
  175648094181902199160125665536537666385322167328571582641516,
  92980157522622457082025198476400379297163645785240169674092,
  208191830500655172232565869933309906949858376665688222528876,
  211781816293060049569750375901990619961095929091273012344172,
  120198563865496698102277812980139023125501752706089022715244,
  59701614624284128505250148301185693288362346931597741978988,
  20344734972775650284692030435068727223347972870231562188140,
  222415271023351930694275009267091146298985999457967924901228,
  79023876198452937720332224628495826101519544417568075609452,
  58164072931992456540099974151515408903645391433450687100268,
  87999296978329444998541857039588160259410630449832983852396,
  212035117068717448648921704536409595719025633896030921356652,
  209213966986383953330345827137675172910053343158932787230060,
  4176134940383613712393922712799142504468832654699577275756,
  210804239009268173248785811200769616440778746822870726145388,
  217326906795282357164018552027758753667952045607396859245932,
  36225482093862398290915662414076773986628528897607240316268,
  146293368752527019299001172755513058364009738439229329700204]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p7 : audit r7_10p7 z7_10p7 paints := by
  decide +kernel

private def z7_10p8 : List ℕ := [
  209261205972264877303993390314074249703270527135960595756396,
  40701699886716242138943420317643318445348453936689022039404,
  34652950884607542679516748015602540005833534368424004482412,
  55500975117546636264150185497539981411256597824840868361580,
  223995308407410812130975964686721630186136103513895340930412,
  117923659771004168373428625915911430311830530396187529114988,
  17711490949564074729286413602124955673207920164292894979436,
  111695014231908798728112502126671672385962534244360424060268,
  215493158509813141802211001962437985803718859679789483881836,
  210540697289040085932995665331962204512695765775518931940716]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c7_10p8 : audit r7_10p8 z7_10p8 paints := by
  decide +kernel

private def z7_10 := z7_10p0 ++ (z7_10p1 ++ (z7_10p2 ++ (z7_10p3 ++ (z7_10p4 ++ (z7_10p5 ++ (z7_10p6 ++ (z7_10p7 ++ (z7_10p8))))))))
private theorem c7_10 : audit r7_10 z7_10 paints :=
  audit_append c7_10p0 (audit_append c7_10p1 (audit_append c7_10p2 (audit_append c7_10p3 (audit_append c7_10p4 (audit_append c7_10p5 (audit_append c7_10p6 (audit_append c7_10p7 (c7_10p8))))))))

private def z8_0p0 : List ℕ := [
  6724916297182618346423790048784617149775011752773033611833166175575417914388055227350444531612197512317626067638581856757909388460387189429792502680740231226701173107011454948432480982850140900647132779545774782962848703687020387576074794061945796385519920166668304845076472988866645164567658206252471110068968448418335576931410814172373477050007892563242756523864145132049142829637792160925203809453879662610458177050476206433112204697739013432731698527552074704931008379471814403874622882955544885594017138140069139522045171465730452007366735379654781356758670984140690742458733399094455515750294298357223998775131703111553368956348639499575684276653882326400444845729331373328896780495439488694743266769840709243356752871356266400342208181323574793220658430560003651920025230375812544436858059306513824717495943038285551544677585854203973993801029296366881800814879045304953443311418218769460762440886651872678960775917805910384213654881546658629356279104415884450144666253125797509598013804672687814334795272738831205518002084964331331865989126042869060207355405402415926945178547620662026173910564396734318338762866424241604610107528861202787839203243678794263326720]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_0p0 : audit r8_0p0 z8_0p0 (steps 8 0 b8_1) := by
  decide +kernel

private def z8_0 := z8_0p0
private theorem c8_0 : audit r8_0 z8_0 (steps 8 0 b8_1) :=
  c8_0p0

private def z8_1p0 : List ℕ := [
  219791647044038702501070122552437715661908884818907829722046873627345029406986120306191044201587289932225290678828999298665198550125123460671271809650332033217637869350071055909072759362041846579346673296271869054205486549408164362071466548892245746952849506388908274861778719566330694227804572457034919900795641159902390869011272886013423289113142255706969923083226565113468642603292572524582594457728650593245249266196613248487557468762360662101241138028046695828014857754650242481455464213809843271812715605425975344403651560208203328576717976671129058680210103118371801153947867504984689574822267839949519661740399671248273591313867329717568611506719297633741426731105372698888913494084014212338020792882494521401188540425576378637982975643245853993803616493498432685913910250140581559278160143743159134263922615687130083019291076572436197469189464448733870746868167306029573040027588851764088609995355475968]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_1p0 : audit r8_1p0 z8_1p0 (steps 8 1 b8_2) := by
  decide +kernel

private def z8_1 := z8_1p0
private theorem c8_1 : audit r8_1 z8_1 (steps 8 1 b8_2) :=
  c8_1p0

private def z8_2p0 : List ℕ := [
  1115159161293403051793451804334428187040638632956921302904166657089307098493299602030439279901809468267110330864792653046107674755561499638044385146482028046047323767214626618975485310562673237519171467218293468769572890848113550855552254354984617108239728523257488403381221574752590209469564078720172887163708679841520563404814997045715746083960939455416214406921921536624629781422698933471790860438375274902366738062530650747127005031110289475887067270072340616404850312621564880381310453125703284170052000488694829550032605235699051690415569892890772403301525876763733504986156541073803568456962228716920383584631211524736567951398644744372674252800,
  579875101460659114280223137865877397361608729023458120126563087598122474911641116285358649881204711231044347076180174713892901899734076406275941677576280102351067606978451646069581900576664563656055755885749797643481541994903076490452583733885411077358955376416668614481985344591615844936190687682519064595791970696957512265569698654716875895440532583958003297777023947502778964961687138423637113004740968221392265794787108598999109348208174627648869328704149180548534389662816776488003282818897750639246827232870552782536242409977187963255672016993830588121274557426473522580572013516878258814929324437542588565460308744075578274564368870801589807433579485916027055687913484295946240,
  258847423252496569701049504301627654707954680422113955403020873415683581513301226989467153983845575626570114386726178199276175659341824028317830198371540633920980971475972346184100998787901283309510511390976739287877788771296490739708486309550715714343927764446180882148831546641329035462025468135820422631957922238213634813664567434176684056169572631183560263052659067836501006980499507105434635087308591783679039358351514248208990501432134895869469119344792587939563140367813208367304899664820404418793630426308000915779928226767301380782722826509919802304808635418149391573400963606371896724434015562499572665401174584497442741825601727026436263584332400701121634133636414590920427865164623744607431074926253322240]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_2p0 : audit r8_2p0 z8_2p0 (steps 8 2 b8_3) := by
  decide +kernel

private def z8_2 := z8_2p0
private theorem c8_2 : audit r8_2 z8_2 (steps 8 2 b8_3) :=
  c8_2p0

private def z8_3p0 : List ℕ := [
  2679179793640695883820927885822041785830820925692660920405829440081726609997639923508155855091119537358118210038121716219129615717374254285054465111275237676607269266381383743251960907250930226283743799342707890778929184516307913815053053088373985615047631685823551931692803693111349061607073240525283922155605971646156232617818142936358623794373418471862019753046389527775177705946489738865958422372139338905494461589508098310815808877944775324297733476352,
  1428876631316380665836741470127333190793857700226950094241590966151923898512047392799027441669564515231907036066377098531848257905898332142451576114868476566859275067730095093458110471456449035671031200195663351316006486627625162107728319175147802982929982853584487282757792273517520284029185515641983372968205109228627599923153042837749344024269764027402673194866903884555720265597561015786884695034237689726400941648413492885669294506986313320578147161889304449479082921515379331925483520,
  25741122193752592376517158797709080119050580084973688563764158971977281469821952000875474445347976197749198747207605746202622505215032744976409684427238593286259731459116491135916036124980790637322287288428257537730572061968911710860522575496039791088700289750985973115619825176325388384662845722199238760828874952547037395536988489655807559617739350557749822922151758789497928619314396045674377914006353295998786059847352359643801636151527906841978710685852535158837868835481782114503941205291876667895808,
  61579602235165225582589435504095093985864395440501228248514573952258279780434690956228765692637006568676130654263963490855642400080369758228912341662456329082609591442585501375594181825072538299980543621401122855474222720058755074348279338550995584129443026088027939859145917883008275125666693468010557522678951760886303626721329015616503200736301557435589606357951719100622513754067414741771668889866430141921924581851053369594553371924106899608891235633271430144039797507236596743361865646613163650257212930454533430232529076076579919945371825386759561319289112567648503314012029718528]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_3p0 : audit r8_3p0 z8_3p0 (steps 8 3 b8_4) := by
  decide +kernel

private def z8_3 := z8_3p0
private theorem c8_3 : audit r8_3 z8_3 (steps 8 3 b8_4) :=
  c8_3p0

private def z8_4p0 : List ℕ := [
  817825307213259608060810885124211442967622838408503555178652437857333578901801549567113682866261875640201874608644381235448377957027789777644306095354633001465897919619737833113637402391071693632856087233064820767592001246792270239468051165506494963812964392960,
  744287424115241924079559331059637776356007520146838281883923407280250920339298762304130350096665896257987782907400358038265642417357699667163865929749019800235097900006672138022408430133785865620821836553569351641675085494371092703545794184983343199680884559450933729356402730582422554830643200,
  19162609681551566640545338287347483760752155789089333393039932354991834286533170000704348796403890741326566934312515808137498438617579691711259121263577239913257051779319500305111461255145580706149579300662214783242020608605446838897565863755709841568531008279669464694266707421504084734046331647672123262111744,
  397017708917321223214884378778640779131740249920236240914013851462552473979787388775245650616199637050038259333808998218485330559153092233227709961277304182985551982236405797907502321383307738246219899663077555374565529893957381321245459494047459356825498635668656262652259763685347870934417470802432465020812424073133488623616,
  145654344725879641568711376408957448742841831494113460110287678591915254091668834329198802800379938019978800410914717654351200221320256220034730585278444170923046692723934638598884209746191956071200589492113107783329057711678053215529375767604362454190342626964216128016231693804444640568540653185415811240288174168950404941322490397667225316034986877514743808,
  500582899811361654986808435045250321358720326390304894877222447555579448797213783160444892256533473444439204264659267624972223638893935911488990068904268156459315372481072801498449784622760839259077327445945707006350451289909990450360104512607877351995126914546762322725617220679053110756389080144267392253660838342531699838976,
  500647774405640372508762309017810795266601301826388470995127732644874445393508909120276808849867412410021905998094662008369149223180444499493292976252068946629340154770409868173344585797762722429347341330793920249106107632984800784020619699221313269644974009251350609311427943081862467285399135880970368062524643456677010677760,
  2623800867628386574512791350207088324428600661676085015237320548540964685370186703076399638937494955263735102438694496351540765656641967418605047237823151898158960352910683386661727432287252954496243945014301055214387433014410146088001937614402541892687924837004483474495562199187290614500366144014839090377848601335335917258587898046240151780327025678132652971349689172627456,
  293387913345153622674759301586990763204526049897042367972320761418017111234313952072959525508304449696670002208636700453313536015116919691807719850451650180854320290047303651849911478520322989368808159707778159385791908017098031869877413203747893047779981645960859301803956783571202272530190292702996835588722891117467080601600,
  524184798493150480156263547569959973013877280763216267417631042642485290243085126155304328864455569852867938788661290394836330388219133034780077507073925011883082068599931915942227702650367904781020578440559693095075309531803450186709753079152366422167868453188610040418020979706045624888085863104029951442342944601649268776753244246992518507579205788178987908356750164757845808620021917414418134614555263299108704021266997932199798223827615712926536486492261778104919916818775145716083516957523679175194896051733441953792]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_4p0 : audit r8_4p0 z8_4p0 (steps 8 4 b8_5) := by
  decide +kernel

private def z8_4 := z8_4p0
private theorem c8_4 : audit r8_4 z8_4 (steps 8 4 b8_5) :=
  c8_4p0

private def z8_5p0 : List ℕ := [
  38326500964177173326982234102986575971645480907888541977957623668845627290366900015791678196229635726083062354767129879536784002444675995996064609695978743130030080,
  1209055951834981574391772122253680645690484830399691093051721353637893190324401650385922591959944589778695247340736277532877973989720898725854703704205172118835046651237780890660864,
  45140023409940551666540451438626666437199272477648241224481932537259331791775329599970130623682119066957611923432106709363546120055140205441202888010274315265716084263174683936943442127458170830848,
  2246501604737526193948190976842843881832559975384381377606942459218741364654803917318347549738375195937420831300768996024279181217602200795338780959162537953401713049569573798420480,
  45140032333951143075560251511020105485083928466404824652092850062809769729543733532827374027187376780112652685267929942737911814960237670134070462042041766687636978806100305045024598285884145598464,
  21781542753989285907065673891876326602486273452013964724383482365994727144436769732471014927291972351699673066939391794892628474878200795241033715804490180971714950559151469248162234709462030094336,
  1149820412270342832334420888181355226442441992965763574018207725336418688457025774158394521699567049820020328701995685124312269923865727547892099005193968115983498998876733338008138128546058784017783272000653950976,
  1382994847685154407130505274845804791177819178387109336251259039154215174209822997340874011688782539213132739845066428688940179737245110281036754260135162284545225667141615004327275736123878018541206949389722317535008800589691901167725680530001612429510331996173878747264408513607528850855845888,
  27788686891651417595137108739682986378091999396419242529314510159668540801706628799793138743540885290605523114628498948430479810240310657977690188320828845326286009906540526266741567482416186675959019810228511757042306542164749354741946826809124277439429608094199119228556481141800874019354481679397159225860096,
  813193631997594270123191668808420237435051296953463575171057689697953342432462004779742347900208569889210452694697207406213445534636042987355382142724008228620360587343791930230463105765007747648718590471521308672]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_5p0 : audit r8_5p0 z8_5p0 (steps 8 5 b8_6) := by
  decide +kernel

private def z8_5 := z8_5p0
private theorem c8_5 : audit r8_5 z8_5 (steps 8 5 b8_6) :=
  c8_5p0

private def z8_6p0 : List ℕ := [
  20202161711641669245339279056415953094786222909510217647405313119141249634098282496,
  278446015612144374275252756631232042520288129812059938769132912640,
  29344889094021158682967991066606521011218006471053231909073209718176635637863876311244769491170463723098676447509445888355802890240,
  500601513938462927025463915238709594866464191113098123552520674305757986842031411547963546709073920,
  162463413455129457571154378484029476152976419907989438391903662132849278584838961613243088955312511550176266594574031775345493155840,
  637273669952504862748010372959835311189952839141165547728269279286432239677056681136833487225364480,
  773805557617480169209165784879430649167953110604559957072232362388829655619535106689506741841895424,
  35379508122378632631332588254415321818140321379610149003051997797231644213209214976,
  1328016885256623201973527298192769848626171203876024224495299809973943180388254711723650409055633571305249959068591104846669352280356889849923526656,
  5323464191848969720203695599948295457668325468640697474730980315910051898818871703251870354319275417050378715837789066147710035842362083915148230656,
  700209720949147003752566310004672455846640837361096113792952053760,
  774043606015288706207578397324466335823582491943669879498821588625927853981055314240015787915018240,
  500637388117001087506482062192598703782616466726080894205586688234237659108333828947076336204185600,
  81509273921945063750763910077293444762979603078854533074814327179631121688163070087415438680448283436535781901936731787119893446466926757936169279717715091947454464,
  910746899013815846091977310547417365894895813332568414304459906708054927774705015429482234345820160]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_6p0 : audit r8_6p0 z8_6p0 (steps 8 6 b8_7) := by
  decide +kernel

private def z8_6 := z8_6p0
private theorem c8_6 : audit r8_6 z8_6 (steps 8 6 b8_7) :=
  c8_6p0

private def z8_7p0 : List ℕ := [
  782918244272148320378682829967360,
  2081589068614648931626775057797120,
  15472552685835636509169782934126630455137348747264,
  60876159284276693651172701549747094976041625649152,
  85609291325117428413523999016166549484610283307008,
  107623183535274160712878518406132968350788975919104,
  4753815107423564516714585059819520]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_7p0 : audit r8_7p0 z8_7p0 (steps 8 7 b8_8) := by
  decide +kernel

private def z8_7 := z8_7p0
private theorem c8_7 : audit r8_7 z8_7 (steps 8 7 b8_8) :=
  c8_7p0

private def z8_8p0 : List ℕ := [
  4458383498119229254478245047707300311581349500729461306611033613281443317079716718072372577973275653500038035333424671350522554343466907571026725756101063554914783865670011473009187662373816531804624371375933086899640796902883534793770421697292217518511990340090229358861435336625362842776222172504968147819842918953432524247192515147777085434868166405564663243831917234481189267652471188581839604260495043435828586158851891703502589513415628400557682774556211441654689387074163158624825880271498225759669486683186930797769289066950796217475575575009965241361369633394176,
  7997014206354100784002595664909975206479658866144566225909265760332964219918490525091791122791653353647341118630695906590328094207789142954137550247000953775218982969975561896415643822463086212972626569977388489331273749339791934826723340873984975183552696418936803700682437679778916660791756511939900834018543408880923215551424551130436300871229802806236233889756231791401100621690976616016447942641255057638589280970791479707928158075711044788724205374562738318849588250336597905099438260237206882022558043999574126266605505561436257370142420901227910672871072680119808,
  188666580228621831158438897141117588276011187270101752023687238449998927102568125362822492057689428695425974832017239887748589704732173430636485440458303490964038862157477141012955331294589788367305130971112077941506564502572642098278273948697686490222448411749628873665461111646028548712193550876407003190626137498723602232756759489477375261665355132956892207936740316780585212055948419733634103596845405716194176855772605765722538573056382207734444086359021896099939817555541510327193089595404994499366681848059525437841004804575000088769377630690323505168709002368157645024685687180800,
  10826771275918097542679866587040601402067074303128533685881769562548710247828748989658332801171338292879043929018657693932259486799678289010423347802380390008590696652685671480115268248014155582932543305609512656498583875542023390372398027474624850864743852328510443834423984724861287884738330026361931082218538246044309215108641397443716451090779290993884575590274515270183880006019849663066310405894842490648953058386387162233113017596961338457461114746362146252194642832449323400428465725171177810353341513457918055945421135640576131355738296798063327023023528290291200,
  252772228755348114166787535315338225657327686705196375832812995097965558603876856846173738488225510346330346833768598635867300897419450009539478525517810705357024901571960402897603546290278774043682441851337383017416885882277189547473955476052310649177249595235563345204692242065457340736680994117240841237452269651522855391678982001475746022724915502018152288002647098141718365340609230360624708088449632661440600248854119498802812018011378641199943883135672187463586563252971948472570152478645104706754520838919754230330229100495873116260367314374373676360501925825596415046348046470656]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_8p0 : audit r8_8p0 z8_8p0 (steps 8 8 b8_9) := by
  decide +kernel

private def z8_8 := z8_8p0
private theorem c8_8 : audit r8_8 z8_8 (steps 8 8 b8_9) :=
  c8_8p0

private def z8_9p0 : List ℕ := [
  2424229495013653189246940806535715512024363425798927452402528426728610847735882360299483069370385320804445680191827895531531192651418890758693114901224381029905866039635985093973686938370100983089293789237618209171012951380477300356388115212994402233892641165417883760909312747446231974352888310967426686085051944563721432472238067326751022214270455278940396150809266357169184901389325071149002820333101846016,
  4783432862312680482803296331573101528321153354330068043231202782194123784467318241985295530414069730252837246549970313387063481522035505745714037570381019290050949643017286638161848764902784397590680826875182966408061356316645270678667004398366109050188984196087225774110189926396672329180459350242331701944229570779340294381454533608074282438693488469490500859413000292383449040205538716392880389629451443712,
  126795712265009891923321949578953481455535925439424292308422665629659967925563749158456609509465990006048153825099634035954682644488841569319497080831877876709330893879108041902645805192137472430136445088334266805311388208441539445186298604640695688431482599434386175446008659280887874220995537576734931570057919922588348062986695697398388273173146275693610118847338991954390391573595735029162306460609109572958695301042155008,
  2987799214538361732615249720226068422973191016395093149997894254701970493750207697631706025566807557388186862031950452661879251227259321672466625449499954251921366107848354912482368943886124494996686803962293032530546723182912083172102163234408395298532595449593947810641187193728726680272579216559233100756459893566959152312362806853863949406986132045851158563039211797640067543769270478055284729607063085882850477792246489225367394770501120,
  201273824242989937093183360432389838486229024370112569637869951130443989633888026915124006752027155908541776842412817051794591569075596911746083146626504960161170049335612636550749221479006548039538229342075252725172290580397111245099885757098424302827738117869788925903201307777156109463130493593479840697471762391839660813661801036552369775520956636249181825943962429241731059480779336669622055958064584993777711447304838656,
  4263822940196224152569224002234425794285043664747414172555714482155873144370466120522725157742419846097277279675058577726791673344045839959007933776700174457917209067179233202248575486061390689198211114536474846295282834085291431269011836055992088517557074796088668192515432237441938126622214020444921834461604016174454078686624346769887368061495053502880878213309553794602628125720606621186720048274131261279464769300057275342921949257940480,
  13040644647859276112491132237213308833481618529185718604954091930645520571653167872707411545637889402553584173106219363039768150057872576685533138947527898995249707718392558885428652457258629136006614257888599136009437765984526253653972589642323781525772425015931130267139535851408914390425437515139033549723485404312282705560796043899483686639118937070775337607991375774382641208601752776326812220851614850560,
  16382849154538042185617259990238156210020265664426034512059624385135494545558305888350394023001839070867740625611660117405884308011911490201102042659082222212071326496944338545162825071515415314552617461726164052864981166922114684529157496456945855041444380357673796243063936497664304293883077485703553873276676861096566063413203935712063243988886453978522578304779478845171801504584749908754855760389298462208,
  17660750956518547104019725033916653600380583866879567163654968949517416023773898921294802785638385752160976476106703097626818950534224314738677146898528613985940909193726977253291863724138814421099358563560264936370978694294906544142247494556558993140013179568539647271826691183709689362137105651475309987586066054339480654073009929093938622643326128124460830698730524868491267429804476130073031071117032300032,
  344606309977782735874016691890659321198175133614127855515884469385622580921827761070088638013643129927474971686566208720550134548119205779959073860006011353951536599192285244966315731195012007440008793092375205036941797335608977691035301770793683959913507396228225955848895773204948270675196402465389326632958993115066082867553182536729373860739520277567496666024648810529571969434421110115438254667396298819340000135735164416,
  190545156700164605459246118975568057431279667528610025264780093452125874008575177105995014296863435247229025131699495200819586639821504649187420293102288690272713015274816205548047326121355541053856743918313948254564795959304347337105490283963838295201468391188399200560195910747690476974536761981522317531661050977561658882448569764754736413273744624942808333524082317734204021768944711194858626230270554563346164385017110016,
  110681062000162051135203820639701465118805714324712824314657937734158252766414117790543027832842549842531404675290764375721169450577731286319965633556549071222439456044694178057261931017072921555885976029349994247096442238011429608803143359118800615031559792940263415488689550240702008559314514998631247186658821828508661346877532555839618868131409750182418206874286105200964197272260286436496554878313845973491215181078823073931012749894453843015446761057792,
  669333657655647165923895204357483500284169375059591133707182259458194000308306982346732586749188679377624688359575042000681823854664727022070493244032734025274325142654196878454107884742336922016433961226176537254036725741994616410789801271117849324784740984767711995812512182154396039697073148746030455908621649431398753591081880396592321230777163828687456113459085341300952977389157257321984,
  6209736826694599918396544699811306199031499919301445370736637997220670654015237287804668479726141874253850149618166921352881351580494209850585641418871462412395214768206161129995653158862923333136683197579441068502459169430736985190518453795959849774643600079317091128137509248473918645228156797269093878244646618729946275459986319282829966994088535948065083033960667987549560873798654088834923946015040126096626691995558143907928735563660800,
  12155943099487484216487195561792983270566847155185196437943257610268871418883353240248595391471915426343902747018915869731983381246602146058315527431496168570473838588105879829957333670274068097845422085133212612865844719092367623747715628337671030494943072931119209700659318031183253594801614458126346659359968187001024906948346427336718218726750062082845123219313176439879381763717965803221388610152570035712,
  215334445640406164761281149320737424804748644778635716144076015812356135930636051908822114492998674577545503048362522999615177732703322182460542376023827332135921477896528839723578264052299962693909083045001774497422078909770643018928860140960955024447498979129602581156405446466499340889300146582092172976291472635919920300916323348933488818703123430644889886152864633616397319098005361092867105963469478652390363708085374464,
  56826928330731883961307551781381165317086668259100664446121186718074657527020384591906049418042579660494253196296257544002566202277436001856738005465398504527045165559495148008306265301078512999605550662838541649762623952972240244795138908444256452425579335370276600062424309005380685017312105066864256477558504530006949409818330113676922622948736916685390837961918171251219968,
  707530935336975952805170288505832301955913813020365508949446027973742620429258326998222372589638222570166183512184361889145677215257987067596989232276907117869431182096682218898449982655247561827839997549088913539744472042592707505685269745129533478505056446675586530923363783551029616062479939323682089323273657033322420504243267084673707198632572537649408214805098306030997862942044930055680,
  227009763736699528446404552775247094234619692090187746827895404069299420486694153897157014417154061290934640220526680824541054647060675537159940221335017172190003580352033626960581378309837724915793843353351053291798883482133478526593724179373409532017674591242128489379590768716618927083357177551553063572444707749107613161490049540238405986283383032265162344509272614481702231883158541835776,
  449084144247111473458895207971875203066514948762222852796627480565356673378171913762075391245451411790284232234075102953884382002003481530370645387630999316756914945250460068230324648366469995973128653589502724478728585266819895426991191853503305521854471219581336216201987578241078286743896318491970684951588655734622972048967907921335953134852249185368861479514717319807977137431830774946261116385488073492495323980596649472,
  7930445606930672542595166737590951188022998569324078954792311195251060860880970453744406323469060074750351959839643462964702725362717469713309010369181404804377303197085954306624627779472406435969798974469367819782193090575267219319464305886232809878329654165332428776119059090207562611615449147233221218558599863326629998802518847235261926287258834141197465858995922382580582360770955186398656258170152425602548066218315234807092183420644864,
  26212863448612178472763054124318592251324138173643358982897054694095381690945415920878968424396101608861499470993399229173780753977894966303756774647233970158215145945699480994744365984655123190702562144972113406611421707378352802475712144820759880642184352438392653094639605556919286738422201076052847603511056377132879721605490809028991867572602912931800823668787048194343276421641489867024061539123965730304,
  1515123532060503386183197373632311902170586572566276690608223459983938537441309671466214694341039356940463475477821680292455168809239104018845298823650959621010446392689482924614524976235127296112092503869362207916985216836575659427416751495973436513312010802858310078660651956231087532797055813452430004697845179319608895643013202391863323823833355852338254234823138623906052997420301615635968,
  442102742081002531716886829158949760766648406855747408673093065455249272980586485881245087343764625870834602547653790757872090887949804150282660951524320986654000529636474847390168068887195393006583395347017487044512314637142098810281403868762970747368868461200139215329441633874591570969523402032669709913142047991677717110818150069211146103912722841315352752052549434837366676649676017175178162666921274472466553042270961152,
  447311814788380194862089544323416703151403520425697043994071149419916865016667799375228640364385987868214284928957333107456571603771983282584298758183950391718102142985365485198937064457760841718367908748709537983497832738071893134594283895167674890403315971803402684936169946861351989300208279212412288522261524507153124275431604659075207030510202304691337396361212457870643829968432911118510379506790459292313006201101106688,
  4802400754276759018668246554383425732644634340287425198533682623412463532156594298052420661497054572441448816834878838651746911923069583297825867475691301650282775641186544433325100609942886765491872321783752107579478974180566315898591556591026785264273500026015553336585855042262901076146566886487673599103089268560571753379846740239278421084348037030361566720,
  1503890267143623797309455943021954983695643788568268723466174453764312373834645781406046599976695985061994865473635976656961503399862245387575780224729877153668018479392742533152836738208242915984111971702222716413527446343872608841566576289956543467647499525299028373249229341624488310361652644544058038687533678823519271012798578611868374390058795430053203183148982586907511825187217153728000,
  91056030899938012196145037323879630068116187405084526519402604707173730453268751536769435476278663252093209634465654916767801309123163096468363748696900694472569187342469060774372846126673411909338078965058076011292712541776650406829095381392875729264293252228209298141972450696233298792716686081598495523051934398130211515580168796339060539893297532532389680283038394002574848,
  30335650813116974907661484141322936043000952549251374295440746095866786220706589026529489684336395110122536953407103199263209338068981637423366666617441274959029619864602844059009516545440679014705280971979746875074111376893948583812581521003894562356479257288304279897908629130775274453621709836842165648751653031191330796835739279546203821652495385638794838489634489556765736987885898636107190323099146980864,
  10101594350613564665684637441473291895673262948416422124573206031091523877881796510340049546135343353802208567236386663964059932681678216380994570601673841424323551957968496792303601668856953312362494305924850565826022675753395695732896264764171301100020395925528541481331328574295334476930389325176323071448297739191118727667261240087182441651800415595949563279385756951883193057158794198788904530016865894246442903317264919059032730173115904,
  33487073831117512550196125498342717154100030575609685807537163078828463218187972532356553498882201190874069225199814515263232058278555432579233358347618736267154326142911278268469615399083355108530891468463779001601691637305468659862802615422644284862476914523519473844342055027574257931831022929634030707069798997487073241221199608353335116839175352607954211616647178080784064997540675200350480969650915184128,
  10769565101058274908516864379297687769854873725096332423370436773594646089649116805640688546519962283045102292838818941455094521001628426294034187995636618786933579159865479719861582468197246179076358037887467955860748073758119080251655855937369599241064258235588572318698456840874527701971392131665594113469235320210740044742722960267995469032179879800898265971891151143104249075361918089556467799512823273674425947082320245058109175793466880]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_9p0 : audit r8_9p0 z8_9p0 (steps 8 9 b8_10) := by
  decide +kernel

private def z8_9p1 : List ℕ := [
  633351203708965867262874453967773539518894823918752165735346349018784522988975906688016127988158492586758313764588666301991870604670535716166138504361102005549092807616819923067221860069592706812906451628973981326639820964097703900981064274161681499477763029893347438061823561785107443063520001421128861994958845714948863307535763553368299251305799540237990084630228911150611049665095672930344616761556712905722223725580062208,
  184238084701164039313509737774132132124683482946739872145952215717779841422242765796772077336610266334668490894576715144610784283443387248510878614766424619847449279790262655044666160497610414888649904767457838828859611371370735871272917504755883457625348620918074732122078709503040529620453538054144474864438431778790060313307473101107775637679137256837947238887640782168562970502432086040189970217354492260075604540714895824915617057430550740007588701736448,
  35152286059900801842395685376447997956419289727807770445546516969127630658632490411237301762360552101232273499697859197040022142034638711638532985711041069399106936837177478129085325303976863298875055335957098748494251799460613229265810191664768470500782540746836373108529250517058150516693946407899760084737554010514616127598567058601823278027000758455107787771275695946301832657127603684809416103220982517248,
  96507841317400590050882875707419834537372678704474433519405017461171424932048197321713816935791047191078250349089892438653404110712876817376616663062498895083034620842449099708648985413793954311952058536523800801518578648241443499001897573293119954494362413634487809919627929026315268631711282752339095027356963063037926175517472303199437348589935503797598768339233414388518400,
  2065937282646548010877180161373185723924337245326457130591183516004898395431902439045297248847595419436867132398247792904475232475513515305997646273251351677901439308773327645717899692117741390402982688186836929505812923151771154022555179879842036209344142841206965936928760014298144246790308122528556908242846626937079139140270930015110046492761782891942005601588052969795375965531833114889728,
  38107078435284069471516070735573391728726113834025711366339441376184222708278853390243606368961051199659768734818082707495803334747896929180840979217322445541118479672343213653934670380119793858369805037484486297128236768030350999387093354744105044337183901700243344407409704198990447139098463745052552682341647337903683528315667517944930531970909973737325595881816952599191214418921082874604841450173454421504,
  38789463230820519365792349713966393162326153218954888105418953371424834531643037975966161570591759955022940407086636515695502632221592714012119047680259977477096981438204115714345589492207938499663870448314215583575177518761217158193077243974496778091823161736910136597610839363259835818240968838341098442078505079076403389083784867612709407893839409571965324624363701913550078333256771662103896886242935180800,
  12844957761093238187568772478386009693871280829495002821377549890683319120898997680636695598369910815524854197020913579616039927060442786496905689719517628623190163073582597897417539767221912515860176527254152620024143760357252968073957484928971723406565681573630423180125311467569214605315042761794642323774039126412610631545943589591974494001380734966529881432000731233111707705204867857119353755841659324453231128631759771798527742978493952,
  231360505245768838842333644137842610179462080534680610570915827849982478418290892504432339120038813925055276207071448230442560945111574082963115967931741282193635062025163928023316786295646923830883978424315807394639028273633983491226512727173190998983518049087817131102933378997213413849254709096082292136609589728020893317250229110388853058904850580795450897817984430443277285325320686865470777051897293317061614328418656444508362640811197729595018393619968]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_9p1 : audit r8_9p1 z8_9p1 (steps 8 9 b8_10) := by
  decide +kernel

private def z8_9 := z8_9p0 ++ (z8_9p1)
private theorem c8_9 : audit r8_9 z8_9 (steps 8 9 b8_10) :=
  audit_append c8_9p0 (c8_9p1)

private def z8_10p0 : List ℕ := [
  148278299934052824382793916142371498612465413682365223204204,
  189147122022173625504478043382355998311332094483845549454700,
  39961887297352877749889292498776879842371159341596502979948,
  217781739250086030507409745255029842217272029402347706578284,
  8457025564189423160784927787790544415950220753476279661932,
  60811718306279007475441214312781771976841665228257511667052,
  173617494972437475471384346300605101979564622977901288813932,
  125706042253210819423289971519722214380936652159697656018284,
  9759189381041690982340290407058341180400635905741857551724,
  8902394334095641242665983478135686895182627711593790371180,
  189146629478598374524104133167330419478469939439076301927788,
  39880827503719868099372928786879735709828842884306765149548,
  208924599571995577747239813753297283296276028200775482930540,
  208267899718226326240525113128589504674905288043733670753644,
  224045640972144871150533021961989146034700323909738224743788,
  96399040621606124925896765879754601768209211994512324097388,
  110909865849056077940688652447197762823079284869700039538028,
  193370985892678936544339282052426436957435071841025247737196,
  211162828792719863196422231497442161118586059367231106381164,
  212102376614601898756117588840512810591909000287810046719340,
  20358181240324446572417005660860910114997356627104184989036,
  208144216583078541875920652315492810418349306453449704797548,
  25426444037603453618179903947291936350884561042857260807532,
  72882696376105841125149882014077440628829095033247727678828,
  9917109778938742456845543454657101971641338356896702985580,
  80112598293795910686491853273892105945917019731578653046124,
  155621417536105648314024072836445858604100713793599220544876,
  215248788283645765408202333664937927549770368228246819763564,
  200515429032903260613373163196596286323835150910757440124268,
  58212639912165678831869949005156262214031068324571330180460,
  73866159801012520138355087780950044748567507399830083007852,
  40865876379970291268729544747360043265982377774542830237036]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p0 : audit r8_10p0 z8_10p0 paints := by
  decide +kernel

private def z8_10p1 : List ℕ := [
  223896392690959485118093967000219033498715265510854030587244,
  210014747343982382647572814025300729820852611582792664151404,
  58740452305620436318675456020248413946460023472480538391916,
  81240029253595178661060013616463686587647291181129237591404,
  38332858419145465480229842488632099278578810398776827377004,
  209742633929388829656350210516103050620063862320252976952684,
  158567022486954354489298117258277612416295983186534335313260,
  93813062283137189155946387110975406745151769076934221034860,
  78607313491407876461702874556059442023539405686075069101420,
  218626626653781157365952084123618242411526131486412934804844,
  58107417158737420766077254067043419136965628561328740037996,
  2095129859000943583082243474994945225953220137087597868396,
  5000204632146090139162485621073853901297374112001266873708,
  223868970743486103350190267149340080345590536093331345962348,
  206698941642942308409400323726531880382171887548839276377452,
  198048362155837850804788640409893721543270586349923579262316,
  54985335189031628979062753107688024440673486325717643621740,
  215905778455018626008444917809937467446480141966153303782764,
  210076696258051841244019428507585092269858199549136783340908,
  15959427617088113570207531733261972120870635630779396060524,
  214330948139341501391794877825803660076251603654627989189996,
  209192117108765389464707643501316128415428863293261755512172,
  218995548608006023351527076309802238828318330821396239545708,
  216558456979106861992258424699398797957146564141244656448876,
  97445540468323433847470406843255669358571868167950627042668,
  36726450156444356312429927730108239157377051342030316041580,
  91095107570667580544434485847724554364652994680012972815724,
  208037686000510706256407038255870342347858223637627383117164,
  210382311498416262673347983113611701071182719083040280999276,
  27610546595820200999475212580924446637259534926433916613996,
  209472075659318599233987757349211967584519544547280051565932,
  59689813253924271733997268292758395297901527713173255026028]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p1 : audit r8_10p1 z8_10p1 paints := by
  decide +kernel

private def z8_10p2 : List ℕ := [
  189160539863840716889501562934086203479201918417246676120940,
  214537601932479357605106366364237602041780021791195931669868,
  215542185594933582728857158517481715463077034030370942416236,
  48624942018966974193580506569998364056336138515819048793452,
  208558448130424609596114427502496089191589492877323109463404,
  89407244898033287150610273611656765341186577205052066035052,
  69211499276399615256850444855407842626479675320667443361132,
  207997440248335321465305268701623878991284888529764732433772,
  192577077110736087287516217870554996416740152310729074865516,
  216427684075985603459920678692984133341616815071399713240428,
  98001734242167548797096091064067573305902019478874092270956,
  138016972929703062159913492355396272491754244563155260601708,
  218754070233619106931185032863540850277870695265284180997484,
  115302775511899437728834238913727022364091213196197620413804,
  209747194502303760699750266719099892372781589889806590866796,
  116260511680169701312836592458316195575798108362228897740140,
  210792632973879363095925036292523738118595768889070011086188,
  114173431584401316252952968714712329972787167715889700992364,
  94737843554698037693761373610463220418454512817541048235372,
  26270446954764999688502529957762230380295384199717437896044,
  209783766023723935471492850617360311854946293944108807157100,
  45586430977992428234249730007182518502135606791592265708908,
  88258835776748248892790456570256446104231835713314532160876,
  215945339712769242258747982848108029962893325152567723619692,
  93181422112629471866257856931848499885849070269045137012076,
  210826066447253605753148045325143606054658832241109380167020,
  190869146249962709121095883496989516974504137199893011559788,
  23500749705922332875562475790892121606313804832646627128684,
  78539367193153940144721905547511722756367076701792488977772,
  74719035336712126605040561508962547608854020409503768180076,
  207778335383444850888153260867624607832519917862898612630892,
  222237257084884919963433589054611750561113966974915051320684]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p2 : audit r8_10p2 z8_10p2 paints := by
  decide +kernel

private def z8_10p3 : List ℕ := [
  208181749962370058166045396057504287209622664471068646634860,
  10125138606139048385929414235767769323173803765759932691820,
  214632722608411706575618560679595155555602314968544961164652,
  116547270549852403303193834885366903838166278291734030775660,
  44279554807736348254374409763621709236508950960603518530924,
  210442387109921340678115617196969253162116556712031787218284,
  191057518319471834241769276666882207011060062539048926639468,
  217782801836510505780722789879917679894664087827487326532972,
  53878824123127340070852878294947344424929922169483184371052,
  207777839716260059145018041783777596020432012508096652703084,
  25137386179786084246070999835642912428628737635260871538028,
  112244878272040077760567094209689578780201890039447813944684,
  208871570279442520870037279995130910748440632611203256743276,
  208215959648543148622554208237079986297777003699809255486828,
  56266043788267481431478786922490921511231721886070673831276,
  8024723092538437302618322623773051389268737304344247727468,
  92322138613875903971642219302422382985057767387866636023148,
  217782922029100792705709947512984444792804709124120426378604,
  215247374505439549574586343652405024583183792069842846938476,
  36608769150831464801217015674169396080285341157299390838124,
  86615860496799126613898510749836644721078431302176701478252,
  6654097727626197766144332149566462919524944733767980610924,
  58869765019857442012378206758327430069003471731250131957100,
  108778388352436809910696567733011291358918737579308008404332,
  58557743385621561861765224948283728096878759399146795103596,
  38228290014629565542896321635119892950501238904744693265772,
  89526078963850498468168247202638098871736377518662820361580,
  56419109219615262979736582887828918591949306271844360058220,
  213982894532424050942293597979613879640824589882168076727660,
  209636026586072681703459502371735341844395272884704808596844,
  74520921352644943212668119953170929072305828402392443188588,
  26713455363413752102615158221212070328845331558070369449324]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p3 : audit r8_10p3 z8_10p3 paints := by
  decide +kernel

private def z8_10p4 : List ℕ := [
  207083585270854655376482878947589628993137471053651233273196,
  149436355807941168584400722441774904624587528183899740763500,
  210542600243321836073526818126873651641069853565097886938476,
  17642396336745674095119879221285752807403866374235523708268,
  55632477306998091186551777408253622929661929271842289022316,
  222286275347042040734308274788066668856351302212581669533036,
  211397996211157234181454636284823877846612269900380889740652,
  209885082292286654069788602018381392999001916310961709184364,
  174491856916893046566169986922731476869398727575108548621676,
  1912903026333510717292915436122962998242728516359372469612,
  111688074352555420564089318765601455437266998823823957882220,
  209753155095490093590450468027980304711684733954792638707052,
  209939134232072481708031788301061652143079473854780572235116,
  192368375664970726510112404567719664835918141344211554596204,
  211323791257939241078524462948285177709417080807558960969068,
  84949551984466132360986085483870421857499600080770251421036,
  154801063556317357664163913755325730927048264807498522621292,
  56394114573383652775516878211959906298523456967050805441900,
  75641814282092014279281787894706543388863266590895964484972,
  60482346596748241498326629463546003203744225122766038037868,
  190319674604676668853004031811671506600978486312039790474604,
  36833863407107529864447968258632436854369195742110687229292,
  111196453855938659655206181952818175283548273527796769027436,
  72276052735407399857521081117078429533592903632649182836076,
  64034771773541595655667473611853593330093146921156722095468,
  9890287675068349868431367799495878262328318197548403455340,
  16705623936270187672590067617787042882516865792978198525292,
  207777836691399624020754370731285449478334845535814813545836,
  217546525963568246381675681984685328111419833653528981468524,
  75958552237550161953384859060836583699667521818679709594988,
  116282005978734464362474768085813989338718275318357551805804,
  112259505462702335343655950730700190806231786406048120501612]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p4 : audit r8_10p4 z8_10p4 paints := by
  decide +kernel

private def z8_10p5 : List ℕ := [
  214171913927990116647013932588902187171473333506633688216940,
  56930207159732069964453065718479912372800014135235324999020,
  117891013587509146018009575315418072781931896433662152734060,
  3559956836265458101961813907450487686680193387252102788460,
  221863512467493287346234914859298292724695048584905032004972,
  45565123865831891497054362869392749461385330356345894663532,
  120692008762126691812957083837400437309217942049352124790124,
  33531002540834470429724574708675448786916341591500608304492,
  96310701969080992899529988775202599169557044629535901676908,
  210519329949640286260270664085279732622002803557993526654316,
  55152411722650741414822536307927878141414189326185574233452,
  209468796625960621344093990195317138423985034677289754621292,
  210802322794240465502455158844247050641223548321422853862764,
  223858625759999566337649121215751113544721418386468516984172,
  38196282662844270598093303448215425417749149018472311485804,
  39786720063822940820740666218056320398623020692922431239532,
  83864040355283901018926822902485987858843272226500564022636,
  190887613878242557571462571478016691378117903530379812074860,
  209788977785475528614122616477598233715024739278571005867372,
  78393012737752433683334753560000405709190391268802295559532,
  193362591822063753297485411884522752269170947405270332798316,
  22799948788625357905636910037197996868512812033672727033196,
  66029204210313959223174557546200356472855147336066515400044,
  40875235883982429560570002172023061244030134782174542230892,
  76882475586043068289909496246225744738057556174088079996268,
  215989362156034007198628554240268122998402249326698977621356,
  215947634515981093574101779203895705167351368185821479630188,
  47034977711560709359352812436231720617932692182434795287916,
  208303367892625152531730636376460896021716148238253467432300,
  217613433535860427885384416325328356234003753140984561333612,
  63286753029311795575413600857104307495721037822933033874796,
  206480176663092166066636838350741373541669573507505813517676]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p5 : audit r8_10p5 z8_10p5 paints := by
  decide +kernel

private def z8_10p6 : List ℕ := [
  76169692391297314458550509482337369360927094507934792349036,
  217495187502390737778643819631473462065594774755194903000428,
  212352726343845457557022787358414074130656633963975448261996,
  19355787203839911378115955006227083128621483760464404739436,
  64359238194632324358993883163461926224628947348733223040364,
  212498769956039266744510004118361672414438074962166724490604,
  112161148224349021886851216794816523015882732904680408282476,
  93230235795003796805947607350457599571853140088432870880620,
  2023663114549110990626622207068458389544987388119954027884,
  192496538363196532011647098380485266533524561922500118508908,
  188889206496694221020436301291254013495200872871223318345068,
  213964205528278198312849113498803121628620800140409578517868,
  73986040202442207060532697782659158233079432270316896580972,
  93995171529034678304273186785137990845613421428423488501100,
  214324432068509575356371755414189829187089093985682463716716,
  215580831136194336631628165504729516746420559318291276690796,
  221932235626422617509891258568656069173396032693075934246252,
  113016238404553244870633162179690267452763973147694224700780,
  117820167215068297201353188143239075490083270433241204323692,
  15180893545052211855935479546218111512971499224628096464236,
  58126535614036463392685272358176518886743330329305860076908,
  223488791675086586417250073187335921819886027296873624958316,
  22780289353654430756136499230244045663682775992173485421932,
  224009345872976833344534428389142471623840877767259677586796,
  189408948072850611127192888322307385472106181040386035479916,
  73380195188817306126745109408479438530663631121753351976300,
  215530390266411449416360018512532429469557679707348429239660,
  216404002795090519516884026107039817896836770516269376796012,
  3613571302360651651185741733965596912061688106854639269228,
  105656751604645171173707217777950005598225006602342019954028,
  209886018357776264285559914107036933063545066021443675682156,
  55643190309191828472884759420885668292799684433008395089260]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p6 : audit r8_10p6 z8_10p6 paints := by
  decide +kernel

private def z8_10p7 : List ℕ := [
  59159016531348591957719234190050179097638913552092242965868,
  76260514260860987371775596930749972236036224782766910010732,
  223720737729514822802010560873758724305339215778037790209388,
  190891075774146851025541507724306301041405606445385278879084,
  60795048101923987076986306416718087134931547329929471128940,
  56860081783839573530077564741146959821813755390512328406380,
  58961188122130529787197540338633942629973114892629493740908,
  95471712775827470896734866371863988157453880631545423525228,
  67553311599813326909143203477873121135721750630688414823788,
  209743416744909348326568418577986231707392651338298103231852,
  91673296191452317540167460311513070769435245106730764137836,
  221867635663350623836815266246359631397035141293617374360940,
  215853936107425916918392710372753617744836544985462367647084,
  218660228942975817969968667315950159583820021701462559880556,
  3738611233476064686517914319152200188835482094160390714732,
  78502973223495275983275819347478997194244847707206330414444,
  215853936107425916918392710372753617744836544985462367647084,
  211982782527218538514211246023590915366672011863524811535724,
  40198726419711983577631824220436972216051380032173348025708,
  60791376623650882646206249902741187070337296589095840839020,
  47744527181891072534114827661830081744547273014159741875564,
  39835829308156889141685829463852094820183288271186155074924,
  212053429815697608276775028575096943897881634620025728726380,
  17996245384143385670915407598129428522022848722833075139948,
  55484279942250472538528901398233532099452784489892470912364,
  211467651813747249883353215999418197632186124813107129546092,
  209253642727821234387425380160206189934143345926668388463980,
  206212062559477074804532027638337662413158980869916411622764,
  83463389010449839017525112394824650662129037841770997413228,
  208211947493985295500585815432065671303080197295199034865004,
  214953376765277198427058482775415501425875086699720921118060,
  210783919694147353546307008401064503123783478357725468751212]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p7 : audit r8_10p7 z8_10p7 paints := by
  decide +kernel

private def z8_10p8 : List ℕ := [
  207951011562054934125293440038679232488662888544384735573356,
  209473740085967341061471051524428968886501004779005837899116,
  165157052579998255380223497829671431465110239473638087390572,
  220502574048288656191956170290883943380178377648271298196844,
  37050768593802501344162734935649888046153320211634836010348,
  78375667789088105730069806067368440635678664603148994016620,
  58830222083066271000111621979115098011023190987998136956268,
  63059696052574252284444851826678977861357819148864107378028,
  17804533938514085471812461852568611487503553106593653257580,
  74572724516237532071899808472064326171249414458573701576044,
  85295691389173429761548961031774232625707832766554268562796,
  17805321928094982684823921326582145141573358600259626661228,
  223481042792076698980122292305692868540354247402825683105132,
  59805936337383870477075092789839542687416636629858191734124,
  211982744623250601163955223333633530277827545619729566463340,
  215467336348106855017554640480513117229100364159587687658860,
  16096265652032024655331914498639623148445007890071786681708,
  209181625587141281498383254498502339837375035354017964029292,
  75072423176762339223989296729166479679294258923736441615724,
  209885079999494660894997071858092093815976393911698173261164,
  215793704132553913141283609115715880527562198917109141796204,
  223970950405291937641828896607485271114766285969027004953964,
  195192769409826002861109243740473105175531833797646430827884,
  17461441129582763864921450582850971375187788035803830875500,
  22860226945948899187421907276994334001904271725721701643628,
  48716736214041478510274148272604845571402668192408152110444,
  18662506129808569516318345799594712434988464936644366890348,
  59679423577263055120562090171683071902721868194130241058156,
  196463594792857661450305881795008907923810911791733551199596,
  210792941714562033250077407774101480995865105027118331131244,
  209857807453295670206560288482293747499137712247262513263980,
  74747973344216364168509895292909016697616267669803870516588]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p8 : audit r8_10p8 z8_10p8 paints := by
  decide +kernel

private def z8_10p9 : List ℕ := [
  210180137463127501264669465011819235226616573174430460343660,
  187842630915576345633666440814130005254591425235779774641516,
  224265953080455211724960285045758955443227856426705926026604,
  217294678824929660407926776198670376316388641362373050692972,
  74540356399866401073954827687693598141679154306798499722604,
  16096071813143850130056844984023671104804310324355739219308,
  3663044222565836152767293523450749130855214586886606353772,
  146427574399259578536787616832857526211633375062410613552492,
  59696009998557605715205493391916819499689717160145106826604,
  209729249671748852004857591706300557416213247242389740647788,
  40689262093552094941158479251630018469825536370531036362092,
  223892648625614593817146003168848193736620742692789428221292,
  77428853979824856762362728584459627705189180518034081379692,
  215606069193742510278016633815020683993346462724288957707628,
  207898165092477633095262172929967187824593413109882630763884,
  208608840700635577369727250841310436861973483505018668381548,
  220997012441111009129036092101092517757819925136376972768620,
  92813339248405142293386742463578199935783798443926654612844,
  40039190406738977177791179284304918675836880357071761765740,
  26607504451711794571128263066839729074995677671526114325868,
  177589871006936856346590352131354411697749513811110595982700,
  95159887384547469239952141989966733227410520840785658443116,
  92978156605035064358815777677612088656894566627948792444268,
  214369966622980020591337680787368215004251098284143028270444,
  214283212982904244922523428501231303547884857660340625536364,
  65986517085698916449975568823370115056582939998776105694572,
  34194363712473049938924731844026710154176695070367767393644,
  58072850640546435659220666686217698550063087234340946244972,
  175172024308090457109131028679627371058069621258411798492524,
  209992638098593371467025457219908249767537609713898007360876,
  2349407012441721720543011698279060036490586494993973441900,
  207768754291473070475714989748441220396609069104803619861868]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p9 : audit r8_10p9 z8_10p9 paints := by
  decide +kernel

private def z8_10p10 : List ℕ := [
  79089153098551415638116854165798375132403756070898782500204,
  217701027352277326997735177953990169007854105126250094589292,
  91549918114296571984337612332172470627768569013581736899948,
  209882970221465448461398234707969615548575822522945233548652,
  190837654414583301600098866598401341625901873844142129083756,
  15898626846549393231118196740374120513201548377582667101548,
  212624588180657781287603118793322317363810164549130013963628,
  40201456240886582811351728795856627032332837284926049809772,
  46514016696493259178420561212116419867883105103482367833452,
  211445836602854598589934237795141816884815883258661731890540,
  216402092223617317576665001315400194711967339964593142035820,
  208116613374950196327507602810446027300017916656799739344236,
  198046158294969665748936532015312788030928943369008719918444,
  211412383398164671522838024429606202143253454476197469418860,
  39296077556854251762348725891820666167378487177159133427052,
  76988126602251630161024603525158418041345648110320010196332,
  54664817867507704913535653726770260372129399815434296685932,
  214285297961991349273726678639286990664158941358354295747948,
  57312889917440712550819970282848947098969813019737634698604,
  209891027741973862425138602163900960819375277603718196688236,
  74503529272139512736999637519842569320738559128249558693228,
  63102507129539801105474006533295177007043290174690094282092,
  209181100142607763153813882965983116001593355975590915405164,
  206685240933425920453599165328760828049236942630286493807980,
  23415778592065509116690257490758562656711796964150886593900,
  215851628958237963975332536395511736013618892902979925243244,
  214556657565771934470120805240667364106462057748086900192620,
  2042075688838893497114171034609499156925538426409805739372,
  99704088714577230350559600770825628826924328215397937247596,
  209714092746502115385984365177293669128635189648332559283564,
  211469174219878764017976240391191931150526474243179560105324,
  214667745664892113536074707585071055683040722796547007116652]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p10 : audit r8_10p10 z8_10p10 paints := by
  decide +kernel

private def z8_10p11 : List ℕ := [
  209918964882931115681886864120701486568044558795032229639532,
  98542137448349716486317650108480803287909151677729483847020,
  208264072973998362254059185444786053721362068778226522322284,
  40288578257083141124463802018965735708673178656225035613548,
  78589583917369198189146247835029336307212078846199211029868,
  66010787023125831680012882698283292375512861430907811984748,
  99051132716855170717806829997287143468780677597661035820396,
  18698318462624536691986563785315964906244028384178653164908,
  187375571835328010281153276721552669977732508216540735010156,
  95906510966082392337179023576746162265336791947279709566316,
  93098259455249087044788199689194039043247220103552180221292,
  56283623763688656718001190170542234147075425268257737471340,
  105343607568128611451905618546813572363991697482007642436972,
  39962635256757378214730727484384662264148519691107073586540,
  110235036601272637677190267128321814674383683630931127367020,
  175199311233570027482630909006342724811001496159512613942636,
  55714941546499387980571966920537478826841182683054456239468,
  75251536626698274757695102008858980074665581627618679911788,
  187547495227047065444468561878238422015875617835599396664684,
  130710781707960838990490717753574243737430025367430816920940,
  86445858415759877845530263807002606632739641768706803823980,
  209892778419727460988171514947549132871706601820920652559724,
  70176963499478762085922029904871797591747330009124578325868,
  18694518401005567450089249472056242801027179502779875784044,
  131483369944094572195217772184942318111662258313540967134572,
  211443329613147991291774116821232622519144804401852210541932,
  209981215913483293890106046454286485335269640781558997382508,
  209787005280647952536129963999253927326205481285349578437996,
  63810605557256084195520179918364669203612922373775760881004,
  187187071333516257351263849116707256414356184134130268435820,
  220718494291492752425794349291120150933239213399106156033388,
  216034247827123113019461560381677867879191423358282146575724]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p11 : audit r8_10p11 z8_10p11 paints := by
  decide +kernel

private def z8_10p12 : List ℕ := [
  214810856384334867534673177028999601369175441860734159222124,
  56400408475973940474230453095473502886876183780162356966764,
  209571873144939074211596378808893764348962475933647342728556,
  6980927786910889355037660015716914017438449767938145449324,
  213096632533053464870287572734200704837957751913400960349548,
  213586591386898522607287615714406620770728082358161879397740,
  209855877736811928954416568605858650717506242796478074254700,
  220989688287564177027374495898567587879878944218575583114604,
  189615544132631186617965995728223862435030538390616674202988,
  207886654034620323079026301470037269629747933333680324146540,
  111697110037691880063386014924457009235897673578088868148588,
  215947729652027028099344234188378103119187736965979802760556,
  23370601596528251180093043021812434850706590146909825725804,
  7657990396698734181968849407235728139308330887827953612140,
  95423196815482519414621880339822192346263338940029321672044,
  72929255211485385732987851024022803638689181340800482342252,
  209570173921413753642640364659893366618116102674449380996460,
  223385467793253052279760248462396527666775110597550857319788,
  9333551199339214223912684391504784623122821358753124513132,
  14394491462329560193899976744560698823329684301665797993836,
  72477496546426715933005923342167145984248769085443597464940,
  25645761741748155294378370602439349312953756729429965206892,
  212627280525887493573100012595707969287863026922040945603948]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12288 in
private theorem c8_10p12 : audit r8_10p12 z8_10p12 paints := by
  decide +kernel

private def z8_10 := z8_10p0 ++ (z8_10p1 ++ (z8_10p2 ++ (z8_10p3 ++ (z8_10p4 ++ (z8_10p5 ++ (z8_10p6 ++ (z8_10p7 ++ (z8_10p8 ++ (z8_10p9 ++ (z8_10p10 ++ (z8_10p11 ++ (z8_10p12))))))))))))
private theorem c8_10 : audit r8_10 z8_10 paints :=
  audit_append c8_10p0 (audit_append c8_10p1 (audit_append c8_10p2 (audit_append c8_10p3 (audit_append c8_10p4 (audit_append c8_10p5 (audit_append c8_10p6 (audit_append c8_10p7 (audit_append c8_10p8 (audit_append c8_10p9 (audit_append c8_10p10 (audit_append c8_10p11 (c8_10p12))))))))))))

private theorem ex6_0 : exhaustive 6 0 r6_0 := initial
private theorem ex6_1 : exhaustive 6 1 r6_1 := advance ex6_0 c6_0
private theorem ex6_2 : exhaustive 6 2 r6_2 := advance ex6_1 c6_1
private theorem ex6_3 : exhaustive 6 3 r6_3 := advance ex6_2 c6_2
private theorem ex6_4 : exhaustive 6 4 r6_4 := advance ex6_3 c6_3
private theorem ex6_5 : exhaustive 6 5 r6_5 := advance ex6_4 c6_4
private theorem ex6_6 : exhaustive 6 6 r6_6 := advance ex6_5 c6_5
private theorem ex6_7 : exhaustive 6 7 r6_7 := advance ex6_6 c6_6
private theorem ex6_8 : exhaustive 6 8 r6_8 := advance ex6_7 c6_7
private theorem ex6_9 : exhaustive 6 9 r6_9 := advance ex6_8 c6_8
private theorem ex6_10 : exhaustive 6 10 r6_10 := advance ex6_9 c6_9

private theorem ex7_0 : exhaustive 7 0 r7_0 := initial
private theorem ex7_1 : exhaustive 7 1 r7_1 := advance ex7_0 c7_0
private theorem ex7_2 : exhaustive 7 2 r7_2 := advance ex7_1 c7_1
private theorem ex7_3 : exhaustive 7 3 r7_3 := advance ex7_2 c7_2
private theorem ex7_4 : exhaustive 7 4 r7_4 := advance ex7_3 c7_3
private theorem ex7_5 : exhaustive 7 5 r7_5 := advance ex7_4 c7_4
private theorem ex7_6 : exhaustive 7 6 r7_6 := advance ex7_5 c7_5
private theorem ex7_7 : exhaustive 7 7 r7_7 := advance ex7_6 c7_6
private theorem ex7_8 : exhaustive 7 8 r7_8 := advance ex7_7 c7_7
private theorem ex7_9 : exhaustive 7 9 r7_9 := advance ex7_8 c7_8
private theorem ex7_10 : exhaustive 7 10 r7_10 := advance ex7_9 c7_9

private theorem ex8_0 : exhaustive 8 0 r8_0 := initial
private theorem ex8_1 : exhaustive 8 1 r8_1 := advance ex8_0 c8_0
private theorem ex8_2 : exhaustive 8 2 r8_2 := advance ex8_1 c8_1
private theorem ex8_3 : exhaustive 8 3 r8_3 := advance ex8_2 c8_2
private theorem ex8_4 : exhaustive 8 4 r8_4 := advance ex8_3 c8_3
private theorem ex8_5 : exhaustive 8 5 r8_5 := advance ex8_4 c8_4
private theorem ex8_6 : exhaustive 8 6 r8_6 := advance ex8_5 c8_5
private theorem ex8_7 : exhaustive 8 7 r8_7 := advance ex8_6 c8_6
private theorem ex8_8 : exhaustive 8 8 r8_8 := advance ex8_7 c8_7
private theorem ex8_9 : exhaustive 8 9 r8_9 := advance ex8_8 c8_8
private theorem ex8_10 : exhaustive 8 10 r8_10 := advance ex8_9 c8_9

end E19Eleven

open E19Eleven in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1.H4
  intro key q M V D
  let T := Finset.univ.filter fun F => V F ∧ D F ∧ paintable F
  refine ⟨T, ?_, ?_, ?_⟩
  · intro G hG
    exact ⟨(Finset.mem_filter.mp hG).2.1, (Finset.mem_filter.mp hG).2.2.1⟩
  · intro G hG
    exact (Finset.mem_filter.mp hG).2.2.2
  rintro G hV hD ⟨x, hx, -, hlo, hhi⟩
  have hmem : x ∈ G := hx.1
  obtain ⟨hg, hr, ht⟩ := dimensions hmem hV.1 hV.2.2 hD (key (G.erase x)) hlo hhi
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _⟩
  have hm : ∀ a ∈ G, score G a ≤ score G x :=
    fun a ha => hx.2.2 a ha ((ht a ha).trans (ht x hmem).symm)
  obtain ⟨hl, hu, he⟩ := incidence hmem hV.2.1 ht hg hD.2.2 hr hm
  have hb := bounded_score hg ht hm he
  have hc : paintable G := by
    have hcases : score G x = 6 ∨ score G x = 7 ∨ score G x = 8 := by omega
    rcases hcases with h | h | h
    · rw [h] at hb
      exact solve_family ex6_10 c6_10 hmem hV.2.1 ht hg hD.2.2 hr hb h (by decide)
    · rw [h] at hb
      exact solve_family ex7_10 c7_10 hmem hV.2.1 ht hg hD.2.2 hr hb h (by decide)
    · rw [h] at hb
      exact solve_family ex8_10 c8_10 hmem hV.2.1 ht hg hD.2.2 hr hb h (by decide)
  refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV, hD, hc⟩, Equiv.refl _, ?_⟩
  have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
    funext A
    exact Finset.map_refl (s := A)
  rw [hid, Finset.image_id]
