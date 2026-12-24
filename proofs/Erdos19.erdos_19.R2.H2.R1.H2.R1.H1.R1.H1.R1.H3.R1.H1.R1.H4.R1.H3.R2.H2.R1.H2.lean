import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1.H2 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2,
-- solved in proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.lean (LTS 2501d4e). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.lean (via LTS Wiki)

/-!
# Twelve-point Fano core with a non-two-colorable remainder

Prepared with Codex for @sturdy4days. This proves H2 of @bigdegenenergy's
PR #299328. It covers the four-clique and complementary cases of that
author's further split in PR #311373. Their PR #311367 concerns H1.

Set aside one extra block, choosing the unique extra quadruple if present.
The cost bound leaves two or three extra triples on top of the Fano
configuration. At most one Fano line can contain an additional point.
A permutation puts that line, if present, in a prescribed position.

The certificate adapts the permutation and reserved-color method from
our eleven-point work on the branch of @wqty123's PR #284160. It checks
766 single-triple insertions and 47 twelve-colorings. Each coloring includes
every uncovered pair. Inserting the set-aside block removes some pairs and
uses color 12. All finite checks are performed by the Lean kernel.
-/

namespace E19TwelveFano

open Finset

private abbrev V := Fin 13
private abbrev Block := Finset V
private abbrev Family := Finset Block

private def pt (i : Fin 7) : V := ⟨i.val, by omega⟩
private def line (i : Fin 7) : Block := {pt i, pt (i + 1), pt (i + 3)}
private def seed (s : ℕ) : Family :=
  univ.image fun i : Fin 7 => if i = 0 ∧ s = 1 then insert 7 (line i) else line i

private theorem extra_shapes (X : Family) (s : ℕ)
    (hmin : ∀ x ∈ X, 3 ≤ x.card)
    (hcost : 3 * s + ∑ b ∈ X, (b.card * (b.card - 1) / 2 - 1) ≤ 9)
    (hno : ¬ ∃ c : ↑X → Fin 2,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    (s ≤ 1 ∧ X.card = 3 ∧ ∀ x ∈ X, x.card = 3) ∨
    (s = 0 ∧ X.card = 4 ∧ ∀ x ∈ X, x.card = 3) ∨
    (s = 0 ∧ ∃ q ∈ X, q.card = 4 ∧ (X.erase q).card = 2 ∧
      ∀ x ∈ X.erase q, x.card = 3) := by
  classical
  have hlo : 3 ≤ X.card := by
    by_contra! h
    have hc : Fintype.card (↑X) ≤ Fintype.card (Fin 2) := by
      simpa using (show X.card ≤ 2 by omega)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    exact hno ⟨f, fun _ _ hn _ he => hn (f.injective he)⟩
  let fee (b : Block) := b.card * (b.card - 1) / 2 - 1
  change 3 * s + ∑ b ∈ X, fee b ≤ 9 at hcost
  have lower (Y : Family) (hy : Y ⊆ X) : 2 * Y.card ≤ ∑ b ∈ Y, fee b := by
    calc
      _ = ∑ _ ∈ Y, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => by
        have h := hmin b (hy hb)
        have := Nat.mul_le_mul h (show 2 ≤ b.card - 1 by omega)
        dsimp [fee]
        omega
  have hX := lower X (Subset.refl _)
  by_cases trip : ∀ x ∈ X, x.card = 3
  · by_cases hc : X.card = 3
    · exact .inl ⟨by omega, hc, trip⟩
    · exact .inr (.inl ⟨by omega, by omega, trip⟩)
  have large (x : Block) (hx : x ∈ X) (hne : x.card ≠ 3) : 5 ≤ fee x := by
    have h := hmin x hx
    have := Nat.mul_le_mul (show 4 ≤ x.card by omega) (show 3 ≤ x.card - 1 by omega)
    dsimp [fee]
    omega
  push Not at trip
  obtain ⟨q,hq,hne⟩ := trip
  have hq5 := large q hq hne
  have hrest := lower _ (erase_subset q X)
  have hsize := card_erase_of_mem hq
  rw [← add_sum_erase _ fee hq] at hcost
  have hq4 : q.card = 4 := by
    have := hmin q hq
    by_contra! h
    have hbig : 9 ≤ fee q := by
      have := Nat.mul_le_mul (show 5 ≤ q.card by omega) (show 4 ≤ q.card - 1 by omega)
      dsimp [fee]
      omega
    omega
  refine .inr (.inr ⟨by omega, q, hq, hq4, by omega, ?_⟩)
  intro x hx
  by_contra h
  have hx5 := large x (mem_of_mem_erase hx) h
  rw [← add_sum_erase _ fee hx] at hcost
  omega

/- A doubly pointed extension fixes the unused point and the one possible
exterior incidence. Translation of Fin 7 preserves the Fano differences. -/
private def fanoPin {α : Type} (x : V) (f : α → V) : Option α → V
  | none => x
  | some i => f i

private theorem fanoPin_inj {α : Type} (x : V) (f : α → V)
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (fanoPin x f) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact ((hx j) h.symm).elim
  | some i =>
    cases j with
    | none => exact ((hx i) h).elim
    | some j => exact congrArg some (hf h)

private theorem fano_outer (B : Fin 7 → Block) (Q : Block) (hq : Q.card = 5)
    (hs : (∑ c : Fin 7, (B c ∩ Q).card) ≤ 1) :
    ∃ d : Fin 7, ∃ v ∈ Q, ∀ i : Fin 7, B i ∩ Q =
      if i = d ∧ (∑ c : Fin 7, (B c ∩ Q).card) = 1 then {v} else ∅ := by
  by_cases h : ∀ i, B i ∩ Q = ∅
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact ⟨0,v,hv,fun i => by simp [h]⟩
  push Not at h
  obtain ⟨d,hd⟩ := h
  have hspl := sum_erase_add (f := fun c => (B c ∩ Q).card) univ (mem_univ d)
  have hn := card_pos.mpr hd
  have hd1 : (B d ∩ Q).card = 1 := by omega
  have hs1 : (∑ c : Fin 7, (B c ∩ Q).card) = 1 := by omega
  obtain ⟨v,hv⟩ := card_eq_one.mp hd1
  have hvQ : v ∈ Q := (mem_inter.mp (show v ∈ B d ∩ Q by simp [hv])).2
  refine ⟨d,v,hvQ,?_⟩
  intro i
  by_cases hi : i = d
  · subst i
    simp [hs1,hv]
  · have hle : (B i ∩ Q).card ≤ ∑ c ∈ univ.erase d, (B c ∩ Q).card :=
      single_le_sum (f := fun c => (B c ∩ Q).card) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hi,mem_univ i⟩)
    simp only [hi, false_and, if_false, ← card_eq_zero]
    omega

private theorem fano_permutation (u v : V) (P Q : Block) (eP : Fin 7 ≃ P) (d : Fin 7)
    (hu : u ∉ P ∪ Q) (hpq : Disjoint P Q) (hv : v ∈ Q) :
    ∃ e : Equiv.Perm V, e u = 12 ∧ e v = 7 ∧ ∀ i : Fin 7, e (eP i) = pt (i - d) := by
  let f : Fin 7 → V := fun i => (eP i : V)
  let g : Fin 7 → V := fun i => pt (i - d)
  have hf : Function.Injective f := fun _ _ h => eP.injective (Subtype.ext h)
  have hg : Function.Injective g := by
    intro i j h
    have he : (g i).val = (g j).val := congrArg Fin.val h
    have hij : i - d = j - d := Fin.ext he
    simpa using congrArg (fun t => t + d) hij
  have hfv : ∀ i, f i ≠ v := by
    intro i hi
    have hm : f i ∈ P := (eP i).property
    exact disjoint_left.mp hpq (hi ▸ hm) hv
  have hgu : ∀ i, fanoPin v f i ≠ u := by
    intro i hi
    apply hu
    rw [←hi]
    cases i with
    | none => exact mem_union_right _ hv
    | some i => exact mem_union_left _ (eP i).property
  have hg7 : ∀ i, g i ≠ 7 := by
    intro i hi
    have hh := congrArg (fun z : V => z.val) hi
    change (i-d).val = 7 at hh
    omega
  have hg12 : ∀ i, fanoPin 7 g i ≠ 12 := by
    intro j
    cases j with
    | none => exact (by decide : (7 : V) ≠ 12)
    | some i =>
      intro hi
      have hh := congrArg (fun z : V => z.val) hi
      change (i-d).val = 12 at hh
      omega
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ _
    (fanoPin_inj u _ (fanoPin_inj v f hf hfv) hgu)
    (fanoPin_inj 12 _ (fanoPin_inj 7 g hg hg7) hg12)
  exact ⟨e,he none,he (some none),fun i => he (some (some i))⟩

private theorem normalize_seed (u : V) (P Q : Block) (eP : Fin 7 ≃ P) (B : Fin 7 → Block)
    (hu : u ∉ P ∪ Q) (hpq : Disjoint P Q) (_hp : P.card = 7) (hq : Q.card = 5)
    (hsub : ∀ i, B i ⊆ P ∪ Q)
    (hline : ∀ c : Fin 7, B c ∩ P = {(eP c : V), (eP (c + 1) : V), (eP (c + 3) : V)})
    (hs : (∑ c : Fin 7, (B c ∩ Q).card) ≤ 1) :
    ∃ e : Equiv.Perm V, e u = 12 ∧
      (univ.image B).image (Finset.map e.toEmbedding) =
        seed (∑ c : Fin 7, (B c ∩ Q).card) := by
  obtain ⟨d,v,hv,hout⟩ := fano_outer B Q hq hs
  obtain ⟨e,heu,hev,hep⟩ := fano_permutation u v P Q eP d hu hpq hv
  refine ⟨e,heu,?_⟩
  let s := ∑ c : Fin 7, (B c ∩ Q).card
  let target := fun i : Fin 7 => if i = 0 ∧ s = 1 then insert 7 (line i) else line i
  have he : ∀ i, (B i).map e.toEmbedding = target (i - d) := by
    intro i
    have hdec : B i = B i ∩ P ∪ B i ∩ Q := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr (hsub i)]
    have hP : (B i ∩ P).map e.toEmbedding = line (i - d) := by
      rw [hline]
      have h1 : i + 1 - d = i - d + 1 := by abel
      have h3 : i + 3 - d = i - d + 3 := by abel
      simp only [map_insert,map_singleton,Equiv.toEmbedding_apply,hep,h1,h3,line]
    rw [hdec, map_union, hP, hout]
    change line (i-d) ∪ (if i = d ∧ s = 1 then {v} else ∅ : Block).map e.toEmbedding =
      if i - d = 0 ∧ s = 1 then insert 7 (line (i-d)) else line (i-d)
    simp only [sub_eq_zero]
    split
    · rw [map_singleton, Equiv.toEmbedding_apply, hev, union_comm, singleton_union]
    · rw [map_empty, union_empty]
  change (univ.image B).image (Finset.map e.toEmbedding) = univ.image target
  ext b
  constructor
  · intro hb
    obtain ⟨b0,hb0,rfl⟩ := mem_image.mp hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb0
    exact mem_image.mpr ⟨i - d,mem_univ _,(he i).symm⟩
  · intro hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨B (i+d),mem_image.mpr ⟨i+d,mem_univ _,rfl⟩,
      by rw [he, add_sub_cancel_right]⟩

-- A block is a thirteen-bit mask. Each coded family contains only masks
-- below 4096, so it is stored as a single number with twelve bits per block.
private def verts := List.finRange 13
private def sel (a : ℕ) := verts.filter (fun i => a.testBit i.val)
private def edge (a : ℕ) := (sel a).toFinset
private def sys (L : List ℕ) := (L.map edge).toFinset
private def one (i : V) : ℕ := 2 ^ i.val

private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, t => t % 4096 :: unpack n (t / 4096)


-- Increasing high, middle, then low bit gives numeric order on triples.
private def candidates : List ℕ :=
  (verts.filter fun k => k.val < 12).flatMap fun k =>
  (verts.filter fun j => j < k).flatMap fun j =>
  (verts.filter fun i => i < j).map fun i => one i ||| (one j ||| one k)

private def thin (v : ℕ) : Bool :=
  let w := v % 8192
  w &&& (w - 1) == 0

private def choices (L : List ℕ) : List ℕ :=
  candidates.filter fun a => L.all fun b => thin (a &&& b)

-- Each extension carries a base-twelve permutation on the twelve support
-- points followed by an index below 32 into the next list of families.
private def point (p : ℕ) (i : V) : V :=
  if i.val < 12 then ⟨(p / 12 ^ i.val) % 12, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  else i

private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0

private def related (n : ℕ) (L R : List ℕ) (a z : ℕ) : Bool :=
  let j := z / 8916100448256
  let T := (a :: L).map (move z)
  let K := unpack (n+1) (R[j]?.getD 0)
  (move z 8191 == 8191) && j < R.length &&
    (T.all fun x => K.contains x) && (K.all fun x => T.contains x)

private def grows (n : ℕ) (L R : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: A, z => related n L R a (z % 285315214344192) &&
      grows n L R A (z / 285315214344192)

private def steps (n : ℕ) (R : List ℕ) (u z : ℕ) : Bool :=
  let L := unpack n u
  grows n L R (choices L) z

private def pairs : List ℕ :=
  verts.flatMap fun i => (verts.filter (fun j => i < j)).map (fun j => one i ||| one j)

-- Point 12 is outside the support. Its twelve pairs receive colors
-- 0 through 11 in order, the fixed first twelve base-twelve digits.
private def required (L : List ℕ) : List ℕ :=
  (pairs.filter fun a => 4096 ≤ a) ++
    (L ++ (pairs.filter fun a => a < 4096 && !(L.any fun b => a &&& b == a)))

private def code (t : ℕ) := 8842413667692 + t * 8916100448256

private def hue (t : ℕ) : Fin 13 :=
  ⟨t % 12, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private def assign : List ℕ → ℕ → List (ℕ × Fin 13)
  | [], _ => []
  | a :: A, t => (a, hue t) :: assign A (t / 12)

private def stamp (u : ℕ × Fin 13) : ℕ := u.1 <<< (13 * u.2.val)

private def clean : List (ℕ × Fin 13) → ℕ → Bool
  | [], _ => true
  | u :: U, w => (w &&& stamp u == 0) && clean U (w ||| stamp u)

private def paints (L : List ℕ) (t : ℕ) := clean (assign (required L) (code t)) 0

private def colors (n u t : ℕ) : Bool := paints (unpack n u) t

private def audit (S Z : List ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2

private def smallSet : Finset (Fin 13) := univ.filter fun i => i.val < 12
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

private theorem encoded_triple (A : Block) (h : A.card = 3) (ha : A ⊆ smallSet) :
    ∃ a ∈ candidates, edge a = A := by
  let f := A.orderEmbOfFin h
  have hij : f 0 < f 1 := f.strictMono (by decide)
  have hjk : f 1 < f 2 := f.strictMono (by decide)
  have hk : (f 2).val < 12 :=
    (Finset.mem_filter.mp (ha (A.orderEmbOfFin_mem h 2))).2
  refine ⟨one (f 0) ||| (one (f 1) ||| one (f 2)), ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨f 2, List.mem_filter.mpr ⟨vmem _, decide_eq_true hk⟩,
      List.mem_flatMap.mpr ⟨f 1, List.mem_filter.mpr ⟨vmem _, decide_eq_true hjk⟩,
      List.mem_map.mpr ⟨f 0, List.mem_filter.mpr ⟨vmem _, decide_eq_true hij⟩, rfl⟩⟩⟩
  have he : univ.image f = A := A.image_orderEmbOfFin_univ h
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.image_insert, Finset.image_insert, Finset.image_singleton] at he
  have hone : edge (one (f 2)) = {f 2} := by simpa [eempty] using eadd 0 (f 2)
  rw [eadd, eadd, hone, he]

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
    (X : Finset (Fin 13)) :
    paintable (insert X (sys L)) := by
  let F := insert X (sys L)
  let D := F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
  let U := assign (required L) (code t)
  have cov (A : Finset (Fin 13)) (ha : A ∈ D) :
      ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ ∃ a, (a,i) ∈ U ∧ edge a = A) := by
    by_cases heq : A = X
    · exact ⟨12, Or.inl ⟨rfl, heq⟩⟩
    have aux (a : ℕ) (h : a ∈ required L) (he : edge a = A) :
        ∃ i : Fin 13, (i = 12 ∧ A = X) ∨ (i ≠ 12 ∧ ∃ a, (a,i) ∈ U ∧ edge a = A) := by
      obtain ⟨i, hn, hm⟩ := assigned _ (code t) h
      exact ⟨i, Or.inr ⟨hn, a, hm, he⟩⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a, hL, he⟩ := smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
      exact aux a (List.mem_append_right _ (List.mem_append_left _ hL)) he
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨a, hp, he⟩ := pair_mem (Finset.mem_powersetCard.mp ha).2
    by_cases big : 4096 ≤ a
    · exact aux a (List.mem_append_left _ (List.mem_filter.mpr ⟨hp, decide_eq_true big⟩)) he
    refine aux a (List.mem_append_right _ (List.mem_append_right _
      (List.mem_filter.mpr ⟨hp, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (lt_of_not_ge big), ?_⟩⟩))) he
    have hsub (b : ℕ) (h : a &&& b == a) : A ⊆ edge b := by
      have hc := einter a b
      rw [eq_of_beq h, he] at hc
      exact fun i hh => (Finset.mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hh)).2
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hor
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp hor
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


private def represented (u : V) (G : Family) (n : ℕ) (S : List ℕ) : Prop :=
  ∃ b ∈ S, ∃ e : Equiv.Perm V, e u = 12 ∧
    G.image (Finset.map e.toEmbedding) = sys (unpack n b)

private theorem cons_sys (a : ℕ) (L : List ℕ) : sys (a :: L) = insert (edge a) (sys L) := by
  simp [sys]

private theorem audit_sound {S Z : List ℕ} {f : ℕ → ℕ → Bool}
    (h : audit S Z f) (L : ℕ) (hl : L ∈ S) : ∃ z, f L z := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at h
  have he : S.length = Z.length := eq_of_beq h.1
  have hm : L ∈ (S.zip Z).map Prod.fst := by rw [List.map_fst_zip he.le]; exact hl
  obtain ⟨⟨_, z⟩, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, h.2 _ hz⟩

private theorem lookup {n : ℕ} {L : List ℕ} {R : List ℕ} {C : List ℕ} {z a : ℕ}
    (h : grows n L R C z) (ha : a ∈ C) : ∃ p, related n L R a p := by
  induction C generalizing z with
  | nil => simp at ha
  | cons b C ih =>
    simp only [grows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨_, h.1⟩
    exact ih h.2 ht


private theorem expands {S R Z : List ℕ} {n : ℕ}
    (h : audit S Z (steps n R)) (u : ℕ) (hu : u ∈ S)
    (a : ℕ) (ha : a ∈ choices (unpack n u)) :
    represented 12 (sys (a :: unpack n u)) (n+1) R := by
  let L := unpack n u
  obtain ⟨z, hz⟩ := audit_sound h u hu
  obtain ⟨p, hr⟩ := lookup (n := n) (L := L) (R := R) (z := z) hz ha
  let j := p / 8916100448256
  let b := R[j]?.getD 0
  let K := unpack (n+1) b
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

  have hb : b ∈ R := by
    change j < R.length at hj
    dsimp only [b]
    rw [List.getElem?_eq_getElem hj]
    exact List.getElem_mem _
  refine ⟨b, hb, e, ?_, ?_⟩
  · change point p 12 = 12
    exact if_neg (by decide)
  have he : sys M = sys K := by
    ext A
    rw [smem, smem]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hmk b hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hkm b hb, h⟩⟩
  change (sys (a :: L)).image (Finset.map e.toEmbedding) = sys K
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

private theorem maps_twice {F : Finset (Finset (Fin 13))} (e d : Equiv.Perm (Fin 13)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)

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

private theorem edge_same_bits {a b : ℕ} (h : edge a = edge b) : a % 8192 = b % 8192 := by
  change a % (2^13) = b % (2^13)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 13
  · have he : a.testBit i = b.testBit i := by
      apply Bool.eq_iff_iff.mpr
      change a.testBit (⟨i,hi⟩ : V).val = true ↔ b.testBit (⟨i,hi⟩ : V).val = true
      rw [← emem, ← emem, h]
    rw [he]
  · simp [hi]

private theorem thin_ok (v : ℕ) (h : (edge v).card ≤ 1) : thin v := by
  unfold thin
  by_cases hz : (edge v).card = 0
  · have hv : v % 8192 = 0 :=
      edge_same_bits ((Finset.card_eq_zero.mp hz).trans eempty.symm)
    simp [hv]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (edge v).card = 1 by omega)
  have hone : edge (one i) = {i} := by simpa [eempty] using eadd 0 i
  have hlt : one i < 8192 := Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt
  have hv : v % 8192 = 2^i.val :=
    (edge_same_bits (hi.trans hone.symm)).trans (Nat.mod_eq_of_lt hlt)
  simp [hv]

private theorem extend {u : V} {F : Family} {n : ℕ} {S R Z : List ℕ}
    (test : audit S Z (steps n R)) (prev : represented u F n S)
    (X : Block) (hx : X.card = 3) (hu : u ∉ X)
    (hlin : ∀ Y ∈ F, (X ∩ Y).card ≤ 1) :
    represented u (insert X F) (n+1) R := by
  obtain ⟨b, hb, e, he, hform⟩ := prev
  let L := unpack n b
  have hsub : X.map e.toEmbedding ⊆ smallSet := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have hne : e j ≠ 12 := fun h => hu ((e.injective (h.trans he.symm)) ▸ hj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (e j).val < 12
    have hi : (e j).val ≠ 12 := fun h => hne (Fin.ext h)
    have hjlt : (e j).val < 13 := (e j).isLt
    omega
  obtain ⟨a, ha, hA⟩ := encoded_triple _ (by rw [Finset.card_map, hx]) hsub
  have ht : (insert X F).image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, Finset.image_insert, hform]
  have hel : a ∈ choices L := by
    refine List.mem_filter.mpr ⟨ha, List.all_eq_true.mpr ?_⟩
    intro c hc
    apply thin_ok
    have hB : edge c ∈ sys L := smem.mpr ⟨c, hc, rfl⟩
    rw [← hform] at hB
    obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
    rw [einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
    exact hlin Y hY
  obtain ⟨b', hb', d, hd, hbd⟩ := expands test b hb a hel
  refine ⟨b', hb', e.trans d, ?_, ?_⟩
  · rw [Equiv.trans_apply, he, hd]
  rw [maps_twice, ht, hbd]

private def staged (u : V) (K : Family) (k : ℕ) (S : List ℕ) : Prop :=
  ∀ H : Family, H.card = k → (∀ x ∈ H, x.card = 3 ∧ u ∉ x ∧ x ∉ K) →
    (∀ a ∈ K ∪ H, ∀ b ∈ K ∪ H, a ≠ b → (a ∩ b).card ≤ 1) →
    represented u (K ∪ H) (7+k) S

private theorem stage0 {u : V} {K : Family} {S : List ℕ} (prev : represented u K 7 S) :
    staged u K 0 S := by
  intro H h _ _
  simpa only [Finset.card_eq_zero.mp h, Finset.union_empty] using prev

private theorem advance {u : V} {K : Family} {k : ℕ} {S R Z : List ℕ}
    (prev : staged u K k S) (test : audit S Z (steps (7+k) R)) :
    staged u K (k+1) R := by
  intro H hcard h hl
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have hs : K ∪ H.erase x ⊆ K ∪ H :=
    Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)
  have hp := prev (H.erase x) (by rw [Finset.card_erase_of_mem hx, hcard, Nat.add_sub_cancel])
    (fun y hy => h y (Finset.mem_of_mem_erase hy))
    (fun a ha b hb => hl a (hs ha) b (hs hb))
  obtain ⟨h3, hu, hn⟩ := h x hx
  have hlin (y : Block) (hy : y ∈ K ∪ H.erase x) : (x ∩ y).card ≤ 1 := by
    apply hl x (Finset.mem_union_right _ hx) y (hs hy)
    rintro rfl
    exact (Finset.mem_union.mp hy).elim hn (Finset.notMem_erase _ _)
  have he := extend test hp x h3 hu hlin
  rw [← Finset.union_insert, Finset.insert_erase hx] at he
  exact he

private theorem solved {u : V} {F : Family} {n : ℕ} {S Z : List ℕ}
    (prev : represented u F n S) (hc : audit S Z (colors n)) (X : Block) :
    paintable (insert X F) := by
  obtain ⟨b, hb, e, _, he⟩ := prev
  obtain ⟨t, ht⟩ := audit_sound hc b hb
  apply pullback e
  rw [Finset.image_insert, he]
  exact cover_of_paints _ t ht _

private def fS00 : List ℕ := [
    0x6205804503102c01600b]

private def fS01 : List ℕ := [
    0x18106205804503102c01600b,
    0x38006205804503102c01600b]

private def fZ01 : List ℕ := [
    0x2ad150b69620e1a9d1c61571dcb2731e98ab816292946696ccf2c43c2d5eaa3227ecc662aa8d5f351ed7043a58fcc0b430a73135914f46435089fada18e2121b0805c53abae7baa30f6da6d93c41be3e87d3692c5aa412f24ea60acd0d68338e37d4b375aa30fb44a584dfa4d7fae434975aec7f50cb5006f7ee3fa05e79ec7d0e468e9c0fdaf97a78bcb4ed200017a34df69e3c42a9643d7506469455ab28f8810772e14f4a9e518a05d0f83c7b460bbfeab78396b13c2910a6644e623831adfab95f6e1046ea7154f3363bb9ba52158bfe74f3a2597c202f281ff9a6e64a69b54fafcdbc37f5aaa05a22f71af0f158f396034ca349f2d180bf1a5e246a6b98df70b6115d844d1be57143a4cc0c6b8e49527cc20046f57815a32b0d5799ef59ae586dd3d57532c3e257f7c129734c81d2d1505c4d6ec5af1dc84d0325c55f30fb05e2eaa8741776fe8848e46062551f685bbe2a1479c3c9fbfef716e3cacb17fab3333fd22c85ae247684d89892e8adfe323a478aa50e4dde3bc25a2ff6d149fa0bd9baa6779b472ff1879827ee08302ba22f8585774ecd974f38b29389bca494f72f0df97641e0e2ce95d09e041b028afeadb288551bab97c7f7ca7dbc18928c5b4e81e92c387cd61d09dabd1c73abac6612187cd648a823f03bb4e8ecf56c]

private def fS02 : List ℕ := [
    0x28218106205804503102c01600b,
    0x60118106205804503102c01600b,
    0x60218106205804503102c01600b,
    0x68018106205804503102c01600b,
    0xe0018106205804503102c01600b,
    0xc8038006205804503102c01600b]

private def fZ02 : List ℕ := [
    0x5f0ef29f0ae65db4ff219e640aa63d790124a6981323765fe65bcd40c344579a62e5917a91c82201d3b58544519dea5b8be58947f22a02fdbe931aae1ca2413495e931ca7068e1666223f35c2360a029ba70f9d3739afd02f7158bee570f68340f10789d43e29b088d99a3fcc9ebab617172794ec9bb7c47111bc51756f30a985fc8685d8cf872966fbde6fd07b7c3fd26e465cbdca0f701739dd092b94ee17e008f6d64897acda00521a47e4ae027e12514272228a37acf368f7c3debdb228c8d5c9701401b6d38e36a93c213e32ccc02a846f242fb647add04787694956b390300814f708eac61a2a5eb51ff8715e794de98fa5c5f5bebfd9e0c1279fbda6d22bd829fd4ebf070c2ffb8b0ec5ab7a460b6a6ab68e6ca1620ebea7fd8f4aa3c589e14979929a93bcb9209ee268cb6206a2849694f174f9ca75476c58fdd5b8c7010e7ea7c14925dd6c11a8c9f55de706501cc7a8dc48022bc767636cabfd2f6eddbc2c21908c20a7d46677d81cc08c7d89822e7e166adcf90a3ecdfc8ecf56c,
    0x60f5989df6699f3bf246a19a7f635b04b2c0b9229c0bfbaa1cd0c2b6bbac2f456b9d09fc110cd362893f81e14af0f07319accee459db8013282cee5fe208a1bee15add5f43f3427472d5d983c83bca8c2e9b64daf7a6f61f69cca14ce90ecfe6b4fed5c275f037bfe11fb6d66e81276b74699e5755c8995c5698f6474dbab946600840d0037de44e58bcb06af1a347c05f4880688878098e844087edf7a9bb7292ff4df20debb8fa59166fdd02e401316e9ddeaa718e7e9818d1c3fdfdf8a132981bb3c14c2820c1bed0358ab0045809da6794a93108ebe249a574dfaebe51b2eeff0dbd3e59cfb06d8e5f29496888f5b77cdf8e48977f4b9cac320a7f89d2e812ffaacaff7ea292f9c42ba68616e00c11f66d725566f053680b0c068e774194304929c8c104694efd4b2bd3f29cdf5244b7f3ed33f9f56c]

private def fC02 : List ℕ := [
    0x97476f0c70f0f1382643b1e9315fe9570e795a695de,
    0x8de2e940e8bb16f1820be0075f93352e2b540145611,
    0x8cc769404d8bc3aba214a44ec86f4b6b0e8a907485f,
    0xd355bc320f35bbc02b42ce69673d1067acbe9deec4e,
    0x39df7517277b685130450df923affc21a93aabf61dc,
    0x63c174d500427065ed3969c16506f3fc4053480b2f0]

private def fS03 : List ℕ := [
    0x30428218106205804503102c01600b,
    0x30828218106205804503102c01600b,
    0x48428218106205804503102c01600b,
    0x48828218106205804503102c01600b,
    0x50228218106205804503102c01600b,
    0x50428218106205804503102c01600b,
    0x50828218106205804503102c01600b,
    0x70028218106205804503102c01600b,
    0xc0128218106205804503102c01600b,
    0xc0428218106205804503102c01600b,
    0xc0828218106205804503102c01600b,
    0xc8028218106205804503102c01600b,
    0xd0028218106205804503102c01600b,
    0xa8060118106205804503102c01600b,
    0xa8060218106205804503102c01600b,
    0xb0068018106205804503102c01600b]

private def fZ03 : List ℕ := [
    0xcf6f4b29e81fc4af5ca35cb49f75feaf590fced63c40d3d0cab019f3d76502a2ded08b7c992d29c17bac00c1a484a89a718b01cdf1beafcba6ee01d6b7716514512a90461498f6611f51e6070890de8a4f5c90dd9f5d2fec7735f40cd5ea03bad23c5e12bbf5c44cb32d2efe365edd2437255203e4dd8095d3ef1a9901f3beebda2ebac34a0dad390dad32c7b6d9c884dee07dfe357b97d5ad82917461c00101b8723a7dfde2a3a62b17b96865b449ffefa0d37ae99050d2fb2ea2cddf8e51f5ae20347b869d56b6cb016b8e7adbf548448a5c298f4f8955215b37365f87388fae9f2e1597837f57032d2910c3b71f4d30e744f72380d43cb9db0a54ceb32112f1d97e289aed47a91c6cd3832da7e8db89abdeb6792e3c0fc849ccb64abfaa505a7a369ed7a28f27f9db462ab5e048ecf56c,
    0xe25ad73813691a3bc11e372e226c0b513b3e357cb22d13b5fc99fc7307d2cc83d9d8ce961deb0f46141c86101d1b71d12cefe7cf3c02e835e9432bc05b32189ddaa65b74b0015a12434c04ffdeeb5d0bc98fe5e106243c63b1bf833112a27ca959a6cdf58f30c2848786b59658f57b31c240b09511f67c2440870fbbbdd7458ecf20584c05ce47049179fe8b9a60ae93678fe27b4d20eefe1f767a8a63f0985ac60c1d6fb3b1792ac4eaee621d54884dcdfdc75798839da8029c9d4e59234ffe18461147f28fb9c37e183b1af459ea3f0bf0dffb3ccf0f0ff55636f73bbf5c5d5fe7842af3d097c5f328e10587cc1a788412b56ac56eee4b9172f26e9c0a5f3f474679c8176b135cb7b601f854fb7b0123da3006ebe80b0af2b6b116cfb1d01ffb7f5d23e2bcd381533dafe4c64cbb717532636a92a77761,
    0xe5be488231694563c5b35b67ea2f9ef810f3ee0d4cff32ada2ccd34b56d3a1292533cfbac9a0fc3661add24d0f6e3f2f38851a396ae9028339f73b11977e1dff671960b806bb515e397553c479759913d2f52de3a2ac45506a90c495acd6e93649f667ed0e43d4288df420e649c143faaf63988e27f58a530d68ccc75ad6a703cf0d9afd1766a6e3de07f23749ca1ac455e50cbe17390d79ab42636ee0076c7621811f44b4d12d0cd41115d942d7ffb3437e78d5574026ad8a33b4746ae3bed7cccf03d351fe245e06cfa70862fcdae63960b6653b081907cec62c84348af945983a20c645730aa5bca77c444be80220575a3a13f326f4e538aa65245da2b4b906d9bcd7a46e31175e3b1962415185b18883cb9e64f111d8198ec1540379ed19,
    0xdbe57e504146c36a9cb0510de05f9b2a7170ad634a280453f31eaf32cc4d35f05bf783507c7f72e59f1384de3dac44118a04a1e4782d48bd40e395dd917eb7d951004b8185c680cbaab6320101c034eea62ce92ff2adb5108854b3c3ddfe362160b5a30da180418504a9279c765c8d095c56e9b9c5f14d1b2f2b1663e5fb8ce23a07ed25ed4b30e3b0d8a5411b77a24ef05f5f76154e4f462d342f6ecba1c0bfeb4abf396f4cb71571d65dee161445dae0400517cbabcd575f81ad70620d9f4e9659032ce87820ddf14ede92ecbf066f34daf5a506a39f6fabd9e56211ad9f928bc5a37cc03c962107b0dda3486eb56c,
    0xa620579a837bff57b4a9aded8e881bc012f38520a4e09cf6202001279dc479adbbe2c76f7fb662a39d06d8a64430098ad3febe795ba76189886d86674994b1a97e4939e48154d01ac875e229b39ce91106fa9eb98871940a08a49fd3250ff7333a150f2143afe40a94c7ff64b0c29fd45f18996ce752fd6b56ae75a7254c1f1cc97a0cb1229180d284a95edee40d54a7a9ffbb3429991c6650134ad01aa0dc835c3e3c858abebbc3ecfa8952beba1b59e1440a6f976cb9aa66753abef3edb629b2794daa94558119f313221de22ed82a5632a44a1aa77761,
    0xb81d6a5be188bae53ec4d629773a182400217d75ed3a3abc3ca92d236eccfacf4c8bf3ec0966386533e15cf726eadaadd45bd8a2e2268211bca40f7d499bc9892f36fac65ecba6b77611c2de0bd4048d93e072c46210ade7213a8093d8e3d093f4efccaf04ef90f0d00a10dce4477049edef47aca9f2b16fe0db36bef44005aff44919c9eac884e9b0e68fcfd2f98faaffb1a97034616b7e3bb0d06f695028c6fa91c53c50fd756c]

private def fC03 : List ℕ := [
    0x14fd7d931d57ae8d158a907a24c97436749db0e771,
    0xe35444fc224b13b686b8c80bfad7605e85a16b599,
    0x5d9584dc4a41fd8188ccd78ac8dfc27fb6ed702ca,
    0x8c86c2c44000d00a2193a1fd68c232b8e89818f08,
    0x644304ff0a124ad33356e2faedf63b64923b7bab9,
    0x9a0a22dbeefd5882a415957d17143044dd9b51eb9,
    0x1193ea93a8edb47380a6e8a421f141e241f788ada9,
    0x859c8d1d6268c8df2ccb3e280e47919b3d61781b9,
    0x28cfd39cb7e77650da2501bc764ac89cb2457e8ea,
    0x10c5733555e228e0a5920ab8508b2838c2c2bd07e6,
    0x1d49545ea9cbbf24e16e801009845e1a049275dc9,
    0x66b889d0b4fb8e8b4767ccc780a833884bd389047,
    0xf47ab031d163386f7ceae5c9ab735f043f357457a,
    0x149500895ac5381cfc0a73a7b5029d3c00a35baaf,
    0xeb522b9969c8abf3195a3f699b002fac33b0b1dbf,
    0x77bf8ac79be56b5b326daffba7be4e8dec0e6f842]

private def fS10 : List ℕ := [
    0x8b06205804503102c016]

private def fS11 : List ℕ := [
    0x18408b06205804503102c016,
    0x30108b06205804503102c016,
    0x30408b06205804503102c016,
    0x38008b06205804503102c016,
    0x70008b06205804503102c016]

private def fZ11 : List ℕ := [
    0x62878cd1e961c45f71b97fa5ffc7238283a22b29c16fd8471de30e1c02680a4a15b4b0f2d8ca976c488efb91d2f44e941845fa8fda7c23c93e115d3ae0c3a1c19e5a14b61d906223b5196c89f673281a424d5727b70292e986b64af7fa566e3e70fad7857c641997764c1f14cd907ca14aab6f3cc5a594e469042dcc9533b302ffdf52b0f3fbd362ca87307fc2a4d6f1d5193f861615a4870944561d04cfc995c008143f807f3bce7a1aad0c7d5363dc33ff64a7614e59c262eb41f6478a876ea7d7f134a31fd60d19b8ee7f8b4d7f568ad38541191732b9ceb6aebcc43797e3847b0c689fe948cfc98b4d3418bf756a1cbf4e58edd6e53943eb469f32ad4c4dcf4bd247d1729875ca3705d41afbe4a9f7e49338375eccccfa199018580eb994fd9b406bf8eaaab4dd5410525a52748eb791fd21dcdb82ac79ab101e71b35ff19b55890d9f0ef1e8f302bdf5d14a36e4269372375019f4e34a2bebe0c71531fc1aec018f6098ddc270aef8b148010d5511ea91af3be73f55d098b6785114f04ce2743511208cb108509f14b2319ab6237119230448ecf56c]

private def fS12 : List ℕ := [
    0x29018408b06205804503102c016,
    0x30118408b06205804503102c016,
    0x31018408b06205804503102c016,
    0x60118408b06205804503102c016,
    0x60418408b06205804503102c016,
    0x61018408b06205804503102c016,
    0x68018408b06205804503102c016,
    0x70018408b06205804503102c016,
    0xe0018408b06205804503102c016,
    0x50230108b06205804503102c016,
    0x50430108b06205804503102c016,
    0x58030108b06205804503102c016,
    0xc0130108b06205804503102c016,
    0xc0230108b06205804503102c016,
    0xc0430108b06205804503102c016,
    0xc8030108b06205804503102c016,
    0xd0030108b06205804503102c016,
    0x51030408b06205804503102c016,
    0x58030408b06205804503102c016,
    0xc0430408b06205804503102c016,
    0xc1030408b06205804503102c016,
    0xc8030408b06205804503102c016,
    0xd0030408b06205804503102c016,
    0xc8038008b06205804503102c016,
    0xd0038008b06205804503102c016]

private def fZ12 : List ℕ := [
    0x97922e05b35bbbda45981e0d45dd434d1d3b90487559f67d7ed0418730e8b25cce016660eca678e0888d7565820ce837fd5dc840fa43ec3ceabbcac1442d5ef34624d3ebeada14a92ba70d922d807213dcea2ec53af58fc196a0d205779a8a493bbb15c0c95e2280cd95ee727aad5133e0ed6bf1fc2f26c50b36f656cf8bead19b5547086afe70b46956783e49d02b0c2fe1be496576dd5f67dff186d021f3775b677d00c213b19599a4b3dcc50d30e31f025736c4558cb9ceb27ae2a928fba880485e1a71579b39289bdc288d518828ee65c65c4b6b38303a64d9314da13e6b7f85c06622380e57d2632fe9e8502d541a23f372d861b6e8d7bcc28bf5f6604b21c43a9f742fa5f3d9b1fc3902575eb39e236320983b4889c1c454f2a3ac0393c012ee56b90f83852dfa7e1c5c943a107e5ffa42e7d5722ac0e45febe931a2a37225694be9a348ecf56c,
    0x11a8f86848a887201ed23374522179cd07f380a7f35218b64cfa1669c07e28dcc160087a5d4bdcd350a9c556d949717c941dd9cb7143bf17b96546b3a3e20a22e344b88906ecb6812ad111483085326ac65872f8cd395d6d728a431b1311a4db3dc796a9d5669a564d94fce8ba74bd93752b05682f5dec161f865fec357374608f3e7614f14c8635a2d30a58e07addb526300b5761641a464b3ce0cf38a620d0785968387df1e512d31d97076d517642f4c9a2ce431267b55dc94b1cc68c4e7dee431653f9aca88730c1f5ee2c2a975c3a5a5522155f67ced257d5700f281391e1957bceee62387ec6c50aa0d58c9cc3e04bd86aaf36b9fe3d790d3c7daa55eb68138fc297e9b1d36d3ed48ad04eb1e6371378ae0500e3861f40a8cbe737e070d3ec16fb84c1087ad559c6d0e19537321f6bfc6bb6499c2f95516f9ba8d392b2039ecf56c,
    0x1741dd443872fc8999c5c537c93d0240506c52eca30ac01b0aa12b5e0af484bb6b93ef32426902627f08054f990e4ffd4317625469b9dadccdff2504e6a4a3c7c34fdec6b6d255abc49e008ba0b8f6b9f31cf8f23cfb0347147cc5b371e331808aa71f851fe5704740f25c066d13e76406964f210f4dfc8ace07970d7f6d014f37151c85ef39aa57980625d285b8edcbd2e712698203995fba76e32168a52a1f0491e29f11801ac1385c07fa4dcf0251683f1310087c90f0b8aec1bbd6f0c9b607a63dc798910e86b9609707fa09b500c161709e7646834ef97ebf1a7b3ed32cac441f5e822e80eab972af30cec68d0e3d81efdeb9e3a507d4e50d42eb216cd12dbc503b9c1cd809a4ae212afe42bc38f798a37f6f005e54687bd781ef7838f233a20628522794b4761898b32e5beb8fe93227adf2ac2908c,
    0x174e6a9bbb8f5d30991da50301d377021e5fdbf782cadb571c307d96abb9a0a39541cafe5adc5d4a9a5a87c06829fea23db1fd15dc500ecf845cad36c021793ae56eb1cdb7845a1f45fe745e8c4e3fec7c57c7fb5af91eab3c98b2d2a3d2582dfe5b03400928a1ace75077f48ffa154148a18aa81b6140cc370419c51a4ed9e336d60019442a8254738831ea810627880ec687fb3febfc180906d922e6a2ad3d44cdff67f20709f550fa440f37c2406fb09e223362b9b301d744e3046771785b57583d32cce5cd1c94808b65aadd418706bdcefce25f42ecde6b0080de59da0279af5fcb319868f56196e54a34fe68ac6398b4d6d7c7ca148b7ef48f849acbb90b5ca3d64dd74394311d61792e640f39066f9f56c,
    0x155528f26e71bc1827ffdf373042dc13a360887e4b4320d70587309d7dbf724aab7e715418100e943aca08b4a634b80c183394fa7c8995223273759c0fddd76fe23a0f1158c01249d940a0404aa45e2b87747f3e1cfa65db149008c6108a8b3e54fe8bfab69ebea1cdd2900ac78b8775f6ac6ebe7db20442112ad286fdfe85d4f2c3b9c62c56928b7bee3c763e191f866f8951aadea63b99bfe8c3f409babf75e00a022f2fbab190afce27d295045a5e9181d2ec1a9bfa7417f44b4ab765424c6d7b14cced82a9ad2a611715be6fd33cde2df6eeb70c95995628ee786fbf248eddc79d8a42a008f4535f95bc7dfecf56c]

private def fC12 : List ℕ := [
    0x13bf1f1d257b8dfae25a1bc1f97459f9e8af3ecc,
    0x16e0c7b9746fbb3ef533e97a683ffa2bc551cdf21,
    0x1e1bf1b6b5c595527eb35ccee811658bafba20ce4,
    0x1cb1c0856d54b635b257f5b1e075a3329cf72fd59,
    0x42dbda617de0dcecc6a2a1f845175cfd40ca3df8,
    0x145e8e540cf93a1e20c6a3532a33abf02d25aa32f,
    0x18c2138d3d5429e9d810ccc6e9c2220d4d35a3fab,
    0x17c1dd165f3541aabc98fac08fe4d484adf21b5d6,
    0x2931bd78233b78d3116256b8323d35612d4e72d5,
    0x81a050b9555d741ed972ee60e2454ba3d641f594,
    0x199c6cf49d4634a9a0faa3bae5f8d2425853dad51,
    0x10f164c544116f553e8b423e128aed2a91a2e16a1,
    0x13bf915bfe63b45037f9aa0e0c1efffa280788738,
    0xdd59e3d857c99712738e02c6eb0b9cd2bbc02f99,
    0x159318873ccdf1bb2a1a2ec4cc92254798e92dc5,
    0x15b35d9ff7045ffbefb8ae75218c8b20a1d2abd1,
    0x1510573f642bd4a0a7a96fe5b5e4feb15aa6d2d51,
    0xbba94d2073e52165b9e1340477509dcfab395e13,
    0x1b6aca411aeaa432b2820abc057cdf60d52ef025b,
    0x1c5294c0157ab927266c1285acb81cc28ba44a97b,
    0x14a5942f1c744a90427f7abf4ecbea9128d5e31c7,
    0xa528dee496716b35789b5e74b0b3a679e0782bff,
    0x1c52166ecd3452df14fd30693bacbb0dfe554fd2a,
    0x2166d556f07bdd13a9b8b47897d90046cbfad718f,
    0x22c90a639af3a2b61cc56f41a7ed90a50bca05981]

set_option maxHeartbeats 1000000 in
private theorem seed0 : seed 0 = sys (unpack 7 0x6205804503102c01600b) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step01 : audit fS00 fZ01 (steps 7 fS01) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step02 : audit fS01 fZ02 (steps 8 fS02) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem paint02 : audit fS02 fC02 (colors 9) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step03 : audit fS02 fZ03 (steps 9 fS03) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem paint03 : audit fS03 fC03 (colors 10) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem seed1 : seed 1 = sys (unpack 7 0x8b06205804503102c016) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step11 : audit fS10 fZ11 (steps 7 fS11) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step12 : audit fS11 fZ12 (steps 8 fS12) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem paint12 : audit fS12 fC12 (colors 9) := by
  decide +kernel

-- Only three terminal types occur.  An extended line leaves exactly two
-- residual triples.  Otherwise the residual length is two or three.
private theorem complete {u : V} {K H : Family} {s : ℕ}
    (hn : ∃ e : Equiv.Perm V, e u = 12 ∧ K.image (Finset.map e.toEmbedding) = seed s)
    (hk : (s ≤ 1 ∧ H.card = 2) ∨ (s = 0 ∧ H.card = 3))
    (ht : ∀ x ∈ H, x.card = 3 ∧ u ∉ x ∧ x ∉ K)
    (hl : ∀ a ∈ K ∪ H, ∀ b ∈ K ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (X : Block) : paintable (insert X (K ∪ H)) := by
  obtain ⟨e, he, heq⟩ := hn
  by_cases hs : s = 0
  · rw [hs, seed0] at heq
    have p : represented u K 7 fS00 := ⟨0x6205804503102c01600b, by simp [fS00], e, he, heq⟩
    have q := advance (advance (stage0 p) step01) step02
    rcases hk with ⟨_, h⟩ | ⟨_, h⟩
    · exact solved (q H h ht hl) paint02 X
    · exact solved (advance q step03 H h ht hl) paint03 X
  · have h' : s = 1 ∧ H.card = 2 := by omega
    rw [h'.1, seed1] at heq
    have p : represented u K 7 fS10 := ⟨0x8b06205804503102c016, by simp [fS10], e, he, heq⟩
    have q := advance (advance (stage0 p) step11) step12
    exact solved (q H h'.2 ht hl) paint12 X

private theorem restrict_colors (L : Family) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hp : paintable (L.filter fun b => 3 ≤ b.card)) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let H := L.filter fun b => 3 ≤ b.card
  obtain ⟨c, hc⟩ := hp
  have cov (a : Block) (ha : a ∈ L) :
      a ∈ H ∪ ((univ.powersetCard 2).filter fun z => ∀ b ∈ H, ¬ z ⊆ b) := by
    by_cases h3 : 3 ≤ a.card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h3⟩)
    have h2 : a.card = 2 := by have := hsize a ha; omega
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, h2⟩, ?_⟩)
    intro b hb hab
    obtain ⟨hL, hB⟩ := Finset.mem_filter.mp hb
    have hne : a ≠ b := fun h => h3 (h.symm ▸ hB)
    have h := hlin a ha b hL hne
    rw [Finset.inter_eq_left.mpr hab, h2] at h
    omega
  exact ⟨fun A => c A.1, fun A B h => hc _ _ (cov _ A.2) (cov _ B.2)
    (fun he => h (Subtype.ext he))⟩

end E19TwelveFano

open E19TwelveFano in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1.H2 := by
  classical
  intro L hsize hlin _ _ _ _ u P Q eP B hu hW hd hP hQ hB _ hline _ hcost _ hno
  let W := L.filter fun b => 3 ≤ b.card
  let K := Finset.univ.image B
  let X := W \ K
  let s := ∑ c : Fin 7, (B c ∩ Q).card
  have hK : K ⊆ W := by
    intro b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    exact hB c
  have hX (x : Block) (hx : x ∈ X) : 3 ≤ x.card :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have hsub (i : Fin 7) : B i ⊆ P ∪ Q := by
    rw [← hW]
    exact fun _ h => Finset.mem_biUnion.mpr ⟨B i, hB i, h⟩
  have hu' : u ∉ P ∪ Q := by rwa [← hW]
  apply restrict_colors L hsize hlin
  have done (q : Block) (hq : q ∈ X)
      (hk : (s ≤ 1 ∧ (X.erase q).card = 2) ∨ (s = 0 ∧ (X.erase q).card = 3))
      (ht : ∀ x ∈ X.erase q, x.card = 3) : paintable W := by
    have hs : s ≤ 1 := by omega
    have hn := normalize_seed u P Q eP B hu' hd hP hQ hsub hline hs
    have heq : K ∪ X = W := Finset.union_sdiff_of_subset hK
    have hf : K ∪ X.erase q ⊆ W :=
      (Finset.union_subset_union (Finset.Subset.refl K) (Finset.erase_subset q X)).trans heq.subset
    have htr (x : Block) (hx : x ∈ X.erase q) : x.card = 3 ∧ u ∉ x ∧ x ∉ K := by
      obtain ⟨hwa, hnk⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)
      exact ⟨ht x hx, fun h => hu (Finset.mem_biUnion.mpr ⟨x, hwa, h⟩), hnk⟩
    have hL (a : Block) (ha : a ∈ K ∪ X.erase q) : a ∈ L :=
      (Finset.mem_filter.mp (hf ha)).1
    have h := complete hn hk htr (fun a ha b hb => hlin a (hL a ha) b (hL b hb)) q
    change paintable (insert q (K ∪ X.erase q)) at h
    rw [← Finset.union_insert, Finset.insert_erase hq, heq] at h
    exact h
  rcases extra_shapes X s hX hcost hno with ⟨hs, hc, ht⟩ | ⟨hs, hc, ht⟩ | ⟨hs, q, hq, _, hc, ht⟩
  · obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    exact done q hq (Or.inl ⟨hs, by rw [Finset.card_erase_of_mem hq, hc]⟩)
      (fun x hx => ht x (Finset.mem_of_mem_erase hx))
  · obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    exact done q hq (Or.inr ⟨hs, by rw [Finset.card_erase_of_mem hq, hc]⟩)
      (fun x hx => ht x (Finset.mem_of_mem_erase hx))
  · exact done q hq (Or.inl ⟨by omega, hc⟩) ht
