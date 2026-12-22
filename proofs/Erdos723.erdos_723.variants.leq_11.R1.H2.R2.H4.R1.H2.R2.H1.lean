import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2
import Mathlib.Data.Finset.Powerset

/-! Build the six-row layouts from the complete graph: delete missing pairs
and replace the edge sets of the nonsingleton columns by their vertex sets. -/

namespace A1Closure

open Finset

abbrev V := Fin 6
abbrev S := Finset V
abbrev F := Finset S
def edges (s : S) : F := s.powersetCard 2
def complete : F := edges univ
def score (f : F) : Nat := ∑ t ∈ f, (t.card - 1)
def move (e : Equiv.Perm V) (f : F) := f.map (mapEmbedding e.toEmbedding).toEmbedding
def merge (f : F) (s : S) := insert s (f \ edges s)
def block (n : Fin 64) : S := univ.filter fun a => n.val.testBit a.val
def family (k : Nat) : F := (univ.filter fun n : Fin 64 => k.testBit n.val).image block

theorem score_move (e : Equiv.Perm V) (f : F) : score (move e f) = score f := by
  simp [score, move, mapEmbedding_apply]

theorem move_trans (e g : Equiv.Perm V) (f : F) :
    move g (move e f) = move (e.trans g) f := by
  unfold move
  rw [map_map]
  apply congrArg (fun k : S ↪ S => f.map k)
  ext s : 1
  change (s.map e.toEmbedding).map g.toEmbedding = s.map (e.trans g).toEmbedding
  exact map_map _ _ _

theorem move_erase (e : Equiv.Perm V) (f : F) (s : S) :
    move e (f.erase s) = (move e f).erase (s.map e.toEmbedding) := by
  rw [move, map_erase]
  rfl

theorem move_merge (e : Equiv.Perm V) (f : F) (s : S) :
    move e (merge f s) = merge (move e f) (s.map e.toEmbedding) := by
  simp only [move, merge, edges, map_insert, Finset.map_sdiff, powersetCard_map]
  rfl

theorem shared_score (C : Fin 19 → S)
    (rows : ∀ i : V, (univ.filter fun j => i ∈ C j).card = 5)
    (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    11 ≤ score ((univ.filter fun p => 2 ≤ (C p).card).image C) := by
  let shared := univ.filter fun p => 2 ≤ (C p).card
  have inj : (shared : Set (Fin 19)).InjOn C := by
    intro p hp q hq eq
    by_contra ne
    have small := lin p q ne
    rw [eq, inter_self] at small
    have := (mem_filter.mp hq).2
    omega
  have total : (∑ p, (C p).card) = 30 := by
    calc
      _ = ∑ p, ∑ i : V, if i ∈ C p then (1 : Nat) else 0 := by
        apply sum_congr rfl
        intro p _
        simp
      _ = ∑ i : V, ∑ p, if i ∈ C p then (1 : Nat) else 0 := sum_comm
      _ = ∑ _i : V, 5 := sum_congr rfl fun i _ => by simpa [← sum_filter] using rows i
      _ = _ := by decide
  have pointwise (p : Fin 19) : (C p).card ≤ 1 + (if 2 ≤ (C p).card then (C p).card-1 else 0) := by
    split <;> omega
  have bound := sum_le_sum (s := univ) fun p _ => pointwise p
  change 11 ≤ score (shared.image C)
  rw [score, sum_image inj]
  simp only [sum_add_distrib, ← sum_filter, total, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at bound
  dsimp only [shared]
  omega

private theorem edges_le (s : S) : edges s ⊆ complete :=
  powersetCard_mono (subset_univ s)

private theorem pair_score (f : F) (pairs : f ⊆ complete) : score f = f.card := by
  unfold score
  calc
    _ = ∑ _t ∈ f, 1 := sum_congr rfl fun t ht => by
      have hc := (mem_powersetCard.mp (pairs ht)).2
      omega
    _ = _ := by simp

private theorem score_le_pairs : ∀ s : S, s.card - 1 ≤ (edges s).card := by decide

/-- It suffices to certify the two local operations, only on the recorded orbits.
No assumption about the catalogue containing every layout enters the induction. -/
theorem generate (seen : F → Prop) (start : seen complete)
    (del : ∀ f s, seen f → s ∈ f → s.card = 2 → 11 ≤ score (f.erase s) → seen (f.erase s))
    (join : ∀ f s, seen f → 3 ≤ s.card → edges s ⊆ f → 11 ≤ score (merge f s) →
      seen (merge f s))
    (f : F) (large : ∀ s ∈ f, 2 ≤ s.card)
    (linear : ∀ s ∈ f, ∀ t ∈ f, s ≠ t → (s ∩ t).card ≤ 1)
    (enough : 11 ≤ score f) : seen f := by
  have covered (s : S) (hs : s ∈ f) (t : S) (ht : t ∈ f) (ne : s ≠ t) :
      Disjoint (edges s) (edges t) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨es, ec⟩ := mem_powersetCard.mp h₁
    have small := linear s hs t ht ne
    have le := card_le_card (subset_inter es (mem_powersetCard.mp h₂).1)
    omega
  let all := f.biUnion edges
  have allPairs : all ⊆ complete := biUnion_subset.mpr fun t _ => edges_le t
  have cap : score f ≤ all.card := by
    change _ ≤ (f.biUnion edges).card
    rw [card_biUnion (fun s hs t ht ne => covered s hs t ht ne)]
    exact sum_le_sum fun t _ => score_le_pairs t
  let rec prune (x : F) (hx : x ⊆ complete) (ha : all ⊆ x) (known : seen x) : seen all := by
    by_cases eq : all = x
    · rwa [eq]
    obtain ⟨s, hs, out⟩ := exists_mem_notMem_of_card_lt_card
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha, eq⟩))
    have sub : all ⊆ x.erase s := fun z hz =>
      mem_erase.mpr ⟨fun e => out (e ▸ hz), ha hz⟩
    have inc := card_le_card sub
    have cardS : s.card = 2 := (mem_powersetCard.mp (hx hs)).2
    have new := del x s known hs cardS (by
      rw [pair_score _ ((erase_subset _ _).trans hx)]
      omega)
    exact prune (x.erase s) ((erase_subset _ _).trans hx) sub new
  termination_by x.card
  decreasing_by exact card_lt_card (erase_ssubset hs)
  have base := prune complete Subset.rfl allPairs start
  -- For an unprocessed subfamily g, its cliques are still split into edges.
  let state (g : F) := (f \ g) ∪ g.biUnion edges
  have apart (g : F) (sub : g ⊆ f) : Disjoint (f \ g) (g.biUnion edges) := by
    apply disjoint_left.mpr
    intro t htg ht
    obtain ⟨s, hs, ht⟩ := mem_biUnion.mp ht
    obtain ⟨ts, c⟩ := mem_powersetCard.mp ht
    have lt := linear t (mem_sdiff.mp htg).1 s (sub hs) (fun eq => (mem_sdiff.mp htg).2 (eq ▸ hs))
    rw [inter_eq_left.mpr ts, c] at lt
    omega
  have state_score (g : F) (sub : g ⊆ f) : score f ≤ score (state g) := by
    change score f ≤ ∑ t ∈ (f \ g) ∪ g.biUnion edges, _
    rw [sum_union (apart g sub)]
    have part := sum_sdiff (f := fun t : S => t.card - 1) sub
    have pairs := pair_score (g.biUnion edges) (biUnion_subset.mpr fun t _ => edges_le t)
    have small : score g ≤ (g.biUnion edges).card := by
      rw [card_biUnion (fun s hs t ht ne => covered s (sub hs) t (sub ht) ne)]
      exact sum_le_sum fun t _ => score_le_pairs t
    change score (f \ g) + score g = score f at part
    change _ ≤ score (f \ g) + score (g.biUnion edges)
    omega
  let rec finish (g : F) (sub : g ⊆ f) (known : seen (state g)) : seen f := by
    by_cases empty : g = ∅
    · simpa [state, empty] using known
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr empty
    let rest := g.erase s
    have sub' : rest ⊆ f := (erase_subset _ _).trans sub
    have missing : s ∉ rest := notMem_erase _ _
    have step : insert s rest = g := insert_erase hs
    have no : Disjoint (edges s) (state rest \ {s}) := by
      apply disjoint_left.mpr
      intro t ht hz
      obtain ⟨hit, diff⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hit with old | split
      · have ts := (mem_powersetCard.mp ht).1
        have eq := (mem_powersetCard.mp ht).2
        have bound := linear t (mem_sdiff.mp old).1 s (sub hs)
          (by simpa only [mem_singleton] using diff)
        rw [inter_eq_left.mpr ts, eq] at bound
        omega
      · obtain ⟨u, hu, he⟩ := mem_biUnion.mp split
        exact disjoint_left.mp (covered s (sub hs) u (sub' hu)
          (fun eq => missing (eq ▸ hu))) ht he
    have form : state g = (state rest \ {s}) ∪ edges s := by
      have rg : g.biUnion edges = edges s ∪ rest.biUnion edges := by
        rw [← step, biUnion_insert]
      ext z
      simp only [state, rg, mem_union, mem_sdiff, mem_singleton, rest, mem_erase]
      have notin : s ∉ (g.erase s).biUnion edges := by
        intro bad
        exact disjoint_left.mp (apart rest sub')
          (mem_sdiff.mpr ⟨sub hs, missing⟩) bad
      by_cases same : z = s
      · subst z
        simp [hs, notin]
      · simp [same, or_comm, or_left_comm]
    have old : s ∈ state rest := mem_union_left _ (mem_sdiff.mpr ⟨sub hs, missing⟩)
    have restore : insert s (state rest \ {s}) = state rest := by
      ext t
      simp only [mem_insert, mem_sdiff, mem_singleton]
      grind
    have sSize := large s (sub hs)
    have next : seen (state rest) := by
      by_cases two : s.card = 2
      · have edgeEq : edges s = {s} := by rw [edges, ← two, powersetCard_self]
        rw [form, edgeEq, union_singleton, restore] at known
        exact known
      · have mEq : merge (state g) s = state rest := by
          rw [merge, form, union_sdiff_cancel_right no.symm, restore]
        rw [← mEq]
        apply join _ _ known (by omega) (by rw [form]; exact subset_union_right)
        rw [mEq]
        exact enough.trans (state_score rest sub')
    exact finish rest sub' next
  termination_by g.card
  decreasing_by exact card_lt_card (erase_ssubset hs)
  apply finish f Subset.rfl
  simpa [state, all] using base

end A1Closure

/- Certify the closure table by checking each local operation and its relabeling. -/

namespace A1Closure

open Finset

def labels : List Nat := [0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x10200161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x100001200061668, 0x10000200061668, 0x1011000061668] ++
  [0x100001000061668, 0x610060668, 0x1210060668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x1011200060668, 0x100001200060668, 0x1000000200060668, 0x100201120668, 0x4100201120668, 0x11401120668, 0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668] ++
  [0x4100000120668, 0x4000210020668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x2011001100668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x2000401144228, 0x100001400144228, 0x2010400144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008]

abbrev Ix := Fin 66
def rep (i : Ix) := labels[i.val]'(by exact i.isLt)
def model (i : Ix) := family (rep i)
def Seen (f : F) := ∃ i : Ix, ∃ e : Equiv.Perm V, f = move e (model i)

def labelMask (s : S) : Fin 64 := ⟨(∑ a ∈ s, 2^a.val) % 64, Nat.mod_lt _ (by decide)⟩
private theorem unmask : ∀ s : S, block (labelMask s) = s := by decide +kernel

def applyCode (w : Nat) (a : V) : V := ⟨((w >>> (3*a.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩
def decodeMap (w : Nat) (f : F) : F := f.image fun s => s.image (applyCode w)

-- Each entry gives a target orbit (low seven bits) and the permutation
-- carrying its representative to the result of this operation.
def entryCheck (records : List (Nat × Nat)) (n : Fin 64) (next : F) : Bool :=
  match records.lookup n.val with
  | none => false
  | some v =>
    let j : Ix := ⟨(v % 128) % 66, Nat.mod_lt _ (by decide)⟩
    let w := v / 128
    decide (∀ a b : V, applyCode w a = applyCode w b → a = b) &&
      decide (next = decodeMap w (model j))

theorem entry_sound {rs n next} (ok : entryCheck rs n next = true) : Seen next := by
  unfold entryCheck at ok
  split at ok
  · contradiction
  next v _ =>
    obtain ⟨inj, eq⟩ := Bool.and_eq_true_iff.mp ok
    have inj' : ∀ a b : V, applyCode (v / 128) a = applyCode (v / 128) b → a = b :=
      of_decide_eq_true inj
    let e := Equiv.ofBijective (applyCode (v / 128))
      (Finite.injective_iff_bijective.mp (fun {_ _} h => inj' _ _ h))
    refine ⟨⟨(v % 128) % 66, Nat.mod_lt _ (by decide)⟩, e, ?_⟩
    rw [of_decide_eq_true eq]
    unfold decodeMap move
    rw [map_eq_image]
    apply image_congr
    intro s _
    change _ = s.map e.toEmbedding
    rw [map_eq_image]
    rfl

def localCheck (i : Ix) (rs : List (Nat × Nat)) (n : Fin 64) : Bool :=
  let f := model i
  let s := block n
  if s.card = 2 then
    if s ∈ f ∧ 11 ≤ score (f.erase s) then entryCheck rs n (f.erase s) else true
  else
    if 3 ≤ s.card ∧ edges s ⊆ f ∧ 11 ≤ score (merge f s) then
      entryCheck rs n (merge f s) else true

def RowOK (i : Ix) (rs : List (Nat × Nat)) : Prop := ∀ n, localCheck i rs n = true
def Local (i : Ix) : Prop := ∃ rs, RowOK i rs

private theorem seen_move (f : F) (h : Seen f) (e : Equiv.Perm V) : Seen (move e f) := by
  obtain ⟨i, g, rfl⟩ := h
  exact ⟨i, g.trans e, move_trans _ _ _⟩

theorem classified (cert : ∀ i, Local i) (C : Fin 19 → S)
    (rows : ∀ i : V, (univ.filter fun p => i ∈ C p).card = 5)
    (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    Seen ((univ.filter fun p => 2 ≤ (C p).card).image C) := by
  apply generate Seen
  · exact ⟨4, Equiv.refl _, (by decide +kernel : complete = model 4)⟩
  · rintro f s ⟨i,e,rfl⟩ hs hc enough
    obtain ⟨rs, checked⟩ := cert i
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    change (t.map e.toEmbedding).card = 2 at hc
    rw [card_map] at hc
    change 11 ≤ score ((move e _).erase (t.map e.toEmbedding)) at enough
    rw [← move_erase, score_move] at enough
    have h := checked (labelMask t)
    change localCheck i rs (labelMask t) = true at h
    simp only [localCheck, unmask, hc, ht, enough, and_self, if_true] at h
    change Seen ((move e _).erase (t.map e.toEmbedding))
    rw [← move_erase]
    exact seen_move _ (entry_sound h) e
  · rintro f s ⟨i,e,rfl⟩ hc all enough
    obtain ⟨rs, checked⟩ := cert i
    obtain ⟨t, rfl⟩ := e.finsetCongr.surjective s
    change 3 ≤ (t.map e.toEmbedding).card at hc
    rw [card_map] at hc
    change edges (t.map e.toEmbedding) ⊆ move e (model i) at all
    change (t.map e.toEmbedding).powersetCard 2 ⊆ (model i).map _ at all
    rw [powersetCard_map, map_subset_map] at all
    change edges t ⊆ model i at all
    change 11 ≤ score (merge (move e _) (t.map e.toEmbedding)) at enough
    rw [← move_merge, score_move] at enough
    have h := checked (labelMask t)
    change localCheck i rs (labelMask t) = true at h
    have ne : t.card ≠ 2 := by omega
    simp only [localCheck, unmask, ne, if_false, hc, all, enough, and_self, if_true] at h
    change Seen (merge (move e _) (t.map e.toEmbedding))
    rw [← move_merge]
    exact seen_move _ (entry_sound h) e
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hp).2
  · intro s hs t ht ne
    obtain ⟨p, _, rfl⟩ := mem_image.mp hs
    obtain ⟨q, _, rfl⟩ := mem_image.mp ht
    exact lin p q (fun eq => ne (congrArg C eq))
  · exact shared_score C rows lin

theorem solutionOf (cert : ∀ i, Local i) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2.H1 := by
  intro C rows lin
  obtain ⟨i, e, eq⟩ := classified cert C rows lin
  refine ⟨rep i, List.getElem_mem _, e, ?_⟩
  rw [eq]
  unfold move model family
  rw [map_eq_image, image_image]
  apply image_congr
  intro n _
  change (block n).map e.toEmbedding = _
  rw [map_eq_image]
  rfl

end A1Closure

namespace A1Closure

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row0 : Local 0 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row1 : Local 1 := by
  refine ⟨[(3, 21531918), (5, 22056075), (6, 22121483), (7, 22090139), (9, 22579339), (10, 22644747), (11, 22614299), (12, 22709253), (13, 22679704), (14, 22687768), (17, 23095435), (18, 23160843), (19, 23137563), (20, 23225349), (21, 23202968), (22, 23211032), (24, 23282693), (25, 23267480), (26, 23275544), (28, 23282711), (33, 23281792), (34, 23282688), (35, 21531919)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row2 : Local 2 := by
  refine ⟨[(3, 21531916), (5, 22056076), (6, 22121484), (7, 22090140), (9, 15468680), (10, 15476744), (11, 22614297), (12, 15483912), (13, 22679705), (14, 22687769), (17, 19597448), (18, 19605512), (19, 23137561), (20, 19612680), (21, 23202969), (22, 23211033), (24, 23282694), (25, 18679953), (26, 18688017), (28, 18695185), (33, 23267457), (34, 23275521), (35, 21531917), (36, 23282689), (37, 22056077), (38, 22121485)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row3 : Local 3 := by
  refine ⟨[(3, 7081225), (5, 11275401), (6, 11283465), (7, 22090138), (9, 15468681), (10, 15476745), (11, 22614298), (12, 15483913), (13, 22679706), (14, 22687770), (15, 22684222), (17, 19425410), (18, 19490818), (19, 17345802), (20, 19555330), (21, 17869962), (22, 17935370), (23, 17896864), (24, 19612674), (25, 18393226), (26, 18458634), (27, 18421024), (28, 18523146), (29, 18486432), (30, 18494496), (33, 23095426), (34, 23160834), (35, 21531914), (36, 23225346), (37, 22056074), (38, 22121482), (39, 22090144), (40, 23282690), (41, 22579338), (42, 22644746), (43, 22614304), (44, 22709258), (45, 22679712), (46, 22687776)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row4 : Local 4 := by
  refine ⟨[(3, 4558083), (5, 8752259), (6, 9276419), (7, 8958343), (9, 12945539), (10, 13469699), (11, 13152519), (12, 13992963), (13, 13676679), (14, 13742087), (15, 13702685), (17, 17131651), (18, 17655811), (19, 17345799), (20, 18179075), (21, 17869959), (22, 17935367), (23, 17896861), (24, 18695171), (25, 18393223), (26, 18458631), (27, 18421021), (28, 18523143), (29, 18486429), (30, 18494493), (33, 21260419), (34, 21784579), (35, 21531911), (36, 22307843), (37, 22056071), (38, 22121479), (39, 22090141), (40, 22823939), (41, 22579335), (42, 22644743), (43, 22614301), (44, 22709255), (45, 22679709), (46, 22687773), (48, 23282691), (49, 23095431), (50, 23160839), (51, 23137565), (52, 23225351), (53, 23202973), (54, 23211037), (56, 23282695), (57, 23267485), (58, 23275549), (60, 23282717)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row5 : Local 5 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row6 : Local 6 := by
  refine ⟨[(3, 7102750), (5, 11296926), (6, 11297822), (7, 23208376), (9, 15468677), (10, 15476741), (11, 15274273), (12, 15483909), (13, 15339681), (14, 15347745), (17, 19597445), (18, 19605509), (19, 19467553), (20, 19612677), (21, 19532961), (22, 19541025), (33, 23267461), (34, 23275525), (35, 23137569), (36, 23282693), (37, 23202977), (38, 23211041)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row7 : Local 7 := by
  refine ⟨[(3, 7102746), (5, 11296922), (6, 11297818), (7, 9276473), (9, 15468682), (10, 15476746), (11, 13467938), (12, 15483914), (13, 13992098), (14, 13992994), (15, 15344191), (17, 19597450), (18, 19605514), (19, 17654050), (20, 19612682), (21, 18178210), (22, 18179106), (23, 19538367), (33, 23267466), (34, 23275530), (35, 21782818), (36, 23282698), (37, 22306978), (38, 22307874), (39, 23208383)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row8 : Local 8 := by
  refine ⟨[(3, 23137571), (5, 10838162), (6, 10839058), (7, 17896878), (9, 15483026), (10, 15483922), (11, 22614318), (12, 22823952), (13, 13992104), (14, 13993000), (17, 19554443), (18, 19555339), (19, 19466661), (20, 19555333), (21, 18156692), (22, 18164756), (33, 23281803), (34, 23282699), (35, 23137573), (40, 23282693), (41, 22808724), (42, 22816788)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row9 : Local 9 := by
  refine ⟨[(3, 7104548), (5, 10723468), (6, 10724364), (7, 10555046), (9, 15368332), (10, 15369228), (11, 15272486), (12, 13992968), (13, 13676691), (14, 13742099), (17, 19554444), (18, 19555340), (19, 19466662), (20, 18179080), (21, 17869971), (22, 17935379), (33, 23281804), (34, 23282700), (35, 23137574), (40, 22823944), (41, 22579347), (42, 22644755), (48, 23282696), (49, 23095443), (50, 23160851)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row10 : Local 10 := by
  refine ⟨[(3, 21782822), (5, 11296921), (6, 11297817), (7, 9276474), (9, 15483027), (10, 15483923), (11, 22614319), (12, 22709265), (13, 13992105), (14, 13993001), (17, 19611795), (18, 19612691), (19, 23137583), (20, 23225361), (21, 18178217), (22, 18179113), (33, 23281805), (34, 23282701), (35, 21782823)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row11 : Local 11 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row12 : Local 12 := by
  refine ⟨[(3, 7104547), (5, 11297827), (6, 19541022), (7, 9204785), (9, 15347733), (10, 22644754), (11, 15272491), (12, 22709266), (13, 15337003), (14, 13742111), (17, 19541013), (18, 23160850), (19, 19466667), (20, 23225362), (21, 19531179), (22, 17935391), (33, 23282702), (40, 22823947), (41, 22579350), (48, 23282699), (49, 23095446)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row13 : Local 13 := by
  refine ⟨[(3, 21782821), (5, 22306981), (6, 22307873), (7, 23208379), (9, 22808726), (10, 22644756), (11, 22614320), (12, 22709268), (13, 22679728), (14, 22687789), (17, 23267478), (18, 23160852), (19, 23137584), (20, 23225364), (21, 23202992), (22, 23211053), (33, 23282703)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row14 : Local 14 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row15 : Local 15 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row16 : Local 16 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row17 : Local 17 := by
  refine ⟨[(3, 23137585), (5, 11296927), (6, 11297823), (7, 23208380), (9, 15483032), (10, 15483928), (11, 13469755), (12, 15483927), (13, 13992109), (14, 13993005), (17, 19611796), (18, 19612692), (19, 19467570), (33, 23281812), (34, 23282708), (35, 23137586)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row18 : Local 18 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row19 : Local 19 := by
  refine ⟨[(3, 17654059), (5, 22306987), (6, 23211048), (7, 9276477), (9, 15483946), (10, 19605535), (11, 18456884), (12, 23282719), (13, 22708404), (14, 15369267), (17, 19605526), (18, 19490836), (19, 17654060), (33, 23282710), (36, 23225364), (37, 22306988)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row20 : Local 20 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row21 : Local 21 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row22 : Local 22 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row23 : Local 23 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row24 : Local 24 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row25 : Local 25 := by
  refine ⟨[(3, 6509614), (5, 11297835), (6, 10824744), (7, 9219125), (9, 15483947), (10, 15018024), (11, 13412405), (17, 19612709), (18, 19612705), (19, 17519666), (33, 23282715), (36, 23225368), (37, 22306992), (40, 23282712), (41, 22823088)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row26 : Local 26 := by
  refine ⟨[(3, 6509596), (5, 11297830), (6, 5534745), (7, 5530287), (9, 15483942), (10, 6050841), (11, 6046383), (17, 19612710), (18, 6509593), (19, 6505135), (33, 23282716), (36, 22307865), (37, 22306991), (40, 22823961), (41, 22823087), (48, 23282713), (49, 23281839)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row27 : Local 27 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row28 : Local 28 := by
  refine ⟨[(3, 21784632), (5, 22306990), (6, 22307886), (7, 4361916), (9, 22823086), (10, 22823982), (11, 4426428), (17, 23281838), (18, 23282734), (19, 4483772), (36, 22307867), (40, 22823963), (48, 23282715)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row29 : Local 29 := by
  refine ⟨[(3, 7104574), (5, 11296928), (6, 11297824), (7, 9276479), (9, 15483040), (10, 15483936), (11, 13469759), (17, 19611808), (18, 19612704), (19, 17655871), (33, 23281824), (34, 23282720), (35, 21784639)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row30 : Local 30 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row31 : Local 31 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row32 : Local 32 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row33 : Local 33 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row34 : Local 34 := by
  refine ⟨[(3, 7032879), (5, 11283503), (6, 22121513), (7, 9276470), (9, 15476783), (10, 22644777), (11, 13469750), (17, 19612719), (20, 23225385), (21, 18179126), (24, 23282729), (25, 18695222), (33, 23282727)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row35 : Local 35 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row36 : Local 36 := by
  refine ⟨[(3, 4412963), (5, 8664483), (6, 9245091), (7, 8958378), (9, 12858659), (10, 13439267), (11, 13152554), (17, 16995491), (20, 18156707), (21, 17869994), (24, 18679971), (25, 18393258), (34, 21712931), (36, 22293539), (38, 22121514), (40, 22816803), (42, 22644778), (48, 23282723), (52, 23225386), (56, 23282730)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row37 : Local 37 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row38 : Local 38 := by
  refine ⟨[(3, 7029294), (5, 22290865), (6, 21655595), (7, 5574196), (9, 22815025), (10, 21712939), (11, 6097460), (17, 19611822), (20, 23225387), (21, 18156724), (24, 23282731), (25, 18679988), (34, 21712933), (48, 23282725)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row39 : Local 39 := by
  refine ⟨[(3, 21709362), (5, 22290866), (6, 22121516), (7, 22090167), (9, 22815026), (10, 22644780), (11, 22614327), (17, 23281842), (20, 23225388), (21, 23202999), (24, 23282732), (25, 23267511)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row40 : Local 40 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row41 : Local 41 := by
  refine ⟨[(3, 7047220), (5, 11297844), (6, 22307891), (7, 9276480), (9, 15476784), (10, 15476781), (11, 13469751), (17, 19612720), (20, 19612717), (21, 18179127), (33, 23282732)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row42 : Local 42 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row43 : Local 43 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row44 : Local 44 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row45 : Local 45 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row46 : Local 46 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row47 : Local 47 := by
  refine ⟨[(3, 21784636), (5, 19532981), (6, 23211060), (7, 10592704), (9, 19597493), (10, 23275572), (11, 14786880), (17, 19611826), (36, 23225392), (40, 23282736)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row48 : Local 48 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row49 : Local 49 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row50 : Local 50 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row51 : Local 51 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row52 : Local 52 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row53 : Local 53 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row54 : Local 54 := by
  refine ⟨[(3, 18686272), (5, 22823104), (6, 23282752), (7, 22293569), (9, 15468727), (18, 19605559), (36, 23282743)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row55 : Local 55 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row56 : Local 56 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row57 : Local 57 := by
  refine ⟨[(3, 5812538), (5, 10006714), (9, 13676730), (18, 19490874), (20, 19555386), (24, 19612730), (34, 23160890), (36, 23225402), (40, 23282746)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row58 : Local 58 := by
  refine ⟨[(3, 6099261), (5, 10293437), (9, 13963451), (18, 19605565), (20, 19612733), (24, 13992123), (34, 23275579), (36, 23282747)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row59 : Local 59 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row60 : Local 60 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row61 : Local 61 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row62 : Local 62 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row63 : Local 63 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row64 : Local 64 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row65 : Local 65 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Ix, Local i := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65

end A1Closure

theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2.H1 :=
  A1Closure.solutionOf A1Closure.checked
