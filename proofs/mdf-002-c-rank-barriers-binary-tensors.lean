import OMAStatements.S_mdf_002_c_rank_barriers_binary_tensors

-- Problem: mdf-002-c-rank-barriers-binary-tensors
-- Upstream: https://lefttosolve.com/p/mdf-002-c-rank-barriers-binary-tensors
-- Credit: @EugeneDraitsev

/- At every step we exhibit a partition into lines and a matching
lower bound. Each part has one distinguished cell (a token). No box
contained in the support can contain two tokens. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors

lemma row_box {B : Table} {p : Cell} (hp : p ∈ B)
    (h : ∀ q ∈ B, q.1 = p.1 ∧ q.2.2 = p.2.2) : IsBox B := by
  refine ⟨⟨p,hp⟩,{p.1},{y | (p.1,y,p.2.2) ∈ B},{p.2.2},?_⟩
  ext ⟨x,y,z⟩
  change (x,y,z) ∈ B ↔ x = p.1 ∧ (p.1,y,p.2.2) ∈ B ∧ z = p.2.2
  constructor
  · intro hm
    obtain ⟨rfl,rfl⟩ : x = p.1 ∧ z = p.2.2 := h _ hm
    exact ⟨rfl,hm,rfl⟩
  · rintro ⟨rfl,hm,rfl⟩
    exact hm

lemma col_box {B : Table} {p : Cell} (hp : p ∈ B)
    (h : ∀ q ∈ B, q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) : IsBox B := by
  refine ⟨⟨p,hp⟩,{x | (x,p.2.1,p.2.2) ∈ B},{p.2.1},{p.2.2},?_⟩
  ext ⟨x,y,z⟩
  change (x,y,z) ∈ B ↔ (x,p.2.1,p.2.2) ∈ B ∧ y = p.2.1 ∧ z = p.2.2
  constructor
  · intro hm
    obtain ⟨rfl,rfl⟩ : y = p.2.1 ∧ z = p.2.2 := h _ hm
    exact ⟨hm,rfl,rfl⟩
  · rintro ⟨hm,rfl,rfl⟩
    exact hm

lemma partition_keys {S : Table} {F : Finset Cell} {key : Cell → Cell}
    (mem : ∀ p ∈ S, key p ∈ F) (fixed : ∀ p ∈ F, p ∈ S ∧ key p = p)
    (line : ∀ p ∈ F,
      (∀ q ∈ S, key q = p → q.1 = p.1 ∧ q.2.2 = p.2.2) ∨
      (∀ q ∈ S, key q = p → q.2.1 = p.2.1 ∧ q.2.2 = p.2.2)) :
    Partition S F.card := by
  let e := F.equivFin.symm
  let P := fun i : Fin F.card => {q ∈ S | key q = (e i).val}
  refine ⟨P,?_,?_,?_⟩
  · intro i
    have h : (e i).val ∈ P i := fixed _ (e i).property
    rcases line _ (e i).property with a|a
    · exact row_box h fun q hq => a q hq.1 hq.2
    · exact col_box h fun q hq => a q hq.1 hq.2
  · intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      h (e.injective (Subtype.ext (hi.2.symm.trans hj.2)))
  · ext q
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨_,h⟩ => h.1, fun h => ?_⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨key q, mem q h⟩
    exact ⟨i,h,by rw [hi]⟩

lemma partition_bot {S : Table} {F : Finset Cell} (sub : ∀ p ∈ F, p ∈ S)
    (sep : ∀ B, IsBox B → B ⊆ S → ∀ p ∈ F, ∀ q ∈ F, p ∈ B → q ∈ B → p = q)
    {r : ℕ} (h : Partition S r) : F.card ≤ r := by
  obtain ⟨P,hP,_,hU⟩ := h
  have pick : ∀ p : ↥F, ∃ i, p.val ∈ P i := by
    intro p
    rw [← Set.mem_iUnion, hU]
    exact sub _ p.property
  choose f hf using pick
  have inj : Function.Injective f := by
    intro p q e
    have incl : P (f q) ⊆ S := by rw [← hU]; exact Set.subset_iUnion _ _
    exact Subtype.ext (sep _ (hP _) incl _ p.property _ q.property (e ▸ hf p) (hf q))
  simpa using Fintype.card_le_of_injective f inj

lemma box_cross {B : Table} (hb : IsBox B) {p q : Cell} (hp : p ∈ B) (hq : q ∈ B) :
    (q.1,p.2.1,p.2.2) ∈ B ∧ (p.1,q.2.1,p.2.2) ∈ B ∧ (p.1,p.2.1,q.2.2) ∈ B := by
  obtain ⟨_,X,Y,Z,rfl⟩ := hb
  exact ⟨⟨hq.1,hp.2⟩,⟨hp.1,hq.2.1,hp.2.2⟩,⟨hp.1,hp.2.1,hq.2.2⟩⟩

end RankPath

/- Build a path of states indexed from 0 to 8K in a cube of side
24K+3. Only layers 0 and 1 are used. Private leaves rule out any
switch involving the border of the table. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors

/- The core is a tridiagonal band. Every occupied position (x,y) has a single
   layer, 0 or 1. In state t the first t pairs of off-diagonal entries have
   changed layers. On the diagonal only position t has reversed parity. -/
def side (K : ℕ) := 24*K+3

def band (K x y : ℕ) : Prop :=
  x ≤ 8*K ∧ y ≤ 8*K ∧ x ≤ y+1 ∧ y ≤ x+1

def diag (t x : ℕ) := if x = t then 1 - x%2 else x%2
def rail (t x : ℕ) := if x < t then 1 - x%2 else x%2
def layer (t x y : ℕ) := if x = y then diag t x else rail t (min x y)

lemma layer_le (t x y : ℕ) : layer t x y ≤ 1 := by
  unfold layer diag rail; split_ifs <;> omega

/- Each private leaf forces a separate box. All core rows and columns
   have one leaf in each layer, except the row 4j and column 4j+1
   (j < 2K), which each have one leaf in the preferred layer only. -/
def leaf (K x z : ℕ) := 8*K+1+2*x+z
def pref (K x : ℕ) := if x < 4*K then 0 else 1
def hasRow (K x z : ℕ) : Prop :=
  x ≤ 8*K ∧ z ≤ 1 ∧ (x%4 ≠ 0 ∨ x = 8*K ∨ z = pref K x)
def hasCol (K y z : ℕ) : Prop :=
  y ≤ 8*K ∧ z ≤ 1 ∧ (y%4 ≠ 1 ∨ z = pref K y)

def pins (K : ℕ) : Table := {p |
  (hasRow K p.1 p.2.2 ∧ p.2.1 = leaf K p.1 p.2.2) ∨
  (hasCol K p.2.1 p.2.2 ∧ p.1 = leaf K p.2.1 p.2.2)}

def state (K t : ℕ) : Table := {p |
  (band K p.1 p.2.1 ∧ p.2.2 = layer t p.1 p.2.1) ∨ p ∈ pins K}

lemma at_pin {K x y z : ℕ} : (x,y,z) ∈ pins K ↔
    (hasRow K x z ∧ y = leaf K x z) ∨ (hasCol K y z ∧ x = leaf K y z) := Iff.rfl

lemma at_state {K t x y z : ℕ} : (x,y,z) ∈ state K t ↔
    (band K x y ∧ z = layer t x y) ∨ (x,y,z) ∈ pins K := Iff.rfl

lemma inside (K t : ℕ) : Inside (side K) (state K t) := by
  rintro ⟨x,y,z⟩ h
  change x < side K ∧ y < side K ∧ z < side K
  rw [at_state, at_pin] at h
  unfold side
  have := layer_le t x y
  unfold band hasRow hasCol leaf at h
  omega

lemma z_small {K t x y z : ℕ} (h : (x,y,z) ∈ state K t) : z ≤ 1 := by
  rcases at_state.mp h with ⟨_,rfl⟩ | h
  · exact layer_le _ _ _
  rcases at_pin.mp h with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h.2.1

lemma private_col {K t x y z u w : ℕ} (h : (x,y,z) ∈ state K t)
    (hy : y = leaf K u w) (hw : w ≤ 1) : x = u ∧ z = w := by
  rw [at_state, at_pin] at h
  unfold leaf at hy
  unfold hasRow hasCol band leaf at h
  omega

lemma private_row {K t x y z u w : ℕ} (h : (x,y,z) ∈ state K t)
    (hx : x = leaf K u w) (hw : w ≤ 1) : y = u ∧ z = w := by
  rw [at_state, at_pin] at h
  unfold leaf at hx
  unfold hasRow hasCol band leaf at h
  omega

lemma core {K t x y z : ℕ} (hx : x ≤ 8*K) (hy : y ≤ 8*K) :
    (x,y,z) ∈ state K t ↔ band K x y ∧ z = layer t x y := by
  rw [at_state, at_pin]
  unfold leaf
  exact or_iff_left (by rintro (⟨_,h⟩|⟨_,h⟩) <;> omega)

lemma unique {K t x y z w : ℕ} (h : (x,y,z) ∈ state K t)
    (h' : (x,y,w) ∈ state K t) : z = w := by
  rcases at_state.mp h with ⟨b,rfl⟩|p
  · exact ((core b.1 b.2.1).mp h').2.symm
  rcases at_pin.mp p with ⟨r,e⟩|⟨r,e⟩
  · exact (private_col h' e r.2.1).2.symm
  · exact (private_row h' e r.2.1).2.symm

lemma core_corner {K t x y z a b w v : ℕ}
    (h : (x,y,z) ∈ state K t) (u : (a,y,w) ∈ state K t) (r : (x,b,v) ∈ state K t)
    (hx : x ≠ a) (hy : y ≠ b) : band K x y ∧ z = layer t x y := by
  rcases at_state.mp h with g|p
  · exact g
  rcases at_pin.mp p with ⟨l,e⟩|⟨l,e⟩
  · exact False.elim (hx (private_col u e l.2.1).1.symm)
  · exact False.elim (hy (private_row r e l.2.1).1.symm)

end RankPath

/- One token at each private leaf, plus an extra one for every
selected position (4j,4j+1) in the wrong layer. The first K selected
positions leave the preferred layer before any of the last K enter it. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors Finset

def extra (t j : ℕ) : Cell := (4*j,4*j+1,rail t (4*j))
def bad (K t : ℕ) := (range (2*K)).filter (fun j => rail t (4*j) ≠ pref K (4*j))

noncomputable def tags (K : ℕ) : Finset Cell := by
  classical
  exact (range (side K) ×ˢ (range (side K) ×ˢ range 2)).filter (fun p => p ∈ pins K)

noncomputable def tokens (K t : ℕ) := tags K ∪ (bad K t).image (extra t)

lemma mem_tags {K : ℕ} {p : Cell} : p ∈ tags K ↔ p ∈ pins K := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  have hp : p ∈ state K 0 := Or.inr h
  have hi := inside K 0 p hp
  have hz : p.2.2 < 2 := Nat.lt_succ_iff.mpr (z_small hp)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi.1,
    mem_product.mpr ⟨mem_range.mpr hi.2.1,mem_range.mpr hz⟩⟩,h⟩

lemma mem_bad {K t j : ℕ} : j ∈ bad K t ↔ j < 2*K ∧ rail t (4*j) ≠ pref K (4*j) := by
  simp only [bad, mem_filter, mem_range]

lemma mem_tok {K t : ℕ} {p : Cell} : p ∈ tokens K t ↔
    p ∈ pins K ∨ ∃ j ∈ bad K t, extra t j = p := by
  rw [tokens, mem_union, mem_tags, mem_image]

lemma in_state {K t : ℕ} {p : Cell} (hp : p ∈ tokens K t) : p ∈ state K t := by
  rcases mem_tok.mp hp with g|⟨j,hj,rfl⟩
  · exact Or.inr g
  have := (mem_bad.mp hj).1
  apply at_state.mpr
  left
  exact ⟨by unfold band; omega, by simp [layer]⟩

lemma extra_free {K t j : ℕ} (hj : j ∈ bad K t) :
    ¬hasRow K (4*j) (rail t (4*j)) ∧ ¬hasCol K (4*j+1) (rail t (4*j)) := by
  obtain ⟨h,e⟩ := mem_bad.mp hj
  unfold hasRow hasCol pref at *
  split_ifs at * <;> omega

lemma no_pin {K t j : ℕ} (hj : j ∈ bad K t) : extra t j ∉ pins K := by
  have := (mem_bad.mp hj).1
  unfold extra
  rw [at_pin]
  unfold leaf
  rintro (⟨_,h⟩|⟨_,h⟩) <;> omega

lemma tok_count (K t : ℕ) : (tokens K t).card = (tags K).card + (bad K t).card := by
  have hd : Disjoint (tags K) ((bad K t).image (extra t)) := by
    refine Finset.disjoint_left.mpr fun p hp h => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact no_pin hj (mem_tags.mp hp)
  have he : Function.Injective (extra t) := by
    intro i j h
    have : 4*i = 4*j := congrArg Prod.fst h
    omega
  rw [tokens, card_union_of_disjoint hd, card_image_of_injective _ he]

lemma bad_start (K : ℕ) : (bad K 0).card = K := by
  have h : bad K 0 = Ico K (2*K) := by
    ext j
    rw [mem_bad, mem_Ico]
    unfold rail pref
    split_ifs <;> omega
  rw [h, Nat.card_Ico]
  omega

lemma bad_finish (K : ℕ) : (bad K (8*K)).card = K := by
  have h : bad K (8*K) = range K := by
    ext j
    rw [mem_bad, mem_range]
    unfold rail pref
    split_ifs <;> omega
  rw [h, card_range]

lemma bad_middle (K : ℕ) : (bad K (4*K)).card = 2*K := by
  have h : bad K (4*K) = range (2*K) := by
    ext j
    rw [mem_bad, mem_range]
    unfold rail pref
    split_ifs <;> omega
  rw [h, card_range]

noncomputable def key (K : ℕ) (p : Cell) : Cell := by
  classical
  exact if hasRow K p.1 p.2.2 then (p.1, leaf K p.1 p.2.2, p.2.2) else
    if hasCol K p.2.1 p.2.2 then (leaf K p.2.1 p.2.2, p.2.1, p.2.2) else p

lemma unassigned {K t x y z : ℕ} (h : (x,y,z) ∈ state K t)
    (r : ¬hasRow K x z) (c : ¬hasCol K y z) :
    ∃ j ∈ bad K t, extra t j = (x,y,z) := by
  rcases at_state.mp h with ⟨b,e⟩|p
  · obtain ⟨hx,hy,hxy,hyx⟩ := b
    have hz : z ≤ 1 := e ▸ layer_le t x y
    unfold hasRow at r
    unfold hasCol at c
    have he : y = x+1 := by omega
    subst y
    simp [layer] at e
    refine ⟨x/4,mem_bad.mpr ⟨by omega,?_⟩,?_⟩
    · rw [show 4*(x/4) = x by omega, ← e]
      omega
    · unfold extra
      rw [show 4*(x/4) = x by omega, ← e]
  · rcases at_pin.mp p with ⟨r',_⟩|⟨c',_⟩
    · exact False.elim (r r')
    · exact False.elim (c c')

lemma key_in {K t : ℕ} {p : Cell} (h : p ∈ state K t) : key K p ∈ tokens K t := by
  apply mem_tok.mpr
  unfold key
  split
  · rename_i r; exact Or.inl (at_pin.mpr (Or.inl ⟨r,rfl⟩))
  · rename_i r; split
    · rename_i c; exact Or.inl (at_pin.mpr (Or.inr ⟨c,rfl⟩))
    · rename_i c; exact Or.inr (unassigned h r c)

end RankPath

/- Assign each core cell first to a row leaf in its layer, then to
a column leaf if possible, otherwise to itself. For the lower bound,
a leaf determines its row or column and its layer. Two distinct extra
tokens cannot span a box, since a cross position lies outside the band. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors

lemma key_fixed {K t : ℕ} {p : Cell} (hp : p ∈ tokens K t) : key K p = p := by
  rcases mem_tok.mp hp with g|⟨j,hj,rfl⟩
  · obtain ⟨x,y,z⟩ := p
    rcases at_pin.mp g with ⟨r,rfl⟩|⟨c,rfl⟩
    · simp [key,r]
    · have h : ¬hasRow K (leaf K y z) z := by unfold hasRow leaf; omega
      simp [key,h,c]
  · obtain ⟨r,c⟩ := extra_free hj
    simp [key,extra,r,c]

lemma key_line {K : ℕ} (p : Cell) :
    (∀ q : Cell, key K q = p → q.1 = p.1 ∧ q.2.2 = p.2.2) ∨
    (∀ q : Cell, key K q = p → q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) := by
  by_cases h : p.1 ≤ 8*K
  · left
    intro q e
    unfold key at e
    split_ifs at e <;> subst p <;> first | exact ⟨rfl,rfl⟩ | (simp [leaf] at h; omega)
  · right
    intro q e
    unfold key at e
    split_ifs at e with r c <;> subst p
    · exact False.elim (h r.1)
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

lemma upper (K t : ℕ) : Partition (state K t) (tokens K t).card := by
  refine partition_keys (fun _ h => key_in h) (fun _ h => ⟨in_state h,key_fixed h⟩) ?_
  intro p _
  rcases key_line (K := K) p with l|l
  · exact Or.inl fun q _ => l q
  · exact Or.inr fun q _ => l q

lemma pin_unique {K t : ℕ} {B : Table} (hb : IsBox B) (sub : B ⊆ state K t)
    {p q : Cell} (hp : p ∈ pins K) (hq : q ∈ tokens K t) (a : p ∈ B) (b : q ∈ B) :
    p = q := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨i,j,w⟩ := q
  have hc := box_cross hb a b
  have hw : w = z := unique (sub hc.2.2) (sub a)
  subst w
  have fix := key_fixed hq
  rcases at_pin.mp hp with ⟨r,e⟩|⟨c,e⟩
  · have hi : i = x := (private_col (sub hc.1) e r.2.1).1
    subst i y
    simpa only [key,if_pos r] using fix
  · have hj : j = y := (private_row (sub hc.2.1) e c.2.1).1
    subst j x
    have hr : ¬hasRow K i z := by
      intro r
      have l : leaf K i z = y := congrArg (fun q : Cell => q.2.1) (by
        simpa only [key, if_pos r] using fix : (i,leaf K i z,z) = (i,y,z))
      have := c.1
      unfold leaf at l
      omega
    simpa only [key,if_neg hr,if_pos c] using fix

lemma extra_unique {K t : ℕ} {B : Table} (hb : IsBox B) (sub : B ⊆ state K t)
    {i j : ℕ} (hi : i ∈ bad K t) (hj : j ∈ bad K t)
    (a : extra t i ∈ B) (b : extra t j ∈ B) : extra t i = extra t j := by
  have h := (mem_bad.mp hi).1
  have g := (mem_bad.mp hj).1
  have c := box_cross hb a b
  have u := ((core (K := K) (x := 4*j) (y := 4*i+1) (by omega) (by omega)).mp
    (sub c.1)).1
  have v := ((core (K := K) (x := 4*i) (y := 4*j+1) (by omega) (by omega)).mp
    (sub c.2.1)).1
  unfold band at u v
  exact congrArg (extra t) (by omega)

lemma lower {K t r : ℕ} (h : Partition (state K t) r) : (tokens K t).card ≤ r := by
  refine partition_bot (fun _ hp => in_state hp) ?_ h
  intro B hb sub p hp q hq a b
  rcases mem_tok.mp hp with h|⟨i,hi,rfl⟩
  · exact pin_unique hb sub h hq a b
  rcases mem_tok.mp hq with h|⟨j,hj,rfl⟩
  · exact (pin_unique hb sub h hp b a).symm
  exact extra_unique hb sub hi hj a b

lemma exact_rank (K t : ℕ) : boxRank (state K t) = (tags K).card + (bad K t).card := by
  rw [← tok_count]
  have h : (tokens K t).card ∈ {r | Partition (state K t) r} := upper K t
  exact le_antisymm (Nat.sInf_le h) (lower (Nat.sInf_mem ⟨_,h⟩))

end RankPath

/- The two alternating sets in a consecutive square give the
forward and reverse moves. Everything off that square is unchanged. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors

def tile (i z w : ℕ) := parity i (i+1) i (i+1) z w

lemma four {i z w : ℕ} {S : Table} : tile i z w ⊆ S ↔
    (i,i,z) ∈ S ∧ (i,i+1,w) ∈ S ∧ (i+1,i,w) ∈ S ∧ (i+1,i+1,z) ∈ S := by
  simp [tile, parity, Set.insert_subset_iff]

lemma square {i z w : ℕ} {p : Cell} (hp : p ∈ tile i z w) :
    (p.1 = i ∨ p.1 = i+1) ∧ (p.2.1 = i ∨ p.2.1 = i+1) := by
  simp only [tile, parity, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> simp

lemma on_square {K t i z w : ℕ} (h : tile i z w ⊆ state K t)
    {p : Cell} (hp : p ∈ state K t) (hx : p.1 = i ∨ p.1 = i+1)
    (hy : p.2.1 = i ∨ p.2.1 = i+1) : p ∈ tile i z w := by
  obtain ⟨a,b,c,d⟩ := four.mp h
  obtain ⟨a',b',c',d'⟩ := four.mp (Set.Subset.rfl (s := tile i z w))
  obtain ⟨x,y,v⟩ := p
  change x = i ∨ x = i+1 at hx
  change y = i ∨ y = i+1 at hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [unique hp a]; exact a'
  · rw [unique hp b]; exact b'
  · rw [unique hp c]; exact c'
  · rw [unique hp d]; exact d'

lemma tile_in {K i : ℕ} (hi : i < 8*K) :
    tile i (1-i%2) (i%2) ⊆ state K i ∧ tile i (i%2) (1-i%2) ⊆ state K (i+1) := by
  rw [four, four]
  simp only [core (K := K) (x := i) (y := i) (by omega) (by omega),
    core (K := K) (x := i) (y := i+1) (by omega) (by omega),
    core (K := K) (x := i+1) (y := i) (by omega) (by omega),
    core (K := K) (x := i+1) (y := i+1) (by omega) (by omega)]
  simp [band,layer,diag,rail]; omega

lemma tile_disjoint {i z w : ℕ} (h : z ≠ w) : Disjoint (tile i z w) (tile i w z) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  simp only [tile, parity, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> simp [tile,parity,h,h.symm] at hq

lemma outside {K i x y z : ℕ} (h : ¬((x = i ∨ x = i+1) ∧ (y = i ∨ y = i+1))) :
    (x,y,z) ∈ state K i ↔ (x,y,z) ∈ state K (i+1) := by
  rw [at_state, at_state]
  apply or_congr_left
  by_cases b : band K x y
  · have e : layer i x y = layer (i+1) x y := by
      unfold band at b
      unfold layer diag rail
      rw [Nat.min_def]
      split_ifs <;> omega
    rw [e]
  · simp [b]

lemma outside_change {K i t u z w : ℕ} (adj : (t = i ∧ u = i+1) ∨ (t = i+1 ∧ u = i))
    (h : tile i z w ⊆ state K t) {p : Cell} (hp : p ∈ state K t)
    (hn : p ∉ tile i z w) : p ∈ state K u := by
  have off : ¬((p.1 = i ∨ p.1 = i+1) ∧ (p.2.1 = i ∨ p.2.1 = i+1)) :=
    fun d => hn (on_square h hp d.1 d.2)
  rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (outside off).mp hp
  · exact (outside off).mpr hp

lemma move {K i t u z w : ℕ} (adj : (t = i ∧ u = i+1) ∨ (t = i+1 ∧ u = i))
    (h : tile i z w ⊆ state K t) (g : tile i w z ⊆ state K u) (ne : z ≠ w) :
    Disjoint (state K t) (tile i w z) ∧
    state K u = (state K t \ tile i z w) ∪ tile i w z := by
  have sep := Set.disjoint_left.mp (tile_disjoint (i := i) ne)
  constructor
  · exact Set.disjoint_left.mpr fun p hp hq =>
      sep (on_square h hp (square hq).1 (square hq).2) hq
  · ext p
    constructor
    · intro hp
      by_cases hq : p ∈ tile i w z
      · exact Or.inr hq
      left
      refine ⟨outside_change (i := i) ?_ g hp hq, ?_⟩
      · tauto
      · exact fun a => hq (on_square g hp (square a).1 (square a).2)
    · rintro (⟨hp,hn⟩|hp)
      · exact outside_change adj h hp hn
      · exact g hp

lemma forward {K i : ℕ} (hi : i < 8*K) : Switch (state K i) (state K (i+1)) := by
  obtain ⟨a,b⟩ := tile_in hi
  exact ⟨i,i+1,i,i+1,1-i%2,i%2,by omega,by omega,by omega,a,
    move (Or.inl ⟨rfl,rfl⟩) a b (by omega)⟩

lemma path {K t : ℕ} (ht : t ≤ 8*K) :
    Relation.ReflTransGen Switch (state K 0) (state K t) := by
  induction t with
  | zero => exact .refl
  | succ t ih => exact .tail (ih (by omega)) (forward ht)

end RankPath

/- Every move from the path stays on the path and changes the
index by one. A path staying strictly below the threshold is trapped
on the initial side of state 4K. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors

/- Two different rows and two different columns can form a switch
   only inside the band. They then have to be the same consecutive
   pair of indices. Their diagonal layers agree precisely at the two
   states bordering that edge of the path. -/
lemma identify {K a b c d t z w : ℕ} (hab : a < b) (hcd : c < d)
    (h : parity a b c d z w ⊆ state K t) :
    a < 8*K ∧ b = a+1 ∧ c = a ∧ d = a+1 ∧
    ((t = a ∧ z = 1-a%2 ∧ w = a%2) ∨ (t = a+1 ∧ z = a%2 ∧ w = 1-a%2)) := by
  simp only [parity, Set.insert_subset_iff, Set.singleton_subset_iff] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨b1,e1⟩ := core_corner h1 h3 h2 hab.ne hcd.ne
  obtain ⟨b2,e2⟩ := core_corner h2 h4 h1 hab.ne hcd.ne'
  obtain ⟨b3,_⟩ := core_corner h3 h1 h4 hab.ne' hcd.ne
  obtain ⟨b4,e4⟩ := core_corner h4 h2 h3 hab.ne' hcd.ne'
  unfold band at b1 b2 b3 b4
  have eb : b = a+1 := by omega
  have ec : c = a := by omega
  have ed : d = a+1 := by omega
  subst b c d
  refine ⟨by omega,rfl,rfl,rfl,?_⟩
  simp [layer,diag,rail] at e1 e2 e4
  split_ifs at * <;> omega

lemma neighbors {K t : ℕ} {S : Table} (h : Switch (state K t) S) :
    ∃ u, u ≤ 8*K ∧ u ≤ t+1 ∧ S = state K u := by
  obtain ⟨a,b,c,d,z,w,hab,hcd,hzw,h,_,e⟩ := h
  obtain ⟨ha,eb,ec,ed,q⟩ := identify hab hcd h
  subst b c d
  obtain ⟨h1,h2⟩ := tile_in ha
  rcases q with ⟨et,ez,ew⟩|⟨et,ez,ew⟩ <;> subst t z w
  · exact ⟨a+1,ha,le_rfl,e.trans (move (Or.inl ⟨rfl,rfl⟩) h1 h2 hzw).2.symm⟩
  · exact ⟨a,ha.le,by omega,e.trans (move (Or.inr ⟨rfl,rfl⟩) h2 h1 hzw).2.symm⟩

lemma before {K : ℕ} (hk : 0 < K) {S : Table}
    (h : Relation.ReflTransGen (fun U V => Switch U V ∧ boxRank V < boxRank (state K 0) + K)
      (state K 0) S) : ∃ t, t < 4*K ∧ S = state K t := by
  induction h with
  | refl => exact ⟨0,by omega,rfl⟩
  | tail h s ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    obtain ⟨u,_,hu,rfl⟩ := neighbors s.1
    have r := s.2
    rw [exact_rank, exact_rank, bad_start] at r
    refine ⟨u,?_,rfl⟩
    by_contra! hge
    have e : u = 4*K := by omega
    rw [e,bad_middle] at r
    omega

lemma different {K t : ℕ} (ht : t < 4*K) : state K (8*K) ≠ state K t := by
  intro e
  have h : (t,t,layer t t t) ∈ state K t := at_state.mpr (Or.inl ⟨by unfold band; omega,rfl⟩)
  rw [← e] at h
  have eq := ((core (K := K) (x := t) (y := t) (by omega) (by omega)).mp h).2
  simp [layer,diag,show t ≠ 8*K by omega] at eq
  omega

end RankPath

open RankPath OMA.S_mdf_002_c_rank_barriers_binary_tensors

theorem OMA.solution : type_of% @OMA.S_mdf_002_c_rank_barriers_binary_tensors.main := by
  intro K hk
  refine ⟨side K,by unfold side; omega,state K 0,state K (8*K),inside _ _,inside _ _,?_,
    path le_rfl,?_⟩
  · rw [exact_rank,exact_rank,bad_start,bad_finish]
  · intro h
    obtain ⟨t, ht, e⟩ := before hk h
    exact different ht e
