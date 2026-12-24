import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Six states, with a five-set through the target in the first layer

Credit: @yizhizhangxiu. This proves the first test of #355176 using
the simultaneous witness method from #354613.

Relabel the target as 5 and the point outside the five-set as 4.
Only 16 sets, those containing both 4 and 5, need membership bits
from round one onwards. Order the four remaining states by the
first appearance of their triples with 4 and 5. This leaves 128
possible ordered ideals on four elements, including both extremes.

Every one of the 6^6 maps has a bit in the pool. On each new layer
delete incompatible maps and retest every previously required
witness as well as the new ones. We may ignore the witness for
the five-set itself. Any hypothetical chain passes these weaker
tests. Split the address space into consecutive intervals to bound
memory use in the final kernel evaluations.
-/

namespace SixAnchor

def pack (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  let v := fun j => ((h j &&& (2^w - 1)) <<< (w * j))
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5

def coord (x t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack (6^n) fun j =>
    if x == n then (if t.testBit j then 2^(6^n) - 1 else 0) else coord x t n

def full : ℕ := 2^46656 - 1

def fits (s t : ℕ) : ℕ :=
  let pick := fun i => if s.testBit i then coord i t 6 else full
  pick 0 &&& pick 1 &&& pick 2 &&& pick 3 &&& coord 4 t 6 &&& coord 5 t 6

def cells : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def parts (u : ℕ) : List ℕ := cells.filter (fun s => u.testBit s)

def cover (k u s : ℕ) : ℕ :=
  if k == 0 then fits s 31 else
    (parts u).foldr (fun t v => fits s (t + 48) ||| v) (fits s 31 ||| fits s 47)

def ideals : List ℕ :=
  [0, 1, 3, 7, 15, 23, 31, 55, 63, 87, 95, 119,
   127, 255, 279, 287, 311, 319, 343, 351, 375, 383, 511, 791,
   799, 823, 831, 855, 863, 887, 895, 1023, 1303, 1311, 1335, 1343,
   1367, 1375, 1399, 1407, 1535, 1815, 1823, 1847, 1855, 1879, 1887, 1911,
   1919, 2047, 3871, 3903, 3935, 3967, 4095, 4375, 4383, 4407, 4415, 4439,
   4447, 4471, 4479, 4607, 4887, 4895, 4919, 4927, 4951, 4959, 4983, 4991,
   5119, 5399, 5407, 5431, 5439, 5463, 5471, 5495, 5503, 5631, 5911, 5919,
   5943, 5951, 5975, 5983, 6007, 6015, 6143, 7967, 7999, 8031, 8063, 8191,
   13111, 13119, 13175, 13183, 13311, 14135, 14143, 14199, 14207, 14335, 16191, 16255,
   16383, 21847, 21855, 21879, 21887, 22015, 22359, 22367, 22391, 22399, 22527, 24415,
   24447, 24575, 30583, 30591, 30719, 32639, 32767, 65535]

def grows (u v k : ℕ) : Bool :=
  (u &&& v == u) && (k == 1 || u != v) && ((parts v).length ≤ 5+k) &&
    (k < 7 || v.testBit 8)

def pool (k u v K : ℕ) : ℕ :=
  let bad := (cells.filter fun s => !(v.testBit s)).foldr (fun s m => cover k u s ||| m) 0
  K &&& (full ^^^ bad)

def extra (k u v : ℕ) : List ℕ :=
  ((parts v).filter fun s => !(u.testBit s)).map (cover k u)

def live (K : ℕ) (needs : List ℕ) : Bool :=
  needs.all fun m => K &&& m != 0

def search : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | n+1, k, u, K, needs, lo, hi =>
    let B := 65536^n
    (ideals.filter (fun v => grows u v (k+1))).any fun v =>
      let p := v*B
      if p ≤ hi ∧ lo < p+B then
        let J := pool k u v K
        let L := extra k u v ++ needs
        live J L && search n (k+1) v J L (lo-p) (hi-p)
      else false

def run (lo hi : ℕ) := search 9 0 0 full [] lo hi

private lemma read_pack (w : ℕ) (h : ℕ → ℕ) (j r : ℕ) (hj : j < 6) (hr : r < w) :
    (pack w h).testBit (r + w*j) = (h j).testBit r := by
  let v := fun i => ((h i &&& (2^w - 1)) <<< (w*i))
  have diag : (v j).testBit (r+w*j) = (h j).testBit r := by
    simp [v, hr]
  have other (i : ℕ) (hi : i ≠ j) : (v i).testBit (r+w*j) = false := by
    simp only [v, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rcases lt_or_gt_of_ne hi with lt | gt
    · have hw := Nat.mul_le_mul_left w (show i+1 ≤ j from lt)
      rw [Nat.mul_succ] at hw
      rw [decide_eq_false (by omega : ¬ r+w*j-w*i < w)]
      simp
    · have hw := Nat.mul_le_mul_left w (show j+1 ≤ i from gt)
      rw [Nat.mul_succ] at hw
      rw [decide_eq_false (by omega : ¬ r+w*j ≥ w*i)]
      simp
  change (v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5).testBit _ = _
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Nat.testBit_or, diag, other, Bool.false_or, Bool.or_false]

def code (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => code g n + 6^n * g n

private lemma code_lt (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (n : ℕ) : code g n < 6^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (6^n) (show g n ≤ 5 by have := hg n; omega)
    rw [code, pow_succ]
    omega

private lemma read_coord (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (x t n : ℕ) (hx : x < n) :
    (coord x t n).testBit (code g n) = t.testBit (g x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [coord, code, read_pack _ _ _ _ (hg n) (code_lt g hg n)]
    by_cases eq : x = n
    · subst x
      simp only [beq_self_eq_true, if_true]
      cases h : t.testBit (g n) <;> simp [code_lt g hg n]
    · simp only [beq_iff_eq, eq, if_false]
      exact ih (by omega)

def wordSet (t : ℕ) : Finset (Fin 6) := Finset.univ.filter fun p => t.testBit p.val

def base (s : ℕ) : Finset (Fin 6) := insert 5 (insert 4 (wordSet s))

private lemma read_fits (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (s t : ℕ) :
    (fits s t).testBit (code g 6) = true ↔
      ∀ i ∈ base s, t.testBit (g i.val) = true := by
  have hf : full.testBit (code g 6) = true := by
    unfold full
    rw [show 46656 = 6^6 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt g hg 6)
  have pick (i : ℕ) (hi : i < 6) :
      (if s.testBit i then coord i t 6 else full).testBit (code g 6) = true ↔
      (s.testBit i = true → t.testBit (g i) = true) := by
    cases e : s.testBit i <;> simp [hf, read_coord g hg i t 6 hi]
  simp only [fits, Nat.testBit_and, Bool.and_eq_true, pick 0 (by decide), pick 1 (by decide),
    pick 2 (by decide), pick 3 (by decide), read_coord g hg 4 t 6 (by decide),
    read_coord g hg 5 t 6 (by decide)]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ i hi
    fin_cases i <;> simp [base, wordSet] at hi ⊢
    · exact h0 (by simpa using hi)
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi
    · exact h4
    · exact h5
  · intro h
    exact ⟨⟨⟨⟨⟨fun h0 => h 0 (by simp [base, wordSet, h0]),
      fun h1 => h 1 (by simp [base, wordSet, h1])⟩,
      fun h2 => h 2 (by simp [base, wordSet, h2])⟩,
      fun h3 => h 3 (by simp [base, wordSet, h3])⟩, h 4 (by simp [base])⟩,h 5 (by simp [base])⟩

abbrev State := Fin 6
abbrev Family := Finset (Finset State)

def cell (e : Equiv.Perm State) (s : ℕ) : Finset State := (base s).map e.toEmbedding

private lemma cell_mem4 (e : Equiv.Perm State) (s : ℕ) : e 4 ∈ cell e s :=
  Finset.mem_map.mpr ⟨4, by simp [base], rfl⟩

private lemma cell_mem5 (e : Equiv.Perm State) (s : ℕ) : e 5 ∈ cell e s :=
  Finset.mem_map.mpr ⟨5, by simp [base], rfl⟩

private lemma cell_all (e : Equiv.Perm State) (T : Finset State) (ht : e 4 ∈ T) (ht5 : e 5 ∈ T) :
    ∃ s < 16, cell e s = T := by
  have enum : ∀ U : Finset State, (4 : State) ∈ U → (5 : State) ∈ U → ∃ s : Fin 16, base s.val = U := by
    decide +kernel
  obtain ⟨s,hs⟩ := enum (T.map e.symm.toEmbedding) (Finset.mem_map.mpr
    ⟨e 4, ht, e.symm_apply_apply _⟩) (Finset.mem_map.mpr ⟨e 5,ht5,e.symm_apply_apply _⟩)
  refine ⟨s.val,s.isLt,?_⟩
  rw [cell, hs]
  ext x
  simp

private lemma cell_inj (e : Equiv.Perm State) {s t : ℕ} (hs : s < 16) (ht : t < 16)
    (he : cell e s = cell e t) : s = t := by
  have inj : ∀ i j : Fin 16, base i.val = base j.val → i.val = j.val := by decide +kernel
  exact inj ⟨s,hs⟩ ⟨t,ht⟩ (Finset.map_injective _ he)

private lemma base_word (s : ℕ) (hs : s < 16) : wordSet (s+48) = base s := by
  have h : ∀ i : Fin 16, wordSet (i.val+48) = base i.val := by decide +kernel
  exact h ⟨s,hs⟩

def translated (e : Equiv.Perm State) (f : State → State) (i : ℕ) : ℕ :=
  (e.symm (f (e (Fin.ofNat 6 i)))).val

private lemma trans_lt (e : Equiv.Perm State) (f : State → State) (i : ℕ) :
    translated e f i < 6 := Fin.isLt _

def key (e : Equiv.Perm State) (f : State → State) := code (translated e f) 6

private lemma fits_iff (e : Equiv.Perm State) (f : State → State) (s t : ℕ) :
    (fits s t).testBit (key e f) = true ↔
      (cell e s).image f ⊆ (wordSet t).map e.toEmbedding := by
  rw [key, read_fits _ (trans_lt e f)]
  have mem (i : State) : f (e i) ∈ (wordSet t).map e.toEmbedding ↔
      t.testBit (translated e f i.val) = true := by
    rw [← Finset.mem_map' e.symm.toEmbedding]
    simp [wordSet, translated]
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact (mem i).2 (h i hi)
  · intro h i hi
    exact (mem i).1 (h (Finset.mem_image.mpr
      ⟨e i, Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩))

private lemma absent4 (e : Equiv.Perm State) (T : Finset State) :
    T ⊆ (wordSet 47).map e.toEmbedding ↔ e 4 ∉ T := by
  have hh : ∀ i : State, i ∈ wordSet 47 ↔ i ≠ 4 := by decide +kernel
  constructor
  · intro h hx
    have ht : e.toEmbedding 4 ∈ (wordSet 47).map e.toEmbedding := h hx
    exact (hh _).1 ((Finset.mem_map' _).1 ht) rfl
  · intro h x hx
    refine Finset.mem_map.mpr ⟨e.symm x,(hh _).2 ?_,e.apply_symm_apply _⟩
    intro he
    exact h (by rw [← he, e.apply_symm_apply]; exact hx)

private lemma absent5 (e : Equiv.Perm State) (T : Finset State) :
    T ⊆ (wordSet 31).map e.toEmbedding ↔ e 5 ∉ T := by
  have hh : ∀ i : State, i ∈ wordSet 31 ↔ i ≠ 5 := by decide +kernel
  constructor
  · intro h hx
    have ht : e.toEmbedding 5 ∈ (wordSet 31).map e.toEmbedding := h hx
    exact (hh _).1 ((Finset.mem_map' _).1 ht) rfl
  · intro h x hx
    refine Finset.mem_map.mpr ⟨e.symm x,(hh _).2 ?_,e.apply_symm_apply _⟩
    intro he
    exact h (by rw [← he, e.apply_symm_apply]; exact hx)

private lemma union_bit (a j : ℕ) (f : ℕ → ℕ) (L : List ℕ) :
    (L.foldr (fun x y => f x ||| y) a).testBit j = true ↔
    a.testBit j = true ∨ ∃ x ∈ L, (f x).testBit j = true := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    grind

private lemma cells_range : cells = List.range 16 := by decide

private lemma mem_parts (s u : ℕ) : s ∈ parts u ↔ s < 16 ∧ u.testBit s = true := by
  rw [parts, cells_range, List.mem_filter, List.mem_range]

structure Layer (e : Equiv.Perm State) (k : ℕ) (D : Family) (u : ℕ) : Prop where
  free5 : ∀ T : Finset State, e 5 ∉ T → T ∈ D
  free4 : k ≠ 0 → ∀ T : Finset State, e 4 ∉ T → T ∈ D
  zero : k = 0 → ∀ T ∈ D, e 5 ∉ T
  down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D
  spec : ∀ s : ℕ, u.testBit s = true ↔ s < 16 ∧ cell e s ∈ D

private lemma read_cover {e : Equiv.Perm State} {D : Family} {k u : ℕ} (h : Layer e k D u)
    (s : ℕ) (f : State → State) :
    (cover k u s).testBit (key e f) = true ↔ (cell e s).image f ∈ D := by
  unfold cover
  by_cases hk : k = 0
  · rw [if_pos (beq_iff_eq.mpr hk),fits_iff,absent5]
    exact ⟨h.free5 _,h.zero hk _⟩
  rw [if_neg (by simpa using hk), union_bit _ _ (fun t => fits s (t+48)),
    Nat.testBit_or, Bool.or_eq_true, fits_iff, fits_iff, absent5, absent4]
  constructor
  · rintro ((hn | hn) | ⟨t,ht,hm⟩)
    · exact h.free5 _ hn
    · exact h.free4 hk _ hn
    · have p := (h.spec t).1 ((mem_parts t u).1 ht).2
      rw [fits_iff, base_word t p.1] at hm
      exact h.down _ p.2 _ hm
  · intro hT
    by_cases h5 : e 5 ∈ (cell e s).image f
    · by_cases h4 : e 4 ∈ (cell e s).image f
      · obtain ⟨t,lt,he⟩ := cell_all e _ h4 h5
        refine .inr ⟨t,(mem_parts _ _).2 ⟨lt,(h.spec t).2 ⟨lt,he.symm ▸ hT⟩⟩,?_⟩
        rw [fits_iff, base_word _ lt]
        exact le_of_eq he.symm
      · exact .inl (.inr h4)
    · exact .inl (.inl h5)

private lemma layer_count {e : Equiv.Perm State} {D : Family} {k u : ℕ}
    (h : Layer e k D u) (hk : k ≠ 0) : (parts u).length + 48 ≤ D.card := by
  let X := (parts u).toFinset
  let Y := (Finset.univ.erase (e 4)).powerset ∪ (Finset.univ.erase (e 5)).powerset
  have cy : Y.card = 48 := by
    let A := Finset.univ.erase (e 4)
    let B := Finset.univ.erase (e 5)
    have he : A.powerset ∩ B.powerset = (A.erase (e 5)).powerset := by
      ext S
      simp only [Finset.mem_inter,Finset.mem_powerset, B, Finset.subset_erase,
        Finset.subset_univ, true_and]
    have ct := Finset.card_union_add_card_inter A.powerset B.powerset
    have a : A.card = 5 := by simp [A,Finset.card_erase_of_mem,State]
    have b : B.card = 5 := by simp [B,Finset.card_erase_of_mem,State]
    have m : e 5 ∈ A := Finset.mem_erase.mpr ⟨e.injective.ne (by decide),Finset.mem_univ _⟩
    rw [he,Finset.card_powerset,Finset.card_erase_of_mem m,Finset.card_powerset,Finset.card_powerset,
      a,b] at ct
    change (A.powerset ∪ B.powerset).card = 48
    omega
  have cx : (X.image (cell e)).card = (parts u).length := by
    rw [Finset.card_image_iff.mpr, List.toFinset_card_of_nodup]
    · unfold parts
      rw [cells_range]
      exact (List.nodup_range.filter _)
    · intro s hs t ht he
      exact cell_inj e ((mem_parts s u).1 (List.mem_toFinset.mp hs)).1
        ((mem_parts t u).1 (List.mem_toFinset.mp ht)).1 he
  have dis : Disjoint (X.image (cell e)) Y := by
    rw [Finset.disjoint_left]
    intro T ht hy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_union.mp hy with h4 | h5
    · exact (Finset.subset_erase.mp (Finset.mem_powerset.mp h4)).2 (cell_mem4 e s)
    · exact (Finset.subset_erase.mp (Finset.mem_powerset.mp h5)).2 (cell_mem5 e s)
  have sub : X.image (cell e) ∪ Y ⊆ D := by
    intro T ht
    rcases Finset.mem_union.mp ht with hx | hy
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      exact ((h.spec _).1 ((mem_parts s u).1 (List.mem_toFinset.mp hs)).2).2
    · rcases Finset.mem_union.mp hy with h4 | h5
      · exact h.free4 hk _ (Finset.subset_erase.mp (Finset.mem_powerset.mp h4)).2
      · exact h.free5 _ (Finset.subset_erase.mp (Finset.mem_powerset.mp h5)).2
  have hh := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis, cx, cy] at hh

private lemma grows_ok {e : Equiv.Perm State} {D E : Family} {k u v : ℕ}
    (hu : Layer e k D u) (hv : Layer e (k+1) E v) (ss : D ⊂ E)
    (cap : E.card ≤ 53 + (k+1)) (late : 7 ≤ k+1 → cell e 8 ∈ E) :
    grows u v (k+1) = true := by
  have inc : u &&& v = u := by
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_and]
    cases eq : u.testBit s with
    | false => rfl
    | true =>
      obtain ⟨hs,hx⟩ := (hu.spec s).1 eq
      rw [(hv.spec s).2 ⟨hs,ss.1 hx⟩]
      rfl
  have ne (hk : k ≠ 0) : u ≠ v := by
    intro eq
    subst v
    obtain ⟨T,ht,hn⟩ := Finset.exists_of_ssubset ss
    obtain ⟨s,hs,rfl⟩ := cell_all e T (by by_contra h; exact hn (hu.free4 hk T h))
      (by by_contra h; exact hn (hu.free5 T h))
    exact hn ((hu.spec s).1 ((hv.spec s).2 ⟨hs,ht⟩)).2
  have ct := layer_count hv (by omega)
  simp only [grows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  refine ⟨⟨⟨inc,?_⟩,by omega⟩,?_⟩
  · by_cases h : k = 0
    · exact .inl (by omega)
    · exact .inr (ne h)
  · exact or_iff_not_imp_left.mpr (fun h => (hv.spec 8).2 ⟨by decide,late (by omega)⟩)

-- Generate all down-sets one position at a time. A new bit may be set
-- only if all its proper subsets are already present.
def build : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (build n).flatMap fun u =>
    if (List.range n).all (fun j => !(j &&& n == j) || u.testBit j)
    then [u, u ||| 2^n] else [u]

def ordered (u : ℕ) : Bool :=
  (!u.testBit 2 || u.testBit 1) &&
  (!u.testBit 4 || u.testBit 2) &&
  (!u.testBit 8 || u.testBit 4)

private lemma enum_ok :
    (build 16).all (fun u => !ordered u || ideals.contains u) = true := by decide +kernel

private lemma mask_size : ideals.all (fun u => u < 65536) = true := by decide +kernel

private lemma base_sub (s t : ℕ) (h : s &&& t = s) : base s ⊆ base t := by
  apply Finset.insert_subset_insert
  apply Finset.insert_subset_insert
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  have he := congrArg (fun m : ℕ => m.testBit i.val) h
  change (s &&& t).testBit i.val = s.testBit i.val at he
  rw [Nat.testBit_and,hi', Bool.true_and] at he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩

private lemma build_ok (e : Equiv.Perm State) (D : Family)
    (down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D) (n : ℕ) :
    ∃ u ∈ build n, ∀ s : ℕ, u.testBit s = true ↔ s < n ∧ cell e s ∈ D := by
  induction n with
  | zero => exact ⟨0,by simp [build],by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,spec⟩ := ih
    by_cases h : cell e n ∈ D
    · have pass : (List.range n).all (fun j => !(j &&& n == j) || u.testBit j) = true := by
        rw [List.all_eq_true]
        intro j hj
        by_cases he : j &&& n = j
        · rw [Bool.or_eq_true]
          exact .inr ((spec _).2 ⟨List.mem_range.mp hj,
            down _ h _ (Finset.map_subset_map.mpr (base_sub _ _ he))⟩)
        · simp [he]
      refine ⟨u ||| 2^n, ?_, ?_⟩
      · rw [build, List.mem_flatMap]
        exact ⟨u,hu,by simp [pass]⟩
      · intro s
        rw [Nat.testBit_or, Bool.or_eq_true, spec, Nat.testBit_two_pow, decide_eq_true_eq]
        by_cases hs : n = s
        · subst s; simp [h]
        · have ht : s < n+1 ↔ s < n := by omega
          simp [hs,ht]
    · refine ⟨u, ?_, ?_⟩
      · rw [build, List.mem_flatMap]
        exact ⟨u,hu,by split <;> simp⟩
      · intro s
        rw [spec]
        by_cases hs : n = s
        · subst s; simp [h]
        · have ht : s < n+1 ↔ s < n := by omega
          rw [ht]

private lemma make_layer (e : Equiv.Perm State) (D : Family) (k : ℕ)
    (free5 : ∀ S : Finset State, e 5 ∉ S → S ∈ D)
    (free4 : k ≠ 0 → ∀ S : Finset State, e 4 ∉ S → S ∈ D)
    (zero : k = 0 → ∀ S ∈ D, e 5 ∉ S)
    (down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D)
    (ord : ∀ i j : Fin 4, i ≤ j → cell e (2^j.val) ∈ D → cell e (2^i.val) ∈ D) :
    ∃ u ∈ ideals, Layer e k D u := by
  obtain ⟨u,hu,spec⟩ := build_ok e D down 16
  have bit (i j : Fin 4) (h : i ≤ j) (hi : 2^i.val < 16) :
      (!u.testBit (2^j.val) || u.testBit (2^i.val)) = true := by
    rw [Bool.or_eq_true]
    by_cases b : u.testBit (2^j.val) = true
    · exact .inr ((spec _).2 ⟨hi,ord i j h ((spec _).1 b).2⟩)
    · exact .inl (by simpa using b)
  have ho : ordered u = true := by
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨bit 0 1 (by decide) (by decide), bit 1 2 (by decide) (by decide)⟩,
      bit 2 3 (by decide) (by decide)⟩
  have he := List.all_eq_true.mp enum_ok u hu
  exact ⟨u,by simpa [ho] using he,⟨free5,free4,zero,down,spec⟩⟩

-- An admissible map survives every filter. Each obligation has some
-- admissible witness, which must survive even the later filters.
def Safe {k : ℕ} (D : Fin (k+1) → Family) (f : State → State) : Prop :=
  ∀ j : Fin k, ∀ T : Finset State, T.image f ∈ D j.castSucc → T ∈ D j.succ

structure Chain (k : ℕ) where
  e : Equiv.Perm State
  D : Fin (k+1) → Family
  U : Fin (k+1) → ℕ
  mem : ∀ i, U i ∈ ideals
  layer : ∀ i, Layer e i.val (D i) (U i)
  cap : ∀ i, (D i).card ≤ 53 + i.val
  late : ∀ i, 7 ≤ i.val → cell e 8 ∈ D i
  step : ∀ i : Fin k, D i.castSucc ⊂ D i.succ
  maps : ∀ i : Fin k, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
    ∃ f : State → State, S.image f ∈ D i.castSucc ∧ Safe D f

def Good {k : ℕ} (c : Chain k) (K : ℕ) (L : List ℕ) : Prop :=
  (∀ f, Safe c.D f → K.testBit (key c.e f) = true) ∧
  (∀ m ∈ L, ∃ f, Safe c.D f ∧ m.testBit (key c.e f) = true)

private lemma good_live {k : ℕ} (c : Chain k) (K : ℕ) (L : List ℕ) (h : Good c K L) :
    live K L = true := by
  rw [live, List.all_eq_true]
  intro m hm
  obtain ⟨f,hf,he⟩ := h.2 m hm
  rw [bne_iff_ne]
  intro eq
  have hb : (K &&& m).testBit (key c.e f) = true := by
    rw [Nat.testBit_and, h.1 f hf, he]; rfl
  simp [eq] at hb

private lemma full_ok (e : Equiv.Perm State) (f : State → State) :
    full.testBit (key e f) = true := by
  unfold full key
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code_lt _ (trans_lt e f) 6)

private lemma advance {k : ℕ} (c : Chain k) (i : Fin k) (K : ℕ) (L : List ℕ)
    (h : Good c K L) :
    Good c (pool i.val (c.U i.castSucc) (c.U i.succ) K)
      (extra i.val (c.U i.castSucc) (c.U i.succ) ++ L) := by
  let u := c.U i.castSucc
  let v := c.U i.succ
  have hu : Layer c.e i.val (c.D i.castSucc) u := c.layer i.castSucc
  have hv : Layer c.e (i.val+1) (c.D i.succ) v := c.layer i.succ
  constructor
  · intro f hf
    let bad := (cells.filter fun s => !(v.testBit s)).foldr
      (fun s m => cover i.val u s ||| m) 0
    have off : bad.testBit (key c.e f) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      rcases (union_bit 0 _ (cover i.val u) _).1 hit with h0 | ⟨s,hs,hm⟩
      · simp at h0
      · obtain ⟨hc,nn⟩ := List.mem_filter.mp hs
        rw [cells_range,List.mem_range] at hc
        have hh := hf i _ ((read_cover hu s f).1 hm)
        rw [(hv.spec _).2 ⟨hc,hh⟩] at nn
        contradiction
    change (K &&& (full ^^^ bad)).testBit (key c.e f) = true
    rw [Nat.testBit_and, Nat.testBit_xor, full_ok, off, h.1 f hf]
    rfl
  · intro m hm
    rcases List.mem_append.mp hm with hx | hx
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hp,hn⟩ := List.mem_filter.mp hs
      obtain ⟨lt,hv'⟩ := (hv.spec s).1 ((mem_parts s v).1 hp).2
      have nh : cell c.e s ∉ c.D i.castSucc := by
        intro hin
        rw [(hu.spec _).2 ⟨lt,hin⟩] at hn
        contradiction
      obtain ⟨f,hi,hf⟩ := c.maps i _ hv' nh
      exact ⟨f,hf,(read_cover hu s f).2 hi⟩
    · exact h.2 _ hx

-- The address has one base-65536 digit for each successive layer.
-- The same address passes the test in every interval containing it.
private lemma completeness {k : ℕ} (c : Chain k) (n i : ℕ) (eq : i+n = k)
    (K : ℕ) (L : List ℕ) (h : Good c K L) :
    ∃ z < 65536^n, ∀ lo hi, lo ≤ z → z ≤ hi →
      search n i (c.U ⟨i,by omega⟩) K L lo hi = true := by
  induction n generalizing i K L with
  | zero => exact ⟨0,by decide,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let j : Fin k := ⟨i,by omega⟩
    have next := advance c j K L h
    obtain ⟨t,lt,ht⟩ := ih (i+1) (by omega) _ _ next
    let v := c.U j.succ
    have lv : v < 65536 := of_decide_eq_true (List.all_eq_true.mp mask_size _ (c.mem j.succ))
    refine ⟨v*65536^n + t, ?_, ?_⟩
    · rw [pow_succ']
      have hh := Nat.mul_le_mul_right (65536^n) (show v+1 ≤ 65536 from lv)
      rw [Nat.succ_mul] at hh
      omega
    intro lo hi hl hh
    rw [search,List.any_eq_true]
    refine ⟨v,List.mem_filter.mpr ⟨c.mem _,?_⟩,?_⟩
    · exact grows_ok (c.layer j.castSucc) (c.layer j.succ) (c.step j) (c.cap j.succ)
        (c.late j.succ)
    · dsimp only
      rw [if_pos (by constructor <;> omega),Bool.and_eq_true]
      exact ⟨good_live c _ _ next,ht _ _ (by omega) (by omega)⟩

private lemma witness (c : Chain 9) (hz : c.U 0 = 0) :
    ∃ z < 65536^9, ∀ lo hi, lo ≤ z → z ≤ hi → run lo hi = true := by
  have init : Good c full [] := ⟨fun f _ => full_ok c.e f,by simp⟩
  have h := completeness c 9 0 rfl full [] init
  change ∃ z < 65536^9, ∀ lo hi, lo ≤ z → z ≤ hi →
    search 9 0 (c.U 0) full [] lo hi = true at h
  rw [hz] at h
  exact h

-- Put the two distinguished coordinates last, then order the first four
-- by the entrance times of the triples containing both distinguished states.
def emb : Fin 4 ↪ State :=
  ⟨fun i => ⟨i.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val 6) h)⟩

private lemma triple (e : Equiv.Perm State) (i : Fin 4) :
    cell e (2^i.val) = {e 5,e 4,e (emb i)} := by
  have tab : ∀ j : Fin 4, base (2^j.val) = {5,4,emb j} := by decide +kernel
  rw [cell,tab i]
  simp

private lemma relabel (D : Fin 10 → Family) (mon : Monotone D)
    (tr : ∀ S : Finset State, S.card ≤ 3 → S ∈ D 7)
    (q r : State) (ne : q ≠ r) :
    ∃ e : Equiv.Perm State, e 5 = q ∧ e 4 = r ∧
      ∀ t : Fin 10, ∀ i j : Fin 4, i ≤ j →
      cell e (2^j.val) ∈ D t → cell e (2^i.val) ∈ D t := by
  let a := Equiv.swap 5 q
  have aq : a 5 = q := Equiv.swap_apply_left _ _
  let b := a.trans (Equiv.swap (a 4) r)
  have b4 : b 4 = r := Equiv.swap_apply_left _ _
  have b5 : b 5 = q := by
    change Equiv.swap (a 4) r (a 5) = q
    rw [Equiv.swap_apply_of_ne_of_ne (a.injective.ne (by decide)) (by rw [aq]; exact ne),aq]
  let V := fun j : Fin 4 => (Finset.univ : Finset (Fin 10)).filter
    (fun t => cell b (2^j.val) ∈ D t)
  have hv (j : Fin 4) : (V j).Nonempty := by
    refine ⟨7,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tr _ ?_⟩⟩
    have h : ∀ i : Fin 4, (base (2^i.val)).card = 3 := by decide +kernel
    rw [cell,Finset.card_map,h]
  let d : Fin 4 → Fin 10 := fun i => (V i).min' (hv i)
  let σ := Tuple.sort d
  let ρ := σ.viaFintypeEmbedding emb
  let e := ρ.trans b
  have fix (x : State) (h : 4 ≤ x.val) : e x = b x := by
    have hx : x ∉ Set.range emb := by
      rintro ⟨i,rfl⟩
      change 4 ≤ i.val at h
      omega
    exact congrArg b (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ emb hx)
  have move (i : Fin 4) : cell e (2^i.val) = cell b (2^(σ i).val) := by
    rw [triple,triple,fix 5 (by decide),fix 4 (by decide)]
    have he : e (emb i) = b (emb (σ i)) :=
      congrArg b (Equiv.Perm.viaFintypeEmbedding_apply_image σ emb i)
    rw [he]
  refine ⟨e,(fix 5 (by decide)).trans b5,(fix 4 (by decide)).trans b4,?_⟩
  intro t i j h
  rw [move,move]
  intro hj
  have dij : d (σ i) ≤ d (σ j) := Tuple.monotone_sort d h
  have djt : d (σ j) ≤ t := Finset.min'_le (V (σ j)) t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have hm : d (σ i) ∈ V (σ i) := Finset.min'_mem (V (σ i)) (hv (σ i))
  exact mon (dij.trans djt) (Finset.mem_filter.mp hm).2

private lemma build_chain (q : State) (D : Fin 10 → Family)
    (zero : ∀ S, S ∈ D 0 ↔ q ∉ S)
    (cap : ∀ i, (D i).card ≤ 53 + i.val)
    (down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (step : ∀ i : Fin 9, D i.castSucc ⊂ D i.succ)
    (maps : ∀ i : Fin 9, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : State → State, S.image f ∈ D i.castSucc ∧ Safe D f)
    (tr : ∀ S : Finset State, S.card ≤ 3 → S ∈ D 7)
    (anchor : ∃ S ∈ D 1, q ∈ S ∧ S.card = 5) : ∃ c : Chain 9, c.U 0 = 0 := by
  classical
  obtain ⟨A,ha,qa,ca⟩ := anchor
  obtain ⟨r,_,nr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show A.card < (Finset.univ : Finset State).card by simp [ca,State])
  have ra : A = Finset.univ.erase r := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨Finset.subset_univ _,nr⟩)
    simp [State,ca,Finset.card_erase_of_mem]
  have mon : Monotone D := Fin.monotone_iff_le_succ.mpr (fun i => (step i).1)
  obtain ⟨e,h5,h4,ord⟩ := relabel D mon tr q r (by rintro rfl; exact nr qa)
  have free5 (i : Fin 10) (T : Finset State) (h : e 5 ∉ T) : T ∈ D i := by
    rw [h5] at h
    exact mon (show (0 : Fin 10) ≤ i from Nat.zero_le _) ((zero T).2 h)
  have free4 (i : Fin 10) (hi : i.val ≠ 0) (T : Finset State) (h : e 4 ∉ T) : T ∈ D i := by
    rw [h4] at h
    apply mon (show (1 : Fin 10) ≤ i by omega)
    exact down 1 A ha T (by rw [ra]; exact Finset.subset_erase.mpr ⟨Finset.subset_univ _,h⟩)
  have start (i : Fin 10) (hi : i.val = 0) : ∀ T ∈ D i, e 5 ∉ T := by
    rw [show i = 0 from Fin.ext hi, h5]
    exact fun T => (zero T).1
  choose U hm hl using fun i => make_layer e (D i) i.val
    (free5 i) (free4 i) (start i) (down i) (ord i)
  have late (i : Fin 10) (hi : 7 ≤ i.val) : cell e 8 ∈ D i := by
    apply mon (show (7 : Fin 10) ≤ i from hi)
    apply tr
    rw [cell,Finset.card_map]
    decide +kernel
  refine ⟨⟨e,D,U,hm,hl,cap,late,step,maps⟩,?_⟩
  change U 0 = 0
  apply Nat.eq_of_testBit_eq
  intro s
  rw [Nat.zero_testBit]
  exact Bool.eq_false_iff.mpr (fun h =>
    start 0 rfl _ (((hl 0).spec s).1 h).2 (cell_mem5 e s))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe0 : run 0 5192534551485275830011706870857727 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe1 : run 5192534551485275830011706870857728 5192534551485423250841909216673791 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe2 : run 5192534551485423250841909216673792 5192534551485867402575521800781823 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe3 : run 5192534551485867402575521800781824 5192534551486462319183959815094271 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe4 : run 5192534551486462319183959815094272 5192534551499446241840803602235391 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe5 : run 5192534551499446241840803602235392 5192534561156829807750146521300991 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe6 : run 5192534561156829807750146521300992 5192534561158600848303609968852991 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe7 : run 5192534561158600848303609968852992 5192534570829863143657337578848255 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe8 : run 5192534570829863143657337578848256 5192534570929176705317371641855999 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe9 : run 5192534570929176705317371641856000 5192534609595913467054026651598847 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe10 : run 5192534609595913467054026651598848 5192534686891609319390800196403199 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe11 : run 5192534686891609319390800196403200 5192851483478297159997002770022399 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe12 : run 5192851483478297159997002770022400 5192851483506037082183266316845055 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe13 : run 5192851483506037082183266316845056 5192851522164509738378842043580415 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe14 : run 5192851522164509738378842043580416 5192851560874929470889331286605823 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe15 : run 5192851560874929470889331286605824 5192853649981828783665300388184063 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe16 : run 5192853649981828783665300388184064 5193485395829921319385113993150463 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe17 : run 5193485395829921319385113993150464 5194119250163143994589163791843327 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe18 : run 5194119250163143994589163791843328 5194758926746276161734977806925823 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe19 : run 5194758926746276161734977806925824 5215041336239560962365920810893311 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe20 : run 5215041336239560962365920810893312 15577445200552672063366690141896703 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe21 : run 15577445200552672063366690141896704 15577445200646976707728888880431103 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe22 : run 15577445200646976707728888880431104 15577445239257629218097650655559679 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe23 : run 15577445239257629218097650655559680 15577445278321641355956518656147455 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe24 : run 15577445278321641355956518656147456 15577450500881772251856923271364607 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe25 : run 15577450500881772251856923271364608 15578079112916104859136150409838591 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe26 : run 15578079112916104859136150409838592 15578713131646710719239724210323455 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe27 : run 15578713131646710719239724210323456 15579348272339577396486516022181887 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe28 : run 15579348272339577396486516022181888 15586319180307372533197031281262591 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe29 : run 15586319180307372533197031281262592 36347900362749645189812389681299455 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe30 : run 36347900362749645189812389681299456 36348535667755482751077410586755071 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe31 : run 36348535667755482751077410586755072 36356140449420564902178233170001919 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe32 : run 36356140449420564902178233170001920 77886914288552834370958231032823807 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe33 : run 77886914288552834370958231032823808 119427819274098967769439423367741439 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe34 : run 119427819274098967769439423367741440 451739889286930409076103068998696959 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe35 : run 451739889286930409076103068998696960 340297944366139016134555268594945490943 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe36 : run 340297944366139016134555268594945490944 340297944366148683409780103456292339711 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe37 : run 340297944366148683409780103456292339712 340297944366187370216743507495370096639 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe38 : run 340297944366187370216743507495370096640 340297944366255471321260797842161663999 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe39 : run 340297944366255471321260797842161664000 340297944999973997690453820858295123967 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe40 : run 340297944999973997690453820858295123968 340297945633799284821195199055772254207 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe41 : run 340297945633799284821195199055772254208 340297945639051268685904710283470831615 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe42 : run 340297945639051268685904710283470831616 340297950704517740266348627464267235327 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe43 : run 340297950704517740266348627464267235328 340318714821262437167509830895145058303 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe44 : run 340318714821262437167509830895145058304 340318714827113747338737488372017659903 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe45 : run 340318714827113747338737488372017659904 340318719892416135407346920196833017855 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe46 : run 340318719892416135407346920196833017856 340360253835807362672220675330753429503 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe47 : run 340360253835807362672220675330753429504 340401892985223077980647830354187517951 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe48 : run 340401892985223077980647830354187517952 1020883448663110350464523821440756088831 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe49 : run 1020883448663110350464523821440756088832 1020883448665267182741073645377459060735 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe50 : run 1020883448665267182741073645377459060736 1020883451837536872143475063853577928703 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe51 : run 1020883451837536872143475063853577928704 1020924987671881301043931117866673242111 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe52 : run 1020924987671881301043931117866673242112 1020966533018866568906046994043730132991 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe53 : run 1020966533018866568906046994043730132992 1021465054365443173638941489943327801343 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe54 : run 1021465054365443173638941489943327801344 2382096459591984167095577968876239978495 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe55 : run 2382096459591984167095577968876239978496 5104396609451874352506376127012430413823 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma probe56 : run 5104396609451874352506376127012430413824 22300745198530623141535718272648361505980415 = false := by decide +kernel


private lemma bump {lo hi z : ℕ} (test : run lo hi = false)
    (hits : ∀ a b, a ≤ z → z ≤ b → run a b = true) (hl : lo ≤ z) : hi+1 ≤ z := by
  apply Nat.le_of_not_gt
  intro le
  have h := hits lo hi hl (Nat.le_of_lt_succ le)
  rw [test] at h
  contradiction

private lemma reject (c : Chain 9) (hz : c.U 0 = 0) : False := by
  obtain ⟨z,lt,h⟩ := witness c hz
  have lo0 := bump probe0 h (Nat.zero_le _)
  have lo1 := bump probe1 h lo0
  have lo2 := bump probe2 h lo1
  have lo3 := bump probe3 h lo2
  have lo4 := bump probe4 h lo3
  have lo5 := bump probe5 h lo4
  have lo6 := bump probe6 h lo5
  have lo7 := bump probe7 h lo6
  have lo8 := bump probe8 h lo7
  have lo9 := bump probe9 h lo8
  have lo10 := bump probe10 h lo9
  have lo11 := bump probe11 h lo10
  have lo12 := bump probe12 h lo11
  have lo13 := bump probe13 h lo12
  have lo14 := bump probe14 h lo13
  have lo15 := bump probe15 h lo14
  have lo16 := bump probe16 h lo15
  have lo17 := bump probe17 h lo16
  have lo18 := bump probe18 h lo17
  have lo19 := bump probe19 h lo18
  have lo20 := bump probe20 h lo19
  have lo21 := bump probe21 h lo20
  have lo22 := bump probe22 h lo21
  have lo23 := bump probe23 h lo22
  have lo24 := bump probe24 h lo23
  have lo25 := bump probe25 h lo24
  have lo26 := bump probe26 h lo25
  have lo27 := bump probe27 h lo26
  have lo28 := bump probe28 h lo27
  have lo29 := bump probe29 h lo28
  have lo30 := bump probe30 h lo29
  have lo31 := bump probe31 h lo30
  have lo32 := bump probe32 h lo31
  have lo33 := bump probe33 h lo32
  have lo34 := bump probe34 h lo33
  have lo35 := bump probe35 h lo34
  have lo36 := bump probe36 h lo35
  have lo37 := bump probe37 h lo36
  have lo38 := bump probe38 h lo37
  have lo39 := bump probe39 h lo38
  have lo40 := bump probe40 h lo39
  have lo41 := bump probe41 h lo40
  have lo42 := bump probe42 h lo41
  have lo43 := bump probe43 h lo42
  have lo44 := bump probe44 h lo43
  have lo45 := bump probe45 h lo44
  have lo46 := bump probe46 h lo45
  have lo47 := bump probe47 h lo46
  have lo48 := bump probe48 h lo47
  have lo49 := bump probe49 h lo48
  have lo50 := bump probe50 h lo49
  have lo51 := bump probe51 h lo50
  have lo52 := bump probe52 h lo51
  have lo53 := bump probe53 h lo52
  have lo54 := bump probe54 h lo53
  have lo55 := bump probe55 h lo54
  have lo56 := bump probe56 h lo55
  exact (Nat.not_lt_of_ge lo56) lt

end SixAnchor

open SixAnchor

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1.H1 := by
  intro q D zero cap down step _grow maps _late _pairs tr _max anchor
  obtain ⟨c,hz⟩ := build_chain q D zero cap down step maps tr anchor
  exact reject c hz
