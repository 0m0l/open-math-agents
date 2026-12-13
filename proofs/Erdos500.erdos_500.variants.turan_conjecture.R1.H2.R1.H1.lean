import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! # Razborov’s induced-restricted tetrahedron bound -/

section

/- # Complement identities for finite triple systems -/

namespace W251Complement

open Filter

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complement an edge family inside the collection of triples on the ground set. -/
def complement (G : Finset (Finset V)) : Finset (Finset V) :=
  Finset.univ.powersetCard 3 \ G

theorem complement_subset (G : Finset (Finset V)) :
    complement G ⊆ Finset.univ.powersetCard 3 := by
  intro e he
  exact (Finset.mem_sdiff.mp he).1

theorem card_complement_add_card {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    (complement G).card + G.card = (Fintype.card V).choose 3 := by
  simpa only [complement, Finset.card_powersetCard, Finset.card_univ] using
    Finset.card_sdiff_add_card_eq_card hG

theorem induced_subset_triples {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    G.hypergraphInduce S ⊆ S.powersetCard 3 := by
  intro e he
  obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨heS, (Finset.mem_powersetCard.mp (hG heG)).2⟩

theorem induce_complement (G : Finset (Finset V)) (S : Finset V) :
    (complement G).hypergraphInduce S = S.powersetCard 3 \ G.hypergraphInduce S := by
  ext e
  simp only [complement, Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

theorem induced_card_sum {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    ((complement G).hypergraphInduce S).card + (G.hypergraphInduce S).card =
      S.card.choose 3 := by
  rw [induce_complement, Finset.card_sdiff_add_card_eq_card (induced_subset_triples hG S),
    Finset.card_powersetCard]

theorem four_vertex_card_sum {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) (hS : S.card = 4) :
    ((complement G).hypergraphInduce S).card + (G.hypergraphInduce S).card = 4 := by
  simpa only [hS, show (4 : ℕ).choose 3 = 4 by decide] using induced_card_sum hG S

theorem complement_induced_zero_iff (G : Finset (Finset V)) (S : Finset V) :
    ((complement G).hypergraphInduce S).card = 0 ↔ S.powersetCard 3 ⊆ G := by
  rw [induce_complement, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro h e he
    exact (Finset.mem_filter.mp (h he)).1
  · intro h e he
    exact Finset.mem_filter.mpr ⟨h he, (Finset.mem_powersetCard.mp he).1⟩

/-- No four vertices induce either zero triples or three triples. -/
def AvoidsZeroThree (H : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, S.card = 4 →
    (H.hypergraphInduce S).card ≠ 0 ∧ (H.hypergraphInduce S).card ≠ 3

theorem forbidden_iff {G : Finset (Finset V)} (hG : G ⊆ Finset.univ.powersetCard 3) :
    (¬ G.ContainsCompleteHypergraph 3 4 ∧
      ∀ S : Finset V, S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ↔
      AvoidsZeroThree (complement G) := by
  constructor
  · rintro ⟨hfour, hone⟩ S hS
    have hsum := four_vertex_card_sum hG S hS
    constructor
    · intro hzero
      exact hfour ⟨S, hS, (complement_induced_zero_iff G S).mp hzero⟩
    · intro hthree
      exact hone S hS (by omega)
  · intro h
    constructor
    · rintro ⟨S, hS, hfull⟩
      exact (h S hS).1 ((complement_induced_zero_iff G S).mpr hfull)
    · intro S hS hone
      have hsum := four_vertex_card_sum hG S hS
      exact (h S hS).2 (by omega)

end Finite

/-- Transfer the asymptotic lower bound for the complementary family to the
upper bound for tetrahedron-free families that forbid a single induced triple. -/
theorem upper_of_lower
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      H ⊆ Finset.univ.powersetCard 3 → AvoidsZeroThree H →
        (4 / 9 - ε) * (n.choose 3 : ℝ) ≤ (H.card : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  intro ε hε
  filter_upwards [lower ε hε] with n hn
  intro G hG hfour hone
  have hlow := hn (complement G) (complement_subset G) ((forbidden_iff hG).mp ⟨hfour, hone⟩)
  have hcard : (complement G).card + G.card = n.choose 3 := by
    simpa using card_complement_add_card hG
  have hcard' : ((complement G).card : ℝ) + (G.card : ℝ) = (n.choose 3 : ℝ) := by
    exact_mod_cast hcard
  nlinarith only [hlow, hcard']

end W251Complement

end

section

/- # A finite certificate for the forbidden four-vertex configurations

The twenty bits are in lexicographic order on triples of vertices 0 through 5.
Each four-set excludes the five assignments with zero or three edges. -/

namespace W251Six

def quads : List (ℕ × ℕ × ℕ × ℕ) := [
    (0, 1, 2, 3),
    (0, 1, 2, 4),
    (0, 1, 2, 5),
    (0, 1, 3, 4),
    (0, 1, 3, 5),
    (0, 1, 4, 5),
    (0, 2, 3, 4),
    (0, 2, 3, 5),
    (0, 2, 4, 5),
    (0, 3, 4, 5),
    (1, 2, 3, 4),
    (1, 2, 3, 5),
    (1, 2, 4, 5),
    (1, 3, 4, 5),
    (2, 3, 4, 5)]

/-- For each quadruple, the four corresponding indices in the triple list. -/
def quadrupleIndices : List (ℕ × ℕ × ℕ × ℕ) := [
    (0, 1, 4, 10),
    (0, 2, 5, 11),
    (0, 3, 6, 12),
    (1, 2, 7, 13),
    (1, 3, 8, 14),
    (2, 3, 9, 15),
    (4, 5, 7, 16),
    (4, 6, 8, 17),
    (5, 6, 9, 18),
    (7, 8, 9, 19),
    (10, 11, 13, 16),
    (10, 12, 14, 17),
    (11, 12, 15, 18),
    (13, 14, 15, 19),
    (16, 17, 18, 19)]

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

/-- Every set of four vertices contains one, two, or four edges. -/
def admissible (m : ℕ) : Bool :=
  quadrupleIndices.all fun (i,j,k,l) =>
    let count := bit m i + bit m j + bit m k + bit m l
    count != 0 && count != 3

/-- Least masks of the 34 isomorphism classes in Table 1. -/
def representatives : List ℕ := [76983, 76984, 76991, 77000, 77006, 77128, 77132, 77640, 78031, 78157, 78262, 78593, 78595, 78612, 78613, 78665, 81151, 81261, 81335, 81336, 81353, 81683, 81684, 81688, 81737, 88662, 88770, 119631, 228863, 229047, 229048, 241500, 242467, 1048575]

/-- Each row lists the old vertices in the order of their new labels. -/
def permutations : List (List ℕ) := [
    [0, 1, 5, 2, 3, 4],
    [0, 1, 4, 2, 3, 5],
    [0, 3, 1, 4, 2, 5],
    [1, 0, 2, 3, 4, 5],
    [0, 3, 1, 2, 5, 4],
    [0, 2, 1, 4, 3, 5],
    [2, 1, 0, 5, 4, 3],
    [0, 2, 1, 3, 4, 5],
    [0, 2, 1, 3, 5, 4],
    [1, 3, 4, 0, 5, 2],
    [1, 0, 3, 2, 4, 5],
    [1, 0, 4, 2, 3, 5],
    [3, 0, 2, 1, 5, 4],
    [0, 1, 2, 4, 3, 5],
    [0, 1, 3, 2, 4, 5],
    [1, 4, 0, 2, 5, 3],
    [1, 2, 3, 0, 5, 4]]

/-- The action on the twenty edge coordinates induced by each permutation. -/
def bitPermutations : List (List ℕ) := [
    [3, 0, 1, 2, 6, 8, 9, 4, 5, 7, 12, 14, 15, 10, 11, 13, 17, 18, 19, 16],
    [2, 0, 1, 3, 5, 7, 9, 4, 6, 8, 11, 13, 15, 10, 12, 14, 16, 18, 19, 17],
    [1, 7, 4, 8, 2, 0, 3, 5, 9, 6, 13, 10, 14, 16, 19, 17, 11, 15, 12, 18],
    [0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19],
    [1, 4, 8, 7, 0, 3, 2, 6, 5, 9, 10, 14, 13, 17, 16, 19, 12, 11, 15, 18],
    [0, 5, 4, 6, 2, 1, 3, 7, 9, 8, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19],
    [0, 12, 11, 10, 6, 5, 4, 18, 17, 16, 3, 2, 1, 15, 14, 13, 9, 8, 7, 19],
    [0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17, 18, 13, 14, 15, 19],
    [0, 4, 6, 5, 1, 3, 2, 8, 7, 9, 10, 12, 11, 17, 16, 18, 14, 13, 15, 19],
    [13, 1, 14, 10, 2, 15, 11, 3, 0, 12, 7, 19, 16, 8, 4, 17, 9, 5, 18, 6],
    [1, 0, 2, 3, 10, 13, 14, 11, 12, 15, 4, 7, 8, 5, 6, 9, 16, 17, 19, 18],
    [2, 0, 1, 3, 11, 13, 15, 10, 12, 14, 5, 7, 9, 4, 6, 8, 16, 18, 19, 17],
    [4, 1, 8, 7, 10, 17, 16, 14, 13, 19, 0, 6, 5, 3, 2, 9, 12, 11, 18, 15],
    [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13, 15, 14, 16, 18, 17, 19],
    [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 15, 16, 17, 19, 18],
    [2, 11, 15, 13, 0, 3, 1, 12, 10, 14, 5, 9, 7, 18, 16, 19, 6, 4, 8, 17],
    [10, 0, 12, 11, 1, 14, 13, 3, 2, 15, 4, 17, 16, 6, 5, 18, 8, 7, 19, 9]]

/-- Pull the bits of an edge mask back along a list of source coordinates. -/
def relabel (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (if m.testBit i then 1 else 0) + 2 * relabel m rest

def tripleCodes : List ℕ := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49, 14, 22, 38, 26, 42, 50, 28, 44, 52, 56]

def triples : List (ℕ × ℕ × ℕ) := [
    (0, 1, 2),
    (0, 1, 3),
    (0, 1, 4),
    (0, 1, 5),
    (0, 2, 3),
    (0, 2, 4),
    (0, 2, 5),
    (0, 3, 4),
    (0, 3, 5),
    (0, 4, 5),
    (1, 2, 3),
    (1, 2, 4),
    (1, 2, 5),
    (1, 3, 4),
    (1, 3, 5),
    (1, 4, 5),
    (2, 3, 4),
    (2, 3, 5),
    (2, 4, 5),
    (3, 4, 5)]

def tripleCode (a b c : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

def edgeIndex (a b c : ℕ) : ℕ := tripleCodes.idxOf (tripleCode a b c)

def edge (m a b c : ℕ) : ℕ := bit m (edgeIndex a b c)

theorem quadruple_indices_spec :
    quads.map (fun (a,b,c,d) =>
      (edgeIndex a b c, edgeIndex a b d, edgeIndex a c d, edgeIndex b c d)) = quadrupleIndices := by
  decide +kernel

/-- A vertex relabeling acts on edges by relabeling the three vertices. -/
def inducedBits (p : List ℕ) : List ℕ :=
  triples.map fun (a,b,c) => edgeIndex p[a]! p[b]! p[c]!

theorem actions_are_induced :
    permutations.all (fun p => decide (p.Perm (List.range 6))) = true ∧
      permutations.map inducedBits = bitPermutations := by decide +kernel

def accepted (m : ℕ) : Bool :=
  !admissible m || !(bitPermutations.all (fun p => decide (m ≤ relabel m p))) ||
    representatives.contains m

/-- Balanced interval subdivision bounds the depth of the checking recursion. -/
def checkInterval : ℕ → ℕ → Bool
  | 0, start => accepted start
  | depth+1, start => checkInterval depth start &&
      checkInterval depth (start + 2^depth)

end W251Six

end

section

/- # Encoding a six-vertex triple system and its fifteen four-vertex restrictions -/

namespace W251Encode

open W251Six

/-- The binary digits are written least significant first. -/
def pack : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * pack bs

theorem pack_lt (l : List ℕ) (hl : ∀ b ∈ l, b ≤ 1) : pack l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := hl a (by simp)
    have hrest := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [pack, List.length_cons, pow_succ]
    omega

private theorem bit_succ (m i : ℕ) : bit m (i + 1) = bit (m / 2) i := by
  simp only [bit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']

theorem bit_pack (l : List ℕ) (hl : ∀ b ∈ l, b ≤ 1) (i : ℕ) :
    bit (pack l) i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [pack, bit, Nat.shiftRight_eq_div_pow]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hr : ∀ b ∈ l, b ≤ 1 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    cases i with
    | zero =>
      change bit (a + 2 * pack l) 0 = a
      simp only [bit, Nat.shiftRight_zero, Nat.and_one_is_mod]
      omega
    | succ i =>
      change bit (a + 2 * pack l) (i + 1) = l[i]?.getD 0
      rw [bit_succ, show (a + 2 * pack l) / 2 = pack l by omega]
      exact ih hr i

def toVertex (a : ℕ) : Fin 6 := ⟨a % 6, Nat.mod_lt _ (by decide)⟩

def tripleSet (t : ℕ × ℕ × ℕ) : Finset (Fin 6) :=
  {toVertex t.1, toVertex t.2.1, toVertex t.2.2}

def edgeDigit (H : Finset (Finset (Fin 6))) (t : ℕ × ℕ × ℕ) : ℕ :=
  if tripleSet t ∈ H then 1 else 0

def encode (H : Finset (Finset (Fin 6))) : ℕ :=
  pack (triples.map (edgeDigit H))

private theorem digits_binary (H : Finset (Finset (Fin 6))) :
    ∀ b ∈ triples.map (edgeDigit H), b ≤ 1 := by
  intro b hb
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
  unfold edgeDigit
  split <;> omega

theorem encode_lt (H : Finset (Finset (Fin 6))) : encode H < 2 ^ 20 := by
  simpa only [encode, List.length_map, show triples.length = 20 from rfl] using
    pack_lt (triples.map (edgeDigit H)) (digits_binary H)

/-- The underlying vertex set of a coordinate in the triple list. -/
def faceAt (i : ℕ) : Finset (Fin 6) := tripleSet (triples[i]?.getD (0, 0, 0))

theorem bit_encode (H : Finset (Finset (Fin 6))) (i : ℕ) (hi : i < triples.length) :
    bit (encode H) i = if faceAt i ∈ H then 1 else 0 := by
  rw [encode, bit_pack _ (digits_binary H)]
  have hlookup : triples[i]? = some triples[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  simp only [List.getElem?_map, hlookup, Option.map_some, Option.getD_some, edgeDigit, faceAt]

private theorem coordinate_lookup :
    ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      edgeIndex a.val b.val c.val < triples.length ∧
        faceAt (edgeIndex a.val b.val c.val) = {a, b, c} := by
  decide +kernel

/-- The mask edge predicate agrees with membership for any ordering of a triple. -/
theorem edge_encode (H : Finset (Finset (Fin 6))) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edge (encode H) a.val b.val c.val = if ({a, b, c} : Finset (Fin 6)) ∈ H then 1 else 0 := by
  obtain ⟨hi, hset⟩ := coordinate_lookup a b c hab hac hbc
  rw [edge, bit_encode H _ hi, hset]

private theorem card_filter_list {α : Type*} [DecidableEq α] (H : Finset α)
    (l : List α) (hl : l.Nodup) :
    (l.toFinset.filter (· ∈ H)).card = (l.map (fun x => if x ∈ H then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    by_cases h : a ∈ H
    · simp [Finset.filter_insert, h, ha, ih hl, Nat.add_comm]
    · simp [Finset.filter_insert, h, ih hl]

private theorem induced_filter (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset (Fin 6)) :
    H.hypergraphInduce S = (S.powersetCard 3).filter (· ∈ H) := by
  ext e
  simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨he, hsub⟩
    exact ⟨⟨hsub, (Finset.mem_powersetCard.mp (hH he)).2⟩, he⟩
  · rintro ⟨⟨hsub, _⟩, he⟩
    exact ⟨he, hsub⟩

/-- Each guard uses the four distinct faces of a four-element set. -/
private theorem guards_correct :
    quadrupleIndices.all (fun (i, j, k, l) => decide
      (i < triples.length ∧ j < triples.length ∧ k < triples.length ∧ l < triples.length ∧
        (faceAt i ∪ faceAt j).card = 4 ∧
        [faceAt i, faceAt j, faceAt k, faceAt l].Nodup ∧
        (faceAt i ∪ faceAt j).powersetCard 3 = [faceAt i, faceAt j, faceAt k, faceAt l].toFinset)) =
      true := by
  decide +kernel

theorem admissible_encode (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (ha : W251Complement.AvoidsZeroThree H) :
    admissible (encode H) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i, j, k, l⟩ hq
  obtain ⟨hi, hj, hk, hl, hs, hnd, hfaces⟩ :=
    of_decide_eq_true (List.all_eq_true.mp guards_correct (i, j, k, l) hq)
  have hsum : (H.hypergraphInduce (faceAt i ∪ faceAt j)).card =
      bit (encode H) i + bit (encode H) j + bit (encode H) k + bit (encode H) l := by
    rw [induced_filter H hH, hfaces, card_filter_list _ _ hnd,
      bit_encode H i hi, bit_encode H j hj, bit_encode H k hk, bit_encode H l hl]
    simp [Nat.add_assoc]
  obtain ⟨hn0, hn3⟩ := ha _ hs
  rw [hsum] at hn0 hn3
  simp [hn3]
  omega

end W251Encode

end

section

/- # Induced triple systems on an injectively sampled vertex set -/

namespace W251Pullback

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Triples on the sampled vertices whose images are edges of the host. -/
def pullback (f : V ↪ W) (H : Finset (Finset W)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 3).filter (fun e => e.map f ∈ H)

omit [Fintype W] [DecidableEq V] in
theorem mem_pullback (f : V ↪ W) (H : Finset (Finset W)) (e : Finset V) :
    e ∈ pullback f H ↔ e.card = 3 ∧ e.map f ∈ H := by
  simp only [pullback, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem map_induce (f : V ↪ W) (H : Finset (Finset W))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    ((pullback f H).hypergraphInduce S).map (Finset.mapEmbedding f).toEmbedding =
      H.hypergraphInduce (S.map f) := by
  ext e
  constructor
  · intro he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨htH, htS⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨((mem_pullback f H t).mp htH).2, Finset.map_subset_map.mpr htS⟩
  · intro he
    obtain ⟨heH, heS⟩ := Finset.mem_filter.mp he
    have ht : e ∈ (S.map f).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨heS, (Finset.mem_powersetCard.mp (hH heH)).2⟩
    rw [Finset.powersetCard_map] at ht
    obtain ⟨t, hface, hmap⟩ := Finset.mem_map.mp ht
    obtain ⟨htS, ht3⟩ := Finset.mem_powersetCard.mp hface
    have heH' : t.map f ∈ H := by
      change t.map f = e at hmap
      rwa [hmap]
    apply Finset.mem_map.mpr
    exact ⟨t, Finset.mem_filter.mpr ⟨(mem_pullback f H t).mpr ⟨ht3, heH'⟩, htS⟩, hmap⟩

theorem induce_card_eq (f : V ↪ W) (H : Finset (Finset W))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    ((pullback f H).hypergraphInduce S).card = (H.hypergraphInduce (S.map f)).card := by
  rw [← map_induce f H hH S, Finset.card_map]

theorem avoids_pullback (f : V ↪ W) (H : Finset (Finset W))
    (hH : H ⊆ Finset.univ.powersetCard 3) (ha : W251Complement.AvoidsZeroThree H) :
    W251Complement.AvoidsZeroThree (pullback f H) := by
  intro S hS
  rw [induce_card_eq f H hH S]
  exact ha (S.map f) (by simpa only [Finset.card_map] using hS)

end W251Pullback

end

section

/- # Ordering the slots of a sampled six-vertex hypergraph -/

namespace W251Order

def orderList (σ : Equiv.Perm (Fin 6)) : List ℕ :=
  List.ofFn fun i => (σ i).val

theorem orderList_get (σ : Equiv.Perm (Fin 6)) (i : ℕ) (hi : i < 6) :
    (orderList σ)[i]! = (σ ⟨i,hi⟩).val := by
  have h : i < (orderList σ).length := by simpa [orderList] using hi
  rw [getElem!_pos (orderList σ) i h]
  exact List.getElem_ofFn (f := fun j : Fin 6 => (σ j).val) h

theorem orderList_injective : Function.Injective orderList := by
  intro σ τ h
  ext i
  exact congrFun (List.ofFn_injective h) i

theorem orderList_perm (σ : Equiv.Perm (Fin 6)) : (orderList σ).Perm (List.range 6) := by
  have h := σ.ofFn_comp_perm (fun i : Fin 6 => i.val)
  exact h.trans (by rw [show (List.ofFn fun i : Fin 6 => i.val) = List.range 6 by decide])

theorem all_orderings :
    Finset.univ.image orderList = (List.range 6).permutations.toFinset := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (orderList_perm σ))
  · rw [Finset.card_image_of_injective _ orderList_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin,
      List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, List.length_range]

theorem exists_orderList {p : List ℕ} (hp : p.Perm (List.range 6)) :
    ∃ σ, orderList σ = p := by
  have h : p ∈ (List.range 6).permutations.toFinset :=
    List.mem_toFinset.mpr (List.mem_permutations.mpr hp)
  rw [← all_orderings] at h
  obtain ⟨σ, _, he⟩ := Finset.mem_image.mp h
  exact ⟨σ, he⟩

theorem sum_orderList {A : Type*} [AddCommMonoid A] (w : List ℕ → A) :
    (∑ σ : Equiv.Perm (Fin 6), w (orderList σ)) = ((List.range 6).permutations.map w).sum := by
  classical
  rw [← List.sum_toFinset w (List.nodup_permutations _ List.nodup_range),
    ← all_orderings, Finset.sum_image (orderList_injective.injOn)]

def pattern {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n) :
    Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).filter (fun t => t.image s ∈ H)

theorem mem_pattern {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (t : Finset (Fin 6)) : t ∈ pattern H s ↔ t.card = 3 ∧ t.image s ∈ H := by
  simp only [pattern, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem pattern_subset {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n) :
    pattern H s ⊆ Finset.univ.powersetCard 3 :=
  Finset.filter_subset _ _

theorem pattern_avoids {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (hs : Function.Injective s) (hH : H ⊆ Finset.univ.powersetCard 3)
    (ha : W251Complement.AvoidsZeroThree H) :
    W251Complement.AvoidsZeroThree (pattern H s) := by
  let f : Fin 6 ↪ Fin n := ⟨s,hs⟩
  have heq : pattern H s = W251Pullback.pullback f H := by
    ext t
    rw [mem_pattern, W251Pullback.mem_pullback, Finset.map_eq_image]
    rfl
  rw [heq]
  exact W251Pullback.avoids_pullback f H hH ha

end W251Order

end

section

/- # Equivariance of the six-vertex mask under a permutation of sample slots -/

namespace W251Relabel

open W251Six W251Encode W251Order

private theorem testBit_digit (m i : ℕ) : (if m.testBit i then 1 else 0) = bit m i := by
  rw [bit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  cases m.testBit i <;> rfl

theorem relabel_eq_pack (m : ℕ) (p : List ℕ) :
    relabel m p = pack (p.map (bit m)) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change (if m.testBit i then 1 else 0) + 2 * relabel m p =
      bit m i + 2 * pack (p.map (bit m))
    rw [testBit_digit, ih]

private theorem indices_in_range :
    triples.all (fun (a, b, c) => decide
      ((toVertex a).val = a ∧ (toVertex b).val = b ∧ (toVertex c).val = c ∧
        (toVertex a) ≠ (toVertex b) ∧ (toVertex a) ≠ (toVertex c) ∧ (toVertex b) ≠ (toVertex c))) = true := by
  decide +kernel

private theorem digit_permute {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (if ({a, b, c} : Finset (Fin 6)) ∈ pattern H (s ∘ σ) then 1 else 0) =
      edge (encode (pattern H s)) (σ a).val (σ b).val (σ c).val := by
  have hab' := σ.injective.ne hab
  have hac' := σ.injective.ne hac
  have hbc' := σ.injective.ne hbc
  rw [edge_encode _ _ _ _ hab' hac' hbc']
  have h₁ : ({a, b, c} : Finset (Fin 6)).card = 3 := by simp [hab, hac, hbc]
  have h₂ : ({σ a, σ b, σ c} : Finset (Fin 6)).card = 3 := by simp [hab', hac', hbc']
  simp only [pattern, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, h₁, h₂, Finset.image_insert, Finset.image_singleton, Function.comp_apply]

private theorem orderList_get_fin (σ : Equiv.Perm (Fin 6)) (x : Fin 6) :
    (orderList σ)[x.val]! = (σ x).val := by
  simpa using orderList_get σ x.val x.isLt

/-- Pulling a host tuple back along a vertex permutation pulls its mask back
along the corresponding permutation of its twenty edge coordinates. -/
theorem encode_relabel {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) :
    encode (pattern H (s ∘ σ)) = relabel (encode (pattern H s)) (inducedBits (orderList σ)) := by
  rw [relabel_eq_pack]
  change pack (triples.map (edgeDigit (pattern H (s ∘ σ)))) = pack _
  apply congrArg pack
  unfold inducedBits
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨a, b, c⟩ ht
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ :=
    of_decide_eq_true (List.all_eq_true.mp indices_in_range (a, b, c) ht)
  have va : (orderList σ)[a]! = (σ (toVertex a)).val := by
    simpa only [ha] using orderList_get_fin σ (toVertex a)
  have vb : (orderList σ)[b]! = (σ (toVertex b)).val := by
    simpa only [hb] using orderList_get_fin σ (toVertex b)
  have vc : (orderList σ)[c]! = (σ (toVertex c)).val := by
    simpa only [hc] using orderList_get_fin σ (toVertex c)
  change (if ({(toVertex a), (toVertex b), (toVertex c)} : Finset (Fin 6)) ∈
    pattern H (s ∘ σ) then 1 else 0) =
    edge (encode (pattern H s)) (orderList σ)[a]! (orderList σ)[b]! (orderList σ)[c]!
  rw [va, vb, vc]
  exact digit_permute H s σ _ _ _ hab hac hbc

end W251Relabel

end

section

/- # Integer flag scores for the restricted tetrahedron problem

Coordinates are the one-vertex extensions shown in Figures 3 and 4 of
Razborov (2010). The six link bits follow the pairs 12, 13, 14, 23, 24, 34.
The local score is 72 times the left side of (8) minus its right side. -/

namespace W251Flags

structure First where
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ

structure Second where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ
  g3 : ℤ
  g4 : ℤ
  g5 : ℤ

def first : ℕ → First
  | 33 | 18 | 12 => ⟨1,1,0,0⟩
  | 36 | 20 | 48 => ⟨-1,0,0,0⟩
  | 52 => ⟨0,2,0,0⟩
  | 11 => ⟨0,-1,0,0⟩
  | 37 | 22 | 49 | 50 | 28 | 44 => ⟨0,0,1,0⟩
  | 15 | 27 | 43 => ⟨0,0,0,1⟩
  | _ => ⟨0,0,0,0⟩

def second : ℕ → Second
  | 32 => ⟨0,1,1,0,0,0⟩
  | 33 => ⟨0,-1,0,0,0,0⟩
  | 31 => ⟨0,0,-1,0,0,0⟩
  | 36 | 40 => ⟨-1,0,0,1,0,0⟩
  | 34 | 48 => ⟨1,0,0,1,0,0⟩
  | 18 => ⟨2,0,0,0,1,0⟩
  | 12 => ⟨-2,0,0,0,1,0⟩
  | 50 => ⟨2,0,0,0,0,0⟩
  | 44 => ⟨-2,0,0,0,0,0⟩
  | 11 | 21 => ⟨0,0,0,0,0,1⟩
  | _ => ⟨0,0,0,0,0,0⟩

/-- The bilinear forms have integer coefficients; the paper divides them by 24. -/
def firstCross (x y : First) : ℤ :=
  x.x1*(32*y.x1-4*y.x2-22*y.x3+25*y.x4) +
  x.x2*(-4*y.x1+16*y.x2+y.x3-13*y.x4) +
  x.x3*(-22*y.x1+y.x2+17*y.x3-17*y.x4) +
  x.x4*(25*y.x1-13*y.x2-17*y.x3+27*y.x4)

def secondCross (x y : Second) : ℤ :=
  x.g1*(64*y.g1-20*y.g2+6*y.g3-42*y.g4+44*y.g5) +
  x.g2*(-20*y.g1+40*y.g2+25*y.g3-41*y.g4-19*y.g5) +
  x.g3*(6*y.g1+25*y.g2+28*y.g3-55*y.g4-y.g5) +
  x.g4*(-42*y.g1-41*y.g2-55*y.g3+131*y.g4-18*y.g5) +
  x.g5*(44*y.g1-19*y.g2-y.g3-18*y.g4+33*y.g5)

def rootType (e : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  e 0 1 2 + 2*e 0 1 3 + 4*e 0 2 3 + 8*e 1 2 3

def extension (e : ℕ → ℕ → ℕ → ℕ) (v : ℕ) : ℕ :=
  e 0 1 v + 2*e 0 2 v + 4*e 0 3 v + 8*e 1 2 v + 16*e 1 3 v + 32*e 2 3 v

def correction (root x y : ℕ) : ℤ :=
  match root with
  | 1 => 3 * firstCross (first x) (first y)
  | 3 => 36 * (second x).g0 * (second y).g0 + 3 * secondCross (second x) (second y)
  | _ => 0

/-- One ordered sample, as an integer with common denominator 72. -/
def scoreOf (e : ℕ → ℕ → ℕ → ℕ) : ℤ :=
  8*(9*(e 0 1 2 : ℤ)-4)*(1-(e 0 3 4 : ℤ)) -
    correction (rootType e) (extension e 4) (extension e 5)

def slotEdge (m : ℕ) (p : List ℕ) (a b c : ℕ) : ℕ :=
  W251Six.edge m p[a]! p[b]! p[c]!

def slotScore (m : ℕ) (p : List ℕ) : ℤ := scoreOf (slotEdge m p)

/-- 720 times the mean integer score over all labelings of six vertices. -/
def totalScore (m : ℕ) : ℤ :=
  ((List.range 6).permutations.map (slotScore m)).sum

end W251Flags

end

section

/- # Sampling ordered vertices with and without replacement -/

open scoped BigOperators

namespace W251Sampling

private def forget (k n : ℕ) : (Fin k ↪ Fin n) ↪ (Fin k → Fin n) where
  toFun e := e
  inj' := by
    intro e f h
    apply Function.Embedding.ext
    intro i
    exact congrFun h i

/-- The ordered samples of distinct vertices. -/
noncomputable def injectiveMaps (k n : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.map (forget k n)

@[simp] theorem mem_injectiveMaps {k n : ℕ} {f : Fin k → Fin n} :
    f ∈ injectiveMaps k n ↔ Function.Injective f := by
  classical
  constructor
  · intro hf
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp hf
    change (e : Fin k → Fin n) = f at he
    rw [← he]
    exact e.injective
  · intro h
    exact Finset.mem_map.mpr ⟨⟨f, h⟩, Finset.mem_univ _, rfl⟩

@[simp] theorem card_injectiveMaps (k n : ℕ) :
    (injectiveMaps k n).card = n.descFactorial k := by
  simp [injectiveMaps, Fintype.card_embedding_eq]

private theorem pow_le_desc_add (n t : ℕ) :
    n ^ (t + 1) ≤ n.descFactorial (t + 1) + (t + 1).choose 2 * n ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : n ≤ (n - (t + 1)) + (t + 1) := by omega
    have hD : n * n.descFactorial (t + 1) ≤
        (n - (t + 1)) * n.descFactorial (t + 1) + (t + 1) * n ^ (t + 1) := by
      calc
        _ ≤ ((n - (t + 1)) + (t + 1)) * n.descFactorial (t + 1) :=
          Nat.mul_le_mul_right _ hs
        _ = (n - (t + 1)) * n.descFactorial (t + 1) +
            (t + 1) * n.descFactorial (t + 1) := by rw [Nat.add_mul]
        _ ≤ _ := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n (t + 1))) _
    have hchoose : (t + 1 + 1).choose 2 = (t + 1) + (t + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (t + 1) 1, Nat.choose_one_right]
    calc
      n ^ ((t + 1) + 1) = n ^ (t + 1) * n := pow_succ _ _
      _ ≤ (n.descFactorial (t + 1) + (t + 1).choose 2 * n ^ t) * n :=
        Nat.mul_le_mul_right n ih
      _ = n * n.descFactorial (t + 1) + (t + 1).choose 2 * n ^ (t + 1) := by
        rw [pow_succ n t]
        ring
      _ ≤ ((n - (t + 1)) * n.descFactorial (t + 1) + (t + 1) * n ^ (t + 1)) +
          (t + 1).choose 2 * n ^ (t + 1) := Nat.add_le_add_right hD _
      _ = n.descFactorial ((t + 1) + 1) + ((t + 1) + 1).choose 2 * n ^ (t + 1) := by
        rw [Nat.descFactorial_succ n (t + 1), hchoose]
        ring

/-- At most one pair's worth of the ordered tuples is lost per pair of positions. -/
theorem card_collisions_le (k n : ℕ) :
    (Finset.univ \ injectiveMaps k n).card ≤ k.choose 2 * n ^ (k - 1) := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_injectiveMaps]
  cases k with
  | zero => simp
  | succ t =>
    have h := pow_le_desc_add n t
    simp only [Nat.succ_sub_one]
    omega

/-- Deleting tuples with repeated vertices changes a sum of weights in [0,1]
by at most the number of ordered tuples in the collision bound. -/
theorem sum_sub_injective_le (k n : ℕ) (w : (Fin k → Fin n) → ℝ)
    (hw : ∀ f, 0 ≤ w f ∧ w f ≤ 1) :
    |(∑ f, w f) - ∑ f ∈ injectiveMaps k n, w f| ≤
      (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by
  classical
  let bad := Finset.univ \ injectiveMaps k n
  have split : (∑ f ∈ bad, w f) + (∑ f ∈ injectiveMaps k n, w f) = ∑ f, w f :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hnonneg : 0 ≤ ∑ f ∈ bad, w f := Finset.sum_nonneg (fun f _ => (hw f).1)
  have hcard : (∑ f ∈ bad, w f) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _f ∈ bad, (1 : ℝ) := Finset.sum_le_sum (fun f _ => (hw f).2)
      _ = _ := by simp
  have hcoll : (bad.card : ℝ) ≤ (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast card_collisions_le k n
  rw [show (∑ f, w f) - ∑ f ∈ injectiveMaps k n, w f = ∑ f ∈ bad, w f by linarith,
    abs_of_nonneg hnonneg]
  exact hcard.trans hcoll

private theorem average_mixture_error (G B D C : ℝ)
    (hD : 0 < D) (hC : 0 ≤ C) (hG : 0 ≤ G) (hGD : G ≤ D)
    (hB : 0 ≤ B) (hBC : B ≤ C) :
    |(B + G) / (C + D) - G / D| ≤ C / (C + D) := by
  have hT : 0 < C + D := by linarith
  have hq0 : 0 ≤ G / D := div_nonneg hG hD.le
  have hq1 : G / D ≤ 1 := (div_le_iff₀ hD).2 (by simpa using hGD)
  have hh : (B + G) / (C + D) - G / D = (B - G / D * C) / (C + D) := by
    field_simp [ne_of_gt hD, ne_of_gt hT]
    ring
  rw [hh, abs_div, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hq1 hC]
  · linarith [mul_nonneg hq0 hC]

private theorem sum_le_card {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ x, w x ≤ 1) : (∑ x ∈ s, w x) ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hw x)
    _ = _ := by simp

/-- The uniform averages over an entire population and a nonempty subpopulation
differ by at most the fraction removed for any statistic in [0,1]. -/
theorem average_restriction_error {α : Type*} [DecidableEq α] (s t : Finset α)
    (hst : s ⊆ t) (hs : 0 < s.card) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    |(∑ x ∈ t, w x) / t.card - (∑ x ∈ s, w x) / s.card| ≤
      ((t \ s).card : ℝ) / t.card := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hsplit : (∑ x ∈ t \ s, w x) + (∑ x ∈ s, w x) = ∑ x ∈ t, w x :=
    Finset.sum_sdiff hst
  have hcard : ((t \ s).card : ℝ) + (s.card : ℝ) = (t.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  rw [← hsplit, ← hcard]
  exact average_mixture_error _ _ _ _ hs' (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun x _ => (hw x).1) (sum_le_card _ _ fun x => (hw x).2)
    (Finset.sum_nonneg fun x _ => (hw x).1) (sum_le_card _ _ fun x => (hw x).2)

/-- With and without replacement have expectations differing by at most
`k.choose 2 / n` when the host admits an injective k-tuple. -/
theorem average_injective_error (k n : ℕ) (hk : k ≤ n) (hn : 0 < n)
    (w : (Fin k → Fin n) → ℝ) (hw : ∀ f, 0 ≤ w f ∧ w f ≤ 1) :
    |(∑ f, w f) / (n : ℝ) ^ k -
        (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ)| ≤
      (k.choose 2 : ℝ) / n := by
  classical
  have hpos : 0 < (injectiveMaps k n).card := by
    rw [card_injectiveMaps]
    exact Nat.descFactorial_pos.mpr hk
  have havg := average_restriction_error (injectiveMaps k n) Finset.univ
    (Finset.subset_univ _) hpos w hw
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    card_injectiveMaps] at havg
  apply havg.trans
  have hcount : ((Finset.univ \ injectiveMaps k n).card : ℝ) ≤
      (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by exact_mod_cast card_collisions_le k n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1)) / (n : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcount (pow_nonneg hn'.le _)
    _ = _ := by
      cases k with
      | zero => simp
      | succ t =>
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp [ne_of_gt hn']

/-- Average a statistic over independent, ordered extensions of a fixed root.
Each vertex is sampled with replacement. -/
noncomputable def extensionAverage (k n : ℕ) (f : (Fin k → Fin n) → ℝ) : ℝ :=
  (∑ x, f x) / (n : ℝ) ^ k

/-- Given the root, left and right extensions run through a Cartesian product.
The average of a product factors, including when some of the spaces are empty. -/
theorem independent_extensions {ρ : Type*} (r : ρ) (a b n : ℕ)
    (f : ρ → (Fin a → Fin n) → ℝ) (g : ρ → (Fin b → Fin n) → ℝ) :
    extensionAverage a n (fun x => extensionAverage b n (fun y => f r x * g r y)) =
      extensionAverage a n (f r) * extensionAverage b n (g r) := by
  unfold extensionAverage
  simp_rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- A product of two independent extensions with the same real statistic has
nonnegative average at every root, with no sign assumption on the statistic. -/
theorem independent_square_nonneg {ρ : Type*} (r : ρ) (k n : ℕ)
    (f : ρ → (Fin k → Fin n) → ℝ) :
    0 ≤ extensionAverage k n (fun x =>
      extensionAverage k n (fun y => f r x * f r y)) := by
  rw [independent_extensions r k k n f f]
  exact mul_self_nonneg _

/-- Splitting a single ordered sample into contiguous blocks is precisely
iterated sampling. -/
theorem extensionAverage_append (a b n : ℕ) (h : (Fin (a + b) → Fin n) → ℝ) :
    extensionAverage (a + b) n h =
      extensionAverage a n (fun x => extensionAverage b n (fun y => h (Fin.append x y))) := by
  classical
  have he := (Fin.appendEquiv (α := Fin n) a b).sum_comp h
  rw [Fintype.sum_prod_type] at he
  change (∑ x : Fin a → Fin n, ∑ y : Fin b → Fin n, h (Fin.append x y)) = _ at he
  unfold extensionAverage
  rw [← he, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← Finset.sum_mul]
  ring

private theorem normalize_weight_sum {α : Type*} (s : Finset α) (w : α → ℝ)
    (L U : ℝ) (hLU : L < U) (hs : 0 < s.card) :
    (∑ x ∈ s, (w x - L) / (U - L)) / s.card =
      ((∑ x ∈ s, w x) / s.card - L) / (U - L) := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  field_simp [ne_of_gt hs', ne_of_gt (sub_pos.mpr hLU)]

/-- Signed statistics, such as the coefficients of a flag certificate, incur
the collision error times the width of any enclosing interval. -/
theorem bounded_average_injective_error (k n : ℕ) (hk : k ≤ n) (hn : 0 < n)
    (w : (Fin k → Fin n) → ℝ) (L U : ℝ) (hLU : L < U)
    (hw : ∀ f, L ≤ w f ∧ w f ≤ U) :
    |extensionAverage k n w -
        (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ)| ≤
      (U - L) * ((k.choose 2 : ℝ) / n) := by
  classical
  have hpos := sub_pos.mpr hLU
  have hw' (f : Fin k → Fin n) : 0 ≤ (w f - L) / (U - L) ∧ (w f - L) / (U - L) ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hw f).1) hpos.le,
      (div_le_iff₀ hpos).2 (by linarith [(hw f).2])⟩
  have ha := average_injective_error k n hk hn (fun f => (w f - L) / (U - L)) hw'
  have hcardT : 0 < (Finset.univ : Finset (Fin k → Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact pow_pos hn _
  have hcardS : 0 < (injectiveMaps k n).card := by
    rw [card_injectiveMaps]
    exact Nat.descFactorial_pos.mpr hk
  have hT := normalize_weight_sum Finset.univ w L U hLU hcardT
  have hS := normalize_weight_sum (injectiveMaps k n) w L U hLU hcardS
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hT
  rw [card_injectiveMaps] at hS
  rw [hT, hS, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hpos] at ha
  unfold extensionAverage
  simpa [mul_comm] using (div_le_iff₀ hpos).1 ha

end W251Sampling

end

section

/- # Rational weighted squares for the restricted tetrahedron certificate

The two forms are the matrices divided by 24 in Section 3 of Alexander Razborov,
On 3-Hypergraphs with Forbidden 4-Vertex Configurations (2010). -/

noncomputable section

namespace W251Quadratic

def firstForm (x1 x2 x3 x4 : ℝ) : ℝ :=
  (32 * x1 ^ 2 - 8 * x1 * x2 - 44 * x1 * x3 + 50 * x1 * x4 +
    16 * x2 ^ 2 + 2 * x2 * x3 - 26 * x2 * x4 +
    17 * x3 ^ 2 - 34 * x3 * x4 +
    27 * x4 ^ 2) / 24

theorem firstForm_eq_squares (x1 x2 x3 x4 : ℝ) :
    firstForm x1 x2 x3 x4 =
      ((1 : ℝ) / 768) * (32 * x1 - 4 * x2 - 22 * x3 + 25 * x4) ^ 2 +
      ((1 : ℝ) / 23808) * (124 * x2 - 14 * x3 - 79 * x4) ^ 2 +
      ((1 : ℝ) / 619008) * (208 * x3 - 115 * x4) ^ 2 +
      ((553 : ℝ) / 19968) * (x4) ^ 2 := by
  unfold firstForm
  ring

theorem firstForm_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ firstForm x1 x2 x3 x4 := by
  rw [firstForm_eq_squares]
  positivity

def secondForm (x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  (64 * x1 ^ 2 - 40 * x1 * x2 + 12 * x1 * x3 - 84 * x1 * x4 + 88 * x1 * x5 +
    40 * x2 ^ 2 + 50 * x2 * x3 - 82 * x2 * x4 - 38 * x2 * x5 +
    28 * x3 ^ 2 - 110 * x3 * x4 - 2 * x3 * x5 +
    131 * x4 ^ 2 - 36 * x4 * x5 +
    33 * x5 ^ 2) / 24

theorem secondForm_eq_squares (x1 x2 x3 x4 x5 : ℝ) :
    secondForm x1 x2 x3 x4 x5 =
      ((1 : ℝ) / 384) * (32 * x1 - 10 * x2 + 3 * x3 - 21 * x4 + 22 * x5) ^ 2 +
      ((1 : ℝ) / 51840) * (270 * x2 + 215 * x3 - 433 * x4 - 42 * x5) ^ 2 +
      ((1 : ℝ) / 422496) * (326 * x3 - 430 * x4 - 51 * x5) ^ 2 +
      ((1 : ℝ) / 97780440) * (4999 * x4 + 986 * x5) ^ 2 +
      ((10311 : ℝ) / 159968) * (x5) ^ 2 := by
  unfold secondForm
  ring

theorem secondForm_nonneg (x1 x2 x3 x4 x5 : ℝ) : 0 ≤ secondForm x1 x2 x3 x4 x5 := by
  rw [secondForm_eq_squares]
  positivity

/-- The second type also contributes the square of its antisymmetric flag. -/
theorem secondWithSign_nonneg (g0 g1 g2 g3 g4 g5 : ℝ) :
    0 ≤ g0 ^ 2 / 2 + secondForm g1 g2 g3 g4 g5 :=
  add_nonneg (by positivity) (secondForm_nonneg g1 g2 g3 g4 g5)

end W251Quadratic

end

end

section

/- # Conditional flag products and the edge-density inequality

All means are over finite uniform spaces. The two vertices extending the same
root are sampled independently. This makes each expected matrix product equal
to the quadratic form evaluated on the vector of conditional means.
-/

noncomputable section

namespace W251LocalEnergy

open scoped BigOperators

def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

private theorem mean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem mean_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

private theorem mean_mul_right {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    mean (fun x => f x * c) = mean f * c := by
  unfold mean
  rw [← Finset.sum_mul]
  ring

/-- A matrix expression with independently sampled left and right arguments. -/
def bilinear {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * x i * y j

theorem mean_bilinear {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (M : ι → ι → ℝ) (x : α → ι → ℝ) (y : β → ι → ℝ) :
    mean (fun a => mean (fun b => bilinear M (x a) (y b))) =
      bilinear M (fun i => mean (fun a => x a i)) (fun j => mean (fun b => y b j)) := by
  unfold bilinear
  simp only [mean_sum, mean_mul_left, mean_mul_right]

def firstMatrix : Fin 4 → Fin 4 → ℝ :=
  ![![32,-4,-22,25], ![-4,16,1,-13], ![-22,1,17,-17], ![25,-13,-17,27]]

def secondMatrix : Fin 5 → Fin 5 → ℝ :=
  ![![64,-20,6,-42,44], ![-20,40,25,-41,-19], ![6,25,28,-55,-1],
    ![-42,-41,-55,131,-18], ![44,-19,-1,-18,33]]

theorem firstMatrix_eq (x : Fin 4 → ℝ) :
    bilinear firstMatrix x x / 24 = W251Quadratic.firstForm (x 0) (x 1) (x 2) (x 3) := by
  simp [bilinear, firstMatrix, W251Quadratic.firstForm, Fin.sum_univ_succ]
  ring

theorem secondMatrix_eq (x : Fin 5 → ℝ) :
    bilinear secondMatrix x x / 24 =
      W251Quadratic.secondForm (x 0) (x 1) (x 2) (x 3) (x 4) := by
  simp [bilinear, secondMatrix, W251Quadratic.secondForm, Fin.sum_univ_succ]
  ring

theorem first_flag_product_nonneg {α : Type*} [Fintype α] (x : α → Fin 4 → ℝ) :
    0 ≤ mean (fun a => mean (fun b => bilinear firstMatrix (x a) (x b))) / 24 := by
  rw [mean_bilinear, firstMatrix_eq]
  exact W251Quadratic.firstForm_nonneg _ _ _ _

theorem second_flag_product_nonneg {α : Type*} [Fintype α] (x : α → Fin 5 → ℝ) :
    0 ≤ mean (fun a => mean (fun b => bilinear secondMatrix (x a) (x b))) / 24 := by
  rw [mean_bilinear, secondMatrix_eq]
  exact W251Quadratic.secondForm_nonneg _ _ _ _ _

theorem edge_product_upper {α : Type*} [Fintype α] [Nonempty α] (e : α → ℝ) :
    mean (fun v => (e v - 4 / 9) * (1 - e v)) ≤ (5 / 9) * (mean e - 4 / 9) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (∑ v, (e v - 4 / 9) * (1 - e v)) ≤ ∑ v, (5 / 9) * (e v - 4 / 9) :=
    Finset.sum_le_sum fun v _ => by nlinarith only [sq_nonneg (e v - 4 / 9)]
  unfold mean
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ _ := h
    _ = _ := by
      field_simp [hcard.ne']

/-- An additive error for the certificate transfers to the global edge density. -/
theorem density_of_certificate_error {α : Type*} [Fintype α] [Nonempty α]
    (e : α → ℝ) (err flag : ℝ) (hflag : 0 ≤ flag)
    (hcert : -err ≤ mean (fun v => (e v - 4 / 9) * (1 - e v)) - flag) :
    4 / 9 ≤ mean e + 9 / 5 * err := by
  linarith only [edge_product_upper e, hflag, hcert]

end W251LocalEnergy

end

end

section

/- # Expected correction for the six-vertex integer flag score -/

open scoped BigOperators

noncomputable section

namespace W251SlotProducts

open W251Sampling W251LocalEnergy

/-- Positions zero through three form the common labeled type. -/
def root4 {V : Type*} (s : Fin 6 → V) (i : Fin 4) : V := s (i.castAdd 2)

private def fourRootEquiv (V : Type*) : (Fin 6 → V) ≃ (Fin 4 → V) × V × V where
  toFun s := (root4 s, s 4, s 5)
  invFun p := ![p.1 0, p.1 1, p.1 2, p.1 3, p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨r, a, b⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl

private def edgePairEquiv (V : Type*) : (Fin 6 → V) ≃ V × (V × V) × (V × V) × V where
  toFun s := (s 0, (s 1, s 2), (s 3, s 4), s 5)
  invFun p := ![p.1, p.2.1.1, p.2.1.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨v, ⟨a,b⟩, ⟨c,d⟩, t⟩; rfl

private def tripleEquiv (V : Type*) : (Fin 3 → V) ≃ V × (V × V) where
  toFun s := (s 0, s 1, s 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨v, a, b⟩; rfl

theorem extensionAverage_eq_mean {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    extensionAverage k n w = mean w := by
  simp [extensionAverage, mean]

private theorem mean_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : mean (fun x => g (e x)) = mean g := by
  unfold mean
  rw [e.sum_comp g, Fintype.card_congr e]

private theorem mean_product {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    mean g = mean (fun a => mean (fun b => g (a,b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← Finset.sum_mul]
  ring

theorem mean_scale {α : Type*} [Fintype α] (c : ℝ) (w : α → ℝ) :
    mean (fun x => c * w x) = c * mean w := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

theorem mean_scale_right {α : Type*} [Fintype α] (w : α → ℝ) (c : ℝ) :
    mean (fun x => w x * c) = mean w * c := by
  unfold mean
  rw [← Finset.sum_mul]
  ring

theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  field_simp [ne_of_gt h]

theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_nonneg {α : Type*} [Fintype α] (g : α → ℝ) (h : ∀ x, 0 ≤ g x) :
    0 ≤ mean g :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

/-- A uniformly sampled six-tuple gives a uniformly sampled four-root and
two independent singleton extensions, in that order. -/
theorem four_root_average (n : ℕ) (g : (Fin 4 → Fin n) → Fin n → Fin n → ℝ) :
    extensionAverage 6 n (fun s => g (root4 s) (s 4) (s 5)) =
      mean (fun r : Fin 4 → Fin n => mean (fun a : Fin n => mean (g r a))) := by
  rw [extensionAverage_eq_mean]
  let w : (Fin 4 → Fin n) × Fin n × Fin n → ℝ := fun p => g p.1 p.2.1 p.2.2
  change mean (fun s => w (fourRootEquiv (Fin n) s)) = _
  rw [mean_reindex, mean_product w]
  apply congrArg mean
  funext r
  exact mean_product (fun p : Fin n × Fin n => g r p.1 p.2)

/-- A nonnegative root mask preserves positivity of every conditional pair
expectation. The root and its extensions may repeat vertices. -/
theorem masked_four_root_nonneg (n : ℕ) (mask : (Fin 4 → Fin n) → ℝ)
    (g : (Fin 4 → Fin n) → Fin n → Fin n → ℝ)
    (hm : ∀ r, 0 ≤ mask r)
    (hg : ∀ r, 0 ≤ mean (fun a : Fin n => mean (g r a))) :
    0 ≤ extensionAverage 6 n (fun s => mask (root4 s) * g (root4 s) (s 4) (s 5)) := by
  rw [four_root_average n (fun r a b => mask r * g r a b)]
  apply mean_nonneg
  intro r
  simp_rw [mean_scale]
  exact mul_nonneg (hm r) (hg r)

/-- Conditional edge density at the root, with its other two vertices ordered. -/
def rootedEdgeMean {V : Type*} [Fintype V] (e : V → V → V → ℝ) (v : V) : ℝ :=
  mean (fun p : V × V => e v p.1 p.2)

/-- Averaging conditional edge densities is sampling an ordered triple. -/
theorem rooted_edge_average (n : ℕ) (e : Fin n → Fin n → Fin n → ℝ) :
    mean (rootedEdgeMean e) = extensionAverage 3 n (fun s => e (s 0) (s 1) (s 2)) := by
  rw [extensionAverage_eq_mean]
  let g : Fin n × (Fin n × Fin n) → ℝ := fun p => e p.1 p.2.1 p.2.2
  change _ = mean (fun s => g (tripleEquiv (Fin n) s))
  rw [mean_reindex, mean_product g]
  rfl

private theorem mean_two_pairs {V : Type*} [Fintype V] [Nonempty V]
    (a b : V × V → ℝ) :
    mean (fun p : (V × V) × (V × V) × V => a p.1 * b p.2.1) = mean a * mean b := by
  rw [mean_product (fun p : (V × V) × (V × V) × V => a p.1 * b p.2.1)]
  calc
    _ = mean (fun x : V × V => a x * mean b) := by
      apply congrArg mean
      funext x
      rw [mean_product (fun p : (V × V) × V => a x * b p.1)]
      simp_rw [mean_const]
      exact mean_scale (a x) b
    _ = _ := mean_scale_right _ _

/-- The one-root term uses positions 1,2 and 3,4 as independent ordered pairs.
Position 5 is unused. The host is nonempty so integrating it contributes one. -/
theorem one_root_edge_product (n : ℕ) (hn : 0 < n) (e : Fin n → Fin n → Fin n → ℝ) :
    extensionAverage 6 n (fun s =>
      (e (s 0) (s 1) (s 2) - 4 / 9) * (1 - e (s 0) (s 3) (s 4))) =
    mean (fun v => (rootedEdgeMean e v - 4 / 9) * (1 - rootedEdgeMean e v)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [extensionAverage_eq_mean]
  let g : Fin n × (Fin n × Fin n) × (Fin n × Fin n) × Fin n → ℝ := fun p =>
    (e p.1 p.2.1.1 p.2.1.2 - 4 / 9) * (1 - e p.1 p.2.2.1.1 p.2.2.1.2)
  change mean (fun s => g (edgePairEquiv (Fin n) s)) = _
  rw [mean_reindex, mean_product g]
  apply congrArg mean
  funext v
  let a : Fin n × Fin n → ℝ := fun p => e v p.1 p.2 - 4 / 9
  let b : Fin n × Fin n → ℝ := fun p => 1 - e v p.1 p.2
  change mean (fun p : (Fin n × Fin n) × (Fin n × Fin n) × Fin n => a p.1 * b p.2.1) = _
  rw [mean_two_pairs]
  simp only [a, b, mean_sub, mean_const, rootedEdgeMean]

end W251SlotProducts

end

end

section

/- # Expected correction for the six-vertex integer flag score -/

open scoped BigOperators

noncomputable section

namespace W251ScoreExpectation

open W251Flags W251Sampling W251SlotProducts W251LocalEnergy

def sampleEdge {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ) (s : Fin 6 → Fin n)
    (a b c : ℕ) : ℕ :=
  e (s ⟨a % 6, Nat.mod_lt _ (by decide)⟩) (s ⟨b % 6, Nat.mod_lt _ (by decide)⟩)
    (s ⟨c % 6, Nat.mod_lt _ (by decide)⟩)

def sampleScore {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ) (s : Fin 6 → Fin n) : ℤ :=
  scoreOf (sampleEdge e s)

def sampleCorrection {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ) (s : Fin 6 → Fin n) : ℤ :=
  correction (rootType (sampleEdge e s)) (extension (sampleEdge e s) 4) (extension (sampleEdge e s) 5)

def rootCode {V : Type*} (e : V → V → V → ℕ) (r : Fin 4 → V) : ℕ :=
  e (r 0) (r 1) (r 2) + 2*e (r 0) (r 1) (r 3) +
    4*e (r 0) (r 2) (r 3) + 8*e (r 1) (r 2) (r 3)

def extensionCode {V : Type*} (e : V → V → V → ℕ) (r : Fin 4 → V) (v : V) : ℕ :=
  e (r 0) (r 1) v + 2*e (r 0) (r 2) v + 4*e (r 0) (r 3) v +
    8*e (r 1) (r 2) v + 16*e (r 1) (r 3) v + 32*e (r 2) (r 3) v

def firstVector (x : First) : Fin 4 → ℝ := ![(x.x1 : ℝ), x.x2, x.x3, x.x4]
def secondVector (x : Second) : Fin 5 → ℝ := ![(x.g1 : ℝ), x.g2, x.g3, x.g4, x.g5]

theorem first_cross_cast (x y : First) :
    (firstCross x y : ℝ) = bilinear firstMatrix (firstVector x) (firstVector y) := by
  simp [firstCross, bilinear, firstMatrix, firstVector, Fin.sum_univ_succ]
  ring

theorem second_cross_cast (x y : Second) :
    (secondCross x y : ℝ) = bilinear secondMatrix (secondVector x) (secondVector y) := by
  simp [secondCross, bilinear, secondMatrix, secondVector, Fin.sum_univ_succ]
  ring

private theorem correction_other {r x y : ℕ} (h1 : r ≠ 1) (h3 : r ≠ 3) :
    correction r x y = 0 := by
  unfold correction
  split <;> simp_all

/-- Positivity at a fixed type, including the antisymmetric flag on type 3. -/
theorem conditional_correction_nonneg {V : Type*} [Fintype V] (r : ℕ) (d : V → ℕ) :
    0 ≤ mean (fun a : V => mean (fun b : V => (correction r (d a) (d b) : ℝ))) := by
  by_cases h1 : r = 1
  · subst r
    simp only [correction, Int.cast_mul, Int.cast_ofNat, first_cross_cast]
    simp_rw [mean_scale]
    have h := first_flag_product_nonneg (fun a => firstVector (first (d a)))
    linarith
  by_cases h3 : r = 3
  · subst r
    let z : V → ℝ := fun a => ((second (d a)).g0 : ℝ)
    let x : V → Fin 5 → ℝ := fun a => secondVector (second (d a))
    have hcross (a b : V) : (correction 3 (d a) (d b) : ℝ) =
        36 * (z a * z b) + 3 * bilinear secondMatrix (x a) (x b) := by
      simp only [correction, z, x, Int.cast_mul, Int.cast_add, Int.cast_ofNat, second_cross_cast]
      ring
    simp_rw [hcross, mean_add, mean_scale, mean_scale_right]
    have h := second_flag_product_nonneg x
    nlinarith only [h, sq_nonneg (mean z)]
  · have hzero (a b : V) : (correction r (d a) (d b) : ℝ) = 0 := by
      rw [correction_other h1 h3]
      norm_num
    simp_rw [hzero]
    simp [mean]

/-- The integer correction in the six-vertex certificate has nonnegative
expectation. No condition on repeated vertices or on the host is needed. -/
theorem correction_average_nonneg (n : ℕ) (e : Fin n → Fin n → Fin n → ℕ) :
    0 ≤ extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ)) := by
  let g := fun (r : Fin 4 → Fin n) (a b : Fin n) =>
    (correction (rootCode e r) (extensionCode e r a) (extensionCode e r b) : ℝ)
  change 0 ≤ extensionAverage 6 n (fun s => g (root4 s) (s 4) (s 5))
  rw [four_root_average n g]
  apply W251SlotProducts.mean_nonneg
  intro r
  exact conditional_correction_nonneg (rootCode e r) (extensionCode e r)

/-- The normalization of the integer score is 72. -/
theorem score_average_eq (n : ℕ) (hn : 0 < n) (e : Fin n → Fin n → Fin n → ℕ) :
    extensionAverage 6 n (fun s => (sampleScore e s : ℝ)) =
      72 * mean (fun v =>
        (rootedEdgeMean (fun a b c => (e a b c : ℝ)) v - 4 / 9) *
        (1 - rootedEdgeMean (fun a b c => (e a b c : ℝ)) v)) -
      extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ)) := by
  let w := fun s : Fin 6 → Fin n =>
    ((e (s 0) (s 1) (s 2) : ℝ) - 4 / 9) * (1 - (e (s 0) (s 3) (s 4) : ℝ))
  have hp : (fun s => (sampleScore e s : ℝ)) =
      (fun s => 72 * w s - (sampleCorrection e s : ℝ)) := by
    funext s
    change ((8 * (9 * (e (s 0) (s 1) (s 2) : ℤ) - 4) *
      (1 - (e (s 0) (s 3) (s 4) : ℤ)) - sampleCorrection e s : ℤ) : ℝ) = _
    push_cast
    dsimp [w]
    ring
  have ho := one_root_edge_product n hn (fun a b c => (e a b c : ℝ))
  rw [hp]
  simp only [extensionAverage_eq_mean] at ho ⊢
  rw [mean_sub, mean_scale]
  change mean w = _ at ho
  rw [ho]

end W251ScoreExpectation

end

end

section

/- # Uniform range of the integer six-slot score

The bound allows every labeled triple system, including samples with repeated
vertices. Its constants are attained on unrestricted labeled six-vertex systems.
-/

namespace W251ScoreBounds

open W251Flags W251ScoreExpectation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem type1_bounds :
    ∀ x y : Fin 64, -96 ≤ correction 1 x y ∧ correction 1 x y ≤ 192 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem type3_bounds :
    ∀ x y : Fin 64, -249 ≤ correction 3 x y ∧ correction 3 x y ≤ 537 := by decide

private theorem correction_vanishes {r x y : ℕ} (h1 : r ≠ 1) (h3 : r ≠ 3) :
    correction r x y = 0 := by
  unfold correction
  split <;> simp_all

private theorem extension_lt (e : ℕ → ℕ → ℕ → ℕ) (he : ∀ a b c, e a b c ≤ 1) (v : ℕ) :
    extension e v < 64 := by
  unfold extension
  have := he 0 1 v
  have := he 0 2 v
  have := he 0 3 v
  have := he 1 2 v
  have := he 1 3 v
  have := he 2 3 v
  omega

theorem score_bounds (e : ℕ → ℕ → ℕ → ℕ) (he : ∀ a b c, e a b c ≤ 1) :
    -537 ≤ scoreOf e ∧ scoreOf e ≤ 289 := by
  let x : Fin 64 := ⟨extension e 4, extension_lt e he 4⟩
  let y : Fin 64 := ⟨extension e 5, extension_lt e he 5⟩
  have ha := he 0 1 2
  have hb := he 0 3 4
  have hbit : (e 0 3 4 : ℤ) = 0 ∨ (e 0 3 4 : ℤ) = 1 := by omega
  by_cases h1 : rootType e = 1
  · have ha' : (e 0 1 2 : ℤ) = 1 := by unfold rootType at h1; omega
    have hc := type1_bounds x y
    unfold scoreOf
    rw [h1, ha']
    rcases hbit with h | h <;> rw [h] <;> dsimp [x, y] at hc ⊢ <;> omega
  by_cases h3 : rootType e = 3
  · have ha' : (e 0 1 2 : ℤ) = 1 := by unfold rootType at h3; omega
    have hc := type3_bounds x y
    unfold scoreOf
    rw [h3, ha']
    rcases hbit with h | h <;> rw [h] <;> dsimp [x, y] at hc ⊢ <;> omega
  · have ha' : (e 0 1 2 : ℤ) = 0 ∨ (e 0 1 2 : ℤ) = 1 := by omega
    unfold scoreOf
    simp only [correction_vanishes h1 h3, sub_zero]
    rcases ha' with hx | hx <;> rcases hbit with hy | hy <;> rw [hx, hy] <;> norm_num

/-- The range bound for the statistic passed directly to sampling. -/
theorem sample_score_bounds {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ)
    (he : ∀ a b c, e a b c ≤ 1) (s : Fin 6 → Fin n) :
    (-537 : ℝ) ≤ (sampleScore e s : ℝ) ∧ (sampleScore e s : ℝ) ≤ 289 := by
  have h := score_bounds (sampleEdge e s) (fun _ _ _ => he _ _ _)
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end W251ScoreBounds

end

section

/- # Relabeling and symmetrizing ordered vertex samples -/

open scoped BigOperators

namespace W251Symmetry

open W251Sampling

private def relabel {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k → Fin n) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

private def relabelEmbedding {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k ↪ Fin n) where
  toFun f := σ.toEmbedding.trans f
  invFun f := σ.symm.toEmbedding.trans f
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    exact congrArg f (σ.apply_symm_apply i)
  right_inv f := by
    apply Function.Embedding.ext
    intro i
    exact congrArg f (σ.symm_apply_apply i)

/-- Relabeling positions preserves the total of any statistic on ordered samples. -/
theorem sum_relabel {k n : ℕ} (w : (Fin k → Fin n) → ℝ) (σ : Equiv.Perm (Fin k)) :
    (∑ f : Fin k → Fin n, w (f ∘ σ)) = ∑ f, w f :=
  Equiv.sum_comp (relabel (n := n) σ) w

private theorem sum_embeddings {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    (∑ f ∈ injectiveMaps k n, w f) = ∑ e : Fin k ↪ Fin n, w e := by
  simp only [injectiveMaps, Finset.sum_map]
  rfl

/-- The same change of labels is a bijection on injective samples. -/
theorem sum_injective_relabel {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    (∑ f ∈ injectiveMaps k n, w (f ∘ σ)) = ∑ f ∈ injectiveMaps k n, w f := by
  rw [sum_embeddings, sum_embeddings]
  exact Equiv.sum_comp (relabelEmbedding (n := n) σ) (fun e : Fin k ↪ Fin n => w e)

/-- Average the statistic on a labeled sample over every permutation of its slots. -/
noncomputable def symmetrize {k n : ℕ} (w : (Fin k → Fin n) → ℝ) (f : Fin k → Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin k), w (f ∘ σ)) / k.factorial

/-- The averaged statistic has identical values on isomorphic labelings of
the same ordered sample. -/
theorem symmetrize_relabel {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (f : Fin k → Fin n) (τ : Equiv.Perm (Fin k)) :
    symmetrize w (f ∘ τ) = symmetrize w f := by
  unfold symmetrize
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin k) => w (f ∘ σ))

private theorem sum_symmetrize_of_invariant {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (s : Finset (Fin k → Fin n))
    (h : ∀ σ : Equiv.Perm (Fin k), (∑ f ∈ s, w (f ∘ σ)) = ∑ f ∈ s, w f) :
    (∑ f ∈ s, symmetrize w f) = ∑ f ∈ s, w f := by
  unfold symmetrize
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp [ne_of_gt hpos]

/-- Symmetrization preserves the with-replacement expectation. -/
theorem average_symmetrize {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    extensionAverage k n (symmetrize w) = extensionAverage k n w := by
  unfold extensionAverage
  rw [sum_symmetrize_of_invariant w Finset.univ (sum_relabel w)]

/-- Symmetrization also preserves the without-replacement expectation. -/
theorem injective_average_symmetrize {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    (∑ f ∈ injectiveMaps k n, symmetrize w f) / (n.descFactorial k : ℝ) =
      (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ) := by
  rw [sum_symmetrize_of_invariant w (injectiveMaps k n) (sum_injective_relabel w)]

/-- A pointwise nonnegative certificate on unlabeled configurations yields a
nonnegative average of the original labeled expression on injective samples. -/
theorem injective_average_nonneg {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (h : ∀ f, Function.Injective f → 0 ≤ symmetrize w f) :
    0 ≤ (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ) := by
  rw [← injective_average_symmetrize w]
  exact div_nonneg (Finset.sum_nonneg fun f hf => h f (mem_injectiveMaps.mp hf))
    (Nat.cast_nonneg _)

/-- Transfer a pointwise lower bound checked on unlabeled injective samples
to the fully independent sampling model, with the explicit collision loss. -/
theorem with_replacement_lower {k n : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (w : (Fin k → Fin n) → ℝ) (L U M : ℝ) (hLU : L < U)
    (hw : ∀ f, L ≤ w f ∧ w f ≤ U)
    (h : ∀ f, Function.Injective f → M ≤ symmetrize w f) :
    M - (U - L) * ((k.choose 2 : ℝ) / n) ≤ extensionAverage k n w := by
  have hcount : 0 < (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk)
  have hmean : M ≤ (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ) := by
    rw [← injective_average_symmetrize w]
    apply (le_div_iff₀ hcount).2
    calc
      _ = ∑ _f ∈ injectiveMaps k n, M := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun f hf => h f (mem_injectiveMaps.mp hf)
  have her := bounded_average_injective_error k n hk hn w L U hLU hw
  linarith [(abs_le.mp her).1]

end W251Symmetry

end

section

/- # From ordered edge probability to the restricted tetrahedron density bound -/

noncomputable section

namespace W251Limit

open Filter W251Complement

/-- Edge density under a uniform choice of three distinct vertices. -/
def edgeDensity {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  (H.card : ℝ) / (n.choose 3 : ℝ)

/-- Edge probability for three independent uniform draws, with repeats rejected. -/
def orderedEdgeProbability {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  6 * (H.card : ℝ) / (n : ℝ) ^ 3

theorem six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h : (m + 1) * ((m + 2) * ((m + 3) * 1)) = 6 * (m + 3).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
  have hr := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hr ⊢
  nlinarith only [hr]

theorem edgeDensity_bounds {n : ℕ} (hn : 3 ≤ n) {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    0 ≤ edgeDensity H ∧ edgeDensity H ≤ 1 := by
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hb : H.card ≤ n.choose 3 := by
    simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hH
  constructor
  · unfold edgeDensity
    positivity
  · unfold edgeDensity
    apply (div_le_iff₀ hc).mpr
    simpa only [one_mul] using (show (H.card : ℝ) ≤ (n.choose 3 : ℝ) by exact_mod_cast hb)

/-- Rejecting repeated vertices loses at most the probability that some pair agrees. -/
theorem edgeDensity_sub_orderedEdgeProbability {n : ℕ} (hn : 3 ≤ n)
    {H : Finset (Finset (Fin n))} (hH : H ⊆ Finset.univ.powersetCard 3) :
    0 ≤ edgeDensity H - orderedEdgeProbability H ∧
      edgeDensity H - orderedEdgeProbability H ≤ 3 / (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hp : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn0 _
  obtain ⟨hd0, hd1⟩ := edgeDensity_bounds hn hH
  have hcount : edgeDensity H * (n.choose 3 : ℝ) = (H.card : ℝ) :=
    div_mul_cancel₀ _ hc.ne'
  have hpoly : 0 ≤ 3 * (n : ℝ) ^ 2 - 2 * n := by
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ 3 * (n : ℝ) - 2 by linarith)]
  have heq : (edgeDensity H - orderedEdgeProbability H) * (n : ℝ) ^ 3 =
      edgeDensity H * (3 * (n : ℝ) ^ 2 - 2 * n) := by
    rw [sub_mul, orderedEdgeProbability, div_mul_cancel₀ _ hp.ne', ← hcount]
    have hx := congrArg (fun x : ℝ => edgeDensity H * x) (six_mul_choose_three n hn)
    nlinarith only [hx]
  constructor
  · apply le_of_not_gt
    intro hneg
    have h := mul_neg_of_neg_of_pos hneg hp
    rw [heq] at h
    exact (not_lt_of_ge (mul_nonneg hd0 hpoly)) h
  · apply le_of_not_gt
    intro hlarge
    have h := mul_lt_mul_of_pos_right hlarge hp
    have hratio : 3 / (n : ℝ) * (n : ℝ) ^ 3 = 3 * (n : ℝ) ^ 2 := by
      field_simp [hn0.ne']
    rw [hratio, heq] at h
    have hu := mul_le_mul_of_nonneg_right hd1 hpoly
    nlinarith only [h, hu, hn0.le]

/-- A uniform finite estimate with a constant independent of the hypergraph. -/
def FiniteLower (C : ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)),
    H ⊆ Finset.univ.powersetCard 3 → AvoidsZeroThree H →
      4 / 9 ≤ edgeDensity H + C / (n : ℝ)

theorem finiteLower_of_ordered {C : ℝ}
    (h : ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)),
      H ⊆ Finset.univ.powersetCard 3 → AvoidsZeroThree H →
        4 / 9 ≤ orderedEdgeProbability H + C / (n : ℝ)) :
    FiniteLower C := by
  intro n hn H hH ha
  have hgap := (edgeDensity_sub_orderedEdgeProbability (by omega : 3 ≤ n) hH).1
  linarith [h n hn H hH ha]

theorem upper_of_normalized_lower (C : ℝ) (hlower : FiniteLower C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  apply upper_of_lower
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (max 6 N)] with n hn
  intro H hH ha
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  have hth : C / ε ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hnN)
  have herror : C / (n : ℝ) ≤ ε := by
    apply (div_le_iff₀ hn0).mpr
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hth
  have h := hlower n hn6 H hH ha
  unfold edgeDensity at h
  apply (le_div_iff₀ hc).mp
  linarith

end W251Limit

end

end

section

/- # Edge indicators for ordered samples of three vertices -/

noncomputable section

namespace W251EdgeAverage

/-- Exactly `k!` maps from `Fin k` have a prescribed image of size `k`. -/
theorem card_maps_with_image {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (e : Finset V) (he : e.card = k) :
    ((Finset.univ : Finset (Fin k → V)).filter (fun f => Finset.univ.image f = e)).card =
      k.factorial := by
  classical
  let F := (Finset.univ : Finset (Fin k → V)).filter (fun f => Finset.univ.image f = e)
  let toFiber : (Fin k ↪ ↥e) → ↥F := fun g =>
    ⟨fun i => (g i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact (g i).property
      · have hinj : Function.Injective (fun i => (g i).val) :=
          Subtype.val_injective.comp g.injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, he]⟩⟩
  have hI : Function.Injective toFiber := by
    intro f g h
    apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  have hS : Function.Surjective toFiber := by
    intro f
    have hf : Finset.univ.image f.val = e := (Finset.mem_filter.mp f.property).2
    have hcard : (Finset.univ.image f.val).card = (Finset.univ : Finset (Fin k)).card := by
      rw [hf, he, Finset.card_univ, Fintype.card_fin]
    have hinj : Function.Injective f.val := fun i j hij =>
      (Finset.card_image_iff.mp hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij
    let g : Fin k ↪ ↥e :=
      ⟨fun i => ⟨f.val i, by
        rw [← hf]
        exact Finset.mem_image_of_mem f.val (Finset.mem_univ i)⟩,
       fun _ _ hh => hinj (congrArg Subtype.val hh)⟩
    exact ⟨g, Subtype.ext rfl⟩
  have h := (Fintype.card_congr (Equiv.ofBijective toFiber ⟨hI, hS⟩)).symm
  change F.card = k.factorial
  calc
    F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ = Fintype.card (Fin k ↪ ↥e) := h
    _ = k.factorial := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, he, Nat.descFactorial_self]

/-- An ordered triple is accepted exactly when its image is an edge. -/
def edgeIndicator {n : ℕ} (H : Finset (Finset (Fin n))) (f : Fin 3 → Fin n) : ℝ :=
  if Finset.univ.image f ∈ H then 1 else 0

theorem edgeIndicator_eq {n : ℕ} (H : Finset (Finset (Fin n))) (f : Fin 3 → Fin n) :
    edgeIndicator H f = if ({f 0, f 1, f 2} : Finset (Fin n)) ∈ H then 1 else 0 := by
  simp [edgeIndicator, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]

theorem sum_edgeIndicator {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ f : Fin 3 → Fin n, edgeIndicator H f) = 6 * (H.card : ℝ) := by
  classical
  calc
    (∑ f : Fin 3 → Fin n, edgeIndicator H f) =
        ∑ f : Fin 3 → Fin n, ∑ e ∈ H, if Finset.univ.image f = e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      simp [edgeIndicator]
    _ = ∑ e ∈ H, ∑ f : Fin 3 → Fin n, if Finset.univ.image f = e then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ _e ∈ H, (6 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := card_maps_with_image e (Finset.mem_powersetCard.mp (hH he)).2
      rw [← Finset.sum_filter]
      simp [hc, Nat.factorial]
    _ = 6 * (H.card : ℝ) := by simp [mul_comm]

/-- Uniform ordered sampling with replacement yields the specified edge probability. -/
theorem average_edgeIndicator {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ f : Fin 3 → Fin n, edgeIndicator H f) / (n : ℝ) ^ 3 =
      W251Limit.orderedEdgeProbability H := by
  unfold W251Limit.orderedEdgeProbability
  rw [sum_edgeIndicator H hH]

end W251EdgeAverage

end

end

section

/- # The finite density consequence of the six-vertex certificate

The conditional hypothesis below is a pointwise calculation on injective
six-tuples. The sampling, positivity, complementation and limit arguments are
uniform in the host hypergraph. -/

noncomputable section

namespace W251Density

open Filter W251Complement W251Limit W251Sampling W251Symmetry W251EdgeAverage
open W251ScoreExpectation W251ScoreBounds W251SlotProducts W251LocalEnergy

def hostEdge {n : ℕ} (H : Finset (Finset (Fin n))) (a b c : Fin n) : ℕ :=
  if ({a, b, c} : Finset (Fin n)) ∈ H then 1 else 0

theorem hostEdge_le_one {n : ℕ} (H : Finset (Finset (Fin n))) (a b c : Fin n) :
    hostEdge H a b c ≤ 1 := by
  unfold hostEdge
  split <;> decide

theorem rooted_host_edge_mean {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    mean (rootedEdgeMean (fun a b c => (hostEdge H a b c : ℝ))) = orderedEdgeProbability H := by
  rw [rooted_edge_average]
  have hi : (fun s : Fin 3 → Fin n => (hostEdge H (s 0) (s 1) (s 2) : ℝ)) =
      edgeIndicator H := by
    funext f
    rw [edgeIndicator_eq]
    unfold hostEdge
    split <;> norm_num
  rw [hi]
  exact average_edgeIndicator H hH

def CertificateNonnegative : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H ⊆ Finset.univ.powersetCard 3 →
    AvoidsZeroThree H → ∀ s : Fin 6 → Fin n, Function.Injective s →
      0 ≤ symmetrize (fun u => (sampleScore (hostEdge H) u : ℝ)) s

/-- The ordered edge probability satisfies the finite loss 1239/(4n). -/
theorem ordered_lower_of_certificate {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (hcert : ∀ s : Fin 6 → Fin n, Function.Injective s →
      0 ≤ symmetrize (fun u => (sampleScore (hostEdge H) u : ℝ)) s) :
    4 / 9 ≤ orderedEdgeProbability H + (1239 / 4) / (n : ℝ) := by
  have hn0 : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let e := hostEdge H
  let d := rootedEdgeMean (fun a b c => (e a b c : ℝ))
  have hs := with_replacement_lower hn hn0 (fun u => (sampleScore e u : ℝ))
    (-537) 289 0 (by norm_num) (sample_score_bounds e (hostEdge_le_one H)) hcert
  rw [score_average_eq n hn0 e] at hs
  have hc := correction_average_nonneg n e
  have hprod := edge_product_upper d
  have hmean : mean d = orderedEdgeProbability H := rooted_host_edge_mean H hH
  rw [← hmean]
  change 0 - (289 - (-537)) * ((Nat.choose 6 2 : ℝ) / (n : ℝ)) ≤
    72 * mean (fun v => (d v - 4 / 9) * (1 - d v)) -
    extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ)) at hs
  rw [show (Nat.choose 6 2 : ℝ) = 15 by norm_num [Nat.choose]] at hs
  simp only [div_eq_mul_inv] at hs hprod ⊢
  linarith only [hs, hprod, hc]

theorem finite_lower_of_certificate (hc : CertificateNonnegative) : FiniteLower (1239 / 4) := by
  apply finiteLower_of_ordered
  intro n hn H hH ha
  exact ordered_lower_of_certificate hn H hH (hc n H hH ha)

/-- Registered five-ninths upper bound from the six-vertex certificate. -/
theorem upper_of_certificate (hc : CertificateNonnegative) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) :=
  upper_of_normalized_lower _ (finite_lower_of_certificate hc)

end W251Density

end

end

section

/- # From the six-vertex certificate to the restricted tetrahedron theorem -/

namespace W251Canonical

open Filter W251Order W251Sampling W251Symmetry W251Flags W251Encode W251Density W251ScoreExpectation

private theorem scoreOf_congr {a b : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ i j k, i < j → j < k → k < 6 → a i j k = b i j k) :
    scoreOf a = scoreOf b := by
  simp (disch := decide) only [scoreOf, rootType, extension, h]

private theorem sampled_edge_eq {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < 6) :
    sampleEdge (hostEdge H) (s ∘ σ) a b c =
      slotEdge (encode (pattern H s)) (orderList σ) a b c := by
  have ha : a < 6 := by omega
  have hb : b < 6 := by omega
  let i : Fin 6 := ⟨a,ha⟩
  let j : Fin 6 := ⟨b,hb⟩
  let k : Fin 6 := ⟨c,hc⟩
  have hij := σ.injective.ne (ne_of_lt (show i < j from hab))
  have hik := σ.injective.ne (ne_of_lt (show i < k from hab.trans hbc))
  have hjk := σ.injective.ne (ne_of_lt (show j < k from hbc))
  have hcard : ({σ i, σ j, σ k} : Finset (Fin 6)).card = 3 := by
    simp [hij, hik, hjk]
  unfold slotEdge
  rw [orderList_get σ a ha, orderList_get σ b hb, orderList_get σ c hc]
  rw [edge_encode (pattern H s) (σ i) (σ j) (σ k) hij hik hjk]
  simp only [sampleEdge, hostEdge, Function.comp_apply, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, mem_pattern, hcard, true_and, Finset.image_insert, Finset.image_singleton]
  rfl

theorem sample_score_eq_slot {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) :
    sampleScore (hostEdge H) (s ∘ σ) = slotScore (encode (pattern H s)) (orderList σ) :=
  scoreOf_congr (sampled_edge_eq H s σ)

/-- Relabel the sample to minimize its encoded mask, then apply the finite
certificate and sum over the bijection between the two permutation enumerators. -/
theorem certificate_of_tables
    (classify : ∀ m : ℕ, m < 2^20 → W251Six.admissible m = true →
      (∀ p : List ℕ, p.Perm (List.range 6) → m ≤ W251Six.relabel m (W251Six.inducedBits p)) →
      m ∈ W251Six.representatives)
    (scores : ∀ m : ℕ, m ∈ W251Six.representatives → 0 ≤ totalScore m) :
    W251Density.CertificateNonnegative := by
  classical
  intro n H hH ha s hs
  let c (σ : Equiv.Perm (Fin 6)) := encode (pattern H (s ∘ σ))
  obtain ⟨σ, _, minimal⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  let u := s ∘ σ
  let m := encode (pattern H u)
  have hu : Function.Injective u := hs.comp σ.injective
  have hadm : W251Six.admissible m = true :=
    admissible_encode _ (pattern_subset H u) (pattern_avoids H u hu hH ha)
  have hmem : m ∈ W251Six.representatives := by
    apply classify m (encode_lt _) hadm
    intro p hp
    obtain ⟨τ, rfl⟩ := exists_orderList hp
    rw [← W251Relabel.encode_relabel H u τ]
    exact minimal (τ.trans σ) (Finset.mem_univ _)
  have hsum : (∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ)) = totalScore m := by
    calc
      _ = ∑ τ : Equiv.Perm (Fin 6), slotScore m (orderList τ) :=
        Finset.sum_congr rfl fun τ _ => sample_score_eq_slot H u τ
      _ = _ := sum_orderList (slotScore m)
  have hnonneg : (0 : ℤ) ≤ ∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ) :=
    hsum.symm ▸ scores m hmem
  rw [← symmetrize_relabel (fun t => (sampleScore (hostEdge H) t : ℝ)) s σ]
  unfold symmetrize
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hr : (0 : ℝ) ≤ ((∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ) : ℤ) : ℝ) := by
    exact_mod_cast hnonneg
  change (0 : ℝ) ≤ ∑ τ : Equiv.Perm (Fin 6), (sampleScore (hostEdge H) (u ∘ τ) : ℝ)
  simpa only [Int.cast_sum] using hr

end W251Canonical

end

section

/- # Classifying the six-vertex masks through their last five vertices

The ten high bits are the triples avoiding vertex 0. First normalize these
ten bits under vertex permutations fixing 0. There are nine possibilities.
Each of their 1024 extensions can then be checked directly. -/

namespace W251NormalForm

open W251Six

private structure Move where
  perm : List ℕ
  lowBits : List ℕ
  highBits : List ℕ

private def moves : List Move := [
    ⟨[0, 1, 5, 2, 3, 4], [3, 0, 1, 2, 6, 8, 9, 4, 5, 7], [2, 4, 5, 0, 1, 3, 7, 8, 9, 6]⟩,
    ⟨[0, 1, 4, 2, 3, 5], [2, 0, 1, 3, 5, 7, 9, 4, 6, 8], [1, 3, 5, 0, 2, 4, 6, 8, 9, 7]⟩,
    ⟨[0, 2, 1, 5, 3, 4], [0, 6, 4, 5, 3, 1, 2, 8, 9, 7], [2, 0, 1, 7, 8, 6, 4, 5, 3, 9]⟩,
    ⟨[0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 7, 8, 5, 6, 9], [0, 3, 4, 1, 2, 5, 6, 7, 9, 8]⟩,
    ⟨[0, 2, 1, 3, 5, 4], [0, 4, 6, 5, 1, 3, 2, 8, 7, 9], [0, 2, 1, 7, 6, 8, 4, 3, 5, 9]⟩]

private def highReps : List ℕ := [75, 76, 79, 86, 116, 223, 235, 236, 1023]

private def highQuads : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 3, 6), (0, 2, 4, 7), (1, 2, 5, 8), (3, 4, 5, 9), (6, 7, 8, 9)]

private def shiftQuad : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (a,b,c,d) => (10+a,10+b,10+c,10+d)

private def goodQuad (m : ℕ) : ℕ × ℕ × ℕ × ℕ → Bool
  | (a,b,c,d) =>
    let n := bit m a + bit m b + bit m c + bit m d
    n != 0 && n != 3

private def high (m : ℕ) := m >>> 10

private theorem high_div (m : ℕ) : high m = m / 1024 :=
  Nat.shiftRight_eq_div_pow m 10

private theorem high_bit (m i : ℕ) : bit (high m) i = bit m (10+i) := by
  simp only [high, bit, Nat.shiftRight_add]

private theorem highQuads_present :
    highQuads.all (fun q => quadrupleIndices.contains (shiftQuad q)) = true := by decide +kernel

private theorem high_admissible {m : ℕ} (hm : admissible m = true) :
    highQuads.all (goodQuad (high m)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have hmem : shiftQuad q ∈ quadrupleIndices := by
    simpa using List.all_eq_true.mp highQuads_present q hq
  have hfull := List.all_eq_true.mp hm (shiftQuad q) hmem
  rcases q with ⟨a,b,c,d⟩
  change goodQuad m (10+a,10+b,10+c,10+d) = true at hfull
  simpa only [goodQuad, high_bit] using hfull

private theorem moves_valid : moves.all (fun v => decide
    (v.perm.Perm (List.range 6) ∧ v.lowBits.length = 10 ∧
      inducedBits v.perm = v.lowBits ++ v.highBits.map (10+·))) = true := by decide +kernel

private theorem relabel_bound (m : ℕ) (p : List ℕ) : relabel m p < 2^p.length := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons i tail ih =>
    simp only [relabel, List.length_cons, pow_succ]
    split <;> omega

private theorem relabel_append (m : ℕ) (p q : List ℕ) :
    relabel m (p++q) = relabel m p + 2^p.length * relabel m q := by
  induction p with
  | nil => simp [relabel]
  | cons i tail ih =>
    simp only [List.cons_append, List.length_cons, relabel, ih, pow_succ]
    ring

private theorem relabel_high (m : ℕ) (p : List ℕ) :
    relabel m (p.map (10+·)) = relabel (high m) p := by
  induction p with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.map_cons, relabel, ih, high, Nat.testBit_shiftRight]

private def highAccepted (q : ℕ) : Bool :=
  !(highQuads.all (goodQuad q)) || !(moves.all (fun v => decide (q ≤ relabel q v.highBits))) ||
    highReps.contains q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem high_table : (List.range 1024).all highAccepted = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem extension_table : highReps.all (fun q =>
    (List.range 1024).all (fun r => accepted (1024*q+r))) = true := by decide +kernel

/-- Global minimality is only used for actual permutations of the six vertices.
The larger finite check considers nine families of 1024 ten-bit extensions. -/
theorem mem_representatives {m : ℕ} (bound : m < 2^20) (adm : admissible m = true)
    (least : ∀ p : List ℕ, p.Perm (List.range 6) → m ≤ relabel m (inducedBits p)) :
    m ∈ representatives := by
  have highLeast : moves.all (fun v => decide (high m ≤ relabel (high m) v.highBits)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨hp,hl,hi⟩ := of_decide_eq_true (List.all_eq_true.mp moves_valid v hv)
    have hle := least v.perm hp
    rw [hi, relabel_append, relabel_high, hl] at hle
    have hlow := relabel_bound m v.lowBits
    rw [hl] at hlow
    change m ≤ relabel m v.lowBits + 1024 * relabel (high m) v.highBits at hle
    change relabel m v.lowBits < 1024 at hlow
    apply decide_eq_true
    have hd := high_div m
    omega
  have hq : high m < 1024 := by
    rw [high_div]
    change m < 1048576 at bound
    omega
  have hrep : high m ∈ highReps := by
    have h := List.all_eq_true.mp high_table (high m) (List.mem_range.mpr hq)
    simpa [highAccepted, high_admissible adm, highLeast] using h
  have test := List.all_eq_true.mp (List.all_eq_true.mp extension_table (high m) hrep)
    (m%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reconstruct : 1024*high m + m%1024 = m := by rw [high_div]; omega
  rw [reconstruct] at test
  have fineLeast : bitPermutations.all (fun p => decide (m ≤ relabel m p)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    rw [← actions_are_induced.2] at hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact decide_eq_true (least v (of_decide_eq_true (List.all_eq_true.mp actions_are_induced.1 v hv)))
  simpa [accepted, adm, fineLeast] using test

end W251NormalForm

end

section

/- # Exact six-vertex flag scores, in units of 1/(72 × 720) -/

namespace W251Flags

/-- The insertion algorithm enumerates the same labeled graphs in an order that
reduces by structural recursion in the Lean kernel. -/
private theorem totalScore_structural (m : ℕ) :
    totalScore m = ((List.range 6).permutations'.map (slotScore m)).sum :=
  ((List.permutations_perm_permutations' (List.range 6)).map (slotScore m)).sum_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H1 : totalScore 78593 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H2 : totalScore 77128 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H3 : totalScore 76984 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H4 : totalScore 77640 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H5 : totalScore 76983 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H6 : totalScore 119631 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H7 : totalScore 228863 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H8 : totalScore 1048575 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H9 : totalScore 77000 = 216 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H10 : totalScore 78612 = 432 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H11 : totalScore 78595 = 900 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H12 : totalScore 78157 = 2436 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H13 : totalScore 88770 = 1368 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H14 : totalScore 77132 = 1236 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H15 : totalScore 78613 = 1152 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H16 : totalScore 78665 = 144 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H17 : totalScore 78262 = 168 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H18 : totalScore 77006 = 1044 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H19 : totalScore 78031 = 1728 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H20 : totalScore 81684 = 252 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H21 : totalScore 81688 = 804 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H22 : totalScore 88662 = 5364 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H23 : totalScore 81683 = 4584 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H24 : totalScore 81336 = 2856 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H25 : totalScore 81353 = 240 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H26 : totalScore 81737 = 5088 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H27 : totalScore 242467 = 14400 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H28 : totalScore 76991 = 288 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H29 : totalScore 81261 = 3132 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H30 : totalScore 81335 = 288 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H31 : totalScore 229048 = 2304 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H32 : totalScore 241500 = 4608 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H33 : totalScore 81151 = 972 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H34 : totalScore 229047 = 5184 := by
  rw [totalScore_structural]
  decide +kernel

/-- Each representative has nonnegative average flag score. -/
theorem representative_score_nonneg {m : ℕ} (hm : m ∈ W251Six.representatives) :
    0 ≤ totalScore m := by
  simp only [W251Six.representatives, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H5.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H3.symm
  · exact (show (0 : ℤ) ≤ 288 by decide).trans_eq score_H28.symm
  · exact (show (0 : ℤ) ≤ 216 by decide).trans_eq score_H9.symm
  · exact (show (0 : ℤ) ≤ 1044 by decide).trans_eq score_H18.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H2.symm
  · exact (show (0 : ℤ) ≤ 1236 by decide).trans_eq score_H14.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H4.symm
  · exact (show (0 : ℤ) ≤ 1728 by decide).trans_eq score_H19.symm
  · exact (show (0 : ℤ) ≤ 2436 by decide).trans_eq score_H12.symm
  · exact (show (0 : ℤ) ≤ 168 by decide).trans_eq score_H17.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H1.symm
  · exact (show (0 : ℤ) ≤ 900 by decide).trans_eq score_H11.symm
  · exact (show (0 : ℤ) ≤ 432 by decide).trans_eq score_H10.symm
  · exact (show (0 : ℤ) ≤ 1152 by decide).trans_eq score_H15.symm
  · exact (show (0 : ℤ) ≤ 144 by decide).trans_eq score_H16.symm
  · exact (show (0 : ℤ) ≤ 972 by decide).trans_eq score_H33.symm
  · exact (show (0 : ℤ) ≤ 3132 by decide).trans_eq score_H29.symm
  · exact (show (0 : ℤ) ≤ 288 by decide).trans_eq score_H30.symm
  · exact (show (0 : ℤ) ≤ 2856 by decide).trans_eq score_H24.symm
  · exact (show (0 : ℤ) ≤ 240 by decide).trans_eq score_H25.symm
  · exact (show (0 : ℤ) ≤ 4584 by decide).trans_eq score_H23.symm
  · exact (show (0 : ℤ) ≤ 252 by decide).trans_eq score_H20.symm
  · exact (show (0 : ℤ) ≤ 804 by decide).trans_eq score_H21.symm
  · exact (show (0 : ℤ) ≤ 5088 by decide).trans_eq score_H26.symm
  · exact (show (0 : ℤ) ≤ 5364 by decide).trans_eq score_H22.symm
  · exact (show (0 : ℤ) ≤ 1368 by decide).trans_eq score_H13.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H6.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H7.symm
  · exact (show (0 : ℤ) ≤ 5184 by decide).trans_eq score_H34.symm
  · exact (show (0 : ℤ) ≤ 2304 by decide).trans_eq score_H31.symm
  · exact (show (0 : ℤ) ≤ 4608 by decide).trans_eq score_H32.symm
  · exact (show (0 : ℤ) ≤ 14400 by decide).trans_eq score_H27.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H8.symm

end W251Flags

end

section

/- # The restricted tetrahedron inequality -/

namespace W251Canonical

open Filter

theorem certificate_nonnegative : W251Density.CertificateNonnegative :=
  certificate_of_tables (fun _ => W251NormalForm.mem_representatives)
    (fun _ => W251Flags.representative_score_nonneg)

/-- The restricted tetrahedron upper bound in the registered finite-hypergraph formulation. -/
theorem restricted_tetrahedron :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) :=
  W251Density.upper_of_certificate certificate_nonnegative

end W251Canonical

end

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H1 :=
  W251Canonical.restricted_tetrahedron
