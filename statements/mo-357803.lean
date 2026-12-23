import Mathlib

/-!
# Infinite positions in 3D chomp

Source: https://mathoverflow.net/questions/357803
Question by Thomas (CC BY-SA). Credit: @sturdy4days
Rules: https://mathoverflow.net/questions/226124

Columns are labeled by the ordered pair of finite coordinates. The
height is the number of cells left or top for omega. Every such nonempty downset is
playable by biting at the first missing level in each finite column,
omitting empty moves. With four infinite columns the poison is present.
We omit the instantly losing move at the origin, so a terminal position
is losing. The order on boards is the well-founded pointwise order.

To classify the positions we give the set by an arithmetic membership
criterion. The right side uses only finite Boolean tests and two
successive eventual values. In particular it has no reference to Lost
or to play of unbounded length. Both the square and the two orientations
of the hook are included. The outer index bounds moves on infinite
columns at multiplicity four. The inner index does so at multiplicity
three. The number of moves tested at multiplicity two is explicit.

We exhibit the transpose separately since the question displays matrices
and does not specify a symmetry quotient. Readers identifying transposes
can remove the original and its transpose on each side of the set equality.
The criterion applies unchanged. This formula leaves open the existence of a further symmetry class and
the problem of finding an effective stopping rule for the two limits.
-/

namespace OMA.S_mo_357803

abbrev Sq := Fin 3 × Fin 3
abbrev Board := Sq → ℕ∞

noncomputable def bite (h : Board) (i : Sq) (k : ℕ) : Board :=
  fun j => if i ≤ j then min (h j) (k : ℕ∞) else h j

def Safe (h : Board) (i : Sq) (k : ℕ) : Prop :=
  (k : ℕ∞) < h i ∧ (i ≠ 0 ∨ k ≠ 0)

def tops (h : Board) : Finset Sq := Finset.univ.filter (fun i => h i = ⊤)

def Lost : Board → Prop :=
  (wellFounded_lt (α := Board)).fix fun h rec =>
    ∀ (i : Sq) (k : ℕ) (s : Safe h i k), ¬rec (bite h i k)
      (Pi.lt_def.mpr ⟨fun j => by unfold bite; split <;> simp,
        i, by simpa only [bite, le_refl, if_true] using min_lt_of_right_lt s.1⟩)


def qt (h : Board) : Prop := Antitone h ∧ (tops h).card = 4

def width (B : ℕ) := 9 * B + 2
def bound (B : ℕ) := B + 2 + 2 ^ ((B+1)^9 * (1 + (width B + 1)^2))

def ceilingN (a b : ℕ) (h : Board) : ℕ :=
  max (max a b) (Finset.univ.sup fun i => (h i).toNat)

def score (M : ℕ) (h : Board) : ℕ :=
  ∑ i, if h i = ⊤ then M else (h i).toNat

def crop (h : Board) (i : Sq) (k : ℕ) : Board :=
  fun j => if i ≤ j then
    if h j = ⊤ then k else (min (h j).toNat k : ℕ)
    else h j

def movesN (a b M : ℕ) (h : Board) (i : Sq) : ℕ :=
  if h i = ⊤ then
    if (tops h).card = 4 then a else if (tops h).card = 3 then b else M
  else (h i).toNat

def scan (a b M : ℕ) : ℕ → Board → Bool
  | 0, _ => false
  | n+1, h =>
    if (tops h).card = 1 then false else
    (List.finRange 3).all fun x =>
      (List.finRange 3).all fun y =>
        (List.range (movesN a b M h (x,y))).all fun k =>
          decide ((x,y) = (0:Sq) ∧ k = 0) || !(scan a b M n (crop h (x,y) k))

def sieve (a b : ℕ) (h : Board) : Bool :=
  let M := bound (ceilingN a b h)
  scan a b M (score M h + 1) h


def original : Board := fun i => ![![⊤,⊤,1],![⊤,⊤,1],![2,0,0]] i.1 i.2

open Filter

theorem main :
    Lost original ∧
    (∃ h, qt h ∧ h ≠ original ∧ Lost h) ∧
    {h | qt h ∧ h ≠ original ∧ Lost h} =
      {h | qt h ∧ h ≠ original ∧
        ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, sieve a b h = true} ∧
    (∀ h, qt h → ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, (sieve a b h = true ↔ Lost h)) := by
  sorry

end OMA.S_mo_357803
