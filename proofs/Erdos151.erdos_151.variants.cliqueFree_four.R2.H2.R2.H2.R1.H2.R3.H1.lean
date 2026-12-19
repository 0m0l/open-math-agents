import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3

-- Credit: @shawnveltman
/-!
# Triangle edge coloring of K₄-free graphs of maximum degree eight

Credit: @shawnveltman. The degree-eight coloring argument, its finite
two- and three-star checks, and the order-65 extension were developed
in this project.

This proof retains the finite seven-vertex link-extension theorem of
@SanskarX10 and the compact witness verification from PR 62717.
The large-order route is adapted from @Exten298 (PR 46596) and the work of
@divmxnd0x, @tameraktasTU, and the contributors credited in the parent
reductions. Each included module appears once in dependency order.

-/


section WagnerGeometrySource

/- Local geometry of the eight-vertex Wagner graph. -/

namespace DegreeEight

open SimpleGraph
noncomputable section

def WagnerAdj (i j : Fin 8) : Prop := j = i + 1 ∨ i = j + 1 ∨ j = i + 4

instance (i j : Fin 8) : Decidable (WagnerAdj i j) := by
  unfold WagnerAdj
  infer_instance

def WagnerChord (i j : Fin 8) : Bool := decide (j = i + 4)

theorem wagnerAdj_of_chord {i j : Fin 8} (h : WagnerChord i j = true) : WagnerAdj i j :=
  Or.inr (Or.inr (of_decide_eq_true h))

theorem wagner_shift :
    ∀ i j : Fin 8, WagnerAdj i j → WagnerAdj (i + 4) (j + 4) := by decide +kernel

theorem wagnerChord_symm : ∀ i j : Fin 8, WagnerChord i j = WagnerChord j i := by
  decide +kernel

def normalizedSecond (k : Bool) : Fin 8 := if k then 4 else 1

def normalizedMap (i j p : Fin 8) : Fin 8 := if j = i - 1 then i - p else i + p

theorem normalizedMap_inj :
    ∀ i j p q : Fin 8, normalizedMap i j p = normalizedMap i j q → p = q := by
  decide +kernel

def normalizedPerm (i j : Fin 8) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (normalizedMap i j)
    ⟨normalizedMap_inj i j, Finite.surjective_of_injective (normalizedMap_inj i j)⟩

theorem normalizedMap_first :
    ∀ i j : Fin 8, normalizedMap i j 0 = i := by decide +kernel

theorem normalizedMap_second :
    ∀ i j : Fin 8, WagnerAdj i j →
      normalizedMap i j (normalizedSecond (WagnerChord i j)) = j := by decide +kernel

theorem normalizedMap_adj :
    ∀ i j p q : Fin 8, WagnerAdj (normalizedMap i j p) (normalizedMap i j q) ↔ WagnerAdj p q := by
  decide +kernel

theorem normalizedMap_opp :
    ∀ i j p : Fin 8, normalizedMap i j (p + 4) = normalizedMap i j p + 4 := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V} {a b c : V}

structure WagnerChart (G : SimpleGraph V) (a : V) where
  label : Fin 8 ≃ G.neighborSet a
  adj_iff (p q : Fin 8) : G.Adj (label p).val (label q).val ↔ WagnerAdj p q

def LocallyWagner (G : SimpleGraph V) : Prop :=
  ∀ a, (G.neighborSet a).Nonempty → Nonempty (WagnerChart G a)

namespace WagnerChart

def vertex (L : WagnerChart G a) (p : Fin 8) : V := (L.label p).val

theorem adj_vertex_iff (L : WagnerChart G a) (p q : Fin 8) :
    G.Adj (L.vertex p) (L.vertex q) ↔ WagnerAdj p q := L.adj_iff p q

theorem vertex_inj (L : WagnerChart G a) : Function.Injective L.vertex :=
  fun _ _ h => L.label.injective (Subtype.ext h)

theorem adj_vertex (L : WagnerChart G a) (p : Fin 8) : G.Adj a (L.vertex p) :=
  (L.label p).property

def index (L : WagnerChart G a) {v : V} (h : G.Adj a v) : Fin 8 :=
  L.label.symm ⟨v,h⟩

@[simp] theorem vertex_index (L : WagnerChart G a) {v : V} (h : G.Adj a v) :
    L.vertex (L.index h) = v :=
  congrArg Subtype.val (L.label.apply_symm_apply ⟨v,h⟩)

@[simp] theorem index_vertex (L : WagnerChart G a) (p : Fin 8) :
    L.index (L.adj_vertex p) = p :=
  L.label.symm_apply_apply p

def chord (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) : Bool :=
  WagnerChord (L.index hab) (L.index hac)

theorem chord_symm (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) :
    L.chord hab hac = L.chord hac hab :=
  wagnerChord_symm _ _

def normalize (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) :
    WagnerChart G a where
  label := (normalizedPerm (L.index hab) (L.index hac)).trans L.label
  adj_iff p q := (L.adj_iff _ _).trans (normalizedMap_adj _ _ _ _)

theorem normalize_vertex (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (p : Fin 8) :
    (L.normalize hab hac).vertex p = L.vertex (normalizedMap (L.index hab) (L.index hac) p) :=
  rfl

@[simp] theorem normalize_first (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) :
    (L.normalize hab hac).vertex 0 = b := by
  rw [normalize_vertex, normalizedMap_first, vertex_index]

@[simp] theorem normalize_second (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) :
    (L.normalize hab hac).vertex (normalizedSecond (L.chord hab hac)) = c := by
  have h : WagnerAdj (L.index hab) (L.index hac) :=
    (L.adj_vertex_iff _ _).mp (by simpa using hbc)
  rw [normalize_vertex, chord, normalizedMap_second _ _ h, vertex_index]

theorem normalize_chord (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (p q : Fin 8) :
    L.chord ((L.normalize hab hac).adj_vertex p) ((L.normalize hab hac).adj_vertex q) =
      WagnerChord p q := by
  unfold chord
  have h : ∀ j, L.index ((L.normalize hab hac).adj_vertex j) =
      normalizedMap (L.index hab) (L.index hac) j := by
    intro j
    apply L.vertex_inj
    simp only [vertex_index, normalize_vertex]
  rw [h, h]
  unfold WagnerChord
  rw [← normalizedMap_opp]
  exact Bool.decide_congr ⟨normalizedMap_inj _ _ _ _, congrArg _⟩

theorem chord_partner (L : WagnerChart G a) (hab : G.Adj a b) :
    ∃ (x : V) (hax : G.Adj a x), G.Adj b x ∧ L.chord hab hax = true := by
  let i := L.index hab
  let x := L.vertex (i + 4)
  let hax := L.adj_vertex (i + 4)
  refine ⟨x, hax, ?_, ?_⟩
  · have h := (L.adj_vertex_iff i (i + 4)).mpr (Or.inr (Or.inr rfl))
    simpa [i, x] using h
  · simp [chord, i, WagnerChord]

end WagnerChart

end

end DegreeEight

end WagnerGeometrySource


section WagnerTriangleCertSource

/- Finite local certificate for recoloring all stars of a triangle in a
locally-Wagner graph. All checks reduce in the kernel. -/

namespace WagnerTriangleCert

/-- The canonical link removes adjacent ring vertices 0,1 or chord vertices 0,4.
The remaining original labels are renumbered increasingly from zero. -/
def fanEdges : Bool → List (Fin 6 × Fin 6)
  | false => [(0,1),(0,4),(1,2),(1,5),(2,3),(3,4),(4,5)]
  | true => [(0,1),(0,3),(1,2),(1,4),(2,5),(3,4),(4,5)]

def boundary : Bool → Fin 4 → Fin 6
  | false, i => if i = 0 then 2 else if i = 1 then 5 else if i = 2 then 0 else 3
  | true, i => if i = 0 then 0 else if i = 1 then 5 else if i = 2 then 2 else 3

/-- An outside assignment is encoded by its six vertex color bits. -/
def vertexColor (assignment : Fin 64) (vertex : Fin 6) : Bool :=
  assignment.val.testBit vertex.val

def validOutside (chord : Bool) (labels : Fin 128) (assignment : Fin 64) : Bool :=
  (fanEdges chord).zipIdx.all fun ((u, v), index) =>
    !((vertexColor assignment u == labels.val.testBit index) &&
      (vertexColor assignment v == labels.val.testBit index))

/-- Boundary pattern stores the two bits of each of the two shared vertex pairs
in consecutively ordered positions. -/
def boundaryPattern (chord : Bool) (assignment : Fin 64) : ℕ :=
  (vertexColor assignment (boundary chord 0)).toNat +
  2 * (vertexColor assignment (boundary chord 1)).toNat +
  4 * (vertexColor assignment (boundary chord 2)).toNat +
  8 * (vertexColor assignment (boundary chord 3)).toNat

/-- Inclusion-minimal sets of compatible boundary patterns suffice. -/
def families : Bool → List (List ℕ)
  | false => [[0,8,1],[0,8,14],[0,1,7],[0,6,14,7],[8,1,9,15],[8,14,15],[1,7,15],[14,7,15]]
  | true => [[5,10]]

def ofNatAssignments : List (Fin 64) := List.finRange 64

def familyWitness (chord : Bool) (labels : Fin 128) (family : List ℕ) : Bool :=
  family.all fun p => ofNatAssignments.any fun x =>
    validOutside chord labels x && (boundaryPattern chord x == p)


private def fanWitnessTable : Bool → List (ℕ × List (Fin 64))
  | false => [(4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]),
        (5, [26, 41, 45]), (5, [26, 41, 45]), (5, [26, 41, 45]), (5, [26, 41, 45]),
        (4, [26, 22, 30, 45]), (4, [26, 20, 28, 45]), (4, [26, 22, 30, 45]), (4, [26, 20, 28, 45]),
        (5, [26, 41, 45]), (4, [24, 20, 28, 45]), (5, [26, 41, 45]), (4, [24, 20, 28, 45]),
        (0, [18, 26, 22]), (0, [18, 26, 22]), (0, [18, 26, 22]), (0, [18, 26, 22]),
        (1, [18, 26, 41]), (1, [18, 26, 41]), (1, [18, 26, 41]), (1, [18, 26, 41]),
        (0, [18, 26, 22]), (0, [18, 26, 20]), (0, [18, 26, 22]), (0, [18, 26, 20]),
        (1, [18, 26, 41]), (0, [16, 24, 20]), (1, [18, 26, 41]), (0, [16, 24, 20]),
        (6, [22, 37, 45]), (6, [22, 37, 45]), (6, [22, 37, 45]), (6, [22, 37, 45]),
        (7, [41, 37, 45]), (7, [41, 37, 45]), (7, [41, 37, 45]), (7, [41, 37, 45]),
        (6, [22, 37, 45]), (6, [20, 37, 45]), (6, [22, 37, 45]), (6, [20, 37, 45]),
        (7, [41, 37, 45]), (6, [20, 37, 45]), (7, [41, 37, 45]), (6, [20, 37, 45]),
        (2, [18, 22, 37]), (2, [18, 22, 37]), (2, [18, 22, 37]), (2, [18, 22, 37]),
        (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]),
        (2, [18, 22, 37]), (2, [18, 20, 37]), (2, [18, 22, 37]), (2, [18, 20, 37]),
        (3, [18, 33, 41, 37]), (2, [16, 20, 37]), (3, [18, 33, 41, 37]), (2, [16, 20, 37]),
        (4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]), (4, [10, 22, 14, 45]), (4, [10, 22, 14, 45]),
        (5, [26, 41, 45]), (5, [26, 41, 45]), (5, [10, 41, 45]), (5, [10, 41, 45]),
        (4, [26, 22, 30, 45]), (4, [26, 20, 28, 45]), (4, [10, 22, 14, 45]), (4, [10, 20, 12, 45]),
        (5, [26, 41, 45]), (4, [24, 20, 28, 45]), (5, [10, 41, 45]), (4, [8, 20, 12, 45]),
        (0, [18, 26, 22]), (0, [18, 26, 22]), (0, [18, 10, 22]), (0, [18, 10, 22]),
        (1, [18, 26, 41]), (1, [18, 26, 41]), (1, [18, 10, 41]), (1, [18, 10, 41]),
        (0, [18, 26, 22]), (0, [18, 26, 20]), (0, [18, 10, 22]), (0, [18, 10, 20]),
        (1, [18, 26, 41]), (0, [16, 24, 20]), (1, [18, 10, 41]), (0, [16, 8, 20]),
        (6, [22, 37, 45]), (6, [22, 37, 45]), (4, [10, 6, 14, 45]), (4, [10, 6, 14, 45]),
        (7, [41, 37, 45]), (7, [41, 37, 45]), (5, [10, 41, 45]), (5, [10, 41, 45]),
        (6, [22, 37, 45]), (6, [20, 37, 45]), (4, [10, 6, 14, 45]), (4, [10, 4, 12, 45]),
        (7, [41, 37, 45]), (6, [20, 37, 45]), (5, [10, 41, 45]), (4, [8, 4, 12, 45]),
        (2, [18, 22, 37]), (2, [18, 22, 37]), (0, [2, 10, 6]), (0, [2, 10, 6]),
        (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]), (1, [2, 10, 41]), (1, [2, 10, 41]),
        (2, [18, 22, 37]), (2, [18, 20, 37]), (0, [2, 10, 6]), (0, [2, 10, 4]),
        (3, [18, 33, 41, 37]), (2, [16, 20, 37]), (1, [2, 10, 41]), (0, [0, 8, 4])]
  | true => [(0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [7, 42]), (0, [21, 42]), (0, [7, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [5, 42]), (0, [5, 42]), (0, [5, 42]), (0, [5, 42]),
        (0, [5, 42]), (0, [5, 40]), (0, [5, 42]), (0, [5, 40]),
        (0, [7, 42]), (0, [21, 42]), (0, [7, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [5, 42]), (0, [5, 42]), (0, [5, 42]), (0, [5, 42]),
        (0, [5, 42]), (0, [5, 40]), (0, [5, 42]), (0, [5, 40])]

private def verifyFanRow (k : Bool) (l : Fin 128) :
    List ℕ → List (Fin 64) → Bool
  | [], [] => true
  | p :: ps, d :: ds =>
    (validOutside k l d && (boundaryPattern k d == p)) && verifyFanRow k l ps ds
  | _, _ => false

private def verifiedFanLabel (k : Bool) (l : Fin 128) : Bool :=
  let (i, ds) := ((fanWitnessTable k)[l.val]?).getD (0,[])
  match (families k)[i]? with
  | some family => verifyFanRow k l family ds
  | none => false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem allFanLabelsVerified : ∀ (k : Bool) (l : Fin 128),
    verifiedFanLabel k l = true := by decide +kernel

private theorem verifyFanRow_complete (k : Bool) (l : Fin 128) (f : List ℕ)
    (ds : List (Fin 64)) (h : verifyFanRow k l f ds = true) :
    familyWitness k l f = true := by
  induction f generalizing ds with
  | nil => rfl
  | cons p ps ih =>
    cases ds with
    | nil => simp [verifyFanRow] at h
    | cons d ds =>
      have both := Bool.and_eq_true_iff.mp h
      change ((ofNatAssignments.any fun x => validOutside k l x && (boundaryPattern k x == p)) &&
        familyWitness k l ps) = true
      apply Bool.and_eq_true_iff.mpr
      exact ⟨List.any_eq_true.mpr ⟨d, by simp [ofNatAssignments], both.1⟩, ih ds both.2⟩

theorem everyFan (chord : Bool) (labels : Fin 128) :
    (families chord).any (familyWitness chord labels) = true := by
  have checked := allFanLabelsVerified chord labels
  let row := ((fanWitnessTable chord)[labels.val]?).getD (0,[])
  change (match (families chord)[row.1]? with
    | some family => verifyFanRow chord labels family row.2
    | none => false) = true at checked
  cases hfamily : (families chord)[row.1]? with
  | none => simp [hfamily] at checked
  | some f =>
    have hf := List.mem_of_getElem? hfamily
    rw [hfamily] at checked
    exact List.any_eq_true.mpr ⟨f, hf, verifyFanRow_complete chord labels f row.2 checked⟩

/-- Reverse a pair's bit positions when its two local orders disagree. -/
def reversePair (p : ℕ) : ℕ := p / 2 + 2 * (p % 2)

def allowed (flip edgeColor : Bool) (p q : ℕ) : Bool :=
  let q := if flip then reversePair q else q
  if edgeColor then (p &&& q) == 0 else (p ||| q) == 3

def edgeColors : List (Bool × Bool × Bool) :=
  [(false,false,true),(false,true,false),(true,false,false),
   (true,true,false),(true,false,true),(false,true,true)]

/-- Local pair order convention at centers a,b,c is respectively (b,c),
(a,c), (a,b). /2 and /4 act on the natural bit encoding. -/
def gluable (ab ac bc : Bool) (pa pb pc : ℕ) : Bool :=
  edgeColors.any fun (x,y,z) =>
    allowed ab x (pa % 4) (pb % 4) &&
    allowed ac y (pa / 4) (pc % 4) &&
    allowed bc z (pb / 4) (pc / 4)

def extensionCheck (a b c ab ac bc : Bool) : Bool :=
  (families a).all fun fa => (families b).all fun fb => (families c).all fun fc =>
    fa.any fun pa => fb.any fun pb => fc.any fun pc => gluable ab ac bc pa pb pc

/- Mixed local edge types always extend; three chord types extend when the
product of the three identifications has odd flip parity. The canonical chord
boundary matching reverses order at each of the three fans, making this exactly
the case of two outside triangles. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem everyTriangle (a b c ab ac bc : Bool)
    (h : (a ≠ b ∨ b ≠ c) ∨ (a = true ∧ b = true ∧ c = true ∧
      (ab ^^ ac ^^ bc) = true)) : extensionCheck a b c ab ac bc = true := by
  have checked : ∀ (a b c ab ac bc : Bool),
      ((a ≠ b ∨ b ≠ c) ∨ (a = true ∧ b = true ∧ c = true ∧
        (ab ^^ ac ^^ bc) = true)) → extensionCheck a b c ab ac bc = true := by
    decide +kernel
  exact checked a b c ab ac bc h


def pairVertex (kind right index : Bool) : Fin 6 :=
  boundary kind ⟨(if right then 2 else 0) + index.toNat, by
    cases right <;> cases index <;> decide⟩

def OutsideValid (kind : Bool) (labels : Fin 128) (assignment : Fin 64) : Prop :=
  ∀ p q index, ((p,q),index) ∈ (fanEdges kind).zipIdx →
    ¬ (vertexColor assignment p = labels.val.testBit index ∧
       vertexColor assignment q = labels.val.testBit index)

def PairValid (kind₁ side₁ kind₂ side₂ flip color : Bool) (u v : Fin 64) : Prop :=
  ∀ i : Bool, ¬ (vertexColor u (pairVertex kind₁ side₁ i) = color ∧
    vertexColor v (pairVertex kind₂ side₂ (flip ^^ i)) = color)

private def pairCode (k right : Bool) (x : Fin 64) : Fin 4 :=
  Fin.ofNat 4 ((vertexColor x (pairVertex k right false)).toNat +
    2 * (vertexColor x (pairVertex k right true)).toNat)

set_option maxRecDepth 12000 in
private theorem pairCodeVal : ∀ (k right : Bool) (x : Fin 64),
    (pairCode k right x).val =
      if right then boundaryPattern k x / 4 else boundaryPattern k x % 4 := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem pairCodeBit : ∀ (k right : Bool) (x : Fin 64) (i : Bool),
    (pairCode k right x).val.testBit i.toNat = vertexColor x (pairVertex k right i) := by
  decide +kernel

private theorem allowedBits : ∀ (flip color : Bool) (p q : Fin 4),
    allowed flip color p.val q.val = true →
    ∀ i : Bool, ¬ (p.val.testBit i.toNat = color ∧ q.val.testBit (flip ^^ i).toNat = color) := by
  decide +kernel

private theorem allowedPair {k₁ s₁ k₂ s₂ flip color : Bool} {u v : Fin 64}
    (h : allowed flip color
      (if s₁ then boundaryPattern k₁ u / 4 else boundaryPattern k₁ u % 4)
      (if s₂ then boundaryPattern k₂ v / 4 else boundaryPattern k₂ v % 4) = true) :
    PairValid k₁ s₁ k₂ s₂ flip color u v := by
  rw [← pairCodeVal k₁ s₁ u, ← pairCodeVal k₂ s₂ v] at h
  intro i
  simpa only [pairCodeBit] using allowedBits flip color (pairCode k₁ s₁ u) (pairCode k₂ s₂ v) h i

private theorem outsideValid_of_check {k : Bool} {l : Fin 128} {x : Fin 64}
    (h : validOutside k l x = true) : OutsideValid k l x := by
  intro p q i hmem hbad
  have checked := List.all_eq_true.mp h ((p,q),i) hmem
  simp [hbad.1,hbad.2] at checked

private theorem edgeColors_mixed : ∀ (xy xz yz : Bool), (xy,xz,yz) ∈ edgeColors →
    ¬ (xy = xz ∧ xy = yz) := by decide +kernel

/-- Construct assignments that recolor the three stars, including the three
interior triangle edges. PairValid checks the two other triangles on each
interior edge, and OutsideValid checks the one-center triangles. -/
theorem triangleAssignments (a b c ab ac bc : Bool) (ha hb hc : Fin 128)
    (h : (a ≠ b ∨ b ≠ c) ∨ (a = true ∧ b = true ∧ c = true ∧
      (ab ^^ ac ^^ bc) = true)) :
    ∃ (da db dc : Fin 64) (xab xac xbc : Bool),
      OutsideValid a ha da ∧ OutsideValid b hb db ∧ OutsideValid c hc dc ∧
      ¬ (xab = xac ∧ xab = xbc) ∧
      PairValid a false b false ab xab da db ∧
      PairValid a true c false ac xac da dc ∧
      PairValid b true c true bc xbc db dc := by
  obtain ⟨fa,hfa,wa⟩ := List.any_eq_true.mp (everyFan a ha)
  obtain ⟨fb,hfb,wb⟩ := List.any_eq_true.mp (everyFan b hb)
  obtain ⟨fc,hfc,wc⟩ := List.any_eq_true.mp (everyFan c hc)
  have all := everyTriangle a b c ab ac bc h
  have ga := List.all_eq_true.mp all fa hfa
  have gb := List.all_eq_true.mp ga fb hfb
  have gc := List.all_eq_true.mp gb fc hfc
  obtain ⟨pa,hpa,resta⟩ := List.any_eq_true.mp gc
  obtain ⟨pb,hpb,restb⟩ := List.any_eq_true.mp resta
  obtain ⟨pc,hpc,glue⟩ := List.any_eq_true.mp restb
  obtain ⟨da,_,za⟩ := List.any_eq_true.mp (List.all_eq_true.mp wa pa hpa)
  obtain ⟨db,_,zb⟩ := List.any_eq_true.mp (List.all_eq_true.mp wb pb hpb)
  obtain ⟨dc,_,zc⟩ := List.any_eq_true.mp (List.all_eq_true.mp wc pc hpc)
  obtain ⟨va,ea⟩ := Bool.and_eq_true_iff.mp za
  obtain ⟨vb,eb⟩ := Bool.and_eq_true_iff.mp zb
  obtain ⟨vc,ec⟩ := Bool.and_eq_true_iff.mp zc
  obtain ⟨⟨xab,xac,xbc⟩,hcd,cuts⟩ := List.any_eq_true.mp glue
  rw [← beq_iff_eq.mp ea, ← beq_iff_eq.mp eb, ← beq_iff_eq.mp ec] at cuts
  have hab := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cuts).1).1
  have hac := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cuts).1).2
  have hbc := (Bool.and_eq_true_iff.mp cuts).2
  refine ⟨da,db,dc,xab,xac,xbc,outsideValid_of_check va,outsideValid_of_check vb,
    outsideValid_of_check vc,edgeColors_mixed xab xac xbc hcd,?_,?_,?_⟩
  · exact allowedPair (by simpa using hab)
  · exact allowedPair (by simpa using hac)
  · exact allowedPair (by simpa using hbc)

def encodeLabels (edgeColor : Fin 7 → Bool) : Fin 128 :=
  Fin.ofNat 128 ((edgeColor 0).toNat + 2 * (edgeColor 1).toNat +
    4 * (edgeColor 2).toNat + 8 * (edgeColor 3).toNat +
    16 * (edgeColor 4).toNat + 32 * (edgeColor 5).toNat + 64 * (edgeColor 6).toNat)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem encodeLabels_agrees : ∀ (edgeColor : Fin 7 → Bool) (i : Fin 7),
    (encodeLabels edgeColor).val.testBit i.val = edgeColor i := by
  decide +kernel

end WagnerTriangleCert

end WagnerTriangleCertSource


section WagnerFansSource

/- Identification of the common-neighbor pairs of adjacent Wagner fans. -/

namespace DegreeEight

open SimpleGraph
open WagnerTriangleCert
noncomputable section

def outsideIndex (k : Bool) (p : Fin 6) : Fin 8 :=
  ⟨if k && (p.val < 3) then p.val + 1 else p.val + 2, by
    have hp := p.isLt
    split <;> omega⟩

theorem outsideIndex_inj : ∀ k : Bool, ∀ p q : Fin 6,
    outsideIndex k p = outsideIndex k q → p = q := by decide +kernel

theorem outsideIndex_first : ∀ (k : Bool) (p : Fin 6), outsideIndex k p ≠ 0 := by
  decide +kernel

theorem outsideIndex_second : ∀ (k : Bool) (p : Fin 6),
    outsideIndex k p ≠ normalizedSecond k := by decide +kernel

theorem outsideIndex_cover : ∀ (k : Bool) (p : Fin 8), p ≠ 0 →
    p ≠ normalizedSecond k → ∃ q : Fin 6, outsideIndex k q = p := by decide +kernel

def fanEdgeAt (k : Bool) (i : Fin 7) : Fin 6 × Fin 6 :=
  (fanEdges k)[i.val]'(by cases k <;> exact i.isLt)

theorem fanEdgeAt_zip : ∀ (k : Bool) (i : Fin 7),
    (fanEdgeAt k i, i.val) ∈ (fanEdges k).zipIdx := by decide +kernel

theorem fanEdgeAt_cover : ∀ (k : Bool) (p q : Fin 6),
    WagnerAdj (outsideIndex k p) (outsideIndex k q) →
    ∃ i : Fin 7, fanEdgeAt k i = (p,q) ∨ fanEdgeAt k i = (q,p) := by decide +kernel

def sideIndex (k side : Bool) : Fin 8 := if side then normalizedSecond k else 0

def portIndex (k side i : Bool) : Fin 8 := outsideIndex k (pairVertex k side i)

theorem portIndex_inj : ∀ k s i j : Bool, portIndex k s i = portIndex k s j → i = j := by
  decide +kernel

theorem portIndex_adj : ∀ k s i : Bool, WagnerAdj (sideIndex k s) (portIndex k s i) := by
  decide +kernel

theorem portIndex_cover : ∀ (k s : Bool) (p : Fin 8),
    WagnerAdj (sideIndex k s) p → p ≠ sideIndex k (!s) →
    ∃ i : Bool, portIndex k s i = p := by decide +kernel

theorem chordPorts : ∀ i : Bool,
    WagnerChord (portIndex true false i) (portIndex true true (!i)) = true := by
  decide +kernel

theorem chordPorts_adj : ∀ i j : Bool,
    WagnerAdj (portIndex true false i) (portIndex true true j) → i ≠ j := by decide +kernel

theorem oddFlip : ∀ ab ac bc : Bool, (ac ^^ true) ≠ (bc ^^ (!ab)) →
    (ab ^^ ac ^^ bc) = true := by decide +kernel

variable {V : Type*} {G : SimpleGraph V} {a b c : V}

structure WagnerFan (G : SimpleGraph V) (a b c : V) where
  root : WagnerChart G a
  firstAdj : G.Adj a b
  secondAdj : G.Adj a c
  innerAdj : G.Adj b c

namespace WagnerFan

def kind (F : WagnerFan G a b c) : Bool := F.root.chord F.firstAdj F.secondAdj

def chart (F : WagnerFan G a b c) : WagnerChart G a := F.root.normalize F.firstAdj F.secondAdj

@[simp] theorem chart_first (F : WagnerFan G a b c) : F.chart.vertex 0 = b :=
  F.root.normalize_first F.firstAdj F.secondAdj

@[simp] theorem chart_second (F : WagnerFan G a b c) :
    F.chart.vertex (normalizedSecond F.kind) = c :=
  F.root.normalize_second F.firstAdj F.secondAdj F.innerAdj

def outside (F : WagnerFan G a b c) (p : Fin 6) : V := F.chart.vertex (outsideIndex F.kind p)

theorem outside_adj (F : WagnerFan G a b c) (p : Fin 6) : G.Adj a (F.outside p) :=
  F.chart.adj_vertex _

theorem outside_inj (F : WagnerFan G a b c) : Function.Injective F.outside :=
  fun _ _ h => outsideIndex_inj F.kind _ _ (F.chart.vertex_inj h)

theorem outside_ne_first (F : WagnerFan G a b c) (p : Fin 6) : F.outside p ≠ b := by
  intro h
  apply outsideIndex_first F.kind p
  apply F.chart.vertex_inj
  simpa [outside] using h

theorem outside_ne_second (F : WagnerFan G a b c) (p : Fin 6) : F.outside p ≠ c := by
  intro h
  apply outsideIndex_second F.kind p
  apply F.chart.vertex_inj
  simpa [outside] using h

theorem outside_cover (F : WagnerFan G a b c) {x : V}
    (hax : G.Adj a x) (hxb : x ≠ b) (hxc : x ≠ c) :
    ∃ p : Fin 6, F.outside p = x := by
  obtain ⟨p, hp⟩ := outsideIndex_cover F.kind (F.chart.index hax)
    (fun h => hxb (by rw [← F.chart.vertex_index hax, h, F.chart_first]))
    (fun h => hxc (by rw [← F.chart.vertex_index hax, h, F.chart_second]))
  exact ⟨p, by rw [outside, hp, F.chart.vertex_index]⟩

theorem outside_edge (F : WagnerFan G a b c) {p q : Fin 6}
    (h : G.Adj (F.outside p) (F.outside q)) :
    ∃ i : Fin 7, fanEdgeAt F.kind i = (p,q) ∨ fanEdgeAt F.kind i = (q,p) :=
  fanEdgeAt_cover F.kind p q ((F.chart.adj_vertex_iff _ _).mp h)

def side (_F : WagnerFan G a b c) (s : Bool) : V := if s then c else b

theorem chart_side (F : WagnerFan G a b c) (s : Bool) :
    F.chart.vertex (sideIndex F.kind s) = F.side s := by
  cases s <;> simp [sideIndex, side]

def port (F : WagnerFan G a b c) (s i : Bool) : V := F.outside (pairVertex F.kind s i)

theorem port_inj (F : WagnerFan G a b c) (s : Bool) : Function.Injective (F.port s) :=
  fun _ _ h => portIndex_inj F.kind s _ _ (F.chart.vertex_inj h)

theorem port_adj (F : WagnerFan G a b c) (s i : Bool) : G.Adj a (F.port s i) :=
  F.outside_adj _

theorem port_adj_side (F : WagnerFan G a b c) (s i : Bool) : G.Adj (F.side s) (F.port s i) := by
  rw [← F.chart_side s]
  exact (F.chart.adj_vertex_iff _ _).mpr (portIndex_adj F.kind s i)

theorem port_ne_other (F : WagnerFan G a b c) (s i : Bool) : F.port s i ≠ F.side (!s) := by
  cases s
  · exact F.outside_ne_second _
  · exact F.outside_ne_first _

theorem port_cover (F : WagnerFan G a b c) (s : Bool) {x : V}
    (hax : G.Adj a x) (hsx : G.Adj (F.side s) x) (hxo : x ≠ F.side (!s)) :
    ∃ i : Bool, F.port s i = x := by
  have hlink : WagnerAdj (sideIndex F.kind s) (F.chart.index hax) :=
    (F.chart.adj_vertex_iff _ _).mp (by rw [F.chart_side, F.chart.vertex_index]; exact hsx)
  obtain ⟨i, hi⟩ := portIndex_cover F.kind s (F.chart.index hax) hlink
    (fun h => hxo (by rw [← F.chart.vertex_index hax, h, F.chart_side]))
  exact ⟨i, (congrArg F.chart.vertex hi).trans (F.chart.vertex_index hax)⟩

theorem port_chord (F : WagnerFan G a b c) (hk : F.kind = true) (i : Bool) :
    F.root.chord (F.port_adj false i) (F.port_adj true (!i)) = true := by
  change F.root.chord
    ((F.root.normalize F.firstAdj F.secondAdj).adj_vertex (portIndex F.kind false i))
    ((F.root.normalize F.firstAdj F.secondAdj).adj_vertex (portIndex F.kind true (!i))) = true
  rw [WagnerChart.normalize_chord, hk]
  exact chordPorts i

theorem port_chord_adj (F : WagnerFan G a b c) (hk : F.kind = true) {i j : Bool}
    (h : G.Adj (F.port false i) (F.port true j)) : i ≠ j := by
  have hlink : WagnerAdj (portIndex F.kind false i) (portIndex F.kind true j) :=
    (F.chart.adj_vertex_iff _ _).mp h
  exact chordPorts_adj i j (by simpa only [hk] using hlink)

end WagnerFan

private theorem identifyPair {f g : Bool → V}
    (hf : Function.Injective f) (hcover : ∀ i : Bool, ∃ j : Bool, f i = g j) :
    ∃ flip : Bool, ∀ i : Bool, f i = g (flip ^^ i) := by
  obtain ⟨flip, hflip⟩ := hcover false
  obtain ⟨j, hj⟩ := hcover true
  have hne : j ≠ flip := by
    intro h
    exact Bool.false_ne_true (hf (hflip.trans (h.symm ▸ hj.symm)))
  refine ⟨flip, fun i => ?_⟩
  cases i
  · simpa using hflip
  · have heq : j = (flip ^^ true) := by cases j <;> cases flip <;> simp_all
    exact hj.trans (congrArg g heq)

theorem fan_align {d e f : V} (F : WagnerFan G a b c) (F' : WagnerFan G d e f)
    (s t : Bool) (hs : F.side s = d) (ht : F'.side t = a)
    (ho : F.side (!s) = F'.side (!t)) :
    ∃ flip : Bool, ∀ i : Bool, F.port s i = F'.port t (flip ^^ i) := by
  apply identifyPair (F.port_inj s)
  intro i
  obtain ⟨j, hj⟩ := F'.port_cover t
    (hs ▸ F.port_adj_side s i) (ht.symm ▸ F.port_adj s i)
    (ho ▸ F.port_ne_other s i)
  exact ⟨j, hj.symm⟩

end

end DegreeEight

end WagnerFansSource


section WagnerParitySource

/- The chord matchings around a chord triangle have odd flip parity. -/

namespace DegreeEight

open SimpleGraph
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {a b c x y z : V}

def LocallyWagner.cl (W : LocallyWagner G) (hab : G.Adj a b) : WagnerChart G a :=
  Classical.choice (W a ⟨b, hab⟩)

def LocallyWagner.chord (W : LocallyWagner G) (hab : G.Adj a b) (hac : G.Adj a c) : Bool :=
  (W.cl hab).chord hab hac

def LocallyWagner.fan (W : LocallyWagner G) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) : WagnerFan G a b c :=
  ⟨W.cl hab, hab, hac, hbc⟩

def LocallyWagner.uniform (W : LocallyWagner G) : Prop :=
  ∀ (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c),
    W.chord hab hac = W.chord hab.symm hbc ∧
    W.chord hab hac = W.chord hac.symm hbc.symm

def LocallyWagner.chordAt (W : LocallyWagner G) (a b c : V) : Prop :=
  ∃ (hab : G.Adj a b) (hac : G.Adj a c), W.chord hab hac = true

theorem LocallyWagner.chordAt_iff (W : LocallyWagner G)
    (hab : G.Adj a b) (hac : G.Adj a c) : W.chordAt a b c ↔ W.chord hab hac = true := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · exact fun h => ⟨hab, hac, h⟩

theorem LocallyWagner.chordAt_switch (W : LocallyWagner G) (hU : W.uniform)
    (h : W.chordAt a b c) : W.chordAt b a c := by
  obtain ⟨hab, hac, hch⟩ := h
  let L := W.cl hab
  have hbc : G.Adj b c := (L.adj_vertex_iff _ _).mpr
    (wagnerAdj_of_chord (show L.chord hab hac = true from hch)) |> fun h => by
      simpa using h
  exact ⟨hab.symm, hbc, (hU a b c hab hac hbc).1.symm.trans hch⟩

theorem LocallyWagner.chordAt_adj (W : LocallyWagner G) (hab : G.Adj a b)
    (h₁ : W.chordAt x a y) (h₂ : W.chordAt x b z) : G.Adj y z := by
  obtain ⟨hxa, hxy, hy⟩ := h₁
  obtain ⟨hxb, hxz, hz⟩ := h₂
  let L := W.cl hxa
  have hy' : L.index hxy = L.index hxa + 4 := of_decide_eq_true hy
  have hz' : L.index hxz = L.index hxb + 4 := of_decide_eq_true hz
  have hab' : WagnerAdj (L.index hxa) (L.index hxb) :=
    (L.adj_vertex_iff _ _).mp (by simpa using hab)
  have h := wagner_shift _ _ hab'
  rw [← hy', ← hz'] at h
  simpa using (L.adj_vertex_iff _ _).mpr h

theorem WagnerFan.port_adjacencies
    (A : WagnerFan G a b c) (B : WagnerFan G b a c) (C : WagnerFan G c a b) :
    ∃ ab ac bc : Bool,
      (∀ i, A.port false i = B.port false (ab ^^ i)) ∧
      (∀ i, A.port true i = C.port false (ac ^^ i)) ∧
      (∀ i, B.port true i = C.port true (bc ^^ i)) := by
  obtain ⟨ab,jab⟩ := fan_align A B false false rfl rfl rfl
  obtain ⟨ac,jac⟩ := fan_align A C true false rfl rfl rfl
  obtain ⟨bc,jbc⟩ := fan_align B C true true rfl rfl rfl
  exact ⟨ab, ac, bc, jab, jac, jbc⟩

theorem LocallyWagner.odd_parity (W : LocallyWagner G) (hU : W.uniform)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    {ab ac bc : Bool}
    (jab : ∀ i, (W.fan hab hac hbc).port false i =
      (W.fan hab.symm hbc hac).port false (ab ^^ i))
    (jac : ∀ i, (W.fan hab hac hbc).port true i =
      (W.fan hac.symm hbc.symm hab).port false (ac ^^ i))
    (jbc : ∀ i, (W.fan hab.symm hbc hac).port true i =
      (W.fan hac.symm hbc.symm hab).port true (bc ^^ i))
    (ha : W.chord hab hac = true) (hb : W.chord hab.symm hbc = true)
    (hc : W.chord hac.symm hbc.symm = true) : (ab ^^ ac ^^ bc) = true := by
  let A := W.fan hab hac hbc
  let B := W.fan hab.symm hbc hac
  let C := W.fan hac.symm hbc.symm hab
  let x := A.port false false
  let y := A.port true true
  let z := B.port true (!ab)
  have hx : x = B.port false ab := by simpa [x, A, B] using jab false
  have hchA : W.chordAt a x y :=
    ⟨A.port_adj false false, A.port_adj true true, A.port_chord ha false⟩
  have hchB : W.chordAt b x z := by
    rw [hx]
    exact ⟨B.port_adj false ab, B.port_adj true (!ab), B.port_chord hb ab⟩
  have hyz := W.chordAt_adj hab (W.chordAt_switch hU hchA) (W.chordAt_switch hU hchB)
  have hy : y = C.port false (ac ^^ true) := jac true
  have hz : z = C.port true (bc ^^ (!ab)) := jbc (!ab)
  rw [hy, hz] at hyz
  exact oddFlip ab ac bc (C.port_chord_adj hc hyz)


end

end DegreeEight

end WagnerParitySource


section WagnerRecolorSource

/- Lift the finite fan certificate to arbitrary ambient graphs. -/

namespace DegreeEight

open SimpleGraph
open WagnerTriangleCert
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {a b c x y z : V}

/-- A monochromatic triangle with a specified color. -/
structure Mono (G : SimpleGraph V) (col : Sym2 V → Bool) (x y z : V) (k : Bool) : Prop where
  xy : G.Adj x y
  xz : G.Adj x z
  yz : G.Adj y z
  colXY : col s(x,y) = k
  colXZ : col s(x,z) = k
  colYZ : col s(y,z) = k

def Proper (G : SimpleGraph V) (col : Sym2 V → Bool) : Prop :=
  ∀ ⦃x y z : V⦄ ⦃k : Bool⦄, ¬ Mono G col x y z k

namespace Mono

variable {col : Sym2 V → Bool} {k : Bool}

theorem swap₁₂ (h : Mono G col x y z k) : Mono G col y x z k :=
  ⟨h.xy.symm, h.yz, h.xz, by rw [Sym2.eq_swap]; exact h.colXY, h.colYZ, h.colXZ⟩

theorem swap₂₃ (h : Mono G col x y z k) : Mono G col x z y k :=
  ⟨h.xz, h.xy, h.yz.symm, h.colXZ, h.colXY, by rw [Sym2.eq_swap]; exact h.colYZ⟩

theorem rotate (h : Mono G col x y z k) : Mono G col y z x k :=
  h.swap₁₂.swap₂₃

end Mono

private theorem otherLeft [DecidableEq V] (a x : V) (h : a ∈ s(a,x)) : Sym2.Mem.other' h = x := by
  rcases Sym2.eq_iff.mp (Sym2.other_spec' h) with ⟨_,h⟩ | ⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

/-- Leave all outside edges unchanged and recolor the three incident stars. -/
def splice (a b c : V) (old : Sym2 V → Bool) (fa fb fc : V → Bool)
    (ab ac bc : Bool) (e : Sym2 V) : Bool :=
  if ha : a ∈ e then
    let x := Sym2.Mem.other' ha
    if x = b then ab else if x = c then ac else fa x
  else if hb : b ∈ e then
    let x := Sym2.Mem.other' hb
    if x = c then bc else fb x
  else if hc : c ∈ e then fc (Sym2.Mem.other' hc)
  else old e

section Splice
variable (old : Sym2 V → Bool) (fa fb fc : V → Bool) (ab ac bc : Bool)
variable (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
include hab hbc hac

omit hab hbc hac in
private theorem splice_ab : splice a b c old fa fb fc ab ac bc s(a,b) = ab := by simp [splice, otherLeft]

omit hab hac in
private theorem splice_ac : splice a b c old fa fb fc ab ac bc s(a,c) = ac := by simp [splice, otherLeft, hbc.symm]

omit hbc in
private theorem splice_bc : splice a b c old fa fb fc ab ac bc s(b,c) = bc := by
  simp [splice, otherLeft, Sym2.mem_iff, hab, hac]

omit hab hbc hac in
private theorem splice_ax (hxb : x ≠ b) (hxc : x ≠ c) : splice a b c old fa fb fc ab ac bc s(a,x) = fa x := by
  simp [splice, otherLeft, hxb, hxc]

omit hbc hac in
private theorem splice_bx (hxa : x ≠ a) (hxc : x ≠ c) : splice a b c old fa fb fc ab ac bc s(b,x) = fb x := by
  simp [splice, otherLeft, Sym2.mem_iff, hab, hxa.symm, hxc]

omit hab in
private theorem splice_cx (hxa : x ≠ a) (hxb : x ≠ b) : splice a b c old fa fb fc ab ac bc s(c,x) = fc x := by
  simp [splice, otherLeft, Sym2.mem_iff, hac, hbc, hxa.symm, hxb.symm]

omit hab hbc hac in
private theorem splice_out {x y : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) : splice a b c old fa fb fc ab ac bc s(x,y) = old s(x,y) := by
  simp [splice, Sym2.mem_iff, hxa.symm, hxb.symm, hxc.symm, hya.symm, hyb.symm, hyc.symm]

end Splice

def off (a b c x : V) : Prop := x ≠ a ∧ x ≠ b ∧ x ≠ c

private theorem splice_proper (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (old : Sym2 V → Bool) (fa fb fc : V → Bool) (ab ac bc : Bool)
    (hout : ∀ x y z : V, off a b c x → off a b c y → off a b c z →
      ∀ k : Bool, ¬ Mono G old x y z k)
    (hin : ¬ (ab = ac ∧ ab = bc))
    (ha : ∀ x y, off a b c x → off a b c y → G.Adj a x → G.Adj a y → G.Adj x y →
      ¬ (fa x = old s(x,y) ∧ fa y = old s(x,y)))
    (hb : ∀ x y, off a b c x → off a b c y → G.Adj b x → G.Adj b y → G.Adj x y →
      ¬ (fb x = old s(x,y) ∧ fb y = old s(x,y)))
    (hc : ∀ x y, off a b c x → off a b c y → G.Adj c x → G.Adj c y → G.Adj x y →
      ¬ (fc x = old s(x,y) ∧ fc y = old s(x,y)))
    (habx : ∀ x, off a b c x → G.Adj a x → G.Adj b x → ¬ (fa x = ab ∧ fb x = ab))
    (hacx : ∀ x, off a b c x → G.Adj a x → G.Adj c x → ¬ (fa x = ac ∧ fc x = ac))
    (hbcx : ∀ x, off a b c x → G.Adj b x → G.Adj c x → ¬ (fb x = bc ∧ fc x = bc)) :
    Proper G (splice a b c old fa fb fc ab ac bc) := by
  let new := splice a b c old fa fb fc ab ac bc
  have cab : new s(a,b) = ab := splice_ab old fa fb fc ab ac bc
  have cac : new s(a,c) = ac := splice_ac old fa fb fc ab ac bc hbc.ne
  have cbc : new s(b,c) = bc := splice_bc old fa fb fc ab ac bc hab.ne hac.ne
  have cax : ∀ x, off a b c x → new s(a,x) = fa x :=
    fun _ hx => splice_ax old fa fb fc ab ac bc hx.2.1 hx.2.2
  have cbx : ∀ x, off a b c x → new s(b,x) = fb x :=
    fun _ hx => splice_bx old fa fb fc ab ac bc hab.ne hx.1 hx.2.2
  have ccx : ∀ x, off a b c x → new s(c,x) = fc x :=
    fun _ hx => splice_cx old fa fb fc ab ac bc hbc.ne hac.ne hx.1 hx.2.1
  have cxx : ∀ x y, off a b c x → off a b c y → new s(x,y) = old s(x,y) :=
    fun _ _ hx hy => splice_out old fa fb fc ab ac bc hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2
  have h3 {k} (m : Mono G new a b c k) : False := by
    apply hin
    exact ⟨(cab.symm.trans m.colXY).trans (cac.symm.trans m.colXZ).symm,
      (cab.symm.trans m.colXY).trans (cbc.symm.trans m.colYZ).symm⟩
  have h2ab {x k} (hx : off a b c x) (m : Mono G new a b x k) : False := by
    have hk := cab.symm.trans m.colXY
    exact habx x hx m.xz m.yz ⟨(cax x hx).symm.trans (m.colXZ.trans hk.symm),
      (cbx x hx).symm.trans (m.colYZ.trans hk.symm)⟩
  have h2ac {x k} (hx : off a b c x) (m : Mono G new a c x k) : False := by
    have hk := cac.symm.trans m.colXY
    exact hacx x hx m.xz m.yz ⟨(cax x hx).symm.trans (m.colXZ.trans hk.symm),
      (ccx x hx).symm.trans (m.colYZ.trans hk.symm)⟩
  have h2bc {x k} (hx : off a b c x) (m : Mono G new b c x k) : False := by
    have hk := cbc.symm.trans m.colXY
    exact hbcx x hx m.xz m.yz ⟨(cbx x hx).symm.trans (m.colXZ.trans hk.symm),
      (ccx x hx).symm.trans (m.colYZ.trans hk.symm)⟩
  have h1 (v : V) (f : V → Bool)
      (hv : ∀ x y, off a b c x → off a b c y → G.Adj v x → G.Adj v y → G.Adj x y →
        ¬ (f x = old s(x,y) ∧ f y = old s(x,y)))
      (cv : ∀ x, off a b c x → new s(v,x) = f x)
      {x y k} (hx : off a b c x) (hy : off a b c y) (m : Mono G new v x y k) : False := by
    have hk := (cxx x y hx hy).symm.trans m.colYZ
    exact hv x y hx hy m.xy m.xz m.yz ⟨(cv x hx).symm.trans (m.colXY.trans hk.symm),
      (cv y hy).symm.trans (m.colXZ.trans hk.symm)⟩
  have onlyA {x y k} (m : Mono G new a x y k) : False := by
    have hxa := m.xy.ne.symm
    have hya := m.xz.ne.symm
    by_cases hxb : x = b
    · subst x
      by_cases hyc : y = c
      · subst y
        exact h3 m
      · exact h2ab ⟨hya, m.yz.ne.symm, hyc⟩ m
    by_cases hxc : x = c
    · subst x
      by_cases hyb : y = b
      · subst y
        exact h3 m.swap₂₃
      · exact h2ac ⟨hya, hyb, m.yz.ne.symm⟩ m
    have hx : off a b c x := ⟨hxa,hxb,hxc⟩
    by_cases hyb : y = b
    · subst y
      exact h2ab hx m.swap₂₃
    by_cases hyc : y = c
    · subst y
      exact h2ac hx m.swap₂₃
    exact h1 a fa ha cax hx ⟨hya,hyb,hyc⟩ m
  have onlyB {x y k} (hxa : x ≠ a) (hya : y ≠ a) (m : Mono G new b x y k) : False := by
    have hxb := m.xy.ne.symm
    have hyb := m.xz.ne.symm
    by_cases hxc : x = c
    · subst x
      exact h2bc ⟨hya,hyb,m.yz.ne.symm⟩ m
    by_cases hyc : y = c
    · subst y
      exact h2bc ⟨hxa,hxb,hxc⟩ m.swap₂₃
    exact h1 b fb hb cbx ⟨hxa,hxb,hxc⟩ ⟨hya,hyb,hyc⟩ m
  intro x y z k (m : Mono G new x y z k)
  by_cases hxa : x = a
  · subst x
    exact onlyA m
  by_cases hya : y = a
  · subst y
    exact onlyA m.rotate
  by_cases hza : z = a
  · subst z
    exact onlyA m.rotate.rotate
  by_cases hxb : x = b
  · subst x
    exact onlyB hya hza m
  by_cases hyb : y = b
  · subst y
    exact onlyB hza hxa m.rotate
  by_cases hzb : z = b
  · subst z
    exact onlyB hxa hya m.rotate.rotate
  by_cases hxc : x = c
  · subst x
    exact h1 c fc hc ccx ⟨hya,hyb,m.xy.ne.symm⟩ ⟨hza,hzb,m.xz.ne.symm⟩ m
  by_cases hyc : y = c
  · subst y
    exact h1 c fc hc ccx ⟨hza,hzb,m.yz.ne.symm⟩ ⟨hxa,hxb,hxc⟩ m.rotate
  by_cases hzc : z = c
  · subst z
    exact h1 c fc hc ccx ⟨hxa,hxb,hxc⟩ ⟨hya,hyb,hyc⟩ m.rotate.rotate
  have hx : off a b c x := ⟨hxa,hxb,hxc⟩
  have hy : off a b c y := ⟨hya,hyb,hyc⟩
  have hz : off a b c z := ⟨hza,hzb,hzc⟩
  exact hout x y z hx hy hz k
    ⟨m.xy,m.xz,m.yz,(cxx x y hx hy).symm.trans m.colXY,
      (cxx x z hx hz).symm.trans m.colXZ,(cxx y z hy hz).symm.trans m.colYZ⟩

namespace WagnerFan

def color (F : WagnerFan G a b c) (assign : Fin 64) (x : V) : Bool :=
  if hx : ∃ i : Fin 6, F.outside i = x then vertexColor assign (Classical.choose hx) else false

theorem color_outside (F : WagnerFan G a b c) (assign : Fin 64) (p : Fin 6) :
    F.color assign (F.outside p) = vertexColor assign p := by
  have hx : ∃ i : Fin 6, F.outside i = F.outside p := ⟨p, rfl⟩
  have hi := F.outside_inj (Classical.choose_spec hx)
  simp [color, hi]

def oldColors (F : WagnerFan G a b c) (old : Sym2 V → Bool) (i : Fin 7) : Bool :=
  let (p,q) := fanEdgeAt F.kind i
  old s(F.outside p,F.outside q)

theorem outside_colors (F : WagnerFan G a b c) {old : Sym2 V → Bool} {assign : Fin 64}
    (hv : OutsideValid F.kind (encodeLabels (F.oldColors old)) assign)
    {x y : V} (hxb : x ≠ b) (hxc : x ≠ c) (hyb : y ≠ b) (hyc : y ≠ c)
    (hax : G.Adj a x) (hay : G.Adj a y) (hxy : G.Adj x y) :
    ¬ (F.color assign x = old s(x,y) ∧ F.color assign y = old s(x,y)) := by
  obtain ⟨p,rfl⟩ := F.outside_cover hax hxb hxc
  obtain ⟨q,rfl⟩ := F.outside_cover hay hyb hyc
  obtain ⟨i, hi | hi⟩ := F.outside_edge hxy
  · have hm := fanEdgeAt_zip F.kind i
    rw [hi] at hm
    simpa [color_outside, encodeLabels_agrees, oldColors, hi] using hv p q i.val hm
  · have hm := fanEdgeAt_zip F.kind i
    rw [hi] at hm
    have hh := hv q p i.val hm
    simp only [encodeLabels_agrees, oldColors, hi] at hh
    rw [Sym2.eq_swap] at hh
    simpa [color_outside, and_comm] using hh

end WagnerFan

private theorem ports_colors
    {d e f : V} (F : WagnerFan G a b c) (F' : WagnerFan G d e f)
    (s t flip bit : Bool) (da db : Fin 64)
    (hj : ∀ i, F.port s i = F'.port t (flip ^^ i))
    (hv : PairValid F.kind s F'.kind t flip bit da db)
    {x : V} (hax : G.Adj a x) (hsx : G.Adj (F.side s) x) (hxo : x ≠ F.side (!s)) :
    ¬ (F.color da x = bit ∧ F'.color db x = bit) := by
  obtain ⟨i, hi⟩ := F.port_cover s hax hsx hxo
  have h₁ : F.color da x = vertexColor da (pairVertex F.kind s i) := by
    rw [← hi]
    exact F.color_outside _ _
  have h₂ : F'.color db x = vertexColor db (pairVertex F'.kind t (flip ^^ i)) := by
    rw [← hi, hj i]
    exact F'.color_outside _ _
  rw [h₁, h₂]
  exact hv i

theorem wagner_triangle_extends
    (A : WagnerFan G a b c) (B : WagnerFan G b a c) (C : WagnerFan G c a b)
    {ab ac bc : Bool}
    (jab : ∀ i, A.port false i = B.port false (ab ^^ i))
    (jac : ∀ i, A.port true i = C.port false (ac ^^ i))
    (jbc : ∀ i, B.port true i = C.port true (bc ^^ i))
    (hkind : (A.kind ≠ B.kind ∨ B.kind ≠ C.kind) ∨
      (A.kind = true ∧ B.kind = true ∧ C.kind = true ∧ (ab ^^ ac ^^ bc) = true))
    {old : Sym2 V → Bool} (hold : Proper (G.deleteEdges {s(a,b)}) old) :
    ∃ col : Sym2 V → Bool, Proper G col := by
  obtain ⟨da,db,dc,ca,cb,cc,ha,hb,hc,hin,hab,hac,hbc⟩ :=
    triangleAssignments A.kind B.kind C.kind ab ac bc
      (encodeLabels (A.oldColors old)) (encodeLabels (B.oldColors old))
      (encodeLabels (C.oldColors old)) hkind
  refine ⟨splice a b c old (A.color da) (B.color db) (C.color dc) ca cb cc,
    splice_proper A.firstAdj A.secondAdj A.innerAdj old _ _ _ _ _ _ ?_ hin ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y z hx hy hz bit m
    have adj {p q : V} (hp : p ≠ a) (hq : q ≠ a) (h : G.Adj p q) :
        (G.deleteEdges {s(a,b)}).Adj p q := by
      exact deleteEdges_adj.mpr ⟨h, by simp [hp, hq]⟩
    exact hold ⟨adj hx.1 hy.1 m.xy, adj hx.1 hz.1 m.xz,
      adj hy.1 hz.1 m.yz, m.colXY, m.colXZ, m.colYZ⟩
  · exact fun _ _ hx hy => A.outside_colors ha hx.2.1 hx.2.2 hy.2.1 hy.2.2
  · exact fun _ _ hx hy => B.outside_colors hb hx.1 hx.2.2 hy.1 hy.2.2
  · exact fun _ _ hx hy => C.outside_colors hc hx.1 hx.2.1 hy.1 hy.2.1
  · exact fun _ hx hax hbx => ports_colors A B false false ab ca da db jab hab hax hbx hx.2.2
  · exact fun _ hx hax hcx => ports_colors A C true false ac cb da dc jac hac hax hcx hx.2.1
  · exact fun _ hx hbx hcx => ports_colors B C true true bc cc db dc jbc hbc hbx hcx hx.1


end

end DegreeEight

end WagnerRecolorSource


section Threshold13BaseSource

open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

theorem double_common {n : ℕ} (C : SimpleGraph (Fin n))
    (bad : ¬ ∃ c, Good C c)
    (del : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  classical
  obtain ⟨c,hc⟩ := del s(a,b) hab
  by_contra hno
  let d (e : Sym2 (Fin n)) := if e = s(a,b) then
    if hw : ∃ w, C.Adj w a ∧ C.Adj w b then !(c s(a, Classical.choose hw)) else false else c e
  apply bad
  refine ⟨d, fun t ht => ?_⟩
  by_cases h : a ∈ t ∧ b ∈ t
  · have hne : ¬ t ⊆ {a,b} := by
      intro hs
      have hle := card_le_card hs
      rw [ht.2,card_pair hab.ne] at hle
      omega
    obtain ⟨w,hw,hw'⟩ := not_subset.mp hne
    have hwa : w ≠ a := fun h => hw' (by simp [h])
    have hwb : w ≠ b := fun h => hw' (by simp [h])
    have hcw : C.Adj w a ∧ C.Adj w b := ⟨ht.1 hw h.1 hwa, ht.1 hw h.2 hwb⟩
    have hex : ∃ w, C.Adj w a ∧ C.Adj w b := ⟨w,hcw⟩
    have heq : Classical.choose hex = w := by
      by_contra hn
      exact hno ⟨_,_,hn,(Classical.choose_spec hex).1,(Classical.choose_spec hex).2,hcw⟩
    have haw : s(a,w) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with hh | hh
      · exact hwb hh.2
      · exact hab.ne hh.1
    have h1 : d s(a,w) = c s(a,w) := by simp [d,haw]
    have h2 : d s(a,b) = !(c s(a,w)) := by simp [d,hex,heq]
    cases hcol : c s(a,w) with
    | false => exact ⟨⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩,⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩⟩
    | true => exact ⟨⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩,⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩⟩
  · have hdif {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) : s(x,y) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h ⟨hx,hy⟩
      · exact h ⟨hy,hx⟩
    have hs : (C.deleteEdges {s(a,b)}).IsNClique 3 t := by
      refine ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy,?_⟩,ht.2⟩
      exact hdif hx hy
    obtain ⟨⟨i,hi,j,hj,hij,hij'⟩,⟨k,hk,l,hl,hkl,hkl'⟩⟩ := hc t hs
    exact ⟨⟨i,hi,j,hj,hij,by simpa [d,hdif hi hj] using hij'⟩,
      ⟨k,hk,l,hl,hkl,by simpa [d,hdif hk hl] using hkl'⟩⟩
end FullNeighborhood

open Finset
open scoped BigOperators Classical
noncomputable section
lemma localRank_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

theorem OMA.restricted_row_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) : S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
  classical
  let U := univ.filter (fun t => ¬ Disjoint (row t) S)
  let weight (f : S → ℚ) (i : E) := if h : i ∈ S then f ⟨i,h⟩ else 0
  let A : (S → ℚ) →ₗ[ℚ] (U → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, weight f i
      map_add' := by
        intro f g
        ext t
        change (∑ i ∈ row t, weight (f + g) i) = (∑ i ∈ row t, weight f i) + ∑ i ∈ row t, weight g i
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h]
      map_smul' := by
        intro r f
        ext t
        change (∑ i ∈ row t, weight (r • f) i) = r * ∑ i ∈ row t, weight f i
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have he' : weight z e ≠ 0 := by simpa [weight,e.property] using he
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if weight z i = 0 then c i else decide (0 < weight z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, weight z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he' (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨i,hi,hzi⟩ := h0
      have his : i ∈ S := by by_contra hn; simp [weight,hn] at hzi
      have ht : t ∈ U := mem_filter.mpr ⟨mem_univ _, fun h => disjoint_left.mp h hi his⟩
      have hsum : ∑ x ∈ row t, weight z x = 0 := congrFun hz ⟨t,ht⟩
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := localRank_both_signs (row t) (weight z) hsum ⟨i,hi,hzi⟩
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj


open Finset SimpleGraph
open scoped Classical
noncomputable section

def OMA.TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)


namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n))
abbrev CE := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
abbrev CT := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
def pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
def row (t : CT C) : Finset (CE C) := (pairs t.val).subtype (· ∈ C.edgeFinset)
lemma hmem_pairs {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by simp [pairs, and_assoc]
lemma hpairs_edge (t : CT C) {e : Sym2 (Fin n)} (he : e ∈ pairs t.val) : e ∈ C.edgeFinset := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
    have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
    exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
lemma harrow (h : ¬ OMA.TriangleEdgeColorable C) :
    ¬ ∃ c : CE C → Bool, ∀ t : CT C,
       (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  rintro ⟨c, hc⟩
  apply h
  refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
  let t' : CT C := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
  obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
  have hep : e ∈ pairs t := Finset.mem_subtype.mp her
  have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
  constructor
  · induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
      exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
  · induction f using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
      exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
lemma deletion (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) :
    ∀ e : CE C, ∃ c : CE C → Bool, ∀ t : CT C, e ∉ row C t →
      (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  intro e
  obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
  refine ⟨fun x => c x.val, fun t hnot => ?_⟩
  have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
  have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
    refine ⟨?_, ht3.2⟩
    intro a ha b hb hab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
    intro heq
    change s(a, b) = e.val at heq
    apply hnot
    refine Finset.mem_subtype.mpr ?_
    rw [← heq]
    exact hmem_pairs.mpr ⟨ha, hb, hab⟩
  obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
  have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
  have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
  exact ⟨⟨⟨s(a, b), hpairs_edge C t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
         ⟨⟨s(a', b'), hpairs_edge C t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩

def selected (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
def selSub (A : Finset (Fin n)) : Finset (CE C) := (selected C A).subtype (· ∈ C.edgeFinset)
lemma selCard (A : Finset (Fin n)) : (selSub C A).card = (selected C A).card := by
  classical
  have hs : ∀ e ∈ selected C A, e ∈ C.edgeFinset := fun _ he => (mem_filter.mp he).1
  calc
    (selSub C A).card = ((selected C A).filter (· ∈ C.edgeFinset)).card := card_subtype _ _
    _ = _ := congrArg Finset.card (filter_eq_self.mpr hs)

def trHit (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
lemma mapHitFrom (A : Finset (Fin n)) (u : CT C) (hn : ¬ Disjoint (row C u) (selSub C A)) : u.val ∈ trHit C A := by
  classical
  obtain ⟨e,her,hes⟩ := Finset.not_disjoint_iff.mp hn
  have he0 : e.val ∈ selected C A := mem_subtype.mp hes
  have hx : ∃ a ∈ A, a ∈ e.val := (mem_filter.mp he0).2
  obtain ⟨a,haA,hae⟩ := hx
  have hep : e.val ∈ pairs u.val := mem_subtype.mp her
  have hep' : e.val ∈ u.val.sym2 := (mem_filter.mp hep).1
  have hat : a ∈ u.val := Finset.mem_sym2_iff.mp hep' a hae
  exact Finset.mem_filter.mpr ⟨u.property, fun hd => disjoint_left.mp hd hat haA⟩

end Clique151Rank

theorem OMA.restricted_row_density_mapped {E T Z : Type*} [Fintype E] [Fintype T]
    (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
       (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
    (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V) : S.card ≤ V.card := by
  classical
  apply (OMA.restricted_row_density row hram hmin S).trans
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    exact hm t (Finset.mem_filter.mp ht).2
  · exact hf.injOn

open Clique151Rank

theorem OMA.ramsey_core_incident_triangle_count {n : ℕ} (C : SimpleGraph (Fin n))
    (hramC : ¬ OMA.TriangleEdgeColorable C)
    (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) :
    (selected C A).card ≤ (trHit C A).card := by
  classical
  apply (selCard C A).symm.le.trans
  exact @OMA.restricted_row_density_mapped (CE C) (CT C) (Finset (Fin n))
    (Finset.Subtype.fintype C.edgeFinset) (Finset.Subtype.fintype (C.cliqueFinset 3))
    (row C) (harrow C hramC) (deletion C hdelE) (selSub C A) (trHit C A)
    Subtype.val Subtype.val_injective (mapHitFrom C A)



open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank

def endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
  A.filter (fun a => a ∈ e)
def crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (selected C A).filter (fun e => (endsIn A e).card = 1)
def triangleType {n : ℕ} (A t : Finset (Fin n)) :=
  A.filter (fun a => a ∈ t)
def typeTwo {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (trHit C A).filter (fun t => (triangleType A t).card = 2)

lemma card_plus_deficit {T : Type*} (D : Finset T) (f : T → ℕ) (k : ℕ)
    (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
    (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hm := h i (mem_insert_self _ _)
    have hh : ∀ t ∈ D, f t = k ∨ f t = k+1 := fun t ht => h t (mem_insert_of_mem ht)
    have hsum := ih hh
    have hni : i ∉ D.filter (fun t => f t = k) := fun ht => hi (mem_filter.mp ht).1
    rcases hm with hm|hm <;> simp [Finset.filter_insert, hi,hm,hni,Nat.mul_add] <;> omega

lemma sum_incidence {V T : Type*} (A : Finset V) (D : Finset T)
    (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
    (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

theorem selected_edge_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, C.degree a) + (crossEdges C A).card = 2*(selected C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      C.degree a = ((selected C A).filter (fun e => a ∈ e)).card := by
    rw [← C.card_incidenceFinset_eq_degree, C.incidenceFinset_eq_filter]
    apply congrArg Finset.card
    ext e
    simp only [selected,mem_filter]
    constructor
    · intro ⟨he, hae⟩
      exact ⟨⟨he, a, ha, hae⟩, hae⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (selected C A) (fun a e => a ∈ e)]
  apply card_plus_deficit (selected C A) (fun e => (endsIn A e).card) 1
  intro e he
  obtain ⟨he',⟨a,ha,hae⟩⟩ := mem_filter.mp he
  have pos : 0 < (endsIn A e).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hae⟩⟩
  have sub : endsIn A e ⊆ e.toFinset := fun _ h => Sym2.mem_toFinset.mpr (mem_filter.mp h).2
  have hb := card_le_card sub
  rw [Sym2.card_toFinset_of_not_isDiag e (C.not_isDiag_of_mem_edgeFinset he')] at hb
  omega

theorem selected_triangle_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (atleastTwo : ∀ t ∈ trHit C A, 2 ≤ (triangleType A t).card) :
    (∑ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card) + (typeTwo C A).card
      = 3*(trHit C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card =
        ((trHit C A).filter (fun t => a ∈ t)).card := by
    apply congrArg Finset.card
    ext t
    simp only [trHit, mem_filter]
    constructor
    · intro ⟨ht,hat⟩
      exact ⟨⟨ht, fun hd => disjoint_left.mp hd hat ha⟩,hat⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (trHit C A) (fun a t => a ∈ t)]
  apply card_plus_deficit (trHit C A) (fun t => (triangleType A t).card) 2
  intro t ht
  have hlow := atleastTwo t ht
  have hcard := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
  have hsub : triangleType A t ⊆ t := fun _ h => (mem_filter.mp h).2
  have hb := card_le_card hsub
  omega

end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))

lemma ends_of_edge {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
    (endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  classical
  by_cases hb : b ∈ A
  · have heq : endsIn A s(a,b) = {a,b} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),h⟩⟩
    simp [heq,hb,hab]
  · have heq : endsIn A s(a,b) = {a} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
      exact ⟨fun h => h.2.resolve_right (fun eq => hb (eq ▸ h.1)),
        fun eq => ⟨eq ▸ ha,Or.inl eq⟩⟩
    simp [heq,hb]

lemma vertex_cross_card (a : Fin n) (ha : a ∈ A) :
    ((C.neighborFinset a).filter (· ∉ A)).card =
      ((crossEdges C A).filter (fun e => a ∈ e)).card := by
  classical
  let embed : Fin n ↪ Sym2 (Fin n) := ⟨fun b => s(a,b),fun _ _ h => Sym2.congr_right.mp h⟩
  have eqs : ((C.neighborFinset a).filter (· ∉ A)).map embed =
      (crossEdges C A).filter (fun e => a ∈ e) := by
    ext e
    constructor
    · intro hm
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hm
      obtain ⟨hnb,hba⟩ := mem_filter.mp hb
      have hab := (C.mem_neighborFinset a b).mp hnb
      have ham : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
      have hs : s(a,b) ∈ selected C A := mem_filter.mpr ⟨C.mem_edgeFinset.mpr hab,a,ha,ham⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by change (endsIn A s(a,b)).card = 1; rw [ends_of_edge A ha hab.ne, if_neg hba]⟩,ham⟩
    · intro h
      obtain ⟨hcross,hae⟩ := mem_filter.mp h
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
      obtain ⟨hsel,hcard⟩ := mem_filter.mp hcross
      have hab : C.Adj a b := C.mem_edgeFinset.mp (mem_filter.mp hsel).1
      have hb : b ∉ A := by intro hbin; simp [ends_of_edge A ha hab.ne,hbin] at hcard
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card eqs)

theorem crossing_sum_identity :
    (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (crossEdges C A).card := by
  classical
  calc
    _ = ∑ a ∈ A, ((crossEdges C A).filter (fun e => a ∈ e)).card :=
      sum_congr rfl (vertex_cross_card C A)
    _ = ∑ e ∈ crossEdges C A, (endsIn A e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin n) (e : Sym2 (Fin n)) => a ∈ e)
    _ = ∑ _e ∈ crossEdges C A, 1 := sum_congr rfl (fun _ he => (mem_filter.mp he).2)
    _ = _ := by simp

end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank

/-- Through a vertex in A, a triangle with two vertices outside A is
determined by the pair of its neighbors outside A. -/
theorem local_low_pairs {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) :
    (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
      (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
    ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun t => t.erase a)
  · intro t h
    obtain ⟨ht,hcount⟩ := Finset.mem_filter.mp h
    obtain ⟨htri,hat⟩ := Finset.mem_filter.mp ht
    obtain ⟨hcl,hcard⟩ := C.mem_cliqueFinset_iff.mp htri
    have htwo : (t.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem hat,hcard]
    have hsub : t.filter (· ∉ A) ⊆ t.erase a := by
      intro x hx
      obtain ⟨hxt,hxA⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ ha),hxt⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine Finset.mem_powersetCard.mpr ⟨?_,htwo⟩
    intro x hx
    obtain ⟨hxa,hxt⟩ := Finset.mem_erase.mp hx
    have hxf : x ∈ t.filter (· ∉ A) := by rw [heq]; exact hx
    have hxA := (Finset.mem_filter.mp hxf).2
    exact Finset.mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (hcl hat hxt hxa.symm),hxA⟩
  · intro t ht u hu htu
    apply Finset.erase_injOn' a _ _ htu
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2

end Clique151Rank

open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank

theorem high_spokes_bound {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
    (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u) :
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
    (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
  classical
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let H := (C.neighborFinset a).filter (fun u => u ∈ A)
  let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
  have hcH : H.card + r = 8 := by
    simpa [H, r, hc] using
      (card_filter_add_card_filter_not (s := C.neighborFinset a) (fun u => u ∈ A))
  have hs (u : Fin n) (hu : u ∈ H) : 2 ≤ (T.filter (fun t => u ∈ t)).card := by
    have h : C.Adj a u := (C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1
    obtain ⟨w,z,hwz,hw1,hw2,hz1,hz2⟩ := htri u h
    have he (x : Fin n) (hx1 : C.Adj x a) (hx2 : C.Adj x u) :
        ({a,u,x} : Finset (Fin n)) ∈ T.filter (fun t => u ∈ t) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_,by simp⟩,by simp⟩
      exact C.is3Clique_triple_iff.mpr ⟨h,hx1.symm,hx2.symm⟩
    refine one_lt_card.mpr ⟨_,he w hw1 hw2,_,he z hz1 hz2,?_⟩
    intro heq
    have hh : w ∈ ({a,u,z} : Finset (Fin n)) := heq ▸ (by simp : w ∈ ({a,u,w} : Finset (Fin n)))
    simpa [hw1.ne,hw2.ne,hwz] using hh
  have heach (t : Finset (Fin n)) (ht : t ∈ T) :
      (t.filter (fun u => u ∉ A)).card + (H.filter (fun u => u ∈ t)).card = 2 := by
    have hat := (mem_filter.mp ht).2
    have hct := C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1
    have hlow : t.filter (fun u => u ∉ A) = (t.erase a).filter (fun u => u ∉ A) := by
      ext u
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨hut,huA⟩
        exact ⟨⟨fun he => huA (he ▸ ha),hut⟩,huA⟩
      · exact fun h => ⟨h.1.2,h.2⟩
    have hhigh : H.filter (fun u => u ∈ t) = (t.erase a).filter (fun u => u ∈ A) := by
      ext u
      simp only [H,mem_filter,mem_erase,C.mem_neighborFinset]
      constructor
      · exact fun ⟨⟨hau,huA⟩,hut⟩ => ⟨⟨hau.ne.symm,hut⟩,huA⟩
      · exact fun ⟨⟨hua,hut⟩,huA⟩ => ⟨⟨hct.1 hat hut hua.symm,huA⟩,hut⟩
    rw [hlow,hhigh,Nat.add_comm,card_filter_add_card_filter_not,card_erase_of_mem hat,hct.2]
  have hdouble : (∑ u ∈ H, (T.filter (fun t => u ∈ t)).card) =
      ∑ t ∈ T, (H.filter (fun u => u ∈ t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
  have hsum := sum_le_sum hs
  rw [hdouble] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  have heq := sum_congr rfl heach
  rw [sum_add_distrib] at heq
  simp only [sum_const, smul_eq_mul] at heq
  change (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card
  omega

end Clique151Rank

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank

def triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
  2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

theorem local_weight_sum {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
    (∑ t ∈ T, triangleWeight A t) =
      2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
      2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  classical
  simp only [triangleWeight,sum_add_distrib]
  rw [←sum_filter]
  simp [Nat.mul_comm]

theorem global_weight_sum {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
      6*(trHit C A).card := by
  classical
  have heq (a : Fin n) (ha : a ∈ A) : (C.cliqueFinset 3).filter (fun t => a ∈ t) =
      (trHit C A).filter (fun t => a ∈ t) := by
    ext t
    simp only [trHit,mem_filter]
    exact ⟨fun h => ⟨⟨h.1, fun hd => disjoint_left.mp hd h.2 ha⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have dbl : (∑ a ∈ A, ∑ t ∈ (trHit C A).filter (fun t => a ∈ t), triangleWeight A t) =
       ∑ t ∈ trHit C A, ∑ a ∈ (A.filter (fun a => a ∈ t)), triangleWeight A t :=
    sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
      (fun _ t => triangleWeight A t)
  calc
    _ = _ := sum_congr rfl (fun a ha => by rw [heq a ha])
    _ = _ := dbl
    _ = ∑ _t ∈ trHit C A, 6 := by
      apply sum_congr rfl
      intro t ht
      have hc := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
      obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
      have haPos : 0 < (A.filter (fun x => x ∈ t)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨haa,hat⟩⟩
      have ksum := card_filter_add_card_filter_not (s:=t) (fun b => b ∈ A)
      have commute : t.filter (· ∈ A) = A.filter (· ∈ t) := by ext; simp [and_comm]
      rw [commute,hc] at ksum
      have kcases : (t.filter (· ∉ A)).card = 0 ∨ (t.filter (· ∉ A)).card = 1 ∨ (t.filter (· ∉ A)).card = 2 := by omega
      rcases kcases with hk|hk|hk
      · have hi : (A.filter (· ∈ t)).card = 3 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 2 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 1 := by omega
        simp [triangleWeight,hk,hi]
    _ = _ := by simp [Nat.mul_comm]

theorem local_weight_numeric {e r g h : ℕ}
    (total : e+r ≤ 11) (minimum : 8 ≤ e) (high : g+2*(8-r) ≤ 2*e)
    (pairs : h ≤ r.choose 2) (emptyLow : r=0 → g=0) : 2*e+g+2*h+1 ≤ 24+3*r := by
  have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rr with rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] at pairs emptyLow <;> omega

theorem weighted_rank_conflict {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) + 1
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) : False := by
  classical
  have pos := card_pos.mpr hne
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  have L := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega
end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank

end Clique151Rank




namespace FullNeighborhood.Case53Support
def H1 : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)


/-- Reuse the exact kernel-checked extension theorem supplied by the imported parent reduction. -/
theorem certified_link7 : H1 :=
  Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7

lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]



lemma has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

lemma hypergraph_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := has_both_signs (row t) z (congrFun hz t) h0
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

lemma core_with_two_triangles {n : ℕ} (hlink : H1) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (¬ OMA.TriangleEdgeColorable C) ∧
      (∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) := by
  classical
  let Good (D : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), D.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  let Arr (D : SimpleGraph (Fin n)) : Prop := ¬ ∃ c, Good D c
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT Arr G harrow
  have hC4 : C.CliqueFree 4 := hG.anti hCG
  have hbelow : ∀ D < C, ∃ c, Good D c := by
    intro D hlt
    by_contra hnc
    exact hlt.not_ge (hmin.2 hnc hlt.le)
  have hedge : ∃ u v, C.Adj u v := by
    by_contra! hno
    apply hmin.1
    refine ⟨fun _ => false, fun t ht => ?_⟩
    obtain ⟨a, b, _, hab, _⟩ := is3Clique_iff.mp ht
    exact (hno a b hab).elim
  have hdelE : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c := by
    intro e he
    apply hbelow (C.deleteEdges {e})
    refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
    intro heq
    have hnot : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
    rw [heq] at hnot
    exact hnot he
  have htri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b := by
    intro a b hab
    obtain ⟨c, hc⟩ := hdelE s(a, b) hab
    by_contra! hno
    apply hmin.1
    refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
    intro x hx y hy hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
    intro heq
    change s(x, y) = s(a, b) at heq
    have hne : ¬ t ⊆ {a, b} := by
      intro hsub
      have := card_le_card hsub
      rw [ht.2, card_pair hab.ne] at this
      omega
    obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
    have hza : z ≠ a := fun h => hz2 (by simp [h])
    have hzb : z ≠ b := fun h => hz2 (by simp [h])
    have hmem : a ∈ t ∧ b ∈ t := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    exact hno z (ht.1 hz hmem.1 hza) (ht.1 hz hmem.2 hzb)
  have hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    let E := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
    let T := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
    let pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
    let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeFinset)
    have hmem_pairs : ∀ {t : Finset (Fin n)} {a b : Fin n},
        s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
      intro t a b; simp [pairs, and_assoc]
    have hpairs_edge : ∀ (t : T) {e : Sym2 (Fin n)}, e ∈ pairs t.val → e ∈ C.edgeFinset := by
      intro t e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
        have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
        exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
    have hram : ¬ ∃ c : E → Bool, ∀ t : T,
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      rintro ⟨c, hc⟩
      apply hmin.1
      refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
      let t' : T := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
      obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
      have hep : e ∈ pairs t := Finset.mem_subtype.mp her
      have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
      constructor
      · induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
          exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
      · induction f using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
          exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
    have hmine : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      intro e
      obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
      refine ⟨fun x => c x.val, fun t hnot => ?_⟩
      have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
      have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
        refine ⟨?_, ht3.2⟩
        intro a ha b hb hab
        refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
        intro heq
        change s(a, b) = e.val at heq
        apply hnot
        refine Finset.mem_subtype.mpr ?_
        rw [← heq]
        exact hmem_pairs.mpr ⟨ha, hb, hab⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
      have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
      have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
      exact ⟨⟨⟨s(a, b), hpairs_edge t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
             ⟨⟨s(a', b'), hpairs_edge t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩
    have hcard := hypergraph_density row hram hmine
    have hEcard : Fintype.card E = C.edgeFinset.card := Fintype.card_coe C.edgeFinset
    have hTcard : Fintype.card T = (C.cliqueFinset 3).card := Fintype.card_coe (C.cliqueFinset 3)
    omega
  have hdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := by
    intro v hv
    by_contra! hlt
    obtain ⟨u0, hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
    obtain ⟨c, hc⟩ := hbelow (C.deleteIncidenceSet v) (by
      refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
      intro heq
      have hbad : (C.deleteIncidenceSet v).Adj v u0 := by rwa [heq]
      exact (SimpleGraph.deleteIncidenceSet_adj.mp hbad).2.1 rfl)
    let N := C.neighborFinset v
    let k := N.card
    have hk : k ≤ 7 := by
      have : k = C.degree v := C.card_neighborFinset_eq_degree v
      omega
    let eqv : Fin k ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
    let L : SimpleGraph (Fin k) := {
      Adj := fun i j => C.Adj (eqv i).val (eqv j).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => C.irrefl h⟩ }
    have hL3 : L.CliqueFree 3 := by
      intro t ht
      obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := is3Clique_iff.mp ht
      exact not_four_clique hC4
        ((C.mem_neighborFinset v _).mp (eqv i).property)
        ((C.mem_neighborFinset v _).mp (eqv j).property)
        ((C.mem_neighborFinset v _).mp (eqv l).property)
        hij hil hjl
    let colEdge (i j : Fin k) : Bool := c s((eqv i).val, (eqv j).val)
    have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by simp [colEdge, Sym2.eq_swap]
    obtain ⟨d, hd⟩ := hlink k L hk hL3 colEdge hsym
    let colOf (x : Fin n) : Bool := if hx : x ∈ N then d (eqv.symm ⟨x, hx⟩) else false
    let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
      if x = v then colOf y else if y = v then colOf x else c s(x, y), by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, Sym2.eq_swap]⟩
    apply hmin.1
    refine ⟨c', fun t ht => ?_⟩
    by_cases hvt : v ∈ t
    · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      subst htab
      have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
      have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
      have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
      have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
      have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
      let i := eqv.symm ⟨a, haN⟩
      let j := eqv.symm ⟨b, hbN⟩
      have heqvi : (eqv i).val = a := by simp [i]
      have heqvj : (eqv j).val = b := by simp [j]
      have hLij : L.Adj i j := by change C.Adj (eqv i).val (eqv j).val; rw [heqvi, heqvj]; exact hab'
      have hnot := hd i j hLij
      have hcva : c' s(v, a) = d i := by simp [c', colOf, haN, i]
      have hcvb : c' s(v, b) = d j := by simp [c', colOf, hbN, j]
      have hcab : c' s(a, b) = colEdge i j := by
        simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
      cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
      · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
        refine ⟨?_, ht.2⟩
        intro a ha b hb hab
        exact SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
      have hav : a ≠ v := fun h => hvt (h ▸ ha)
      have hbv : b ≠ v := fun h => hvt (h ▸ hb)
      have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
      have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
      exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
             ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
  exact ⟨C, hCG, hedge, htri, FullNeighborhood.double_common C hmin.1 hdelE, hdens, hdeg, hmin.1, hdelE⟩

-- ============================================================================
-- Section 3: Exact Core-Averaged Safe-Outsider Identity
-- ============================================================================

lemma link_eq_twice_tri {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    classical
    intro v
    let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
    have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter]
    rw [← hP]
    let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
    have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
      intro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
      refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
      exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
    have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
        (P.filter (fun p => f p = t)).card = 2 := by
      intro t ht
      obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp ht3
      have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : a ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : b ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
      have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := by
            have hx1 : x ∈ t := by rw [← hfeq]; simp
            have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
            rwa [heq] at hx2
          have hy : y ∈ ({a, b} : Finset (Fin n)) := by
            have hy1 : y ∈ t := by rw [← hfeq]; simp
            have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
            rwa [heq] at hy2
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (C.irrefl hxy).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (C.irrefl hxy).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
          · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
            rw [ht_eq]; ext z; simp [or_comm]
      rw [hset, card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hcnt, Finset.sum_congr rfl hfib]
    simp [mul_comm]



end FullNeighborhood.Case53Support

end
end
end
end
end
end
end

end Threshold13BaseSource


section WagnerCoreSource

/- An edge-minimal triangle-Ramsey graph cannot be locally Wagner. -/

namespace DegreeEight

open SimpleGraph
open scoped Classical

theorem locallyWagner_colorable_of_deletions {V : Type*} {G : SimpleGraph V}
    (W : LocallyWagner G)
    (hdel : ∀ e ∈ G.edgeSet, ∃ col : Sym2 V → Bool, Proper (G.deleteEdges {e}) col) :
    ∃ col : Sym2 V → Bool, Proper G col := by
  by_contra hram
  have hU : W.uniform := by
    intro a b c hab hac hbc
    let A := W.fan hab hac hbc
    let B := W.fan hab.symm hbc hac
    let C := W.fan hac.symm hbc.symm hab
    change A.kind = B.kind ∧ A.kind = C.kind
    by_contra hnon
    have hm : A.kind ≠ B.kind ∨ B.kind ≠ C.kind := by
      by_contra! h
      exact hnon ⟨h.1, h.1.trans h.2⟩
    obtain ⟨ab,ac,bc,jab,jac,jbc⟩ := A.port_adjacencies B C
    obtain ⟨old,hold⟩ := hdel s(a,b) hab
    exact hram (wagner_triangle_extends A B C jab jac jbc (Or.inl hm) hold)
  obtain ⟨a,b,hab⟩ : ∃ a b : V, G.Adj a b := by
    by_contra! hno
    exact hram ⟨fun _ => false, by
      intro x y z k m
      exact hno x y m.xy⟩
  obtain ⟨c,hac,hbc,ha⟩ := (W.cl hab).chord_partner hab
  have hu := hU a b c hab hac hbc
  have hb := hu.1.symm.trans ha
  have hc := hu.2.symm.trans ha
  let A := W.fan hab hac hbc
  let B := W.fan hab.symm hbc hac
  let C := W.fan hac.symm hbc.symm hab
  obtain ⟨ab,ac,bc,jab,jac,jbc⟩ := A.port_adjacencies B C
  have hodd := W.odd_parity hU hab hac hbc jab jac jbc ha hb hc
  obtain ⟨old,hold⟩ := hdel s(a,b) hab
  exact hram (wagner_triangle_extends A B C jab jac jbc
    (Or.inr ⟨ha,hb,hc,hodd⟩) hold)

theorem triangleEdgeColorable_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.TriangleEdgeColorable G ↔ ∃ col, Proper G col := by
  constructor
  · rintro ⟨col,hcol⟩
    refine ⟨col, ?_⟩
    intro a b c k m
    have ht : G.IsNClique 3 {a,b,c} := is3Clique_triple_iff.mpr ⟨m.xy,m.xz,m.yz⟩
    have all (u v : Fin n) (hu : u ∈ ({a,b,c} : Finset (Fin n)))
        (hv : v ∈ ({a,b,c} : Finset (Fin n))) (hne : u ≠ v) :
        col s(u,v) = k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | contradiction | exact m.colXY | exact m.colXZ | exact m.colYZ |
          (rw [Sym2.eq_swap]; first | exact m.colXY | exact m.colXZ | exact m.colYZ)
    have hct := hcol _ ht
    cases k
    · obtain ⟨u,hu,v,hv,hne,hk⟩ := hct.1
      exact Bool.false_ne_true ((all u v hu hv hne).symm.trans hk)
    · obtain ⟨u,hu,v,hv,hne,hk⟩ := hct.2
      exact Bool.false_ne_true (hk.symm.trans (all u v hu hv hne))
  · rintro ⟨col,hcol⟩
    refine ⟨col, fun t ht => ?_⟩
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp ht
    have ha : a ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have hb : b ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have hc : c ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have witness (k : Bool) : ∃ u ∈ ({a,b,c} : Finset (Fin n)),
        ∃ v ∈ ({a,b,c} : Finset (Fin n)), u ≠ v ∧ col s(u,v) = k := by
      by_contra hnone
      have same (u v : Fin n) (hu : u ∈ ({a,b,c} : Finset (Fin n)))
          (hv : v ∈ ({a,b,c} : Finset (Fin n))) (hne : u ≠ v) : col s(u,v) = !k :=
        Bool.eq_not_of_ne (fun he => hnone ⟨u,hu,v,hv,hne,he⟩)
      exact hcol ⟨hab,hac,hbc,same a b ha hb hab.ne,same a c ha hc hac.ne,same b c hb hc hbc.ne⟩
    exact ⟨witness true,witness false⟩

theorem locallyWagner_triangleEdgeColorable_of_deletions {n : ℕ} {G : SimpleGraph (Fin n)}
    (W : LocallyWagner G)
    (hdel : ∀ e ∈ G.edgeSet, OMA.TriangleEdgeColorable (G.deleteEdges {e})) :
    OMA.TriangleEdgeColorable G :=
  (triangleEdgeColorable_iff G).mpr (locallyWagner_colorable_of_deletions W
    (fun e he => (triangleEdgeColorable_iff _).mp (hdel e he)))


end DegreeEight

end WagnerCoreSource


section CoreLinkCountsSource

/- Degree and edge counts for links in a finite graph. -/

namespace DegreeEight

open Finset SimpleGraph
open scoped Classical

theorem link_triangle_free {V : Type*} {C : SimpleGraph V} (hC : C.CliqueFree 4) (v : V) :
    (C.induce (C.neighborSet v)).CliqueFree 3 := by
  intro t ht
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact FullNeighborhood.Case53Support.not_four_clique hC a.property b.property c.property hab hac hbc

theorem link_degree_eq_filter {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (u : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
  let L := C.induce (C.neighborSet v)
  rw [← L.card_neighborFinset_eq_degree u]
  symm
  apply Finset.card_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp
    (mem_filter.mp hx).1⟩ : C.neighborSet v))
  · intro x hx
    exact (L.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
  · intro x _ y _ h
    exact congrArg Subtype.val h
  · intro w hw
    exact ⟨w.val, mem_filter.mpr ⟨(C.mem_neighborFinset v w.val).mpr w.property,
      (L.mem_neighborFinset u w).mp hw⟩, Subtype.ext rfl⟩

theorem link_degree_symm {n : ℕ} (C : SimpleGraph (Fin n)) {u v : Fin n}
    (h : C.Adj v u) :
    (C.induce (C.neighborSet v)).degree ⟨u,h⟩ =
      (C.induce (C.neighborSet u)).degree ⟨v,h.symm⟩ := by
  rw [link_degree_eq_filter, link_degree_eq_filter]
  congr 1
  ext x
  simp [and_comm]

theorem link_edges_eq_incident_triangles {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) :
    (C.induce (C.neighborSet v)).edgeFinset.card =
      ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  let L := C.induce (C.neighborSet v)
  have hsum :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        ∑ u : C.neighborSet v, L.degree u := by
    apply Finset.sum_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp hx⟩ : C.neighborSet v))
    · simp
    · intro x _ y _ h
      exact congrArg Subtype.val h
    · intro u _
      exact ⟨u.val, (C.mem_neighborFinset v u.val).mpr u.property, Subtype.ext rfl⟩
    · intro x hx
      symm
      exact link_degree_eq_filter C v ⟨x, (C.mem_neighborFinset v x).mp hx⟩
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  have hc := FullNeighborhood.Case53Support.link_eq_twice_tri C v
  change L.edgeFinset.card = _
  omega

theorem link_edges_le_twelve {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (hv : C.degree v = 8)
    (hdeg : ∀ w : C.neighborSet v, (C.induce (C.neighborSet v)).degree w ≤ 3) :
    (C.induce (C.neighborSet v)).edgeFinset.card ≤ 12 := by
  let L := C.induce (C.neighborSet v)
  have hc := (C.card_neighborSet_eq_degree v).trans hv
  have hsum : ∑ w : C.neighborSet v, L.degree w ≤ ∑ _ : C.neighborSet v, (3 : ℕ) :=
    Finset.sum_le_sum (fun w _ => hdeg w)
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  simp [hc] at hsum
  change L.edgeFinset.card ≤ 12
  omega

theorem link_cubic_of_twelve {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (hv : C.degree v = 8)
    (hdeg : ∀ w : C.neighborSet v, (C.induce (C.neighborSet v)).degree w ≤ 3)
    (ht : (C.induce (C.neighborSet v)).edgeFinset.card = 12) :
    ∀ w : C.neighborSet v, (C.induce (C.neighborSet v)).degree w = 3 := by
  let L := C.induce (C.neighborSet v)
  intro w
  change L.degree w = 3
  by_contra hne
  have hlt := lt_of_le_of_ne (hdeg w) hne
  have hc := (C.card_neighborSet_eq_degree v).trans hv
  have hsum : ∑ w : C.neighborSet v, L.degree w < ∑ _ : C.neighborSet v, (3 : ℕ) :=
    Finset.sum_lt_sum (fun u _ => hdeg u) ⟨w, Finset.mem_univ _, hlt⟩
  change L.edgeFinset.card = 12 at ht
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ht] at hsum
  simp [hc] at hsum


end DegreeEight

end CoreLinkCountsSource


section EightLinkStructureSource

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

def NearBipartite {V : Type*} (L : SimpleGraph V) : Prop :=
  ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem nearBipartite_adapted {V : Type*} (L : SimpleGraph V)
    (h : NearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  obtain ⟨side,a,b,hs⟩ := h
  let d (x : V) := if side x = side a then !(c a b) else c a b
  refine ⟨d, ?_⟩
  intro x y hxy ⟨hx,hy⟩
  have hinj (i j r k : Bool) :
      (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
    cases i <;> cases j <;> cases r <;> cases k <;> decide
  have he := hinj (side x) (side y) (side a) (c a b) (hx.trans hy.symm)
  have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
  rcases hs x y hxy he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
  · have hx' := hx
    rw [show d x = !(c a b) by simp [d, hxa]] at hx'
    rw [hxa,hyb] at hx'
    exact flip _ hx'
  · have hy' := hy
    rw [show d y = !(c a b) by simp [d, hya]] at hy'
    rw [hxb,hya,hc b a] at hy'
    exact flip _ hy'

theorem triangle_false {V : Type*} (L : SimpleGraph V) (hL : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
  classical
  apply hL {a,b,c}
  rw [is3Clique_triple_iff]
  exact ⟨hab, hac, hbc⟩

/-- A triangle-free graph with a vertex missing at most two other vertices
is bipartite after removing at most one edge. -/
theorem nearBipartite_of_two_nonneighbors {V : Type*} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V)
    (hsmall : (insert v (L.neighborFinset v))ᶜ.card ≤ 2) : NearBipartite L := by
  classical
  let T := (insert v (L.neighborFinset v))ᶜ
  let side (z : V) : Bool := decide (L.Adj v z)
  have internal (x y : V) (hxy : L.Adj x y) (hs : side x = side y) :
      x ∈ T ∧ y ∈ T := by
    have he : L.Adj v x ↔ L.Adj v y := by
      simpa [side] using congrArg (fun b : Bool => b = true) hs
    have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
    have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
    have hxv : x ≠ v := fun h => hny (h ▸ hxy)
    have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
    simpa [T, mem_compl, mem_insert, mem_neighborFinset, not_or] using
      And.intro (And.intro hxv hnx) (And.intro hyv hny)
  by_cases hex : ∃ a ∈ T, ∃ b ∈ T, L.Adj a b
  · obtain ⟨a,ha,b,hb,hab⟩ := hex
    have heq : ({a,b} : Finset V) = T := by
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨ha,hb⟩
      · calc T.card ≤ 2 := hsmall
             _ = ({a,b} : Finset V).card := by simp [hab.ne]
    refine ⟨side,a,b,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    rw [← heq] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (L.irrefl hxy).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (L.irrefl hxy).elim
  · refine ⟨side,v,v,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    exact False.elim (hex ⟨x,hx,y,hy,hxy⟩)

theorem max_degree_four {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L)
    (v : V) : L.degree v ≤ 4 := by
  classical
  by_contra! hd
  apply hbad
  apply nearBipartite_of_two_nonneighbors L hL v
  rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree, hV]
  omega

/-- Two adjacent vertices of degree four already give a bipartition of a
triangle-free eight-vertex graph. -/
theorem nearBipartite_of_adjacent_degree_four {V : Type*} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (x y : V) (hxy : L.Adj x y) (hx : L.degree x = 4) (hy : L.degree y = 4) :
    NearBipartite L := by
  classical
  have hdis : Disjoint (L.neighborFinset x) (L.neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact triangle_false L hL hxy ((L.mem_neighborFinset y z).mp hzy)
      ((L.mem_neighborFinset x z).mp hzx)
  have hcover : L.neighborFinset x ∪ L.neighborFinset y = univ := by
    apply Finset.eq_univ_of_card
    rw [card_union_of_disjoint hdis, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hx,hy,hV]
  have cover (z : V) : L.Adj x z ∨ L.Adj y z := by
    have hz : z ∈ L.neighborFinset x ∪ L.neighborFinset y := by rw [hcover]; exact mem_univ z
    simpa only [mem_union, mem_neighborFinset] using hz
  refine ⟨fun z => decide (L.Adj x z), x,x, ?_⟩
  intro a b hab hs
  have he : L.Adj x a ↔ L.Adj x b := by
    simpa using congrArg (fun q : Bool => q = true) hs
  by_cases hxa : L.Adj x a
  · exact (triangle_false L hL hxa hab (he.mp hxa)).elim
  · have hxb : ¬ L.Adj x b := fun h => hxa (he.mpr h)
    exact (triangle_false L hL ((cover a).resolve_left hxa) hab
      ((cover b).resolve_left hxb)).elim

theorem not_adjacent_degree_four {V : Type*} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (x y : V)
    (hx : L.degree x = 4) (hy : L.degree y = 4) : ¬ L.Adj x y :=
  fun hxy => hbad (nearBipartite_of_adjacent_degree_four hV L hL x y hxy hx hy)

theorem nearBipartite_of_outside_edge_cover {V : Type*} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b : V)
    (hcover : ∀ x y, x ∈ (insert v (L.neighborFinset v))ᶜ →
      y ∈ (insert v (L.neighborFinset v))ᶜ → L.Adj x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : NearBipartite L := by
  classical
  refine ⟨fun z => decide (L.Adj v z), a, b, ?_⟩
  intro x y hxy hs
  have he : L.Adj v x ↔ L.Adj v y := by
    simpa using congrArg (fun b : Bool => b = true) hs
  have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
  have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
  have hxv : x ≠ v := fun h => hny (h ▸ hxy)
  have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
  apply hcover x y _ _ hxy
  · simpa using And.intro hxv hnx
  · simpa using And.intro hyv hny

/-- The three nonneighbors of a degree-four vertex induce a path. -/
theorem degree_four_complement_path {V : Type*} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (v : V) (hv : L.degree v = 4) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (insert v (L.neighborFinset v))ᶜ = {a,b,c} ∧
      L.Adj a b ∧ L.Adj a c ∧ ¬ L.Adj b c := by
  classical
  have hcard : (insert v (L.neighborFinset v))ᶜ.card = 3 := by
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, hV, hv]
  obtain ⟨a,b,c,hab,hac,hbc,hT⟩ := card_eq_three.mp hcard
  have near (p q : V)
      (hpq : ∀ x y, x ∈ ({a,b,c} : Finset V) → y ∈ ({a,b,c} : Finset V) →
        L.Adj x y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) : False := by
    apply hbad
    apply nearBipartite_of_outside_edge_cover L hL v p q
    simpa only [hT] using hpq
  by_cases eab : L.Adj a b <;> by_cases eac : L.Adj a c <;> by_cases ebc : L.Adj b c
  · exact (triangle_false L hL eab ebc eac).elim
  · exact ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩
  · refine ⟨b,a,c,hab.symm,hbc,hac,?_,eab.symm,ebc,eac⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a b
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eac hxy).elim |
      exact (eac hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · refine ⟨c,a,b,hac.symm,hbc.symm,hab,?_,eac.symm,ebc.symm,eab⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near b c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near a a
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact (ebc hxy).elim | exact (ebc hxy.symm).elim

/-- A proper coloring after removing a vertex can be extended with at most
one exceptional edge if either side contains at most one neighbor. -/
theorem nearBipartite_of_small_side {V : Type*} [Fintype V]
    (L : SimpleGraph V) (v : V) (p : V → Bool)
    (hp : ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y)
    (b : Bool) (hb : ((L.neighborFinset v).filter (fun z => p z = b)).card ≤ 1) :
    NearBipartite L := by
  classical
  letI : Nonempty V := ⟨v⟩
  obtain ⟨a,ha⟩ := card_le_one_iff_subset_singleton.mp hb
  let side (z : V) := if z = v then b else p z
  refine ⟨side,v,a,?_⟩
  intro x y hxy hs
  by_cases hx : x = v
  · subst x
    have hyv : y ≠ v := hxy.ne.symm
    have hpy : p y = b := by simpa [side,hyv] using hs.symm
    have hya : y = a := mem_singleton.mp (ha (mem_filter.mpr
      ⟨(L.mem_neighborFinset v y).mpr hxy,hpy⟩))
    exact Or.inl ⟨rfl,hya⟩
  · by_cases hy : y = v
    · subst y
      have hpx : p x = b := by simpa [side,hx] using hs
      have hxa : x = a := mem_singleton.mp (ha (mem_filter.mpr
        ⟨(L.mem_neighborFinset v x).mpr hxy.symm,hpx⟩))
      exact Or.inr ⟨hxa,rfl⟩
    · exact (hp x y hx hy hxy (by simpa [side,hx,hy] using hs)).elim

theorem balanced_of_not_near {V : Type*} [Fintype V]
    (L : SimpleGraph V) (hbad : ¬ NearBipartite L) (v : V)
    (hv : L.degree v = 4) (p : V → Bool)
    (hp : ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) :
    ∀ b : Bool, ((L.neighborFinset v).filter (fun z => p z = b)).card = 2 := by
  classical
  have hlo (b : Bool) : 2 ≤ ((L.neighborFinset v).filter (fun z => p z = b)).card := by
    by_contra! h
    exact hbad (nearBipartite_of_small_side L v p hp b (by omega))
  have hsum : ((L.neighborFinset v).filter (fun z => p z = false)).card +
      ((L.neighborFinset v).filter (fun z => p z = true)).card = 4 := by
    have h := card_filter_add_card_filter_not (s := L.neighborFinset v) (fun z => p z = false)
    simpa [Bool.not_eq_false,card_neighborFinset_eq_degree,hv] using h
  intro b
  cases b <;> have hfalse := hlo false <;> have htrue := hlo true <;> omega

/-- A path on the three nonneighbors produces a proper two-coloring after
the degree-four vertex is removed. -/
theorem path_complement_coloring {V : Type*} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : (insert v (L.neighborFinset v))ᶜ = {a,b,c})
    (eab : L.Adj a b) (eac : L.Adj a c) (ebc : ¬ L.Adj b c) :
    ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ x, L.Adj v x → L.Adj a x → p x = false) ∧
      (∀ x, L.Adj v x → p x = false → ∀ z, z ≠ v → L.Adj x z → z = a) := by
  classical
  have outside (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ≠ v ∧ ¬ L.Adj v z := by
    have h : z ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; exact hz
    simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using h
  have oa := outside a (by simp)
  have ob := outside b (by simp)
  have oc := outside c (by simp)
  have casesT (z : V) (hzv : z ≠ v) (hzn : ¬ L.Adj v z) : z = a ∨ z = b ∨ z = c := by
    have hz : z ∈ (insert v (L.neighborFinset v))ᶜ := by
      simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using And.intro hzv hzn
    rw [hT] at hz
    simpa only [mem_insert,mem_singleton] using hz
  let p (z : V) : Bool := decide (z = a ∨ (L.Adj v z ∧ ¬ L.Adj a z))
  have cross (x z : V) (hx : L.Adj v x) (hzv : z ≠ v) (hzn : ¬ L.Adj v z)
      (hxz : L.Adj x z) : p x ≠ p z := by
    have hxa : x ≠ a := fun h => oa.2 (h ▸ hx)
    rcases casesT z hzv hzn with rfl | rfl | rfl
    · simp [p,hxa,hxz.symm]
    · have hax : ¬ L.Adj a x := fun h => triangle_false L hL eab hxz.symm h
      simp [p,hx,hax,hab.symm,ob.2]
    · have hax : ¬ L.Adj a x := fun h => triangle_false L hL eac hxz.symm h
      simp [p,hx,hax,hac.symm,oc.2]
  refine ⟨p,?_,?_,?_⟩
  · intro x y hxv hyv hxy
    by_cases hx : L.Adj v x
    · by_cases hy : L.Adj v y
      · exact (triangle_false L hL hx hxy hy).elim
      · exact cross x y hx hyv hy hxy
    · by_cases hy : L.Adj v y
      · exact Ne.symm (cross y x hy hxv hx hxy.symm)
      · rcases casesT x hxv hx with rfl | rfl | rfl <;>
          rcases casesT y hyv hy with rfl | rfl | rfl
        all_goals first | exact (L.irrefl hxy).elim | exact (ebc hxy).elim |
          exact (ebc hxy.symm).elim | simp [p,oa.2,ob.2,oc.2,hab.symm,hac.symm]
  · intro x hx hax
    have hxa : x ≠ a := fun h => oa.2 (h ▸ hx)
    simp [p,hxa,hax]
  · intro x hx hpx z hzv hxz
    have hax : L.Adj a x := by
      by_contra hn
      have : p x = true := by simp [p,hx,hn]
      rw [this] at hpx
      contradiction
    have hzn : ¬ L.Adj v z := fun h => triangle_false L hL hx hxz h
    rcases casesT z hzv hzn with rfl | rfl | rfl
    · rfl
    · exact (triangle_false L hL eab hxz.symm hax).elim
    · exact (triangle_false L hL eac hxz.symm hax).elim

theorem degree_four_profile {V : Type*} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (v : V) (hv : L.degree v = 4) :
    ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ b : Bool, ((L.neighborFinset v).filter (fun z => p z = b)).card = 2) ∧
      ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
        (∀ z, z ≠ v → L.Adj leaf z → z = w) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩ := degree_four_complement_path hV L hL hbad v hv
  obtain ⟨p,hp,-,hleaf⟩ := path_complement_coloring L hL v a b c hab hac hbc hT eab eac ebc
  have hbal := balanced_of_not_near L hbad v hv p hp
  obtain ⟨leaf,hleafN⟩ := card_pos.mp (show 0 < ((L.neighborFinset v).filter (fun z => p z = false)).card by rw [hbal]; omega)
  obtain ⟨hleafN,hleafFalse⟩ := mem_filter.mp hleafN
  have hleafAdj := (L.mem_neighborFinset v leaf).mp hleafN
  have hav : a ≠ v := by
    have ha : a ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; simp
    intro h
    exact mem_compl.mp ha (mem_insert.mpr (Or.inl h))
  exact ⟨p,hp,hbal,leaf,a,hleafAdj,hav,hleaf leaf hleafAdj hleafFalse⟩

end DegreeEight

end EightLinkStructureSource


section CoreLinkBridgeSource

open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

/-- A minimal edge-arrowing core cannot have a near-bipartite link. -/
theorem core_link_not_near {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : 0 < C.degree v) :
    ¬ NearBipartite (C.induce (C.neighborSet v)) := by
  classical
  intro hnear
  obtain ⟨u0,hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  obtain ⟨c,hc0⟩ := hdel s(v,u0) hu0
  have hc : FullNeighborhood.Good (C.deleteIncidenceSet v) c := by
    intro t ht
    apply hc0 t
    refine ⟨?_,ht.2⟩
    intro a ha b hb hab
    have h := SimpleGraph.deleteIncidenceSet_adj.mp (ht.1 ha hb hab)
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨h.1, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h.2.1 rfl
    · exact h.2.2 rfl
  let N := C.neighborFinset v
  let L := C.induce (C.neighborSet v)
  let colEdge (i j : C.neighborSet v) : Bool := c s(i.val,j.val)
  have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by
    simp [colEdge,Sym2.eq_swap]
  obtain ⟨d,hd⟩ := nearBipartite_adapted L hnear colEdge hsym
  let colOf (x : Fin n) : Bool := if hx : C.Adj v x then d ⟨x,hx⟩ else false
  let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
    if x = v then colOf y else if y = v then colOf x else c s(x, y), by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, Sym2.eq_swap]⟩
  apply hbad
  refine ⟨c', fun t ht => ?_⟩
  by_cases hvt : v ∈ t
  · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
    have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
    have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
    have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
    subst htab
    have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
    have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
    have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
    have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
    have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
    let i : C.neighborSet v := ⟨a,hva⟩
    let j : C.neighborSet v := ⟨b,hvb⟩
    have heqvi : i.val = a := rfl
    have heqvj : j.val = b := rfl
    have hLij : L.Adj i j := by change C.Adj i.val j.val; rw [heqvi, heqvj]; exact hab'
    have hnot := hd i j hLij
    have hcva : c' s(v, a) = d i := by simp [c', colOf, hva, i]
    have hcvb : c' s(v, b) = d j := by simp [c', colOf, hvb, j]
    have hcab : c' s(a, b) = colEdge i j := by
      simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
    cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
    · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
             ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
    · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
             ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
    · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
             ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
    · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
             ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
    · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
             ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
    · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
             ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
    · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
  · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_, ht.2⟩
      intro a ha b hb hab
      exact SimpleGraph.deleteIncidenceSet_adj.mpr
        ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
    obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
    have hav : a ≠ v := fun h => hvt (h ▸ ha)
    have hbv : b ≠ v := fun h => hvt (h ▸ hb)
    have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
    have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
    exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
           ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
end DegreeEight

end CoreLinkBridgeSource


section RankEqualitySource

/- The equality case of the existing restricted triangle-rank inequality. -/
open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank

theorem weighted_rank_equality {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t)
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) :
    ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t)
      = 24+3*((C.neighborFinset a).filter (· ∉ A)).card := by
  classical
  intro a ha
  by_contra hne
  have strict := lt_of_le_of_ne (localBound a ha) hne
  have L := Finset.sum_lt_sum localBound ⟨a, ha, strict⟩
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  rw [sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega

theorem twelve_triangles_of_closed_eight_core {n : ℕ}
    (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (deg : ∀ a ∈ A, C.degree a = 8)
    (closed : ∀ a ∈ A, ∀ b, C.Adj a b → b ∈ A)
    (triBound : ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card ≤ 12) :
    ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card = 12 := by
  classical
  have out (a : Fin n) (ha : a ∈ A) : (C.neighborFinset a).filter (· ∉ A) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro b hb hn
    exact hn (closed a ha b ((C.mem_neighborFinset a b).mp hb))
  have wt (a : Fin n) (ha : a ∈ A) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
        2 * ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card := by
    have hw (t : Finset (Fin n)) (ht : t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t)) :
        triangleWeight A t = 2 := by
      obtain ⟨htC, hat⟩ := mem_filter.mp ht
      have cl := (C.mem_cliqueFinset_iff.mp htC).1
      have hemp : t.filter (· ∉ A) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro b hb hn
        by_cases hab : a = b
        · exact hn (hab ▸ ha)
        · exact hn (closed a ha b (cl hat hb hab))
      simp [triangleWeight, hemp]
    rw [sum_congr rfl hw]
    simp [Nat.mul_comm]
  have bound (a : Fin n) (ha : a ∈ A) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) ≤
        24 + 3 * ((C.neighborFinset a).filter (· ∉ A)).card := by
    rw [wt a ha, out a ha, card_empty]
    have := triBound a ha
    omega
  intro a ha
  have heq := weighted_rank_equality C A hram hdel deg bound a ha
  rw [wt a ha, out a ha, card_empty] at heq
  omega

end Clique151Rank

end RankEqualitySource


section Pair4CertSource

/- Simultaneous extension across two four-vertex boundary parts. -/

open Finset SimpleGraph

namespace Pair4Cert

def Balanced (p : Fin 4 → Bool) : Prop :=
  ∀ c : Bool, (univ.filter fun i => p i = c).card = 2

def toggleAt (p : Fin 4 → Bool) (leaf : Fin 4) (toggle : Bool) (j : Fin 4) : Bool :=
  if toggle && (j == leaf) then !(p j) else p j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem boundaryChoice : ∀ (p q : Fin 4 → Bool) (leaf : Fin 4),
    Balanced p → Balanced q →
    ∃ toggle flip : Bool, ∀ j : Fin 4,
      ¬ (toggleAt p leaf toggle j = p leaf ∧ (flip ^^ q j) = p leaf) := by
  unfold Balanced
  decide +kernel

private theorem xor_ne (t x y : Bool) (h : x ≠ y) : (t ^^ x) ≠ (t ^^ y) := by
  cases t <;> cases x <;> cases y <;> simp_all

private theorem balanced_xor (p : Fin 4 → Bool) (t : Bool) (h : Balanced p) :
    Balanced (fun i => t ^^ p i) := by
  intro c
  cases t <;> cases c
  · simpa using h false
  · simpa using h true
  · simpa using h true
  · simpa using h false

/-- Adapt to arbitrary fixed edge labels on both link pieces, together with a
single freely chosen common label across all four boundary pairs. -/
theorem extends_pair4 {V W : Type*} [DecidableEq V]
    (L : SimpleGraph V) (R : SimpleGraph W)
    (cL : V → V → Bool) (cR : W → W → Bool)
    (symL : ∀ x y, cL x y = cL y x)
    (f : Fin 4 ↪ V) (g : Fin 4 ↪ W) (p : V → Bool) (q : W → Bool)
    (properL : ∀ x y, L.Adj x y → p x ≠ p y)
    (properR : ∀ x y, R.Adj x y → q x ≠ q y)
    (balanceL : Balanced (p ∘ f)) (balanceR : Balanced (q ∘ g))
    (leaf : ∃ i : Fin 4, ∃ w : V, ∀ x, L.Adj (f i) x → x = w) :
    ∃ (dL : V → Bool) (dR : W → Bool) (common : Bool),
      (∀ x y, L.Adj x y → ¬ (dL x = cL x y ∧ dL y = cL x y)) ∧
      (∀ x y, R.Adj x y → ¬ (dR x = cR x y ∧ dR y = cR x y)) ∧
      (∀ i, ¬ (dL (f i) = common ∧ dR (g i) = common)) := by
  obtain ⟨i,w,hleaf⟩ := leaf
  let s : Bool := p w == cL (f i) w
  let left (x : V) := s ^^ p x
  have hleft : ∀ x y, L.Adj x y → left x ≠ left y :=
    fun x y h => xor_ne s _ _ (properL x y h)
  have freedom : left w ≠ cL (f i) w := by
    change ((p w == cL (f i) w) ^^ p w) ≠ cL (f i) w
    cases p w <;> cases cL (f i) w <;> decide
  have leftBal : Balanced (left ∘ f) := balanced_xor _ s balanceL
  obtain ⟨t,b,choose⟩ := boundaryChoice (left ∘ f) (q ∘ g) i leftBal balanceR
  let dL (x : V) := if t && decide (x = f i) then !(left x) else left x
  let dR (y : W) := b ^^ q y
  refine ⟨dL,dR,left (f i),?_,?_,?_⟩
  · intro x y hxy hbad
    by_cases hx : x = f i
    · subst x
      have hy : y = w := hleaf y hxy
      have hn : y ≠ f i := hxy.ne.symm
      have he : left y = cL (f i) y := by simpa [dL,hn] using hbad.2
      exact freedom (hy ▸ he)
    · by_cases hy : y = f i
      · subst y
        have hw : x = w := hleaf x hxy.symm
        have he : left x = cL (f i) x := by simpa [dL,hx,symL x (f i)] using hbad.1
        exact freedom (hw ▸ he)
      · apply hleft x y hxy
        exact (by simpa [dL,hx] using hbad.1 :
          left x = cL x y).trans (by simpa [dL,hy] using hbad.2 :
          left y = cL x y).symm
  · intro x y hxy hbad
    exact xor_ne b _ _ (properR x y hxy) (hbad.1.trans hbad.2.symm)
  · intro j
    simpa [toggleAt,dL,dR,Function.comp_apply,f.injective.eq_iff,beq_iff_eq] using choose j

end Pair4Cert

end Pair4CertSource


section Pair4BridgeSource

open Finset SimpleGraph

namespace Pair4Cert

def ClearTriangles {V : Type*} (G : SimpleGraph V) (c : V → V → Bool) : Prop :=
  ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ∀ k : Bool,
    ¬ (c a b = k ∧ c a d = k ∧ c b d = k)

def Fan {V : Type*} (G : SimpleGraph V) (x y : V) :=
  {z : V // G.Adj x z ∧ z ≠ y}

theorem ambient_pair4 {V : Type*}
    (G : SimpleGraph V) (x y : V) (hxy : G.Adj x y)
    (f : Fin 4 ↪ V) (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
    (p : Fan G x y → Bool) (q : Fan G y x → Bool)
    (properL : ∀ a b : Fan G x y, G.Adj a.val b.val → p a ≠ p b)
    (properR : ∀ a b : Fan G y x, G.Adj a.val b.val → q a ≠ q b)
    (balanceL : Balanced fun i => p ⟨f i,
      ((boundary (f i)).mpr ⟨i,rfl⟩).1, ((boundary (f i)).mpr ⟨i,rfl⟩).2.ne.symm⟩)
    (balanceR : Balanced fun i => q ⟨f i,
      ((boundary (f i)).mpr ⟨i,rfl⟩).2, ((boundary (f i)).mpr ⟨i,rfl⟩).1.ne.symm⟩)
    (leaf : ∃ i : Fin 4, ∃ w : Fan G x y,
      ∀ z : Fan G x y, G.Adj (f i) z.val → z = w)
    (c : V → V → Bool) (cs : ∀ a b, c a b = c b a)
    (old : ∀ a b d : V, a ≠ x → b ≠ x → d ≠ x →
      a ≠ y → b ≠ y → d ≠ y →
      G.Adj a b → G.Adj a d → G.Adj b d → ∀ k : Bool,
        ¬ (c a b = k ∧ c a d = k ∧ c b d = k)) :
    ∃ d : V → V → Bool, (∀ a b, d a b = d b a) ∧ ClearTriangles G d := by
  classical
  let L := G.induce {z : V | G.Adj x z ∧ z ≠ y}
  let R := G.induce {z : V | G.Adj y z ∧ z ≠ x}
  let fl : Fin 4 ↪ Fan G x y :=
    ⟨fun i => ⟨f i, ((boundary (f i)).mpr ⟨i,rfl⟩).1,
        ((boundary (f i)).mpr ⟨i,rfl⟩).2.ne.symm⟩,
      fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  let fr : Fin 4 ↪ Fan G y x :=
    ⟨fun i => ⟨f i, ((boundary (f i)).mpr ⟨i,rfl⟩).2,
        ((boundary (f i)).mpr ⟨i,rfl⟩).1.ne.symm⟩,
      fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  obtain ⟨l,r,b,hl,hr,hb⟩ := extends_pair4 L R
    (fun a b => c a.val b.val) (fun a b => c a.val b.val) (fun a b => cs a.val b.val)
    fl fr p q properL properR balanceL balanceR leaf
  let ll (a : V) := if h : G.Adj x a ∧ a ≠ y then l ⟨a,h⟩ else false
  let rr (a : V) := if h : G.Adj y a ∧ a ≠ x then r ⟨a,h⟩ else false
  let d (a z : V) := if (a = x ∧ z = y) ∨ (a = y ∧ z = x) then b
    else if a = x then ll z else if z = x then ll a
    else if a = y then rr z else if z = y then rr a else c a z
  have dxy : d x y = b := by simp [d]
  have symm : ∀ a z, d a z = d z a := by
    intro a z
    by_cases h₁ : a = x <;> by_cases h₂ : a = y <;>
      by_cases h₃ : z = x <;> by_cases h₄ : z = y <;>
      simp [d,h₁,h₂,h₃,h₄,cs a z]
  have ll_eq {z : V} (hz : G.Adj x z) (hzy : z ≠ y) : d x z = l ⟨z,hz,hzy⟩ := by
    simp [d,ll,hzy, hxy.ne, hz.ne.symm, hz]
  have rr_eq {z : V} (hz : G.Adj y z) (hzx : z ≠ x) : d y z = r ⟨z,hz,hzx⟩ := by
    simp [d,rr,hzx,hxy.ne.symm,hz.ne.symm,hz]
  have outside {a z : V} (ax : a ≠ x) (ay : a ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
      d a z = c a z := by simp [d,ax,ay,zx,zy]
  have mixedBoth {z : V} (hxz : G.Adj x z) (hyz : G.Adj y z) (k : Bool) :
      ¬ (d x y = k ∧ d x z = k ∧ d y z = k) := by
    obtain ⟨i,rfl⟩ := (boundary z).mp ⟨hxz,hyz⟩
    rw [dxy,ll_eq hxz hyz.ne.symm,rr_eq hyz hxz.ne.symm]
    rintro ⟨rfl,hl',hr'⟩
    exact hb i ⟨hl',hr'⟩
  have mixedX {a z : V} (ha : G.Adj x a) (hz : G.Adj x z) (haz : G.Adj a z) (k : Bool) :
      ¬ (d x a = k ∧ d x z = k ∧ d a z = k) := by
    by_cases he : a = y
    · subst a
      exact mixedBoth hz haz k
    by_cases hf : z = y
    · subst z
      intro h
      exact mixedBoth ha haz.symm k ⟨h.2.1,h.1,(symm y a).trans h.2.2⟩
    rw [ll_eq ha he,ll_eq hz hf,outside ha.ne.symm he hz.ne.symm hf]
    intro h
    exact hl ⟨a,ha,he⟩ ⟨z,hz,hf⟩ haz ⟨h.1.trans h.2.2.symm,h.2.1.trans h.2.2.symm⟩
  have mixedY {a z : V} (ha : G.Adj y a) (hz : G.Adj y z) (haz : G.Adj a z) (k : Bool) :
      ¬ (d y a = k ∧ d y z = k ∧ d a z = k) := by
    by_cases he : a = x
    · subst a
      intro h
      exact mixedBoth haz hz k ⟨(symm x y).trans h.1,h.2.2,h.2.1⟩
    by_cases hf : z = x
    · subst z
      intro h
      exact mixedBoth haz.symm ha k ⟨(symm x y).trans h.2.1,(symm x a).trans h.2.2,h.1⟩
    rw [rr_eq ha he,rr_eq hz hf,outside he ha.ne.symm hf hz.ne.symm]
    intro h
    exact hr ⟨a,ha,he⟩ ⟨z,hz,hf⟩ haz ⟨h.1.trans h.2.2.symm,h.2.1.trans h.2.2.symm⟩
  refine ⟨d,symm,?_⟩
  intro a z w haz haw hzw k h
  by_cases ha : a = x
  · subst a
    exact mixedX haz haw hzw k h
  by_cases hz : z = x
  · subst z
    exact mixedX haz.symm hzw haw k ⟨(symm x a).trans h.1,h.2.2,h.2.1⟩
  by_cases hw : w = x
  · subst w
    exact mixedX haw.symm hzw.symm haz k ⟨(symm x a).trans h.2.1,(symm x z).trans h.2.2,h.1⟩
  by_cases ha' : a = y
  · subst a
    exact mixedY haz haw hzw k h
  by_cases hz' : z = y
  · subst z
    exact mixedY haz.symm hzw haw k ⟨(symm y a).trans h.1,h.2.2,h.2.1⟩
  by_cases hw' : w = y
  · subst w
    exact mixedY haw.symm hzw.symm haz k ⟨(symm y a).trans h.2.1,(symm y z).trans h.2.2,h.1⟩
  rw [outside ha ha' hz hz',outside ha ha' hw hw',outside hz hz' hw hw'] at h
  exact old a z w ha hz hw ha' hz' hw' haz haw hzw k h

end Pair4Cert

end Pair4BridgeSource


section Pair4CoreSource

/- Lift degree-four link profiles to an obstruction in an edge-minimal Ramsey core. -/

open Finset SimpleGraph
open scoped Classical

namespace Pair4Cert

noncomputable def FourProfile {V : Type*} [Fintype V] (L : SimpleGraph V) (v : V) : Prop := by
  classical
  exact ∃ p : V → Bool,
    (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
    (∀ b : Bool, ((L.neighborFinset v).filter fun x => p x = b).card = 2) ∧
    ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
      (∀ z, z ≠ v → L.Adj leaf z → z = w)

theorem no_q4_of_profiles {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : G.Adj x y)
    (common : ((G.neighborFinset x).filter (G.Adj y)).card = 4)
    (px : FourProfile (G.induce (G.neighborSet x)) ⟨y,hxy⟩)
    (py : FourProfile (G.induce (G.neighborSet y)) ⟨x,hxy.symm⟩)
    (hbad : ¬ OMA.TriangleEdgeColorable G)
    (hdel : OMA.TriangleEdgeColorable (G.deleteEdges {s(x,y)})) : False := by
  classical
  let K := (G.neighborFinset x).filter (G.Adj y)
  have Kcard : Fintype.card K = 4 := by
    rw [Fintype.card_coe]
    exact common
  let e := Fintype.equivFinOfCardEq Kcard
  let f : Fin 4 ↪ Fin n := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have fK (i : Fin 4) : f i ∈ K := (e.symm i).property
  have fmem (i : Fin 4) : G.Adj x (f i) ∧ G.Adj y (f i) := by
    have h := mem_filter.mp (fK i)
    exact ⟨(G.mem_neighborFinset _ _).mp h.1,h.2⟩
  have boundary (z : Fin n) : G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f := by
    constructor
    · intro h
      have hz : z ∈ K := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.1,h.2⟩
      refine ⟨e ⟨z,hz⟩, ?_⟩
      change (e.symm (e ⟨z,hz⟩)).val = z
      rw [Equiv.symm_apply_apply]
    · rintro ⟨i,rfl⟩
      exact fmem i
  obtain ⟨p,pok,pbal,a,w,ha,hw,hleaf⟩ := px
  obtain ⟨q,qok,qbal,_,_,_,_,_⟩ := py
  let P (a : Fan G x y) := p ⟨a.val,a.property.1⟩
  let Q (a : Fan G y x) := q ⟨a.val,a.property.1⟩
  have properL (a b : Fan G x y) (hab : G.Adj a.val b.val) : P a ≠ P b :=
    pok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have properR (a b : Fan G y x) (hab : G.Adj a.val b.val) : Q a ≠ Q b :=
    qok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have cardTransfer (x y : Fin n) (hxy : G.Adj x y) (p : G.neighborSet x → Bool)
      (fmem : ∀ i, G.Adj x (f i) ∧ G.Adj y (f i))
      (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
      (k : Bool) :
      ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card =
        (((G.induce (G.neighborSet x)).neighborFinset ⟨y,hxy⟩).filter
          fun z => p z = k).card := by
    refine card_bij (fun i _ => ⟨f i,(fmem i).1⟩) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mpr
        (fmem i).2, (mem_filter.mp hi).2⟩
    · intro i hi j hj hij
      exact f.injective (congrArg (fun z : G.neighborSet x => z.val) hij)
    · intro z hz
      have hyz := ((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mp
        (mem_filter.mp hz).1
      obtain ⟨i,hi⟩ := (boundary z.val).mp ⟨z.property,hyz⟩
      have hz' : (⟨f i,(fmem i).1⟩ : G.neighborSet x) = z := Subtype.ext hi
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hz']; exact (mem_filter.mp hz).2⟩,hz'⟩
  have balanceL : Balanced fun i => P ⟨f i, (fmem i).1,(fmem i).2.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card = 2
    exact (cardTransfer x y hxy p fmem boundary k).trans (pbal k)
  have balanceR : Balanced fun i => Q ⟨f i, (fmem i).2,(fmem i).1.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => q ⟨f i,(fmem i).2⟩ = k).card = 2
    exact (cardTransfer y x hxy.symm q (fun i => (fmem i).symm)
      (fun _ => and_comm.trans (boundary _)) k).trans (qbal k)
  have leaf : ∃ i : Fin 4, ∃ w : Fan G x y,
      ∀ z : Fan G x y, G.Adj (f i) z.val → z = w := by
    obtain ⟨i,hi⟩ := (boundary a.val).mp ⟨a.property,ha⟩
    refine ⟨i,⟨w.val,w.property,fun h => hw (Subtype.ext h)⟩,?_⟩
    intro z hz
    apply Subtype.ext
    have fixed := hleaf ⟨z.val,z.property.1⟩
      (fun h => z.property.2 (congrArg Subtype.val h))
      (by rw [hi] at hz; exact hz)
    exact congrArg (fun z : G.neighborSet x => z.val) fixed
  obtain ⟨c,hcolor⟩ := (DegreeEight.triangleEdgeColorable_iff _).mp hdel
  let colors (a b : Fin n) := c s(a,b)
  have symmetric : ∀ a b, colors a b = colors b a := fun a b => by simp [colors,Sym2.eq_swap]
  have old (a b d : Fin n) (ax : a ≠ x) (bx : b ≠ x) (dx : d ≠ x)
      (ay : a ≠ y) (byy : b ≠ y) (dy : d ≠ y)
      (ab : G.Adj a b) (ad : G.Adj a d) (bd : G.Adj b d) (k : Bool) :
      ¬ (colors a b = k ∧ colors a d = k ∧ colors b d = k) := by
    have lift {u v : Fin n} (uX : u ≠ x) (uY : u ≠ y) (uv : G.Adj u v) :
        (G.deleteEdges {s(x,y)}).Adj u v := by
      apply deleteEdges_adj.mpr
      refine ⟨uv, ?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact uX rfl
      · exact uY rfl
    rintro ⟨cab,cad,cbd⟩
    exact hcolor ⟨lift ax ay ab,lift ax ay ad,lift bx byy bd,cab,cad,cbd⟩
  obtain ⟨d,ds,dgood⟩ := ambient_pair4 G x y hxy f boundary P Q properL properR
    balanceL balanceR leaf colors symmetric old
  apply hbad
  apply (DegreeEight.triangleEdgeColorable_iff _).mpr
  refine ⟨Sym2.lift ⟨d,ds⟩, ?_⟩
  intro a b z k m
  exact dgood a b z m.xy m.xz m.yz k ⟨m.colXY,m.colXZ,m.colYZ⟩

end Pair4Cert

end Pair4CoreSource


section Pair4ExcludeSource

/- No degree-four link pivot can join two degree-eight core vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

theorem no_codegree_four_core8 {n : ℕ} (C : SimpleGraph (Fin n)) (hC : C.CliqueFree 4)
    (bad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    {x y : Fin n} (hxy : C.Adj x y) (cx : C.degree x = 8) (cy : C.degree y = 8) :
    (C.induce (C.neighborSet x)).degree ⟨y,hxy⟩ ≠ 4 := by
  intro qx
  have qy : (C.induce (C.neighborSet y)).degree ⟨x,hxy.symm⟩ = 4 :=
    (link_degree_symm C hxy).symm.trans qx
  have common := (link_degree_eq_filter C x ⟨y,hxy⟩).symm.trans qx
  have notx := core_link_not_near C bad hdel x (by omega)
  have noty := core_link_not_near C bad hdel y (by omega)
  have px : Pair4Cert.FourProfile (C.induce (C.neighborSet x)) ⟨y,hxy⟩ :=
    degree_four_profile ((C.card_neighborSet_eq_degree x).trans cx) _
      (link_triangle_free hC x) notx _ qx
  have py : Pair4Cert.FourProfile (C.induce (C.neighborSet y)) ⟨x,hxy.symm⟩ :=
    degree_four_profile ((C.card_neighborSet_eq_degree y).trans cy) _
      (link_triangle_free hC y) noty _ qy
  exact Pair4Cert.no_q4_of_profiles C hxy common px py bad (hdel _ hxy)

end DegreeEight

end Pair4ExcludeSource


section CubicWagnerFiniteSource

/- Closed finite verification for a cubic link on eight canonically labelled vertices. -/

namespace DegreeEight.CubicWagnerFinite

open Finset

def pairTable (i : Fin 6) : Fin 8 × Fin 8 :=
  ![(4,5), (4,6), (4,7), (5,6), (5,7), (6,7)] i

def pairMem (i : Fin 6) (j : Fin 8) : Bool :=
  j == (pairTable i).1 || j == (pairTable i).2

def edgeForward (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
  if i = 0 then j == 1 || j == 2 || j == 3
  else if i = 1 then pairMem 0 j
  else if i = 2 then pairMem r j
  else if i = 3 then pairMem s j
  else (List.finRange 6).any fun k =>
    (i,j) == pairTable k && m.val.testBit k.val

def adj (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
  edgeForward r s m i j || edgeForward r s m j i

def cubic (r s : Fin 6) (m : Fin 64) : Prop :=
  ∀ i : Fin 8, ((List.finRange 8).filter (adj r s m i)).length = 3

instance (r s : Fin 6) (m : Fin 64) : Decidable (cubic r s m) := by
  unfold cubic
  infer_instance

def triangleFree (r s : Fin 6) (m : Fin 64) : Prop :=
  ∀ i j k : Fin 8, ¬ (adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true)

instance (r s : Fin 6) (m : Fin 64) : Decidable (triangleFree r s m) := by
  unfold triangleFree
  infer_instance

def code (r s : Fin 6) (m : Fin 64) : ℕ := 384 * r.val + 64 * s.val + m.val

def witness : ℕ → Option (Sum (Fin 8 → Fin 8) (Fin 8 → Bool))
  | 628 => some (.inr ![false,true,true,true,false,false,false,true])
  | 684 => some (.inl ![0,2,6,5,1,4,7,3])
  | 732 => some (.inl ![0,1,5,6,2,4,7,3])
  | 1010 => some (.inl ![0,2,7,5,1,4,6,3])
  | 1066 => some (.inr ![false,true,true,true,false,false,true,false])
  | 1114 => some (.inl ![0,1,5,7,2,4,6,3])
  | 1268 => some (.inr ![false,true,true,true,false,false,false,true])
  | 1330 => some (.inl ![0,2,6,4,1,5,7,3])
  | 1494 => some (.inl ![0,1,4,6,2,5,7,3])
  | 1644 => some (.inl ![0,2,7,4,1,5,6,3])
  | 1706 => some (.inr ![false,true,true,true,false,false,true,false])
  | 1870 => some (.inl ![0,1,4,7,2,5,6,3])
  | 2012 => some (.inl ![0,1,5,6,3,4,7,2])
  | 2074 => some (.inl ![0,1,5,7,3,4,6,2])
  | 2134 => some (.inl ![0,1,4,6,3,5,7,2])
  | 2190 => some (.inl ![0,1,4,7,3,5,6,2])
  | _ => none


def validWitness (r s : Fin 6) (m : Fin 64) : Prop :=
  match witness (code r s m) with
  | none => False
  | some (.inl f) =>
    (∀ i j : Fin 8, f i = f j → i = j) ∧
    ∀ i j : Fin 8, adj r s m (f i) (f j) = true ↔ WagnerAdj i j
  | some (.inr p) => ∀ i j : Fin 8, adj r s m i j = true → p i ≠ p j

instance (r s : Fin 6) (m : Fin 64) : Decidable (validWitness r s m) := by
  unfold validWitness
  split <;> infer_instance


private theorem finRangeEight : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
private theorem finRangeSix : List.finRange 6 = [0,1,2,3,4,5] := by decide

private theorem toNat_bit (b : Bool) : (if b then (1 : ℕ) else 0) = b.toNat := by
  cases b <;> rfl

private theorem pair_beq (a b c d : Fin 8) :
    ((a,b) == (c,d)) = ((a == c) && (b == d)) := rfl


private theorem degreeAt4 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 4)).length =
      (pairMem r 4).toNat + (pairMem s 4).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private theorem degreeAt5 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 5)).length =
      (pairMem r 5).toNat + (pairMem s 5).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private theorem degreeAt6 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 6)).length =
      (pairMem r 6).toNat + (pairMem s 6).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 5).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private theorem degreeAt7 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 7)).length =
      (pairMem r 7).toNat + (pairMem s 7).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private def variableCubic (r s : Fin 6) (m : Fin 64) : Prop :=
    (pairMem r 4).toNat + (pairMem s 4).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat = 3 ∧
    (pairMem r 5).toNat + (pairMem s 5).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat = 3 ∧
    (pairMem r 6).toNat + (pairMem s 6).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 5).toNat = 3 ∧
    (pairMem r 7).toNat + (pairMem s 7).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat = 3

private instance (r s : Fin 6) (m : Fin 64) : Decidable (variableCubic r s m) := by
  unfold variableCubic
  infer_instance

private def triangleWitness : ℕ → Option (Fin 8 × Fin 8 × Fin 8)
  | 364 => some (3,6,7)
  | 370 => some (3,6,7)
  | 568 => some (5,6,7)
  | 690 => some (2,4,6)
  | 753 => some (1,4,5)
  | 888 => some (5,6,7)
  | 1004 => some (2,4,7)
  | 1129 => some (1,4,5)
  | 1324 => some (2,5,6)
  | 1446 => some (4,6,7)
  | 1509 => some (1,4,5)
  | 1650 => some (2,5,7)
  | 1766 => some (4,6,7)
  | 1891 => some (1,4,5)
  | 1964 => some (2,6,7)
  | 1970 => some (2,6,7)
  | 2033 => some (1,4,5)
  | 2089 => some (1,4,5)
  | 2149 => some (1,4,5)
  | 2211 => some (1,4,5)
  | 2253 => some (1,4,5)
  | 2259 => some (1,4,5)
  | _ => none

private def hasCheckedTriangle (r s : Fin 6) (m : Fin 64) : Prop :=
  match triangleWitness (code r s m) with
  | none => False
  | some (i,j,k) => adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true

private instance (r s : Fin 6) (m : Fin 64) : Decidable (hasCheckedTriangle r s m) := by
  unfold hasCheckedTriangle
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkModelCandidates : ∀ (r s : Fin 6) (m : Fin 64),
    variableCubic r s m → validWitness r s m ∨ hasCheckedTriangle r s m := by
  decide +kernel

theorem checkModel (r s : Fin 6) (m : Fin 64)
    (hc : cubic r s m) (ht : triangleFree r s m) : validWitness r s m := by
  have d4 := (degreeAt4 r s m).symm.trans (hc 4)
  have d5 := (degreeAt5 r s m).symm.trans (hc 5)
  have d6 := (degreeAt6 r s m).symm.trans (hc 6)
  have d7 := (degreeAt7 r s m).symm.trans (hc 7)
  rcases checkModelCandidates r s m ⟨d4,d5,d6,d7⟩ with hw | bad
  · exact hw
  · unfold hasCheckedTriangle at bad
    split at bad
    · exact bad.elim
    · exact (ht _ _ _ bad).elim

def encode (f : Fin 6 → Bool) : Fin 64 :=
  Fin.ofNat 64 ((List.finRange 6).foldl (fun acc i => acc + if f i then 2 ^ i.val else 0) 0)

theorem encode_agrees : ∀ (f : Fin 6 → Bool) (i : Fin 6),
    (encode f).val.testBit i.val = f i := by decide +kernel

theorem pair_cover : ∀ d e : Fin 8, 4 ≤ d.val → 4 ≤ e.val → d ≠ e →
    ∃ i : Fin 6, pairTable i = (d,e) ∨ pairTable i = (e,d) := by decide +kernel

theorem pair_outside : ∀ i : Fin 6, 4 ≤ (pairTable i).1.val ∧ 4 ≤ (pairTable i).2.val := by
  decide +kernel


end DegreeEight.CubicWagnerFinite

end CubicWagnerFiniteSource


section CubicWagnerSource

/- A triangle-free cubic eight-vertex graph is Wagner or bipartite. -/

namespace DegreeEight

open Finset SimpleGraph CubicWagnerFinite
open scoped Classical

private theorem canonical_chart {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hc : ∀ v : V, L.degree v = 3) :
    ∃ f : Fin 8 ≃ V,
      (∀ j, L.Adj (f 0) (f j) ↔ j = 1 ∨ j = 2 ∨ j = 3) ∧
      ∀ j, L.Adj (f 1) (f j) ↔ j = 0 ∨ pairMem 0 j = true := by
  obtain ⟨o⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hN0c : (L.neighborFinset o).card = 3 := (L.card_neighborFinset_eq_degree o).trans (hc o)
  obtain ⟨a,b,c,hab,hac,hbc,hN0⟩ := Finset.card_eq_three.mp hN0c
  have oa : L.Adj o a := (L.mem_neighborFinset o a).mp (by rw [hN0]; simp)
  have ob : L.Adj o b := (L.mem_neighborFinset o b).mp (by rw [hN0]; simp)
  have oc : L.Adj o c := (L.mem_neighborFinset o c).mp (by rw [hN0]; simp)
  have ho : o ∈ L.neighborFinset a := (L.mem_neighborFinset a o).mpr oa.symm
  have hN1c : ((L.neighborFinset a).erase o).card = 2 := by
    rw [card_erase_of_mem ho, L.card_neighborFinset_eq_degree, hc]
  obtain ⟨d,e,hde,hN1erase⟩ := card_eq_two.mp hN1c
  have hN1 : L.neighborFinset a = {o,d,e} := by rw [← insert_erase ho, hN1erase]
  have hdm : d ∈ (L.neighborFinset a).erase o := by rw [hN1erase]; simp
  have hem : e ∈ (L.neighborFinset a).erase o := by rw [hN1erase]; simp
  have hdo := (mem_erase.mp hdm).1
  have heo := (mem_erase.mp hem).1
  have ad := (L.mem_neighborFinset a d).mp (mem_erase.mp hdm).2
  have ae := (L.mem_neighborFinset a e).mp (mem_erase.mp hem).2
  have hdb : d ≠ b := fun h => triangle_false L hL oa (h ▸ ad) ob
  have hdc : d ≠ c := fun h => triangle_false L hL oa (h ▸ ad) oc
  have heb : e ≠ b := fun h => triangle_false L hL oa (h ▸ ae) ob
  have hec : e ≠ c := fun h => triangle_false L hL oa (h ▸ ae) oc
  have on : o ∉ ({a,b,c,d,e} : Finset V) := by
    simp [oa.ne,ob.ne,oc.ne,hdo.symm,heo.symm]
  have an : a ∉ ({b,c,d,e} : Finset V) := by simp [hab,hac,ad.ne,ae.ne]
  have bn : b ∉ ({c,d,e} : Finset V) := by simp [hbc,hdb.symm,heb.symm]
  have cn : c ∉ ({d,e} : Finset V) := by simp [hdc.symm,hec.symm]
  have hrest : (({o,a,b,c,d,e} : Finset V)ᶜ).card = 2 := by
    rw [card_compl, card_insert_of_notMem on, card_insert_of_notMem an,
      card_insert_of_notMem bn, card_insert_of_notMem cn, card_pair hde, hV]
  obtain ⟨f,g,hfg,hfgset⟩ := card_eq_two.mp hrest
  have fn : f ∉ ({o,a,b,c,d,e} : Finset V) := mem_compl.mp (by rw [hfgset]; simp)
  have gn : g ∉ ({o,a,b,c,d,e} : Finset V) := mem_compl.mp (by rw [hfgset]; simp)
  simp only [mem_insert,mem_singleton,not_or] at fn gn
  let label : Fin 8 → V := ![o,a,b,c,d,e,f,g]
  have hlabel : Function.Injective label := by
    have f0 : f ≠ o := fn.1
    have f1 : f ≠ a := fn.2.1
    have f2 : f ≠ b := fn.2.2.1
    have f3 : f ≠ c := fn.2.2.2.1
    have f4 : f ≠ d := fn.2.2.2.2.1
    have f5 : f ≠ e := fn.2.2.2.2.2
    have g0 : g ≠ o := gn.1
    have g1 : g ≠ a := gn.2.1
    have g2 : g ≠ b := gn.2.2.1
    have g3 : g ≠ c := gn.2.2.2.1
    have g4 : g ≠ d := gn.2.2.2.2.1
    have g5 : g ≠ e := gn.2.2.2.2.2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [label, oa.ne, oa.ne.symm, ob.ne, ob.ne.symm, oc.ne, oc.ne.symm,
        hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ad.ne, ad.ne.symm, ae.ne, ae.ne.symm,
        hdo, hdo.symm, heo, heo.symm, hdb, hdb.symm, hdc, hdc.symm, heb, heb.symm, hec, hec.symm,
        hde, hde.symm, f0, f0.symm, f1, f1.symm, f2, f2.symm, f3, f3.symm, f4, f4.symm,
        f5, f5.symm, g0, g0.symm, g1, g1.symm, g2, g2.symm, g3, g3.symm, g4, g4.symm,
        g5, g5.symm, hfg, hfg.symm]
  have hs : Function.Surjective label :=
    (Fintype.bijective_iff_injective_and_card label).mpr ⟨hlabel, by simp [hV]⟩ |>.2
  refine ⟨Equiv.ofBijective label ⟨hlabel,hs⟩, ?_, ?_⟩
  · intro j
    change L.Adj o (label j) ↔ _
    rw [← L.mem_neighborFinset, hN0]
    change label j ∈ ({label 1,label 2,label 3} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, hlabel.eq_iff]
  · intro j
    change L.Adj a (label j) ↔ _
    rw [← L.mem_neighborFinset, hN1]
    change label j ∈ ({label 0,label 4,label 5} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, hlabel.eq_iff]
    simp [pairMem, pairTable]

private theorem below_cases : ∀ i : Fin 8, i.val < 4 →
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel

private theorem pairMem_zero : ∀ k : Fin 6, pairMem k 0 = false := by decide +kernel

private theorem remaining_row (Q : SimpleGraph (Fin 8)) (hQ : Q.CliqueFree 3)
    (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
    (i : Fin 8) (hi : i = 2 ∨ i = 3) (hc : Q.degree i = 3) :
    ∃ r : Fin 6, ∀ j, Q.Adj i j ↔ j = 0 ∨ pairMem r j = true := by
  have h0i : Q.Adj 0 i := (h0 i).mpr (Or.inr hi)
  have hN0 : 0 ∈ Q.neighborFinset i := (Q.mem_neighborFinset i 0).mpr h0i.symm
  have hc2 : ((Q.neighborFinset i).erase 0).card = 2 := by
    rw [card_erase_of_mem hN0, Q.card_neighborFinset_eq_degree, hc]
  obtain ⟨d,e,hde,hN⟩ := card_eq_two.mp hc2
  have outside (j : Fin 8) (hj : j ∈ (Q.neighborFinset i).erase 0) : 4 ≤ j.val := by
    by_contra! hn
    rcases below_cases j hn with hj0 | hj1 | hj2 | hj3
    · exact (mem_erase.mp hj).1 hj0
    all_goals
      have h0j := (h0 j).mpr (by tauto)
      exact triangle_false Q hQ h0i
        ((Q.mem_neighborFinset i j).mp (mem_erase.mp hj).2) h0j
  obtain ⟨r,hr⟩ := pair_cover d e
    (outside d (by rw [hN]; simp)) (outside e (by rw [hN]; simp)) hde
  have hN' : Q.neighborFinset i = {0,d,e} := by rw [← insert_erase hN0, hN]
  refine ⟨r, fun j => ?_⟩
  rw [← Q.mem_neighborFinset, hN']
  rcases hr with hr | hr
  · simp [pairMem, hr]
  · simp [pairMem, hr, or_comm]

private theorem represented_adj (Q : SimpleGraph (Fin 8))
    (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
    (r s : Fin 6) (h1 : ∀ j, Q.Adj 1 j ↔ j = 0 ∨ pairMem 0 j = true)
    (h2 : ∀ j, Q.Adj 2 j ↔ j = 0 ∨ pairMem r j = true)
    (h3 : ∀ j, Q.Adj 3 j ↔ j = 0 ∨ pairMem s j = true) :
    ∃ m : Fin 64, ∀ i j, Q.Adj i j ↔ adj r s m i j = true := by
  let m := encode (fun k => decide (Q.Adj (pairTable k).1 (pairTable k).2))
  have hmask (k : Fin 6) : m.val.testBit k.val = true ↔
      Q.Adj (pairTable k).1 (pairTable k).2 := by
    simp [m, encode_agrees]
  have low (i j : Fin 8) (hi : i.val < 4) :
      edgeForward r s m i j = true ↔ Q.Adj i j ∧ (i = 0 ∨ j ≠ 0) := by
    rcases below_cases i hi with rfl | rfl | rfl | rfl
    · simp [edgeForward, h0, or_assoc]
    · by_cases hj : j = 0 <;> simp [edgeForward, h1, hj, pairMem_zero]
    · by_cases hj : j = 0 <;> simp [edgeForward, h2, hj, pairMem_zero]
    · by_cases hj : j = 0 <;> simp [edgeForward, h3, hj, pairMem_zero]
  have high (i j : Fin 8) (hi : 4 ≤ i.val) :
      edgeForward r s m i j = true ↔ ∃ k : Fin 6, (i,j) = pairTable k ∧ Q.Adj i j := by
    have hi0 : i ≠ 0 := fun h => by subst i; omega
    have hi1 : i ≠ 1 := fun h => by subst i; omega
    have hi2 : i ≠ 2 := fun h => by subst i; omega
    have hi3 : i ≠ 3 := fun h => by subst i; omega
    simp only [edgeForward, hi0, hi1, hi2, hi3, if_false, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨k,hk,hbit⟩
      exact ⟨k,hk,by simpa only [← hk] using (hmask k).mp hbit⟩
    · rintro ⟨k,hk,hadj⟩
      exact ⟨k,hk,(hmask k).mpr (by simpa only [← hk] using hadj)⟩
  have forward_sound (i j : Fin 8) (h : edgeForward r s m i j = true) : Q.Adj i j := by
    by_cases hi : i.val < 4
    · exact ((low i j hi).mp h).1
    · obtain ⟨_,_,h⟩ := (high i j (by omega)).mp h
      exact h
  refine ⟨m, fun i j => ?_⟩
  simp only [adj, Bool.or_eq_true]
  constructor
  · intro hij
    by_cases h0i : i = 0
    · subst i
      exact Or.inl ((low 0 j (by decide)).mpr ⟨hij, Or.inl rfl⟩)
    by_cases h0j : j = 0
    · subst j
      exact Or.inr ((low 0 i (by decide)).mpr ⟨hij.symm, Or.inl rfl⟩)
    by_cases hi : i.val < 4
    · exact Or.inl ((low i j hi).mpr ⟨hij, Or.inr h0j⟩)
    by_cases hj : j.val < 4
    · exact Or.inr ((low j i hj).mpr ⟨hij.symm, Or.inr h0i⟩)
    obtain ⟨k,hk | hk⟩ := pair_cover i j (by omega) (by omega) hij.ne
    · exact Or.inl ((high i j (by omega)).mpr ⟨k,hk.symm,hij⟩)
    · exact Or.inr ((high j i (by omega)).mpr ⟨k,hk.symm,hij.symm⟩)
  · exact fun h => h.elim (forward_sound i j) (fun hh => (forward_sound j i hh).symm)

theorem cubic_eq_wagner {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L)
    (hc : ∀ v : V, L.degree v = 3) :
    ∃ f : Fin 8 ≃ V, ∀ i j : Fin 8, L.Adj (f i) (f j) ↔ WagnerAdj i j := by
  obtain ⟨f,h0,h1⟩ := canonical_chart hV L hL hc
  let Q := L.comap f
  have hQc (i : Fin 8) : Q.degree i = 3 :=
    ((SimpleGraph.Iso.comap f L).degree_eq i).symm.trans (hc (f i))
  have hQ : Q.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact triangle_false L hL ab bc ac
  obtain ⟨r,h2⟩ := remaining_row Q hQ h0 2 (Or.inl rfl) (hQc 2)
  obtain ⟨s,h3⟩ := remaining_row Q hQ h0 3 (Or.inr rfl) (hQc 3)
  obtain ⟨m,hm⟩ := represented_adj Q h0 r s h1 h2 h3
  have hd : CubicWagnerFinite.cubic r s m := by
    intro i
    let li := (List.finRange 8).filter (CubicWagnerFinite.adj r s m i)
    have hn := (List.nodup_finRange 8).filter (CubicWagnerFinite.adj r s m i)
    have he : li.toFinset = Q.neighborFinset i := by
      ext j
      simp [li, Q.mem_neighborFinset, hm]
    change li.length = 3
    rw [← List.toFinset_card_of_nodup (show li.Nodup from hn), he, Q.card_neighborFinset_eq_degree]
    exact hQc i
  have ht : CubicWagnerFinite.triangleFree r s m := by
    intro i j k ⟨hij,hik,hjk⟩
    exact triangle_false Q hQ ((hm i j).mpr hij) ((hm j k).mpr hjk) ((hm i k).mpr hik)
  have hw := checkModel r s m hd ht
  unfold validWitness at hw
  split at hw
  · exact hw.elim
  · rename_i p hp
    let ep := Equiv.ofBijective p ⟨hw.1, Finite.surjective_of_injective hw.1⟩
    exact ⟨ep.trans f, fun i j => (hm (p i) (p j)).trans (hw.2 i j)⟩
  · rename_i p hp
    exfalso
    apply hbad
    refine ⟨p ∘ f.symm, f 0, f 0, fun x y hxy hsame => ?_⟩
    have hxy' : Q.Adj (f.symm x) (f.symm y) := by simpa [Q] using hxy
    exact (hw _ _ ((hm _ _).mp hxy') hsame).elim


end DegreeEight

end CubicWagnerSource


section DegreeEightMainSource

/- Assemble the degree-eight argument from the link classifications. -/

namespace DegreeEight

open Finset SimpleGraph
open scoped Classical

/-- A four-clique-free graph of maximum degree at most eight admits a
two-edge-coloring with no monochromatic triangle. -/
theorem triangleEdgeColorable_of_max_degree_eight {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 8) :
    OMA.TriangleEdgeColorable G := by
  by_contra hGbad
  obtain ⟨C,hCG,_,_,_,_,hCmin,hCbad,hCdel⟩ :=
    FullNeighborhood.Case53Support.core_with_two_triangles
      FullNeighborhood.Case53Support.certified_link7 G hG hGbad
  have hC4 := hG.anti hCG
  have hC8 (v : Fin n) (hv : 0 < C.degree v) : C.degree v = 8 :=
    le_antisymm ((C.degree_le_of_le hCG).trans (hdeg v)) (hCmin v hv)
  have near (v : Fin n) (hv : 0 < C.degree v) :
      ¬ NearBipartite (C.induce (C.neighborSet v)) :=
    core_link_not_near C hCbad hCdel v hv
  have hL3 (v : Fin n) (u : C.neighborSet v) :
      (C.induce (C.neighborSet v)).degree u ≤ 3 := by
    have hv := (C.degree_pos_iff_exists_adj v).mpr ⟨u.val, u.property⟩
    have hcard := (C.card_neighborSet_eq_degree v).trans (hC8 v hv)
    have hL4 := max_degree_four hcard (C.induce (C.neighborSet v))
      (link_triangle_free hC4 v) (near v hv) u
    have hu := (C.degree_pos_iff_exists_adj u.val).mpr ⟨v, u.property.symm⟩
    have hn := no_codegree_four_core8 C hC4 hCbad hCdel u.property (hC8 v hv) (hC8 u.val hu)
    exact Nat.le_of_lt_succ (lt_of_le_of_ne hL4 hn)
  let A : Finset (Fin n) := univ.filter (fun v => 0 < C.degree v)
  have Amem (v : Fin n) : v ∈ A ↔ 0 < C.degree v := by simp [A]
  have hA8 (v : Fin n) (hv : v ∈ A) : C.degree v = 8 := hC8 v ((Amem v).mp hv)
  have hclosed (v : Fin n) (_hv : v ∈ A) (u : Fin n) (hvu : C.Adj v u) : u ∈ A :=
    (Amem u).mpr ((C.degree_pos_iff_exists_adj u).mpr ⟨v, hvu.symm⟩)
  have hbound (v : Fin n) (hv : v ∈ A) :
      ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card ≤ 12 := by
    rw [← link_edges_eq_incident_triangles C v]
    exact link_edges_le_twelve C v (hA8 v hv) (hL3 v)
  have htwelve := Clique151Rank.twelve_triangles_of_closed_eight_core C A
    hCbad hCdel hA8 hclosed hbound
  have hW : LocallyWagner C := by
    intro v hv
    have hp := C.degree_pos_iff_nonempty.mpr hv
    have h12 := (link_edges_eq_incident_triangles C v).trans (htwelve v ((Amem v).mpr hp))
    have hcard := (C.card_neighborSet_eq_degree v).trans (hC8 v hp)
    obtain ⟨label, adj_iff⟩ := cubic_eq_wagner hcard (C.induce (C.neighborSet v))
      (link_triangle_free hC4 v) (near v hp)
      (link_cubic_of_twelve C v (hC8 v hp) (hL3 v) h12)
    exact ⟨⟨label,adj_iff⟩⟩
  exact hCbad (locallyWagner_triangleEdgeColorable_of_deletions hW hCdel)


end DegreeEight

end DegreeEightMainSource


theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro n G hG hdeg
  exact DegreeEight.triangleEdgeColorable_of_max_degree_eight G hG hdeg

