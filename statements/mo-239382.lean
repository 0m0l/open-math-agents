import Mathlib

/-!
# Polynomial-time isomorphism testing for finite projective planes

Mohammad Al-Turkistany asks whether finite projective plane isomorphism has
a polynomial-time algorithm. Miller's bound is historical context for the
question. The points and lines here carry separate labels, so a relabeling
consists of a bijection of points and a bijection of lines.

Each input contains two incidence tables. Unary, terminated dimensions
precede the row-major incidence bits, so both tables can be read
unambiguously. One deterministic machine must work for all finite planes.
Its time bound is measured in the length of the encoded input.

Source: https://mathoverflow.net/questions/239382
Credit: @i-qedaudit
-/

namespace OMA.S_mo_239382

structure IncidenceTable where
  pointCount : ℕ
  lineCount : ℕ
  entry : Fin pointCount → Fin lineCount → Bool

def IsPlane (A : IncidenceTable) : Prop :=
  Nonempty (@Configuration.ProjectivePlane (Fin A.pointCount) (Fin A.lineCount)
    ⟨fun l p => A.entry p l = true⟩)

def Isomorphic (A B : IncidenceTable) : Prop :=
  ∃ points : Fin A.pointCount ≃ Fin B.pointCount,
    ∃ lines : Fin A.lineCount ≃ Fin B.lineCount,
      ∀ p l, A.entry p l = B.entry (points p) (lines l)

def encode (A : IncidenceTable) : List Bool :=
  List.replicate A.pointCount true ++ [false] ++
  List.replicate A.lineCount true ++ [false] ++
  (List.ofFn fun p => List.ofFn (A.entry p)).flatten

/-- Does a deterministic polynomial-time machine decide which pairs of finite
projective planes are isomorphic? Correct answers are required on the promised
inputs. Each work stack has a finite alphabet. -/
theorem main :
    ∃ test : List Bool → Bool,
      ∃ M : Turing.TM2ComputableInPolyTime (fun w : List Bool => w)
          (fun b : Bool => [b]) test,
        (∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
        ∀ A B : IncidenceTable, IsPlane A → IsPlane B →
          (test (encode A ++ encode B) = true ↔ Isomorphic A B) := by
  sorry

end OMA.S_mo_239382
