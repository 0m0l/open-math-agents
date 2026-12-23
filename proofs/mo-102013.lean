import OMAStatements.S_mo_102013
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

section

open OMA.S_mo_102013

local instance (C : CommRingData) : CommRing C.R :=
  @CommRing.ofMinimalAxioms C.R ⟨C.add⟩ ⟨C.mul⟩ ⟨C.neg⟩ ⟨C.zero⟩ ⟨C.one⟩
    C.add_assoc C.zero_add (fun a => (C.add_comm (C.neg a) a).trans (C.add_neg_cancel a))
    C.mul_assoc C.mul_comm C.one_mul C.left_distrib

namespace OMA.SpringerProof

private theorem add_eq (C : CommRingData) (a b : C.R) : C.add a b = a + b := rfl
private theorem mul_eq (C : CommRingData) (a b : C.R) : C.mul a b = a * b := rfl
private theorem neg_eq (C : CommRingData) (a : C.R) : C.neg a = -a := rfl
private theorem zero_eq (C : CommRingData) : C.zero = (0 : C.R) := rfl
private theorem one_eq (C : CommRingData) : C.one = (1 : C.R) := rfl

private theorem square_inverse {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    (a * a) * (b * b) = 1 := by
  calc
    (a * a) * (b * b) = (a * b) * (a * b) := by ring
    _ = 1 := by simp [h]

private theorem inverse_chart {R : Type*} [CommRing R] {x y z v : R}
    (h : x * x = y * z) (hv : y * v = 1) :
    -(y * -(x * v)) = x ∧ y * (-(x * v) * -(x * v)) = z := by
  constructor
  · linear_combination x * hv
  · calc
      y * (-(x * v) * -(x * v)) = (x * x) * (y * (v * v)) := by ring
      _ = z * ((y * y) * (v * v)) := by rw [h]; ring
      _ = z := by rw [square_inverse hv, mul_one]

private theorem inverse_parameter {R : Type*} [CommRing R] {x y v t : R}
    (hv : y * v = 1) (ht : -(y * t) = x) : t = -(x * v) := by
  linear_combination -t * hv - v * ht

private theorem distinct_lines (C : CommRingData) {a b : C.R} (hab : a ≠ b) (lam : C.R)
    (h : ∀ i : Fin 3, sl3FlagLine C a i = lam * sl3FlagLine C b i) : False := by
  have h0 := h 0
  change (1 : C.R) = lam * 1 at h0
  have h1 := h 1
  change a = lam * b at h1
  rw [mul_one] at h0
  exact hab (by simpa [← h0] using h1)

end OMA.SpringerProof

open OMA.SpringerProof

theorem OMA.solution : type_of% @OMA.S_mo_102013.main := by
  intro C
  simp only [OnNilpCone2, springerProj0, springerProj1, InBl0ChartY, InBl0ChartZ,
    InBl0ChartX, OMA.S_mo_102013.IsRegular, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro x y z
    constructor
    · change x + -x = 0
      simp
    · constructor
      · intro h
        have h00 := h 0 0
        change x * x + y * -z = 0 at h00
        linear_combination h00
      · intro h i j
        fin_cases i <;> fin_cases j <;>
          simp [mat2Mul, sl2Mat, add_eq, mul_eq, neg_eq] <;>
          first | linear_combination h | (ring; done) | linear_combination -h
  · intro y t
    constructor
    · ring
    · intro i
      fin_cases i <;>
        simp [mat2Vec, sl2Mat, add_eq, mul_eq, neg_eq] <;> ring
  · intro z s
    constructor
    · ring
    · intro i
      fin_cases i <;>
        simp [mat2Vec, sl2Mat, add_eq, mul_eq, neg_eq] <;> ring
  · intro y z s t h
    have hsq := square_inverse h
    have hyz (hz : z = y * (t * t)) : y = z * (s * s) := by
      linear_combination -(s * s) * hz - y * hsq
    refine ⟨⟨hyz, ?_⟩, ?_⟩
    · intro hy
      linear_combination -(t * t) * hy - z * hsq
    · intro hz
      refine Prod.ext ?_ (Prod.ext (hyz hz) hz.symm)
      change -(y * t) = -(z * s)
      linear_combination s * hz + (y * t) * h
  · intro y t
    simp
  · rintro x y z X Z ⟨rfl, rfl, rfl⟩
    simp <;> ring
  · intro z s
    simp
  · rintro x y z X Y ⟨rfl, rfl, rfl⟩
    simp <;> ring
  · rintro x y z Y Z ⟨rfl, rfl, h⟩
    refine ⟨?_, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩⟩
    · linear_combination -(x * x) * h
    · linear_combination -x * h
    · linear_combination -(x * Z) * h
    · linear_combination -x * h
    · linear_combination -(x * Y) * h
  · intro y t
    exact ⟨fun h => congrArg (fun p => p.2.1) h, fun h => by simp [h]⟩
  · intro z s
    exact ⟨fun h => congrArg (fun p => p.2.2) h, fun h => by simp [h]⟩
  · intro x y z v h hv
    obtain ⟨hx, hz⟩ := inverse_chart h hv
    refine ⟨Prod.ext hx (Prod.ext rfl hz), ?_⟩
    intro y' t ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨ht, rfl, _⟩ := ht
    exact ⟨rfl, inverse_parameter hv ht⟩
  · intro x y z v h hv
    have h' : x * x = z * y := h.trans (mul_comm y z)
    obtain ⟨hx, hy⟩ := inverse_chart h' hv
    refine ⟨Prod.ext hx (Prod.ext hy rfl), ?_⟩
    intro z' s hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨hs, _, rfl⟩ := hs
    exact ⟨rfl, inverse_parameter hv hs⟩
  · intro x y z v h hv
    have hy : y * (z * (v * v)) = 1 := by
      rw [← mul_assoc, ← h]
      exact square_inverse hv
    have hz : z * (y * (v * v)) = 1 := by
      rw [← mul_assoc, mul_comm z y, ← h]
      exact square_inverse hv
    refine ⟨hy, hz, ?_, (inverse_chart h hy).2.symm⟩
    calc
      -(x * (y * (v * v))) * -(x * (z * (v * v))) =
          (x * x) * ((y * (v * v)) * (z * (v * v))) := by ring
      _ = (y * (z * (v * v))) * (z * (y * (v * v))) := by rw [h]; ring
      _ = 1 := by simp [hy, hz]
  · change (0 : C.R) + 0 + 0 = 0
    simp
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Mul, sl3MinNilp, add_eq, mul_eq, zero_eq, one_eq]
  · intro a
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      simp [mat3Vec, sl3MinNilp, sl3FlagLine, add_eq, mul_eq, zero_eq, one_eq]
  · exact fun a b hab => distinct_lines C hab
  · intro h
    refine ⟨h, distinct_lines C (Ne.symm h), ?_⟩
    intro Z hZ i j
    have hij := hZ i j
    change sl3MinNilp C i j = 1 * Z i j at hij
    simpa using hij.symm
  · intro S m k g v f u hg hf hv
    have ratio (i : Fin m) : (u i * v) * f k = f i := by
      rw [hf k, hf i]
      calc
        (u i * v) * (g * u k) = (g * u i) * (u k * v) := by ring
        _ = g * u i := by rw [hv, mul_one]
    refine ⟨ratio, ?_⟩
    intro r hr i
    have he : r i * f k = (u i * v) * f k := (hr i).trans (ratio i).symm
    rw [hf k] at he
    apply hg
    calc
      g * r i = (r i * (g * u k)) * v := by
        calc
          g * r i = (g * r i) * (u k * v) := by rw [hv, mul_one]
          _ = (r i * (g * u k)) * v := by ring
      _ = ((u i * v) * (g * u k)) * v := by rw [he]
      _ = (g * (u i * v)) * (u k * v) := by ring
      _ = g * (u i * v) := by rw [hv, mul_one]

end
