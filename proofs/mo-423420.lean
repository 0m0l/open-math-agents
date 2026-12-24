import OMAStatements.S_mo_423420
import Mathlib

open OMA.S_mo_423420

theorem OMA.mul_ent (g h : Heis3Z) (i j : Fin 3) :
    (g * h).1.1 i j = ∑ k, g.1.1 i k * h.1.1 k j := rfl

theorem OMA.props (g : Heis3Z) : g.1.1 0 0 = 1 ∧ g.1.1 1 1 = 1 ∧ g.1.1 2 2 = 1 ∧
    g.1.1 1 0 = 0 ∧ g.1.1 2 0 = 0 ∧ g.1.1 2 1 = 0 := g.2

def OMA.mkH (a b c : ℤ) : Heis3Z :=
  ⟨⟨!![1, a, c; 0, 1, b; 0, 0, 1], by simp [Matrix.det_fin_three]⟩,
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl⟩

theorem OMA.mkH_ent (a b c : ℤ) : (OMA.mkH a b c).1.1 = !![1, a, c; 0, 1, b; 0, 0, 1] := rfl

theorem OMA.cent (z : Heis3Z) (hz : z ∈ Subgroup.center Heis3Z) :
    z.1.1 0 1 = 0 ∧ z.1.1 1 2 = 0 := by
  rw [Subgroup.mem_center_iff] at hz
  obtain ⟨h00, h11, h22, h10, h20, h21⟩ := OMA.props z
  have h1 := congrArg (fun g : Heis3Z => g.1.1 0 2) (hz (OMA.mkH 1 0 0))
  have h2 := congrArg (fun g : Heis3Z => g.1.1 0 2) (hz (OMA.mkH 0 1 0))
  simp only [OMA.mul_ent, Fin.sum_univ_three, OMA.mkH_ent] at h1 h2
  simp [h00, h11, h22, h10, h20, h21] at h1 h2
  constructor <;> linarith

theorem OMA.ext_of (z w : Heis3Z) (h1 : z.1.1 0 1 = w.1.1 0 1) (h2 : z.1.1 1 2 = w.1.1 1 2)
    (h3 : z.1.1 0 2 = w.1.1 0 2) : z = w := by
  obtain ⟨a00, a11, a22, a10, a20, a21⟩ := OMA.props z
  obtain ⟨b00, b11, b22, b10, b20, b21⟩ := OMA.props w
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all

theorem OMA.zc_mem (k : ℤ) : OMA.mkH 0 0 k ∈ Subgroup.center Heis3Z := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨a00, a11, a22, a10, a20, a21⟩ := OMA.props g
  apply OMA.ext_of <;> simp only [OMA.mul_ent, Fin.sum_univ_three, OMA.mkH_ent] <;>
    simp [a00, a11, a22, a10, a20, a21] <;> ring

def OMA.phi : Subgroup.center Heis3Z →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (z.1.1.1 0 2)
  map_one' := rfl
  map_mul' z w := by
    obtain ⟨a00, a11, a22, a10, a20, a21⟩ := OMA.props z.1
    obtain ⟨b00, b11, b22, b10, b20, b21⟩ := OMA.props w.1
    obtain ⟨c1, c2⟩ := OMA.cent z.1 z.2
    rw [← ofAdd_add]
    congr 1
    show (z.1 * w.1).1.1 0 2 = _
    simp only [OMA.mul_ent, Fin.sum_univ_three]
    simp [a00, b22, c1]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_423420.main := by
  refine ⟨MulEquiv.ofBijective OMA.phi ⟨?_, ?_⟩⟩
  · intro z w h
    have h' : z.1.1.1 0 2 = w.1.1.1 0 2 := Multiplicative.ofAdd.injective h
    obtain ⟨c1, c2⟩ := OMA.cent z.1 z.2
    obtain ⟨d1, d2⟩ := OMA.cent w.1 w.2
    apply Subtype.ext
    apply OMA.ext_of
    · rw [c1, d1]
    · rw [c2, d2]
    · exact h'
  · intro k
    exact ⟨⟨OMA.mkH 0 0 (Multiplicative.toAdd k), OMA.zc_mem _⟩, rfl⟩
