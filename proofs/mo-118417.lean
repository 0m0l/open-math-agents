import OMAStatements.S_mo_118417
import Mathlib

abbrev M4 := Matrix (Fin 4) (Fin 4) (ZMod 2)

def flat (A : M4) : List (ZMod 2) :=
  [A 0 0, A 0 1, A 0 2, A 0 3, A 1 0, A 1 1, A 1 2, A 1 3,
   A 2 0, A 2 1, A 2 2, A 2 3, A 3 0, A 3 1, A 3 2, A 3 3]

theorem flat_inj {A B : M4} (h : flat A = flat B) : A = B := by
  simp only [flat, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

instance (priority := high) instDecEqM4 : DecidableEq M4 := fun A B =>
  if h : flat A = flat B then isTrue (flat_inj h)
  else isFalse (fun e => h (by rw [e]))

def S0 : Finset M4 := ({!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 1; 1, 1, 1, 0], !![0, 1, 0, 0; 1, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0], !![0, 1, 0, 1; 1, 0, 0, 0; 0, 0, 0, 1; 1, 0, 1, 0], !![0, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, 1; 0, 0, 1, 0], !![0, 1, 1, 1; 1, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0]} : Finset M4)
def Tset : Finset (Finset M4) := {({!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 1; 1, 1, 1, 0], !![0, 1, 0, 0; 1, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0], !![0, 1, 0, 1; 1, 0, 0, 0; 0, 0, 0, 1; 1, 0, 1, 0], !![0, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, 1; 0, 0, 1, 0], !![0, 1, 1, 1; 1, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 1; 0, 1, 1, 0], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0], !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0], !![0, 1, 0, 1; 1, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 0], !![0, 1, 1, 0; 1, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0], !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 1; 1, 0, 1, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0], !![0, 1, 0, 0; 1, 0, 0, 1; 0, 0, 0, 1; 0, 1, 1, 0], !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 1, 1, 0; 1, 0, 0, 0; 1, 0, 0, 1; 0, 0, 1, 0], !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 1; 0, 1, 1, 0], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 1; 1, 1, 1, 0], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0], !![0, 1, 0, 1; 1, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0], !![0, 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], !![0, 1, 1, 1; 1, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0], !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 1, 1; 0, 0, 1, 0; 1, 1, 0, 1; 1, 0, 1, 0], !![0, 1, 0, 0; 1, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0], !![0, 1, 0, 1; 1, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 0], !![0, 1, 1, 0; 1, 0, 0, 0; 1, 0, 0, 1; 0, 0, 1, 0], !![0, 1, 1, 1; 1, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0], !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0], !![0, 0, 1, 1; 0, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0], !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0], !![0, 1, 0, 1; 1, 0, 0, 0; 0, 0, 0, 1; 1, 0, 1, 0], !![0, 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 1; 1, 1, 1, 0], !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 1, 1; 0, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0], !![0, 1, 0, 0; 1, 0, 0, 1; 0, 0, 0, 1; 0, 1, 1, 0], !![0, 1, 0, 1; 1, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0], !![0, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, 1; 0, 0, 1, 0], !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 1; 1, 0, 1, 0]} : Finset M4), ({!![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 1; 1, 1, 1, 0], !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0], !![0, 0, 1, 1; 0, 0, 1, 0; 1, 1, 0, 1; 1, 0, 1, 0], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0], !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 1, 1, 0; 1, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0], !![0, 1, 1, 1; 1, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0]} : Finset M4)}
def Wlist : List M4 := [!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 1, 0, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 1, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 1, 1, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 1, 1, 1]]

def mulf (A B : M4) : M4 :=
  Matrix.of fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

theorem mulf_eq (A B : M4) : mulf A B = A * B := by
  ext i j
  simp [mulf, Matrix.mul_apply, Fin.sum_univ_four]

def D4 (M : M4) : ZMod 2 :=
  (M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0)

theorem detD (M : M4) : M.det = D4 M := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, D4, CharTwo.sub_eq_add, CharTwo.neg_eq]
  ring


def actM (M : M4) (S : Finset M4) : Finset M4 := S.image (fun A => mulf (mulf M A) M.transpose)

theorem actM_mul (M N : M4) (S : Finset M4) : actM (M * N) S = actM M (actM N S) := by
  simp [actM, mulf_eq, Finset.image_image, Function.comp_def, Matrix.transpose_mul, Matrix.mul_assoc]

theorem actM_one (S : Finset M4) : actM 1 S = S := by simp [actM, mulf_eq]

theorem Tcard : Tset.card = 8 := by decide +kernel

theorem trans_ok : ∀ i j : Fin 4, i ≠ j → ∀ c : ZMod 2,
    Tset.image (actM (Matrix.transvection i j c)) ⊆ Tset := by decide +kernel

abbrev GG := Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)

instance : MulAction GG (Finset M4) where
  smul g S := actM g.1 S
  one_smul S := by
    show actM (1 : GG).1 S = S
    simp [actM_one]
  mul_smul g h S := by
    show actM (g * h).1 S = actM g.1 (actM h.1 S)
    rw [Matrix.SpecialLinearGroup.coe_mul, actM_mul]

theorem smul_def (g : GG) (S : Finset M4) : g • S = actM g.1 S := rfl

def PP (g : GG) : Prop := ∀ T ∈ Tset, actM g.1 T ∈ Tset

theorem PP_mul (g h : GG) (hg : PP g) (hh : PP h) : PP (g * h) := by
  intro T hT
  rw [Matrix.SpecialLinearGroup.coe_mul, actM_mul]
  exact hg _ (hh T hT)

theorem PP_one : PP 1 := by
  intro T hT
  rw [Matrix.SpecialLinearGroup.coe_one, actM_one]
  exact hT

theorem PP_list (L : List (Matrix.TransvectionStruct (Fin 4) (ZMod 2)))
    : PP (L.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod := by
  induction L with
  | nil => simpa using PP_one
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons]
    refine PP_mul _ _ ?_ ih
    intro T hT
    rw [Matrix.TransvectionStruct.toSpecialLinearGroup_coe]
    exact trans_ok t.i t.j t.hij t.c (Finset.mem_image_of_mem _ hT)

theorem PP_all (g : GG) : PP g := by
  obtain ⟨L, L2, D, hD, rfl⟩ :=
    Matrix.SpecialLinearGroup.exists_list_transvec_mul_diagonal_mul_list_transvec g
  have h1 : (⟨Matrix.diagonal D, hD⟩ : GG) = (1 : GG) := by
    apply Subtype.ext
    have hne : ∀ i, D i ≠ 0 := by
      intro i
      have := hD
      rw [Matrix.det_diagonal] at this
      exact (Finset.prod_ne_zero_iff.mp (by rw [this]; exact one_ne_zero)) i (Finset.mem_univ i)
    have : D = fun _ => 1 := by
      funext i
      have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact key _ (hne i)
    subst this
    exact Matrix.diagonal_one
  rw [h1]
  rw [mul_one]
  exact PP_mul _ _ (PP_list L) (PP_list L2)

theorem Wd4eq : Wlist.map D4 = List.replicate 8 1 := by decide +kernel

theorem Wdet4 : ∀ M ∈ Wlist, D4 M = 1 := by
  intro M hM
  have h : D4 M ∈ Wlist.map D4 := List.mem_map_of_mem hM
  rw [Wd4eq] at h
  simpa using h

theorem Wdet : ∀ M ∈ Wlist, M.det = 1 := by
  intro M hM
  rw [detD]
  exact Wdet4 M hM

theorem Wcov : Tset ⊆ Wlist.toFinset.image (fun M => actM M S0) := by decide +kernel

theorem Wok : ∀ S ∈ Tset, ∃ M ∈ Wlist, M.det = 1 ∧ actM M S0 = S := by
  intro S hS
  obtain ⟨M, hM, h⟩ := Finset.mem_image.mp (Wcov hS)
  exact ⟨M, List.mem_toFinset.mp hM, Wdet M (List.mem_toFinset.mp hM), h⟩

theorem S0mem : S0 ∈ Tset := by decide +kernel

theorem orbit_eq : MulAction.orbit GG S0 = (Tset : Set (Finset M4)) := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact PP_all g S0 S0mem
  · intro hT
    obtain ⟨M, -, hdet, hM⟩ := Wok T hT
    refine ⟨⟨M, hdet⟩, ?_⟩
    exact hM

theorem OMA.solution : type_of% @OMA.S_mo_118417.main := by
  refine ⟨MulAction.stabilizer GG S0, ?_⟩
  rw [MulAction.index_stabilizer, orbit_eq]
  simp [Tcard]
