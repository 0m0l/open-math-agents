import OMAStatements.S_mo_331319

namespace OMA.CyclicChambers
open OMA.S_mo_331319
open scoped Pointwise

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev K := Padic 2
abbrev R := PadicInt 2
abbrev V := Fin 2 → K

noncomputable def e₀ (a : K) : V := ![a, 0]
noncomputable def e₁ (b : K) : V := ![0, b]

lemma split_coordinates (x : V) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (x 0 / a) • e₀ a + (x 1 / b) • e₁ b = x := by
  funext i
  fin_cases i
  · change x 0 / a * a + x 1 / b * 0 = x 0
    simp [ha]
  · change x 0 / a * 0 + x 1 / b * b = x 1
    simp [hb]

noncomputable def box (a b : K) : Submodule R V :=
  Submodule.span R {e₀ a, e₁ b}

lemma mem_box {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x : V) :
    x ∈ box a b ↔ ‖x 0‖ ≤ ‖a‖ ∧ ‖x 1‖ ≤ ‖b‖ := by
  rw [box, Submodule.mem_span_pair]
  constructor
  · rintro ⟨r, s, h⟩
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    change (r : K) * a + (s : K) * 0 = x 0 at h₀
    change (r : K) * 0 + (s : K) * b = x 1 at h₁
    simp only [mul_zero, add_zero, zero_add] at h₀ h₁
    constructor
    · rw [← h₀, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) r.property
    · rw [← h₁, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) s.property
  · rintro ⟨h₀, h₁⟩
    have h₀' : ‖x 0 / a‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr ha)).2 h₀
    have h₁' : ‖x 1 / b‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hb)).2 h₁
    exact ⟨⟨_, h₀'⟩, ⟨_, h₁'⟩, split_coordinates x a b ha hb⟩

noncomputable def lat (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : Lattice 2 2 := by
  classical
  refine ⟨box a b, ⟨?_, ?_⟩⟩
  · exact ⟨{e₀ a, e₁ b}, by simp [box]⟩
  · apply top_unique
    intro x _
    let S := Submodule.span K (box a b : Set V)
    change x ∈ S
    have h₀ : e₀ a ∈ S := Submodule.subset_span (Submodule.subset_span (by simp))
    have h₁ : e₁ b ∈ S := Submodule.subset_span (Submodule.subset_span (by simp))
    rw [← split_coordinates x a b ha hb]
    exact S.add_mem (S.smul_mem _ h₀) (S.smul_mem _ h₁)

def homSetoid : Setoid (Lattice 2 2) where
  r := Homothetic
  iseqv := by
    constructor
    · intro L
      exact ⟨1, one_ne_zero, one_smul _ _⟩
    · rintro L M ⟨a, ha, h⟩
      refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
      rw [← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    · rintro L M N ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩
      exact ⟨b * a, mul_ne_zero hb ha, by rw [mul_smul, h₁, h₂]⟩

lemma hom_of_eq {L M : Lattice 2 2} (h : vertexOf L = vertexOf M) : Homothetic L M :=
  @Quotient.exact _ homSetoid L M h

lemma two_ne : (2 : K) ≠ 0 := by norm_num
lemma norm_two_lt : ‖(2 : K)‖ < 1 := Padic.norm_p_lt_one (p := 2)

noncomputable def A : Lattice 2 2 := lat 1 1 one_ne_zero one_ne_zero
noncomputable def B : Lattice 2 2 := lat 1 2 one_ne_zero two_ne

lemma mem_A (x : V) : x ∈ A.val ↔ ‖x 0‖ ≤ 1 ∧ ‖x 1‖ ≤ 1 := by
  change x ∈ box 1 1 ↔ _
  simpa only [norm_one] using mem_box one_ne_zero one_ne_zero x (a := 1) (b := 1)

lemma mem_B (x : V) : x ∈ B.val ↔ ‖x 0‖ ≤ 1 ∧ ‖x 1‖ ≤ ‖(2 : K)‖ := by
  change x ∈ box 1 2 ↔ _
  simpa only [norm_one] using mem_box one_ne_zero two_ne x (a := 1)

lemma e₀_in_B : e₀ 1 ∈ B.val := (mem_B _).2 (by
  change ‖(1 : K)‖ ≤ 1 ∧ ‖(0 : K)‖ ≤ ‖(2 : K)‖
  simp)

lemma e₁_in_A : e₁ 1 ∈ A.val := (mem_A _).2 (by
  change ‖(0 : K)‖ ≤ 1 ∧ ‖(1 : K)‖ ≤ 1
  simp)

lemma scalar_large {a : K} (h : e₀ 1 ∈ a • (A.val : Set V)) : 1 ≤ ‖a‖ := by
  obtain ⟨y, hy, he⟩ := Set.mem_smul_set.mp h
  have he₀ := congrFun he (0 : Fin 2)
  change a * y 0 = 1 at he₀
  have hh := mul_le_of_le_one_right (norm_nonneg a) ((mem_A _).1 hy).1
  rwa [← norm_mul, he₀, norm_one] at hh

lemma proper : B.val < A.val := by
  apply lt_of_le_not_ge
  · intro x hx
    obtain ⟨h₀, h₁⟩ := (mem_B x).1 hx
    exact (mem_A x).2 ⟨h₀, h₁.trans norm_two_lt.le⟩
  · intro h
    have hb := ((mem_B _).1 (h e₁_in_A)).2
    change ‖(1 : K)‖ ≤ ‖(2 : K)‖ at hb
    rw [norm_one] at hb
    exact (not_le_of_gt norm_two_lt) hb

lemma proper_scaled : (2 : K) • (A.val : Set V) ⊂ (B.val : Set V) := by
  apply lt_of_le_not_ge
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    obtain ⟨h₀, h₁⟩ := (mem_A y).1 hy
    apply (mem_B _).2
    change ‖(2 : K) * y 0‖ ≤ 1 ∧ ‖(2 : K) * y 1‖ ≤ ‖(2 : K)‖
    simp only [norm_mul]
    exact ⟨(mul_le_of_le_one_right (norm_nonneg _) h₀).trans norm_two_lt.le,
      mul_le_of_le_one_right (norm_nonneg _) h₁⟩
  · intro h
    exact (not_le_of_gt norm_two_lt) (scalar_large (h e₀_in_B))

lemma distinct : vertexOf A ≠ vertexOf B := by
  intro h
  obtain ⟨a, _, he⟩ := hom_of_eq h
  have h₂ : a • e₁ 1 ∈ B.val := by
    change a • e₁ 1 ∈ (B.val : Set V)
    rw [← he]
    exact Set.mem_smul_set.mpr ⟨_, e₁_in_A, rfl⟩
  have hu := ((mem_B _).1 h₂).2
  change ‖a * 1‖ ≤ ‖(2 : K)‖ at hu
  rw [mul_one] at hu
  have h₃ : e₀ 1 ∈ a • (A.val : Set V) := by rw [he]; exact e₀_in_B
  exact (not_le_of_gt norm_two_lt) ((scalar_large h₃).trans hu)

lemma first_chamber : IsChamber (Set.range ![vertexOf A, vertexOf B]) := by
  refine ⟨by omega, ![A, B], ?_, ?_, ?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    have hi' : i = 0 := Fin.ext (by omega)
    have hj' : j = 1 := Fin.ext (by omega)
    subst i
    subst j
    exact proper
  · exact proper_scaled
  · apply congrArg Set.range
    funext i
    fin_cases i <;> rfl

lemma swap_range : Set.range ![vertexOf B, vertexOf A] = Set.range ![vertexOf A, vertexOf B] := by
  ext v
  constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

noncomputable def forward : OrientedChamber 2 2 := ⟨_, first_chamber⟩
noncomputable def backward : OrientedChamber 2 2 :=
  ⟨![vertexOf B, vertexOf A], swap_range.symm ▸ first_chamber⟩

lemma orientations_ne : forward ≠ backward := by
  intro h
  exact distinct (congrArg (fun c : OrientedChamber 2 2 => c.val 0) h)

noncomputable def gallery : Fin (2 + 1) → OrientedChamber 2 2 :=
  ![forward, backward, forward]

lemma every_link (i : Fin 2) :
    (∀ (j : Fin 2) (hj : j.val + 1 < 2),
      (gallery i.succ).val j = (gallery i.castSucc).val ⟨j.val + 1, hj⟩) ∧
    gallery i.castSucc ≠ gallery i.succ := by
  constructor
  · intro j hj
    have hj' : j = 0 := Fin.ext (by omega)
    subst j
    fin_cases i <;> rfl
  · fin_cases i
    · exact orientations_ne
    · exact orientations_ne.symm

end OMA.CyclicChambers

open OMA.S_mo_331319 OMA.CyclicChambers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331319.main) := by
  intro h
  have hd := (h 2 2 2 (by omega) gallery (fun i _ => every_link i)).2.1
  change (chamberGraph 2 2).dist (underlyingChamber forward) (underlyingChamber forward) = 2 at hd
  simpa using hd