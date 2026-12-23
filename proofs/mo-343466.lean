import OMAStatements.S_mo_343466

open OMA.S_mo_343466

namespace OMA.P_mo_343466

lemma dim_eq (a L : ℝ) :
    (Module.finrank ℚ (WeightSlice a L) : ℤ) = sliceDimension a L := by
  classical
  let T := {n : ℕ // (n : ℝ) + a = L}
  letI : Subsingleton T := ⟨fun x y => by
    apply Subtype.ext
    have h : (x.val : ℝ) = (y.val : ℝ) := by
      have hx := x.property
      have hy := y.property
      linarith
    exact_mod_cast h⟩
  letI : Fintype T := Fintype.ofFinite T
  change (Module.finrank ℚ (T → ℚ) : ℤ) = _
  rw [Module.finrank_fintype_fun_eq_card]
  unfold sliceDimension
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hc : Fintype.card T = 1 := Fintype.card_eq_one_iff.mpr
      ⟨⟨n, hn⟩, fun y => Subsingleton.elim _ _⟩
    simp [hc]
  · letI : IsEmpty T := ⟨fun x => h ⟨x.val, x.property⟩⟩
    simp

lemma weights (L : ℝ) (hL : L ≠ 1) :
    (∃ n : ℕ, (n : ℝ) + 1 = L) ↔ (∃ n : ℕ, (n : ℝ) + 2 = L) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exfalso; apply hL; simpa using hn.symm
    | succ n =>
      use n
      push_cast at hn
      linarith
  · rintro ⟨n, hn⟩
    use n + 1
    push_cast
    linarith

lemma series_two (s : ℂ) : series 2 s = Complex.exp (-s) := by
  classical
  unfold series
  rw [tsum_eq_single (1 : ℝ)]
  · have h1 : ∃ n : ℕ, (n : ℝ) + 1 = (1 : ℝ) := ⟨0, by norm_num⟩
    have h2 : ¬ ∃ n : ℕ, (n : ℝ) + 2 = (1 : ℝ) := by
      rintro ⟨n, hn⟩
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    simp [sliceDimension, h1, h2]
  · intro L hL
    simp [sliceDimension, weights L hL]

end OMA.P_mo_343466

open OMA.P_mo_343466

theorem OMA.solution : type_of% @OMA.S_mo_343466.main := by
  classical
  refine ⟨dim_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL x hx
    obtain ⟨he, ho⟩ := hx
    constructor
    · intro n hn
      have := he n hn
      linarith
    · intro n hn
      have := ho n hn
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  · intro L hL x hx
    obtain ⟨he, ho⟩ := hx
    constructor
    · intro n hn
      have := he n hn
      linarith
    · intro n hn
      have := ho n hn
      linarith
  · intro L hL j
    obtain ⟨N, hN⟩ := exists_nat_ge (L-j)
    apply (Set.finite_Iic N).subset
    intro n hn
    change (n : ℝ) + j ≤ L at hn
    change n ≤ N
    exact_mod_cast (show (n : ℝ) ≤ (N : ℝ) by linarith)
  · intro x
    let N := (x.1.support ∪ x.2.support).sup id
    have he : ∀ n ∈ x.1.support, n ≤ N := by
      intro n hn
      exact Finset.le_sup (f := id) (Finset.mem_union_left _ hn)
    have ho : ∀ n ∈ x.2.support, n ≤ N := by
      intro n hn
      exact Finset.le_sup (f := id) (Finset.mem_union_right _ hn)
    refine ⟨(N : ℝ) + 2, by positivity, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro n hn
      have h : (n : ℝ) ≤ N := by exact_mod_cast he n hn
      linarith
    · intro n hn
      have h : (n : ℝ) ≤ N := by exact_mod_cast ho n hn
      linarith
    · intro n hn
      have h : (n : ℝ) ≤ N := by exact_mod_cast he n hn
      linarith
    · intro n hn
      have h : (n : ℝ) ≤ N := by exact_mod_cast ho n hn
      linarith
  · refine ⟨fun _ => 0, fun s => Complex.exp (-s), ?_, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · intro s
      exact ⟨by simp [series], series_two s⟩
    · simp
