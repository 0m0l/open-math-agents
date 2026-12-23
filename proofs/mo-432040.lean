import OMAStatements.S_mo_432040

namespace OMA.P_mo_432040

open OMA.S_mo_432040
open MvPolynomial

private noncomputable def assemble {n : ℕ} (t : ℂ) (z : Fin n → ℂ) : Vec n
  | none => t
  | some (i, j) => z i * z j

private noncomputable def vertex (n : ℕ) : Vec n := assemble 1 0

private theorem vertex_ne_zero (n : ℕ) : vertex n ≠ 0 := by
  intro h
  have h0 := congrFun h none
  simp [vertex, assemble] at h0

private def cone (n k : ℕ) : Set (Vec n) :=
  {x | (∀ i j, x (some (i, j)) = x (some (j, i))) ∧
    (∀ i j a b, x (some (i, a)) * x (some (j, b)) =
      x (some (i, b)) * x (some (j, a))) ∧
    ∀ i j : Fin n, k ≤ (i : ℕ) ∨ k ≤ (j : ℕ) → x (some (i, j)) = 0}

private theorem assemble_mem {n k : ℕ} (t : ℂ) (z : Fin n → ℂ)
    (hz : ∀ i : Fin n, k ≤ (i : ℕ) → z i = 0) : assemble t z ∈ cone n k := by
  refine ⟨fun i j => mul_comm _ _, fun i j a b => ?_, ?_⟩
  · simp only [assemble]
    ring
  · intro i j hij
    rcases hij with hi | hj
    · simp [assemble, hz i hi]
    · simp [assemble, hz j hj]

private theorem cone_factor {n k : ℕ} {x : Vec n} (hx : x ∈ cone n k) :
    ∃ z : Fin n → ℂ, (∀ i j, x (some (i, j)) = z i * z j) ∧
      ∀ i : Fin n, k ≤ (i : ℕ) → z i = 0 := by
  rcases hx with ⟨hs, hm, hc⟩
  by_cases h : ∃ i, x (some (i, i)) ≠ 0
  · obtain ⟨p, hp⟩ := h
    obtain ⟨s, hsquare⟩ := IsAlgClosed.exists_eq_mul_self (x (some (p, p)))
    have hs0 : s ≠ 0 := by
      intro he
      exact hp (by simp [hsquare, he])
    refine ⟨fun i => x (some (i, p)) / s, ?_, ?_⟩
    · intro i j
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hs0 hs0), ← hsquare]
      simpa only [hs p j] using hm i p j p
    · intro i hi
      simp [hc i p (Or.inl hi)]
  · push Not at h
    refine ⟨0, fun i j => ?_, fun _ _ => rfl⟩
    have hprod := hm i j i j
    rw [h i, zero_mul, hs j i] at hprod
    simpa using (mul_eq_zero.mp hprod.symm).elim id id

private theorem cone_closed (n k : ℕ) : ProjectiveClosed (cone n k) := by
  let F : Set (MvPolynomial (Coord n) ℂ) := {f |
    (∃ i j : Fin n, f = X (some (i, j)) - X (some (j, i))) ∨
    (∃ i j a b : Fin n, f = X (some (i, a)) * X (some (j, b)) -
      X (some (i, b)) * X (some (j, a))) ∨
    ∃ i j : Fin n, (k ≤ (i : ℕ) ∨ k ≤ (j : ℕ)) ∧ f = X (some (i, j))}
  refine ⟨F, ?_, ?_⟩
  · intro f hf
    rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, a, b, rfl⟩ | ⟨i, j, _, rfl⟩
    · exact ⟨1, (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)⟩
    · exact ⟨2, ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
    · exact ⟨1, isHomogeneous_X ℂ _⟩
  · ext x
    constructor
    · intro hx f hf
      obtain ⟨hs, hm, hc⟩ := hx
      rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, a, b, rfl⟩ | ⟨i, j, hij, rfl⟩
      · simpa only [map_sub, eval_X] using sub_eq_zero.mpr (hs i j)
      · simpa only [map_sub, map_mul, eval_X] using sub_eq_zero.mpr (hm i j a b)
      · simpa using hc i j hij
    · intro hx
      refine ⟨fun i j => ?_, fun i j a b => ?_, fun i j hij => ?_⟩
      · exact sub_eq_zero.mp (by simpa only [map_sub, eval_X] using hx _ (Or.inl ⟨i, j, rfl⟩))
      · exact sub_eq_zero.mp (by
          simpa only [map_sub, map_mul, eval_X] using hx _ (Or.inr (Or.inl ⟨i, j, a, b, rfl⟩)))
      · simpa using hx _ (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))

private noncomputable def paramPoly (n k : ℕ) :
    Coord n → MvPolynomial (Option (Fin n)) ℂ
  | none => X none
  | some (i, j) => (if (i : ℕ) < k then X (some i) else 0) *
      (if (j : ℕ) < k then X (some j) else 0)

private theorem eval_paramPoly (n k : ℕ) (w : Option (Fin n) → ℂ) :
    (fun j => eval w (paramPoly n k j)) =
      assemble (w none) (fun i => if (i : ℕ) < k then w (some i) else 0) := by
  funext j
  rcases j with _ | ⟨i, j⟩
  · simp [paramPoly, assemble]
  · by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;>
      simp [paramPoly, assemble, hi, hj]

private theorem cone_range (n k : ℕ) :
    cone n k = Set.range (fun w : Option (Fin n) → ℂ => fun j => eval w (paramPoly n k j)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hz0⟩ := cone_factor hx
    refine ⟨fun j => j.elim (x none) z, ?_⟩
    dsimp only
    rw [eval_paramPoly]
    have hclip (i : Fin n) : (if (i : ℕ) < k then z i else 0) = z i := by
      by_cases hi : (i : ℕ) < k
      · simp [hi]
      · simp [hi, hz0 i (Nat.le_of_not_gt hi)]
    funext j
    rcases j with _ | ⟨i, j⟩
    · rfl
    · simpa only [assemble, Option.elim_some, hclip] using (hz i j).symm
  · rintro ⟨w, rfl⟩
    dsimp only
    rw [eval_paramPoly]
    apply assemble_mem
    intro i hi
    simp [Nat.not_lt_of_ge hi]

private theorem eval_substitution {ι κ : Type} (P : ι → MvPolynomial κ ℂ)
    (w : κ → ℂ) (f : MvPolynomial ι ℂ) :
    eval w (aeval P f) = eval (fun j => eval w (P j)) f := by
  change eval w (eval₂ C P f) = _
  exact (eval_assoc P w f).symm

private theorem range_cover {n : ℕ} {ι : Type} (P : Coord n → MvPolynomial ι ℂ)
    {A B : Set (Vec n)} (hA : ProjectiveClosed A) (hB : ProjectiveClosed B) :
    Set.range (fun w : ι → ℂ => fun j => eval w (P j)) ⊆ A ∪ B →
      Set.range (fun w : ι → ℂ => fun j => eval w (P j)) ⊆ A ∨
        Set.range (fun w : ι → ℂ => fun j => eval w (P j)) ⊆ B := by
  classical
  rintro hcover
  obtain ⟨FA, _, rfl⟩ := hA
  obtain ⟨FB, _, rfl⟩ := hB
  by_contra! h
  obtain ⟨_, ⟨wA, rfl⟩, hA⟩ := Set.not_subset.mp h.1
  obtain ⟨_, ⟨wB, rfl⟩, hB⟩ := Set.not_subset.mp h.2
  simp only [Set.mem_ofPred_eq, not_forall, Classical.not_imp] at hA hB
  obtain ⟨f, hf, hfa⟩ := hA
  obtain ⟨g, hg, hgb⟩ := hB
  have hprod : aeval P f * aeval P g = 0 := by
    apply MvPolynomial.funext
    intro w
    simp only [map_mul, map_zero, eval_substitution]
    rcases hcover ⟨w, rfl⟩ with hw | hw
    · rw [hw f hf, zero_mul]
    · rw [hw g hg, mul_zero]
  rcases mul_eq_zero.mp hprod with he | he
  · apply hfa
    rw [← eval_substitution, he, map_zero]
  · apply hgb
    rw [← eval_substitution, he, map_zero]

private theorem cone_variety (n k : ℕ) : ProjectiveVariety (cone n k) := by
  refine ⟨cone_closed n k, ⟨vertex n, assemble_mem 1 0 (fun _ _ => rfl), vertex_ne_zero n⟩, ?_⟩
  rw [cone_range]
  intro A B hA hB
  exact range_cover (paramPoly n k) hA hB

private theorem cone_at_zero (n : ℕ) : cone n 0 = point (vertex n) := by
  ext x
  constructor
  · intro hx
    refine ⟨x none, ?_⟩
    funext j
    rcases j with _ | ⟨i, j⟩
    · simp [vertex, assemble]
    · simp [vertex, assemble, hx.2.2 i j (Or.inl (Nat.zero_le _))]
  · rintro ⟨a, rfl⟩
    have he : (fun j => a * vertex n j) = assemble a 0 := by
      funext j
      rcases j with _ | ⟨i, j⟩ <;> simp [vertex, assemble]
    rw [he]
    exact assemble_mem a 0 (fun _ _ => rfl)

private theorem cone_strictMono (n : ℕ) : StrictMono (fun i : Fin (n + 1) => cone n i) := by
  classical
  intro k l hkl
  change (k : ℕ) < (l : ℕ) at hkl
  have hkn : (k : ℕ) < n := by omega
  let p : Fin n := ⟨k, hkn⟩
  let z : Fin n → ℂ := fun i => if i = p then 1 else 0
  apply lt_of_le_not_ge
  · intro x hx
    exact ⟨hx.1, hx.2.1, fun i j h => hx.2.2 i j
      (h.imp (hkl.le.trans ·) (hkl.le.trans ·))⟩
  · intro hsub
    have hp : assemble 0 z ∈ cone n l := by
      apply assemble_mem
      intro i hi
      have hne : i ≠ p := by
        rintro rfl
        exact (Nat.not_le_of_gt hkl) hi
      simp [z, hne]
    have hz := (hsub hp).2.2 p p (Or.inl (Nat.le_refl _))
    simp [assemble, z] at hz

private theorem vertex_codim (n : ℕ) :
    codimAtLeast n (point (vertex n)) (cone n n) := by
  exact ⟨fun i => cone n i, cone_strictMono n, fun i => cone_variety n i, cone_at_zero n, rfl⟩

private theorem span_nonzero {n : ℕ} {u v : Vec n}
    (hind : ∃ j, minors u v j ≠ 0) {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (fun j => a * u j + b * v j) ≠ 0 := by
  obtain ⟨⟨i, j⟩, hd⟩ := hind
  intro he
  have hi : a * u i + b * v i = 0 := congrFun he i
  have hj : a * u j + b * v j = 0 := congrFun he j
  have ha : a * minors u v (i, j) = 0 := by
    unfold minors
    dsimp
    linear_combination v j * hi - v i * hj
  have hb : b * minors u v (i, j) = 0 := by
    unfold minors
    dsimp
    linear_combination u i * hj - u j * hi
  rcases hab with h | h
  · exact h ((mul_eq_zero.mp ha).resolve_right hd)
  · exact h ((mul_eq_zero.mp hb).resolve_right hd)

private theorem all_lines_meet {n k : ℕ} {u v : Vec n}
    (hind : ∃ j, minors u v j ≠ 0) (hL : spanPair u v ⊆ cone n k) :
    ∃ x ∈ spanPair u v ∩ point (vertex n), x ≠ 0 := by
  have hu : u ∈ cone n k := hL ⟨1, 0, by funext j; simp⟩
  have hv : v ∈ cone n k := hL ⟨0, 1, by funext j; simp⟩
  obtain ⟨U, hU, _⟩ := cone_factor hu
  obtain ⟨V, hV, _⟩ := cone_factor hv
  have hsum : (fun j => 1 * u j + 1 * v j) ∈ cone n k := hL ⟨1, 1, rfl⟩
  have hwedge (i j : Fin n) : U i * V j - V i * U j = 0 := by
    have hm := hsum.2.1 i j i j
    simp only [one_mul, hU, hV] at hm
    have hsq : (U i * V j - V i * U j) ^ 2 = 0 := by
      linear_combination hm
    rw [pow_two] at hsq
    exact (mul_eq_zero.mp hsq).elim id id
  suffices h : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ j l, a * u (some (j, l)) + b * v (some (j, l)) = 0 by
    obtain ⟨a, b, hab, hz⟩ := h
    let x : Vec n := fun j => a * u j + b * v j
    refine ⟨x, ⟨⟨a, b, rfl⟩, x none, ?_⟩, span_nonzero hind hab⟩
    funext j
    rcases j with _ | ⟨i, j⟩
    · simp [vertex, assemble]
    · simpa [x, vertex, assemble] using hz i j
  by_cases h : ∃ i, U i ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨-(V i * V i), U i * U i, Or.inr (mul_ne_zero hi hi), ?_⟩
    intro j l
    rw [hU, hV]
    linear_combination (U i * V l) * hwedge i j + (V i * U j) * hwedge i l
  · push Not at h
    exact ⟨1, 0, Or.inl one_ne_zero, fun j l => by simp [hU, h j]⟩

private theorem no_missing (n : ℕ) :
    cyclesMissing (cone n n) (point (vertex n)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨L, u, v, hind, rfl⟩ ⟨⟨hL, _⟩, hmiss⟩
  obtain ⟨x, hx, hx0⟩ := all_lines_meet hind hL
  exact hx0 (hmiss hx)

private theorem degree_one_nonempty {n : ℕ} (hn : 0 < n) :
    (cyclesOutside (cone n n) (point (vertex n))).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let z : Fin n → ℂ := fun j => if j = i then 1 else 0
  let v : Vec n := assemble 0 z
  have hind : ∃ j, minors (vertex n) v j ≠ 0 := by
    refine ⟨(none, some (i, i)), ?_⟩
    simp [minors, vertex, v, assemble, z]
  refine ⟨lineOf (vertex n) v hind, ?_, ?_⟩
  · rintro x ⟨a, b, rfl⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self b
    have he : (fun j => a * vertex n j + b * v j) = assemble a (fun j => s * z j) := by
      funext j
      rcases j with _ | ⟨j, l⟩
      · simp [vertex, v, assemble]
      · simp only [vertex, v, assemble, Pi.zero_apply, mul_zero, zero_add, hs]
        ring
    rw [he]
    exact assemble_mem a _ (fun j hj => (Nat.not_le_of_gt j.isLt hj).elim)
  · intro h
    have hv : v ∈ spanPair (vertex n) v := ⟨0, 1, by funext j; simp⟩
    obtain ⟨a, ha⟩ := h hv
    have he := congrFun ha (some (i, i))
    simp [v, vertex, assemble, z] at he

private theorem empty_chowClosed (n : ℕ) : ChowClosed (∅ : Set (ChowLine n)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    have he : f = 1 := hf
    exact ⟨0, he ▸ isHomogeneous_one _ ℂ⟩
  · intro u v h
    simp

end OMA.P_mo_432040

open OMA.S_mo_432040 OMA.P_mo_432040 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432040.main) := by
  rintro ⟨B, h⟩
  let n := B + 1
  have hd := h n (cone n n) (vertex n) (vertex_ne_zero n) (vertex_codim n)
  have hempty := hd ∅ (empty_chowClosed n) (by rw [no_missing])
  obtain ⟨L, hL⟩ := degree_one_nonempty (n := n) (by omega)
  exact hempty hL
