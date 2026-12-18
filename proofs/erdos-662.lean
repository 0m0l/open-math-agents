import OMAStatements.S_erdos_662
namespace D8Pairs
open scoped BigOperators

noncomputable def chain {n : ℕ} (i : Fin n) : ℂ := ((i.val : ℝ) : ℂ)

lemma chain_dist {n : ℕ} (i j : Fin n) :
    dist (chain i) (chain j) = |(i.val:ℝ)-(j.val:ℝ)| := by
  exact (Complex.isometry_ofReal.dist_eq _ _).trans (Real.dist_eq _ _)

lemma chain_separated {n : ℕ} : ∀ i j : Fin n,i ≠ j → 1 ≤ dist (chain i) (chain j) := by
  intro i j hij
  have hv : i.val ≠ j.val := by intro h;exact hij (Fin.ext h)
  rw [chain_dist]
  rcases lt_or_gt_of_ne hv with hi | hj
  · have hh : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma chain_adjacent {n : ℕ} (i j : Fin n) (h : j.val=i.val+1) :
    dist (chain i) (chain j) = 1 := by
  have he : (i.val:ℝ)-(j.val:ℝ) = -1 := by
    rw [h,Nat.cast_add,Nat.cast_one]
    ring
  rw [chain_dist,he]
  norm_num

lemma no_uniform_bound (f : ℝ → ℕ) : ¬
    (∀ t : ℝ,∃ N : ℕ,∀ n : ℕ,N ≤ n → ∀ x : Fin n → ℂ,
      (∀ i j : Fin n,i ≠ j → 1 ≤ dist (x i) (x j)) →
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ t)).card ≤ f t) := by
  classical
  intro h
  obtain ⟨N,hN⟩ := h 1
  let c := f 1
  let n := N+c+2
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p => p.1 < p.2 ∧ dist (chain p.1) (chain p.2) ≤ 1)
  let a : Fin (c+1) → Fin n × Fin n := fun i =>
    (⟨i.val,by dsimp [n];omega⟩,⟨i.val+1,by dsimp [n];omega⟩)
  have ha : ∀ i,a i ∈ pairs := by
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · change i.val < i.val+1
      omega
    · rw [chain_adjacent (a i).1 (a i).2 rfl]
  have hai : Function.Injective a := by
    intro i j he
    apply Fin.ext
    exact congrArg (fun p : Fin n × Fin n => p.1.val) he
  let b : Fin (c+1) → {p // p ∈ pairs} := fun i => ⟨a i,ha i⟩
  have hb : Function.Injective b := by
    intro i j he
    exact hai (congrArg Subtype.val he)
  have hc : c+1 ≤ pairs.card := by
    simpa using Fintype.card_le_of_injective b hb
  have hbound := hN n (by dsimp [n];omega) (chain (n:=n)) (chain_separated (n:=n))
  change pairs.card ≤ c at hbound
  omega

end D8Pairs

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_662.main) := by
  exact D8Pairs.no_uniform_bound OMA.S_erdos_662.f
