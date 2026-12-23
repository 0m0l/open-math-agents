import OMAStatements.S_mo_310918
import Mathlib

open OMA.S_mo_310918 in
theorem OMA.solution : type_of% @OMA.S_mo_310918.main := by
  have ext : ∀ (p : Condition) (r : ℕ) (b : Bool), (∀ t ∈ p.val, t.1 < r) →
      ∃ q : Condition, p.val ⊆ q.val ∧ (r, 0, b) ∈ q.val := by
    intro p r b hr
    obtain ⟨x0, hx0⟩ := p.2
    refine ⟨⟨insert (r, 0, b) p.val, fun i c => if i = r ∧ c = 0 then b else x0 i c, ?_⟩,
      Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩
    intro t ht
    rcases Finset.mem_insert.1 ht with h | h
    · subst h; simp
    · have h1 := hr t h
      have h2 := hx0 t h
      simp only
      rw [if_neg (fun hh => absurd hh.1 (Nat.ne_of_lt h1))]
      exact h2
  have big : ∀ p : Condition, ∀ t ∈ p.val, t.1 < p.val.sup (fun t => t.1) + 1 :=
    fun p t ht => Nat.lt_succ_of_le (Finset.le_sup (f := fun t : Assignment => t.1) ht)
  have dfresh : ∀ b N, DenseTest (fresh b N) := by
    intro b N p
    obtain ⟨q, hq1, hq2⟩ := ext p (N + 1 + (p.val.sup (fun t => t.1) + 1)) b
      (by intro t ht; have := big p t ht; omega)
    exact ⟨q, ⟨_, by omega, hq2⟩, hq1⟩
  have ddiff : ∀ σ, DenseTest (differs σ) := by
    intro σ p
    obtain ⟨q, hq1, hq2⟩ := ext p (p.val.sup (fun t => t.1) + 1)
      (!(altBit (σ.symm (p.val.sup (fun t => t.1) + 1)))) (big p)
    refine ⟨q, ⟨σ.symm (p.val.sup (fun t => t.1) + 1), ?_⟩, hq1⟩
    rw [Equiv.apply_symm_apply]; exact hq2
  refine ⟨dfresh, ddiff, ?_⟩
  intro M P hid hfM hdM x hx
  have inf : ∀ b : Bool, (Set.ofPred fun i => x i 0 = b).Infinite := by
    intro b
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, ⟨j, hj, hjp⟩, hc⟩ := hx _ (hfM b N) (dfresh b N)
    exact ⟨j, hc _ hjp, hj⟩
  let f : ℕ → ℕ := fun j => Nat.nth (fun i => x i 0 = altBit j) (j / 2)
  have hf_mem : ∀ j, x (f j) 0 = altBit j := fun j => Nat.nth_mem_of_infinite (inf _) _
  have hpar : ∀ j j', altBit j = altBit j' → j % 2 = j' % 2 := by
    intro j j' h
    simp only [altBit, decide_eq_decide] at h
    omega
  have inj : Function.Injective f := by
    intro j j' h
    have h1 := hf_mem j
    have h2 := hf_mem j'
    rw [h] at h1
    have hb : altBit j = altBit j' := h1.symm.trans h2
    have hjj : j / 2 = j' / 2 := by
      have e : f j = Nat.nth (fun i => x i 0 = altBit j) (j' / 2) := by
        rw [h]; show Nat.nth (fun i => x i 0 = altBit j') (j' / 2) = _; rw [hb]
      exact Nat.nth_injective (inf _) e
    have := hpar j j' hb
    omega
  have surj : Function.Surjective f := by
    intro i
    have hi : i ∈ Set.range (Nat.nth fun i' => x i' 0 = x i 0) := by
      rw [Nat.range_nth_of_infinite (inf _)]; rfl
    obtain ⟨k, hk⟩ := hi
    refine ⟨2 * k + (if x i 0 then 1 else 0), ?_⟩
    have hab : altBit (2 * k + (if x i 0 then 1 else 0)) = x i 0 := by
      cases h : x i 0 <;> simp [altBit] <;> omega
    have hk2 : (2 * k + (if x i 0 then 1 else 0)) / 2 = k := by
      cases x i 0 <;> simp <;> omega
    show Nat.nth (fun i' => x i' 0 = altBit (2 * k + (if x i 0 then 1 else 0)))
      ((2 * k + (if x i 0 then 1 else 0)) / 2) = i
    rw [hab, hk2, hk]
  let π : Equiv.Perm ℕ := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨π, fun j => rfl, hf_mem, ?_, ?_⟩
  · intro hπ
    obtain ⟨p, ⟨j, hj⟩, hc⟩ := hx _ (hdM π hπ) (ddiff π)
    have h1 := hc _ hj
    have h2 := hf_mem j
    change x (f j) 0 = !altBit j at h1
    rw [h2] at h1
    cases h : altBit j <;> simp [h] at h1
  · intro hg
    obtain ⟨p, ⟨j, hj⟩, hc⟩ := hg _ (hdM _ hid) (ddiff _)
    have h1 := hc _ hj
    have h2 := hf_mem j
    change x (f j) 0 = !altBit j at h1
    rw [h2] at h1
    cases h : altBit j <;> simp [h] at h1
