import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1

/-! Pure-kernel proof of R(3,9) >= 36 and R(3,10) >= 40 (R1.H1.R1.H1.R1.H3)
via Kalbfleisch's 35-vertex triangle-free circulant and Exoo's 39-vertex
triangle-free graph, both checked by an in-kernel branch-and-bound search. -/
-- Step: Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H3
-- Credit: @SanskarX10

def s (e : ℕ → ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | f+1, v :: Q, k+1 => Q.length ≤ k || s e f (Q.filter fun x => !e v x && !e x v) k && s e f Q (k+1)
  | _, P, k => P.length ≤ k

theorem ss (e f P k) : s e f P k → ∀ I, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → e x y = false) →
    I ⊆ P.toFinset → I.card ≤ k := by
  fun_induction s e f P k <;> intro h I hI hP <;> have := (Finset.card_mono hP).trans (List.toFinset_card_le _) <;> simp at h this hP
  next _ v Q k ih1 ih2 =>
    rcases h with h | ⟨h1, h2⟩
    · omega
    by_cases hv : v ∈ I
    · have := ih1 h1 (I.erase v) (by simp_all) (fun x hx => by simp at hx; have := hP hx.2; simp_all [hI v hv x, Ne.symm hx.1])
      have := Finset.card_erase_add_one hv; omega
    · exact ih2 h2 I hI ((Finset.subset_insert_iff_of_notMem hv).1 hP)
  · omega

theorem lb (e N K) (hs : s e N (List.range N) K := by rfl) (ht : s (fun i j => !(e i j || e j i)) N (List.range N) 2 := by rfl)
    (n) (hH : K < Erdos151.H n) : N < n := by
  by_contra! hn
  have h : ∀ r k (t : Finset (Fin n)), s r N (List.range N) k → (∀ a ∈ t, ∀ b ∈ t, a ≠ b → !r a b) → t.card ≤ k := fun r k t hs hr => by
    simpa using ss r N _ k hs (t.map Fin.valEmbedding) (by simpa [Fin.val_inj] using hr) (fun x hx => by simp at hx ⊢; omega)
  have hG : (SimpleGraph.fromRel fun x y : Fin n => e x y).CliqueFree 3 := fun t ht' => by
    simpa [ht'.2] using h _ 2 t ht (fun a ha b hb hab => by simpa [hab] using ht'.1 ha hb hab)
  exact hH.not_ge (csSup_le' fun k hk => let ⟨t, ht'⟩ := hk _ hG; ht'.2 ▸ h e _ t hs fun a ha b hb hab => by have := ht'.1 ha hb hab; simp_all)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1.H3 := by
  exact ⟨lb (fun i j => 145117440 >>> (i - j) % 2 == 1) 35 8,
    lb (fun i j => j < i && 2651170507997668629141056712239528734842136769250254096736599368361627987231679775974545538570361987919278221377303207545386443559532887310473936057884639224561944070555329062827611038867433668106401862468678057984 >>> (i*(i-1)/2+j) % 2 == 1) 39 9⟩
