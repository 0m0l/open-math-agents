import OMAReductions.R_arxiv_2609_19038_R2

/-!
Adapt the word process from Ruijun Wang, arXiv:2612.06963, Lemma 2.1.
Allow different outgoing witnesses to cover different parts of a word,
requiring only that their combined monotone cover be impossible.
-/

open Filter OMA.S_arxiv_2609_19038

private lemma hitBefore {p : ℕ → ℕ} (h0 : p 0 = 0)
    (hs : ∀ t, p (t+1) ≤ p t + 1) {r t : ℕ} (h : r < p t) :
    ∃ s < t, p s = r ∧ p s < p (s+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h' : r < p t
    · obtain ⟨s,hs',hp⟩ := ih h'
      exact ⟨s,by omega,hp⟩
    · have := hs t
      exact ⟨t,by omega,by omega,by omega⟩

theorem OMA.solution : OMA.R_arxiv_2609_19038_R2.H1 := by
  classical
  intro n k q N W hN cover X _ _ _ _ F hF hex
  obtain ⟨c,hc⟩ := hex
  let view (p : X → ℕ) (x : X) := W (c x) (p x)
  let bad (p : X → ℕ) (x : X) := ∃ i, x ≠ F i x ∧ view p x = view p (F i x)
  let p : ℕ → X → ℕ := Nat.rec (fun _ => 0)
    (fun _ v x => if bad v x then v x + 1 else v x)
  have h0 (x : X) : p 0 x = 0 := rfl
  have step (t : ℕ) (x : X) : p (t+1) x = if bad (p t) x then p t x + 1 else p t x := rfl
  have mono (x : X) : Monotone (fun t => p t x) := by
    apply monotone_nat_of_le_succ
    intro t
    change p t x ≤ p (t+1) x
    rw [step]
    split <;> omega
  have hs (x : X) (t : ℕ) : p (t+1) x ≤ p t x + 1 := by
    rw [step]
    split <;> omega
  have bound (t : ℕ) : ∀ x, p t x < N := by
    induction t with
    | zero => intro x; exact hN
    | succ t ih =>
      intro x
      by_contra! h
      have hw (r : ℕ) (hr : r < N) : ∃ s : ℕ, ∃ i : Fin n,
          s ≤ t ∧ p s x = r ∧ x ≠ F i x ∧ view (p s) x = view (p s) (F i x) := by
        obtain ⟨s,hst,he,hu⟩ := hitBefore (t:=t+1) (r:=r) (p:=fun t => p t x) (h0 x) (hs x) (hr.trans_le h)
        have hb : bad (p s) x := by
          by_contra hh
          change p s x < p (s+1) x at hu
          rw [step,if_neg hh] at hu
          exact lt_irrefl _ hu
        obtain ⟨i,hi,hv⟩ := hb
        exact ⟨s,i,by omega,he,hi,hv⟩
      obtain ⟨_,i0,_⟩ := hw 0 hN
      have : Nonempty (Fin n) := ⟨i0⟩
      choose! s i hh using hw
      apply cover (c x) (fun j => c (F j x)) i (fun r => p (s r) (F (i r) x))
      · intro r hr
        obtain ⟨hu,he,hi,hv⟩ := hh r hr
        refine ⟨lt_of_le_of_lt (mono _ hu) (ih _), c.valid ?_, ?_⟩
        · rw [generatedGraph,SimpleGraph.fromRel_adj]
          exact ⟨hi,Or.inl ⟨i r,rfl⟩⟩
        · unfold view at hv
          rw [he] at hv
          exact hv
      · intro r u hru hu he
        have hle : s r ≤ s u := by
          by_contra! hlt
          have hm : p (s u) x ≤ p (s r) x := mono x hlt.le
          rw [(hh u hu).2.1,(hh r (hru.trans hu)).2.1] at hm
          exact hru.not_ge hm
        rw [he]
        exact mono _ hle
  have mc : Measurable (fun x => c x) := measurable_to_countable (fun x => hc _)
  have mv (v : X → ℕ) (hv : Measurable v) : Measurable (view v) :=
    (measurable_of_countable (fun z : Fin k × ℕ => W z.1 z.2)).comp (mc.prodMk hv)
  have mp (t : ℕ) : Measurable (p t) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have mb : MeasurableSet {x | bad (p t) x} := by
        unfold bad
        rw [Set.ofPred_exists]
        apply MeasurableSet.iUnion
        intro i
        exact (measurableSet_eq_fun measurable_id (hF i)).compl.inter
          (measurableSet_eq_fun (mv _ ih) ((mv _ ih).comp (hF i)))
      exact Measurable.ite mb (ih.add_const 1) ih
  let L (x : X) := sSup (Set.range fun t => p t x)
  have stable (x : X) : ∀ᶠ t in atTop, p t x = L x := by
    have bd : BddAbove (Set.range fun t => p t x) := by
      exact ⟨N,by rintro _ ⟨i,rfl⟩; exact (bound i x).le⟩
    obtain ⟨t,ht⟩ := Nat.sSup_mem (Set.range_nonempty _) bd
    exact eventually_atTop.2 ⟨t,fun u hu => le_antisymm
      (le_csSup bd ⟨u,rfl⟩) (le_trans (le_of_eq ht.symm) (mono x hu))⟩
  have ml : Measurable L := by
    apply measurable_of_tendsto_metrizable mp
    rw [tendsto_pi_nhds]
    intro x
    exact tendsto_const_nhds.congr' (EventuallyEq.symm (stable x))
  have proper (x : X) (i : Fin n) (hi : x ≠ F i x) : view L x ≠ view L (F i x) := by
    intro he
    obtain ⟨t,ht⟩ := eventually_atTop.1 ((stable x).and (stable (F i x)))
    have eq := step t x
    have hb : bad (p t) x := by
      refine ⟨i,hi,?_⟩
      unfold view
      rw [(ht t le_rfl).1,(ht t le_rfl).2]
      exact he
    rw [if_pos hb,(ht t le_rfl).1,(ht (t+1) (by omega)).1] at eq
    omega
  refine ⟨SimpleGraph.Coloring.mk (view L) ?_,fun a =>
    measurableSet_eq_fun (mv L ml) measurable_const⟩
  intro x y he
  rw [generatedGraph,SimpleGraph.fromRel_adj] at he
  rcases he with ⟨hne,⟨i,rfl⟩|⟨i,rfl⟩⟩
  · exact proper x i hne
  · exact Ne.symm (proper y i hne.symm)
