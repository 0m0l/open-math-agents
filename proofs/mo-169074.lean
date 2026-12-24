import OMAStatements.S_mo_169074

open OMA.S_mo_169074

theorem OMA.solution : type_of% @OMA.S_mo_169074.main := by
  classical
  intro Obj Hom id c E cat mono
  obtain ⟨li, ri, a⟩ := cat
  have cancelUnit {F P p q} (T : IsGoodwillieTower c E F P p q)
      {n X} (ex : E n X) {f g : Hom (P n) X}
      (eq : c _ _ _ f (p n) = c _ _ _ g (p n)) : f = g := by
    obtain ⟨k, _, hk⟩ := T.2.1 n X ex (c _ _ _ g (p n))
    exact (hk f eq).trans (hk g rfl).symm
  have lift {F G PF PG pF qF pG qG}
      (TF : IsGoodwillieTower c E F PF pF qF)
      (TG : IsGoodwillieTower c E G PG pG qG) (s : Hom F G) :
      ∃ τ : ∀ n, Hom (PF n) (PG n),
        IsTowerMor c PF PG qF qG τ ∧
        ∀ n, c _ _ _ (τ n) (pF n) = c _ _ _ (pG n) s := by
    have h n := TF.2.1 n (PG n) (TG.1 n) (c _ _ _ (pG n) s)
    let τ : ∀ n, Hom (PF n) (PG n) := fun n => Classical.choose (h n)
    have ht n : c _ _ _ (τ n) (pF n) = c _ _ _ (pG n) s :=
      (Classical.choose_spec (h n)).1
    refine ⟨τ, ?_, ht⟩
    intro n
    apply cancelUnit TF (mono n (PG n) (TG.1 n))
    rw [← a, ht, a, TG.2.2, ← a, TF.2.2, ht]
  have descend {F G PF PG pF qF pG qG}
      (TF : IsGoodwillieTower c E F PF pF qF)
      (CG : IsConvergentTower c G PG pG qG)
      (τ : ∀ n, Hom (PF n) (PG n)) (ht : IsTowerMor c PF PG qF qG τ) :
      ∃ s : Hom F G,
        (∀ n, c _ _ _ (τ n) (pF n) = c _ _ _ (pG n) s) ∧
        ∀ s' : Hom F G,
          (∀ n, c _ _ _ (τ n) (pF n) = c _ _ _ (pG n) s') → s' = s := by
    obtain ⟨s, hs, uniq⟩ := CG F (fun n => c _ _ _ (τ n) (pF n)) (by
      intro n
      rw [a, ht n, ← a, TF.2.2])
    exact ⟨s, fun n => (hs n).symm, fun s' h => uniq s' (fun n => (h n).symm)⟩
  have cancelProj {G PG pG qG} (TG : IsGoodwillieTower c E G PG pG qG)
      (CG : IsConvergentTower c G PG pG qG)
      {F} {f g : Hom F G}
      (eq : ∀ n, c _ _ _ (pG n) f = c _ _ _ (pG n) g) : f = g := by
    obtain ⟨s, _, hs⟩ := CG F (fun n => c _ _ _ (pG n) g) (by
      intro n
      rw [a, TG.2.2])
    exact (hs f eq).trans (hs g (fun _ => rfl)).symm
  have compProj {F G H : Obj} {PF PG PH : Nat → Obj}
      {pF : ∀ n, Hom F (PF n)} {pG : ∀ n, Hom G (PG n)} {pH : ∀ n, Hom H (PH n)}
      (s : Hom F G) (t : Hom G H)
      (τ : ∀ n : Nat, Hom (PF n) (PG n)) (σ : ∀ n : Nat, Hom (PG n) (PH n))
      (hs : ∀ n, c _ _ _ (τ n) (pF n) = c _ _ _ (pG n) s)
      (ht : ∀ n, c _ _ _ (σ n) (pG n) = c _ _ _ (pH n) t)
      (n : Nat) :
      c _ _ _ (c _ _ _ (σ n) (τ n)) (pF n) =
        c _ _ _ (pH n) (c _ _ _ t s) := by
    rw [← a, hs, a, ht, ← a]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F G PF PG pF qF pG qG TF TG s
    obtain ⟨τ, ht, hs⟩ := lift TF TG s
    exact ⟨τ, ht, hs, fun τ' hs' n => cancelUnit TF (TG.1 n) ((hs' n).trans (hs n).symm)⟩
  · intro F G PF PG pF qF pG qG TF TG CG τ ht
    exact descend TF CG τ ht
  · intro F G H PF PG PH pF qF pG qG pH qH s t τ σ ρ TF TG TH hs ht hr n
    exact cancelUnit TF (TH.1 n) ((hr n).trans (compProj s t τ σ hs ht n).symm)
  · intro F G PF PG pF qF pG qG s τ TF TG CF CG hs
    constructor
    · rintro ⟨t, hts, hst⟩ n
      obtain ⟨σ, _, ht⟩ := lift TG TF t
      refine ⟨σ n, cancelUnit TF (TF.1 n) ?_, cancelUnit TG (TG.1 n) ?_⟩
      · rw [compProj s t τ σ hs ht n, hts, ri, li]
      · rw [compProj t s σ τ ht hs n, hst, ri, li]
    · intro hi
      let σ : ∀ n, Hom (PG n) (PF n) := fun n => Classical.choose (hi n)
      have hl n : c _ _ _ (σ n) (τ n) = id (PF n) :=
        (Classical.choose_spec (hi n)).1
      have hr n : c _ _ _ (τ n) (σ n) = id (PG n) :=
        (Classical.choose_spec (hi n)).2
      obtain ⟨τ', hτ', hs'⟩ := lift TF TG s
      have hτ : IsTowerMor c PF PG qF qG τ := by
        have eq : τ = τ' := funext fun n =>
          cancelUnit TF (TG.1 n) ((hs n).trans (hs' n).symm)
        exact eq ▸ hτ'
      have hσ : IsTowerMor c PG PF qG qF σ := by
        intro n
        calc
          c _ _ _ (qF n) (σ (n + 1)) =
              c _ _ _ (σ n) (c _ _ _ (τ n) (c _ _ _ (qF n) (σ (n + 1)))) := by
                rw [a, hl, li]
          _ = c _ _ _ (σ n) (qG n) := by
                rw [a _ _ _ _ (τ n), ← hτ n, ← a, hr, ri]
      obtain ⟨t, ht, _⟩ := descend TG CF σ hσ
      refine ⟨t, cancelProj TF CF ?_, cancelProj TG CG ?_⟩
      · intro n
        rw [← compProj s t τ σ hs ht n, hl, li, ri]
      · intro n
        rw [← compProj t s σ τ ht hs n, hr, li, ri]
  · intro z hz PF PG DF DG qF qG iF iG τ fF fG ht n
    apply (fG n).2
    rw [a, ht n, ← a, (fF n).1, hz]
