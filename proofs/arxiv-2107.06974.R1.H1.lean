import OMAReductions.R_arxiv_2107_06974_R1

open OMA.S_arxiv_2107_06974 Finset Equiv

private theorem recover {n k : ℕ} (f g : Fin k → Fin n)
    (pat : ∀ i j, f i < f j → g i < g j)
    (hit : ∀ i, ∃ j, f j = g i) (i : Fin k) : g i ≤ f i := by
  by_contra! h
  let S := univ.filter (fun j => f j < g j)
  obtain ⟨x,hx,mx⟩ := S.exists_max_image f ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨y,hy⟩ := hit x
  have lt : f x < f y := hy.symm ▸ (mem_filter.mp hx).2
  exact lt.not_ge (mx y (mem_filter.mpr ⟨mem_univ _,hy.trans_lt (pat x y lt)⟩))

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1.H1 := by
  intro r n k hr allπ
  cases r with
  | zero => omega
  | succ r =>
    classical
    unfold HasTuplet at allπ
    choose p mono inj pat using allπ
    let row (π : Perm (Fin n)) (a : Fin (r+1)) :
        ↥(univ.powersetCard k : Finset (Finset (Fin n))) :=
      ⟨univ.image (p π a),mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_image_of_injective _ (mono π a).injective,card_univ,Fintype.card_fin]⟩⟩
    let pos (π : Perm (Fin n)) : (Fin (r+1) × Fin k) ↪ Fin n :=
      ⟨fun u => p π u.1 u.2,inj π⟩
    let sh (σ : Fin r → Perm (Fin k)) : Fin (r+1) → Perm (Fin k) :=
      Fin.cons (α := fun _ => Perm (Fin k)) (Equiv.refl _) σ
    let twist (π : Perm (Fin n)) (σ : Fin r → Perm (Fin k)) :=
      (Perm.viaEmbedding (Equiv.prodCongrRight (sh σ)) (pos π)).trans π
    have act (π : Perm (Fin n)) (σ : Fin r → Perm (Fin k)) (a : Fin (r+1)) (i : Fin k) :
        twist π σ (p π a i) = π (p π a (sh σ a i)) :=
      congrArg π (Perm.viaEmbedding_apply (Equiv.prodCongrRight (sh σ)) (pos π) (a,i))
    let enc (x : Perm (Fin n) × (Fin r → Perm (Fin k))) := (twist x.1 x.2, row x.1)
    have one : Function.Injective enc := by
      rintro ⟨π,σ⟩ ⟨ρ,τ⟩ eq
      have same : twist π σ = twist ρ τ := congrArg Prod.fst eq
      have sets : row π = row ρ := congrArg Prod.snd eq
      have positions : p π = p ρ := by
        funext a
        have h : (row π a).val.card = k := (mem_powersetCard.mp (row π a).property).2
        refine (orderEmbOfFin_unique h (fun i => mem_image_of_mem _ (mem_univ i))
          (mono π a)).trans (orderEmbOfFin_unique h ?_ (mono ρ a)).symm
        intro i
        rw [sets]
        exact mem_image_of_mem _ (mem_univ i)
      have aligned (a : Fin (r+1)) (i : Fin k) :
          π (p ρ a (sh σ a i)) = ρ (p ρ a (sh τ a i)) := by
        have h := act π σ a i
        rw [positions, same, act] at h
        exact h.symm
      have ref (i : Fin k) : π (p ρ 0 i) = ρ (p ρ 0 i) := by
        simpa [sh] using aligned 0 i
      have matchRows (a : Fin (r+1)) (i j : Fin k) :
          π (p ρ a i) < π (p ρ a j) ↔ ρ (p ρ a i) < ρ (p ρ a j) := by
        have h := pat π a 0 i j
        rw [positions, ref, ref] at h
        exact h.trans (pat ρ 0 a i j)
      have orig (a : Fin (r+1)) (i : Fin k) : π (p ρ a i) = ρ (p ρ a i) := by
        apply le_antisymm
        · refine recover (ρ ∘ p ρ a) (π ∘ p ρ a) (fun u v => (matchRows a u v).mpr) ?_ i
          intro j
          refine ⟨sh τ a ((sh σ a).symm j), ?_⟩
          simpa using (aligned a ((sh σ a).symm j)).symm
        · refine recover (π ∘ p ρ a) (ρ ∘ p ρ a) (fun u v => (matchRows a u v).mp) ?_ i
          intro j
          refine ⟨sh σ a ((sh τ a).symm j), ?_⟩
          simpa using aligned a ((sh τ a).symm j)
      have st : σ = τ := by
        funext a
        ext i : 1
        have h := aligned a.succ i
        rw [orig] at h
        simpa [sh] using (mono ρ a.succ).injective (ρ.injective h)
      have pe : pos π = pos ρ := by
        ext u : 1
        exact congrFun (congrFun positions u.1) u.2
      unfold twist at same
      rw [st, pe] at same
      have pr : π = ρ := by
        ext x : 1
        obtain ⟨y,rfl⟩ := (Perm.viaEmbedding (Equiv.prodCongrRight (sh τ)) (pos ρ)).surjective x
        exact congrArg (fun q : Perm (Fin n) => q y) same
      exact Prod.ext pr st
    have c := Fintype.card_le_of_injective enc one
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_powersetCard,
      card_univ,Fintype.card_fin,Fintype.card_perm] at c
    exact Nat.le_of_mul_le_mul_left c (Nat.factorial_pos n)
