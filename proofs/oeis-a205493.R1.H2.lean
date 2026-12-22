import OMAReductions.R_oeis_a205493_R1

private def myWeakCount (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin m =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card

private def zigzagPi (N : ℕ) (i : Fin N) : ℕ :=
  if i.val = 0 then 0
  else if Odd i.val then if i.val + 1 < N then i.val + 1 else i.val
  else i.val - 1

private lemma zigzagPi_bounds {N : ℕ} (x : Fin N) :
    x.val ≤ zigzagPi N x + 1 ∧ zigzagPi N x ≤ x.val + 1 := by
  dsimp [zigzagPi]
  split_ifs <;> omega

private lemma zigzagPi_inj {N : ℕ} : Function.Injective (zigzagPi N) := by
  intro x y hxy
  ext
  have hxlt : (x : ℕ) < N := x.isLt
  have hylt : (y : ℕ) < N := y.isLt
  have hodd_iff : ∀ a : ℕ, Odd a ↔ a % 2 = 1 := fun a => by
    constructor
    · rintro ⟨k, rfl⟩; omega
    · intro h; exact ⟨a / 2, by omega⟩
  dsimp [zigzagPi] at hxy
  rcases Nat.mod_two_eq_zero_or_one x.val with hx2 | hx2 <;>
  rcases Nat.mod_two_eq_zero_or_one y.val with hy2 | hy2
  · have hx0 : ¬ Odd x.val := by rw [hodd_iff]; omega
    have hy0 : ¬ Odd y.val := by rw [hodd_iff]; omega
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;>
      simp only [hx, hy, hx0, hy0, ↓reduceIte] at hxy <;> omega
  · have hx0 : ¬ Odd x.val := by rw [hodd_iff]; omega
    have hy0 : Odd y.val := (hodd_iff y.val).mpr hy2
    by_cases hx : x.val = 0
    · simp only [hx, hy0, ↓reduceIte] at hxy
      split_ifs at hxy <;> omega
    · have hyne : y.val ≠ 0 := by omega
      simp only [hx, hx0, hyne, hy0, ↓reduceIte] at hxy
      split_ifs at hxy <;> omega
  · have hx0 : Odd x.val := (hodd_iff x.val).mpr hx2
    have hy0 : ¬ Odd y.val := by rw [hodd_iff]; omega
    by_cases hy : y.val = 0
    · simp only [hy, hx0, ↓reduceIte] at hxy
      split_ifs at hxy <;> omega
    · have hxne : x.val ≠ 0 := by omega
      simp only [hy, hxne, hx0, hy0, ↓reduceIte] at hxy
      split_ifs at hxy <;> omega
  · have hx0 : Odd x.val := (hodd_iff x.val).mpr hx2
    have hy0 : Odd y.val := (hodd_iff y.val).mpr hy2
    have hxne : x.val ≠ 0 := by omega
    have hyne : y.val ≠ 0 := by omega
    simp only [hxne, hyne, hx0, hy0, ↓reduceIte] at hxy
    split_ifs at hxy <;> omega

private lemma zigzagPi_upDown {N : ℕ} (i j : Fin N) (hij : j.val = i.val + 1) :
    (Even i.val → zigzagPi N i < zigzagPi N j) ∧
    (Odd i.val → zigzagPi N j < zigzagPi N i) := by
  constructor
  · intro he
    have hjodd : Odd j.val := by
      rcases he with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hjne : j.val ≠ 0 := by omega
    have hi_not_odd : ¬ Odd i.val := Nat.not_odd_iff_even.mpr he
    dsimp [zigzagPi]
    by_cases hi0 : i.val = 0
    · simp only [hi0, hjne, hjodd, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hi0, hi_not_odd, hjne, hjodd, ↓reduceIte]
      split_ifs <;> omega
  · intro ho
    have hjeven : ¬ Odd j.val := by
      rcases ho with ⟨k, hk⟩
      exact Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩
    have hine : i.val ≠ 0 := by
      rcases ho with ⟨k, hk⟩
      omega
    have hjne : j.val ≠ 0 := by omega
    have hi_lt : i.val + 1 < N := by
      rw [← hij]
      exact j.isLt
    dsimp [zigzagPi]
    simp only [hine, ho, hi_lt, hjne, hjeven, ↓reduceIte]
    omega

private lemma zigzagPi_lt_of_succ_lt {N : ℕ} {x y : Fin N} (h : x.val + 1 < y.val) :
    zigzagPi N x < zigzagPi N y := by
  have hx := (zigzagPi_bounds x).2
  have hy := (zigzagPi_bounds y).1
  have hle : zigzagPi N x ≤ zigzagPi N y := by omega
  have hne : zigzagPi N x ≠ zigzagPi N y := by
    intro heq
    have := zigzagPi_inj heq
    have : x.val = y.val := congrArg Fin.val this
    omega
  omega

private lemma bigReturn_iff_zigzagPi_lt {N : ℕ} (σ : Equiv.Perm (Fin N))
    (hσ : OMA.S_oeis_a205493.IsUpDown σ) (j j' : Fin N) (hjj' : j'.val = j.val + 1) :
    (σ.symm j').val + 1 < (σ.symm j).val ↔ zigzagPi N (σ.symm j') < zigzagPi N (σ.symm j) := by
  set u := σ.symm j
  set v := σ.symm j'
  have hlt_j : σ u < σ v := by
    simp only [u, v, Equiv.apply_symm_apply]
    exact Fin.lt_def.mpr (by omega)
  have huv_ne : u ≠ v := by
    intro h
    have : σ u = σ v := congrArg σ h
    exact (ne_of_lt hlt_j) this
  have huv_val_ne : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
  constructor
  · intro hv
    exact zigzagPi_lt_of_succ_lt hv
  · intro hpi
    by_contra hnot
    by_cases h1 : u.val + 1 < v.val
    · have := zigzagPi_lt_of_succ_lt h1
      omega
    · by_cases h2 : v.val = u.val + 1
      · have := hσ u v h2
        rcases Nat.even_or_odd u.val with he | ho
        · have hpi' := (zigzagPi_upDown u v h2).1 he
          omega
        · have := this.2 ho
          exact (not_lt_of_gt hlt_j) this
      · have h3 : u.val = v.val + 1 := by omega
        have := hσ v u h3
        rcases Nat.even_or_odd v.val with he | ho
        · have := this.1 he
          exact (not_lt_of_gt hlt_j) this
        · have hpi' := (zigzagPi_upDown v u h3).2 ho
          omega

private abbrev IsWeakUpDown {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val + 1 →
    (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)

private abbrev IsGoodG {N m : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin m) : Prop :=
  (∀ j₁ j₂ : Fin N, j₁ ≤ j₂ → g j₁ ≤ g j₂) ∧
    ∀ j j' : Fin N, j'.val = j.val + 1 →
      (σ.symm j').val + 1 < (σ.symm j).val → g j < g j'

private def lexKey {N m : ℕ} (f : Fin N → Fin m) (i : Fin N) : ℕ ×ₗ ℕ :=
  toLex ((f i).val, zigzagPi N i)

private lemma lexKey_inj {N m : ℕ} (f : Fin N → Fin m) : Function.Injective (lexKey f) := by
  intro a b h
  have h1 : (toLex ((f a).val, zigzagPi N a) : ℕ ×ₗ ℕ) = toLex ((f b).val, zigzagPi N b) := h
  have h2 : ((f a).val, zigzagPi N a) = ((f b).val, zigzagPi N b) := congrArg ofLex h1
  exact zigzagPi_inj (congrArg Prod.snd h2)

private noncomputable def sortPerm {N m : ℕ} (f : Fin N → Fin m) : Equiv.Perm (Fin N) :=
  let ord : LinearOrder (Fin N) := LinearOrder.lift' (lexKey f) (lexKey_inj f)
  let e := @Finset.orderIsoOfFin (Fin N) ord (Finset.univ : Finset (Fin N)) N (Finset.card_fin N)
  (e.toEquiv.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))).symm

private lemma sortPerm_symm_lt_iff {N m : ℕ} (f : Fin N → Fin m) (j₁ j₂ : Fin N) :
    j₁ < j₂ ↔ lexKey f ((sortPerm f).symm j₁) < lexKey f ((sortPerm f).symm j₂) := by
  let ord : LinearOrder (Fin N) := LinearOrder.lift' (lexKey f) (lexKey_inj f)
  let e := @Finset.orderIsoOfFin (Fin N) ord (Finset.univ : Finset (Fin N)) N (Finset.card_fin N)
  have hle : ∀ a b : Fin N, a ≤ b ↔ lexKey f (e a).1 ≤ lexKey f (e b).1 := fun a b =>
    e.map_rel_iff.symm
  constructor
  · intro h
    have h1 := (hle j₁ j₂).1 (le_of_lt h)
    have h2 : ¬ (lexKey f (e j₂).1 ≤ lexKey f (e j₁).1) := fun hle2 =>
      (not_le_of_gt h) ((hle j₂ j₁).2 hle2)
    exact lt_of_le_not_ge h1 h2
  · intro h
    by_contra hnot
    have hle2 : j₂ ≤ j₁ := Fin.not_lt.mp hnot
    exact (not_le_of_gt h) ((hle j₂ j₁).1 hle2)

private lemma fin_chain_rel {N : ℕ} {P : Fin N → Fin N → Prop}
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hadj : ∀ r : ℕ, (hr : r + 1 < N) → P ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩)
    {j₁ j₂ : Fin N} (h : j₁ < j₂) : P j₁ j₂ := by
  have hstep : ∀ d r : ℕ, (hr : r + d + 1 < N) → P ⟨r, by omega⟩ ⟨r + d + 1, hr⟩ := by
    intro d
    induction d with
    | zero =>
      intro r hr
      exact hadj r hr
    | succ d ih =>
      intro r hr
      have h1 := ih r (by omega)
      have h2 := hadj (r + d + 1) (by omega)
      have hfin : (⟨r + d + 1 + 1, by omega⟩ : Fin N) = ⟨r + (d + 1) + 1, hr⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin] at h2
      exact htrans _ _ _ h1 h2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp h)
  have hltN : j₁.val + d + 1 < N := by
    have := j₂.isLt
    omega
  have hres := hstep d j₁.val hltN
  have hj1 : (⟨j₁.val, by omega⟩ : Fin N) = j₁ := Fin.ext rfl
  have hj2 : (⟨j₁.val + d + 1, hltN⟩ : Fin N) = j₂ := Fin.ext (by dsimp only; omega)
  rw [hj1, hj2] at hres
  exact hres

private lemma sortPerm_isUpDown {N m : ℕ} {f : Fin N → Fin m} (hf : IsWeakUpDown f) :
    OMA.S_oeis_a205493.IsUpDown (sortPerm f) := by
  intro i j hij
  have hpi := zigzagPi_upDown i j hij
  constructor
  · intro he
    have hfi : (f i).val ≤ (f j).val := Fin.le_def.mp ((hf i j hij).1 he)
    have hlex : lexKey f i < lexKey f j := by
      dsimp [lexKey]
      rw [Prod.Lex.toLex_lt_toLex]
      rcases lt_or_eq_of_le hfi with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hpi.1 he⟩
    have hsymm : lexKey f ((sortPerm f).symm (sortPerm f i)) <
        lexKey f ((sortPerm f).symm (sortPerm f j)) := by
      simpa only [Equiv.symm_apply_apply] using hlex
    exact (sortPerm_symm_lt_iff f (sortPerm f i) (sortPerm f j)).2 hsymm
  · intro ho
    have hfi : (f j).val ≤ (f i).val := Fin.le_def.mp ((hf i j hij).2 ho)
    have hlex : lexKey f j < lexKey f i := by
      dsimp [lexKey]
      rw [Prod.Lex.toLex_lt_toLex]
      rcases lt_or_eq_of_le hfi with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hpi.2 ho⟩
    have hsymm : lexKey f ((sortPerm f).symm (sortPerm f j)) <
        lexKey f ((sortPerm f).symm (sortPerm f i)) := by
      simpa only [Equiv.symm_apply_apply] using hlex
    exact (sortPerm_symm_lt_iff f (sortPerm f j) (sortPerm f i)).2 hsymm

private lemma sortPerm_isGoodG {N m : ℕ} {f : Fin N → Fin m} (hf : IsWeakUpDown f) :
    IsGoodG (sortPerm f) (fun j => f ((sortPerm f).symm j)) := by
  constructor
  · intro j₁ j₂ hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · have hlex := (sortPerm_symm_lt_iff f j₁ j₂).1 hlt
      dsimp [lexKey] at hlex
      rw [Prod.Lex.toLex_lt_toLex] at hlex
      rcases hlex with h1 | ⟨h1, _⟩
      · exact Fin.le_def.mpr (le_of_lt h1)
      · exact Fin.le_def.mpr (le_of_eq h1)
  · intro j j' hjj' hret
    have hlt : j < j' := Fin.lt_def.mpr (by omega)
    have hlex := (sortPerm_symm_lt_iff f j j').1 hlt
    have hpi : zigzagPi N ((sortPerm f).symm j') < zigzagPi N ((sortPerm f).symm j) :=
      (bigReturn_iff_zigzagPi_lt (sortPerm f) (sortPerm_isUpDown hf) j j' hjj').1 hret
    dsimp [lexKey] at hlex
    rw [Prod.Lex.toLex_lt_toLex] at hlex
    rcases hlex with h1 | ⟨_, h2⟩
    · exact Fin.lt_def.mpr h1
    · omega

private lemma strictMono_perm_eq_refl {N : ℕ} (ϕ : Equiv.Perm (Fin N)) (hϕ : StrictMono ϕ) :
    ϕ = Equiv.refl (Fin N) := by
  have hle : ∀ (ψ : Fin N → Fin N), StrictMono ψ → ∀ j : Fin N, j.val ≤ (ψ j).val := by
    intro ψ hψ j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_lt hjv
      have h1 := ih hk
      have h2 : ψ ⟨k, hk⟩ < ψ ⟨k + 1, hjv⟩ := hψ (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have h3 : (ψ ⟨k, hk⟩).val < (ψ ⟨k + 1, hjv⟩).val := Fin.lt_def.mp h2
      dsimp only at h1 ⊢
      omega
  have hϕ_symm : StrictMono ϕ.symm := by
    intro a b hab
    by_contra hnot
    have hba : ϕ.symm b ≤ ϕ.symm a := not_lt.mp hnot
    have hba' := hϕ.monotone hba
    simp only [Equiv.apply_symm_apply] at hba'
    exact (not_le_of_gt hab) hba'
  ext j
  have h1 := hle ϕ hϕ j
  have h2 := hle ϕ.symm hϕ_symm j
  have h3 : (ϕ j).val ≤ j.val := by
    by_contra hgt
    have hjlt : j < ϕ j := Fin.lt_def.mpr (by omega)
    have hlt2 := hϕ_symm hjlt
    simp only [Equiv.symm_apply_apply] at hlt2
    have hlt3 : (ϕ.symm j).val < j.val := Fin.lt_def.mp hlt2
    omega
  simp only [Equiv.refl_apply]
  omega

private lemma sortPerm_of_upDown_goodG {N m : ℕ} (σ : Equiv.Perm (Fin N))
    (g : Fin N → Fin m) (hσ : OMA.S_oeis_a205493.IsUpDown σ) (hg : IsGoodG σ g) :
    sortPerm (fun i => g (σ i)) = σ := by
  set f : Fin N → Fin m := fun i => g (σ i)
  have hstrict_σ : ∀ j₁ j₂ : Fin N, j₁ < j₂ →
      lexKey f (σ.symm j₁) < lexKey f (σ.symm j₂) := by
    intro j₁ j₂ hlt
    have hadj : ∀ k : ℕ, (hk : k + 1 < N) →
        lexKey f (σ.symm ⟨k, Nat.lt_of_succ_lt hk⟩) < lexKey f (σ.symm ⟨k + 1, hk⟩) := by
      intro k hk
      let j : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
      let j' : Fin N := ⟨k + 1, hk⟩
      have hle : g j ≤ g j' := hg.1 j j' (Fin.le_def.mpr (Nat.le_succ k))
      have hf_eq : f (σ.symm j) = g j := by simp [f]
      have hf_eq' : f (σ.symm j') = g j' := by simp [f]
      dsimp [lexKey]
      rw [Prod.Lex.toLex_lt_toLex, hf_eq, hf_eq']
      rcases lt_or_eq_of_le hle with hltg | heqg
      · exact Or.inl (Fin.lt_def.mp hltg)
      · refine Or.inr ⟨congrArg Fin.val heqg, ?_⟩
        have hnotret : ¬ ((σ.symm j').val + 1 < (σ.symm j).val) := by
          intro hret
          have := hg.2 j j' rfl hret
          rw [heqg] at this
          exact lt_irrefl _ this
        have hnotpi : ¬ (zigzagPi N (σ.symm j') < zigzagPi N (σ.symm j)) :=
          fun hpi => hnotret ((bigReturn_iff_zigzagPi_lt σ hσ j j' rfl).2 hpi)
        have hne : zigzagPi N (σ.symm j) ≠ zigzagPi N (σ.symm j') := by
          intro hpi_eq
          have heqj : j = j' := Equiv.injective σ.symm (zigzagPi_inj hpi_eq)
          have heqval : j.val = j'.val := congrArg Fin.val heqj
          dsimp [j, j'] at heqval
          omega
        exact lt_of_le_of_ne (not_lt.mp hnotpi) hne
    exact fin_chain_rel (P := fun a b => lexKey f (σ.symm a) < lexKey f (σ.symm b))
      (fun _ _ _ => lt_trans) hadj hlt
  let ϕ : Equiv.Perm (Fin N) := σ.symm.trans (sortPerm f)
  have hϕ_strict : StrictMono ϕ := by
    intro j₁ j₂ hlt
    dsimp [ϕ]
    have h1 := hstrict_σ j₁ j₂ hlt
    have h2 : lexKey f ((sortPerm f).symm (sortPerm f (σ.symm j₁))) <
        lexKey f ((sortPerm f).symm (sortPerm f (σ.symm j₂))) := by
      simpa only [Equiv.symm_apply_apply] using h1
    exact (sortPerm_symm_lt_iff f _ _).2 h2
  have hϕ_id := strictMono_perm_eq_refl ϕ hϕ_strict
  apply Equiv.ext
  intro i
  have h := Equiv.congr_fun hϕ_id (σ i)
  dsimp [ϕ] at h
  simpa only [Equiv.symm_apply_apply] using h

private lemma weakCount_eq_sum_goodG (N m : ℕ) :
    myWeakCount N m =
      ∑ σ ∈ Finset.univ.filter (OMA.S_oeis_a205493.IsUpDown (n := N)),
        (Finset.univ.filter fun g : Fin N → Fin m => IsGoodG σ g).card := by
  rw [← Finset.card_sigma]
  change (Finset.univ.filter (IsWeakUpDown (N := N) (m := m))).card = _
  refine Finset.card_bij
    (fun f _ => ⟨sortPerm f, fun j => f ((sortPerm f).symm j)⟩)
    (fun f hf => ?_)
    (fun f₁ hf₁ f₂ hf₂ h => ?_)
    (fun p hp => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sortPerm_isUpDown hf, sortPerm_isGoodG hf⟩
  · have hσ : sortPerm f₁ = sortPerm f₂ := congrArg Sigma.fst h
    have hg : HEq (fun j => f₁ ((sortPerm f₁).symm j)) (fun j => f₂ ((sortPerm f₂).symm j)) :=
      Sigma.ext_iff.mp h |>.2
    have hg' : (fun j => f₁ ((sortPerm f₂).symm j)) = (fun j => f₂ ((sortPerm f₂).symm j)) := by
      rw [hσ] at hg
      exact eq_of_heq hg
    ext i
    have hval := congrArg (fun fn => fn (sortPerm f₂ i)) hg'
    simpa only [Equiv.symm_apply_apply] using congrArg Fin.val hval
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases p with ⟨σ, g⟩
    rcases hp with ⟨hσ, hg⟩
    refine ⟨fun i => g (σ i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      have hup := hσ i j hij
      constructor
      · intro he
        exact hg.1 (σ i) (σ j) (le_of_lt (hup.1 he))
      · intro ho
        exact hg.1 (σ j) (σ i) (le_of_lt (hup.2 ho))
    · have hperm : sortPerm (fun i => g (σ i)) = σ := sortPerm_of_upDown_goodG σ g hσ hg
      refine Sigma.ext hperm ?_
      rw [hperm]
      exact heq_of_eq (by ext j; simp only [Equiv.apply_symm_apply])

private def isBigRet {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : ℕ) : Prop :=
  if h : j + 1 < N then (σ.symm ⟨j + 1, h⟩).val + 1 < (σ.symm ⟨j, Nat.lt_of_succ_lt h⟩).val
  else False

private instance instDecidableIsBigRet {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : ℕ) :
    Decidable (isBigRet σ j) := by
  unfold isBigRet
  infer_instance

private def bigRetCount {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : ℕ) : ℕ :=
  ((Finset.range j).filter (isBigRet σ)).card

private lemma bigRetCount_zero {N : ℕ} (σ : Equiv.Perm (Fin N)) : bigRetCount σ 0 = 0 := by
  simp [bigRetCount]

private lemma bigRetCount_succ {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : ℕ) :
    bigRetCount σ (j + 1) = bigRetCount σ j + if isBigRet σ j then 1 else 0 := by
  dsimp [bigRetCount]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, Finset.mem_range]
  · rfl

private lemma bigRetCount_le {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : ℕ) :
    bigRetCount σ j ≤ j := by
  dsimp [bigRetCount]
  calc ((Finset.range j).filter (isBigRet σ)).card
      ≤ (Finset.range j).card := Finset.card_filter_le _ _
    _ = j := Finset.card_range j

private lemma bigRetCount_mono {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Monotone (bigRetCount σ) := by
  intro a b hab
  dsimp [bigRetCount]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

private lemma bigRetCount_eq_bigReturns {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    bigRetCount σ N = OMA.S_oeis_a205493.bigReturns σ := by
  dsimp [bigRetCount, OMA.S_oeis_a205493.bigReturns]
  refine Finset.card_bij
    (fun j hj =>
      let h : j + 1 < N := by
        have hm := (Finset.mem_filter.mp hj).2
        dsimp [isBigRet] at hm
        split_ifs at hm with h1
        exact h1
      (⟨j, Nat.lt_of_succ_lt h⟩, ⟨j + 1, h⟩))
    (fun j hj => ?_)
    (fun j₁ hj₁ j₂ hj₂ h => ?_)
    (fun p hp => ?_)
  · have hm := (Finset.mem_filter.mp hj).2
    dsimp [isBigRet] at hm
    split_ifs at hm with h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hm
  · exact congrArg (fun x : Fin N × Fin N => x.1.val) h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p.1.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨p.1.isLt, ?_⟩
      have hlt : p.1.val + 1 < N := by
        rw [← hp.1]
        exact p.2.isLt
      dsimp [isBigRet]
      rw [dif_pos hlt]
      have hp2 : (⟨p.1.val + 1, hlt⟩ : Fin N) = p.2 := Fin.ext hp.1.symm
      rw [hp2]
      exact hp.2
    · ext
      · rfl
      · exact hp.1.symm

private lemma bigRetCount_pred_eq_bigReturns {N : ℕ} (hN : 1 ≤ N) (σ : Equiv.Perm (Fin N)) :
    bigRetCount σ (N - 1) = OMA.S_oeis_a205493.bigReturns σ := by
  rw [← bigRetCount_eq_bigReturns σ]
  have h1 : bigRetCount σ N = bigRetCount σ ((N - 1) + 1) :=
    congrArg (bigRetCount σ) (by omega)
  rw [h1, bigRetCount_succ]
  have hnot : ¬ isBigRet σ (N - 1) := by
    dsimp [isBigRet]
    rw [dif_neg (by omega)]
    exact not_false
  simp [hnot]

private lemma strictMono_le_val {N M : ℕ} (h : Fin N → Fin M) (hh : StrictMono h)
    (j : Fin N) : j.val ≤ (h j).val := by
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_lt hjv
    have h1 := ih hk
    have h2 : (h ⟨k, hk⟩).val < (h ⟨k + 1, hjv⟩).val :=
      Fin.lt_def.mp (hh (Fin.lt_def.mpr (Nat.lt_succ_self k)))
    dsimp only at h1 ⊢
    omega

private lemma strictMono_add_diff_le {N M : ℕ} (hN : 1 ≤ N) (h : Fin N → Fin M)
    (hh : StrictMono h) (j : Fin N) :
    (h j).val + (N - 1 - j.val) ≤ (h ⟨N - 1, by omega⟩).val := by
  have hstep : ∀ d k₁ k₂ (hk₁ : k₁ < N) (hk₂ : k₂ < N), k₂ = k₁ + d →
      (h ⟨k₁, hk₁⟩).val + d ≤ (h ⟨k₂, hk₂⟩).val := by
    intro d
    induction d with
    | zero =>
      intro k₁ k₂ hk₁ hk₂ heq
      subst heq
      simp
    | succ d ih =>
      intro k₁ k₂ hk₁ hk₂ heq
      have hmid : k₁ + d < N := by omega
      have h1 := ih k₁ (k₁ + d) hk₁ hmid rfl
      have h2 : (h ⟨k₁ + d, hmid⟩).val < (h ⟨k₂, hk₂⟩).val :=
        Fin.lt_def.mp (hh (Fin.lt_def.mpr (by dsimp only; omega)))
      omega
  have hjle : j.val ≤ N - 1 := by omega
  exact hstep (N - 1 - j.val) j.val (N - 1) j.isLt (by omega) (by omega)

private lemma strictMono_fin_card (N M : ℕ) :
    (Finset.univ.filter fun h : Fin N → Fin M => StrictMono h).card = M.choose N := by
  have hpow : ((Finset.univ : Finset (Fin M)).powersetCard N).card = M.choose N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij
    (fun h _ => Finset.univ.image h)
    (fun h hh => ?_)
    (fun h₁ hh₁ h₂ hh₂ himg => ?_)
    (fun s hs => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_image_of_injective _ hh.injective, Finset.card_univ, Fintype.card_fin]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
    ext j
    by_contra hne
    have hlt_or : h₁ j < h₂ j ∨ h₂ j < h₁ j := lt_or_gt_of_ne (fun heq => hne (congrArg Fin.val heq))
    have wlog : ∀ (a b : Fin N → Fin M), StrictMono a → StrictMono b →
        Finset.univ.image a = Finset.univ.image b → ∀ j, a j < b j → False := by
      intro a b ha hb hab j0 hlt0
      have hcard : (Finset.univ.filter fun x : Fin N => x ≤ j0).card ≤
          (Finset.univ.filter fun y : Fin N => y < j0).card := by
        have himg_sub : (Finset.univ.filter fun x : Fin N => x ≤ j0).image a ⊆
            (Finset.univ.filter fun y : Fin N => y < j0).image b := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hmem : a x ∈ Finset.univ.image b := by
            rw [← hab]
            exact Finset.mem_image_of_mem a (Finset.mem_univ x)
          rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
          refine Finset.mem_image.mpr ⟨y, ?_, hy⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hnot
          have hle : j0 ≤ y := not_lt.mp hnot
          have h1 : a x ≤ a j0 := ha.monotone hx
          have h2 : b j0 ≤ b y := hb.monotone hle
          rw [hy] at h2
          exact (not_le_of_gt hlt0) (le_trans h2 h1)
        have h1 := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injective _ ha.injective,
            Finset.card_image_of_injective _ hb.injective] at h1
        exact h1
      have hlt_card : (Finset.univ.filter fun y : Fin N => y < j0).card <
          (Finset.univ.filter fun x : Fin N => x ≤ j0).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j0, ?_, ?_⟩
          · simp [Finset.mem_filter]
          · simp [Finset.mem_filter]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact le_of_lt hy
      omega
    rcases hlt_or with hlt | hlt
    · exact wlog h₁ h₂ hh₁ hh₂ himg j hlt
    · exact wlog h₂ h₁ hh₂ hh₁ himg.symm j hlt
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let e : Fin N ≃o s := s.orderIsoOfFin hs
    refine ⟨fun j => (e j).1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab
      exact e.strictMono hab
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).2
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

private lemma goodG_card_eq_choose {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter fun g : Fin N → Fin m => IsGoodG σ g).card =
      (m + N - 1 - OMA.S_oeis_a205493.bigReturns σ).choose N := by
  set k := OMA.S_oeis_a205493.bigReturns σ
  have hk_eq : bigRetCount σ (N - 1) = k := bigRetCount_pred_eq_bigReturns hN σ
  have hk_le : k ≤ N - 1 := by
    rw [← hk_eq]
    exact bigRetCount_le σ (N - 1)
  set M := m + N - 1 - k
  rw [← strictMono_fin_card N M]
  refine Finset.card_bij
    (fun g hg => fun j : Fin N =>
      (⟨(g j).val + j.val - bigRetCount σ j.val, by
        have hcle : bigRetCount σ j.val ≤ j.val := bigRetCount_le σ j.val
        have hjle : j.val ≤ N - 1 := by omega
        have hdiff_mono : ∀ a b : ℕ, a ≤ b → a - bigRetCount σ a ≤ b - bigRetCount σ b := by
          intro a b hab
          have hstep : ∀ d : ℕ, a - bigRetCount σ a ≤ (a + d) - bigRetCount σ (a + d) := by
            intro d
            induction d with
            | zero => simp
            | succ d ih =>
              rw [← Nat.add_assoc, bigRetCount_succ]
              have hle1 := bigRetCount_le σ (a + d)
              split_ifs <;> omega
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          exact hstep d
        have hdiff : j.val - bigRetCount σ j.val ≤ (N - 1) - bigRetCount σ (N - 1) :=
          hdiff_mono j.val (N - 1) hjle
        have hgj : (g j).val < m := (g j).isLt
        omega⟩ : Fin M))
    (fun g hg => ?_)
    (fun g₁ hg₁ g₂ hg₂ h => ?_)
    (fun h hh => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    intro j₁ j₂ hlt
    have hadj : ∀ r : ℕ, (hr : r + 1 < N) →
        (g ⟨r, by omega⟩).val + r - bigRetCount σ r <
          (g ⟨r + 1, hr⟩).val + (r + 1) - bigRetCount σ (r + 1) := by
      intro r hr
      rw [bigRetCount_succ]
      have hle_c := bigRetCount_le σ r
      have hmono : (g ⟨r, by omega⟩).val ≤ (g ⟨r + 1, hr⟩).val :=
        Fin.le_def.mp (hg.1 ⟨r, by omega⟩ ⟨r + 1, hr⟩ (Fin.le_def.mpr (Nat.le_succ r)))
      split_ifs with hbr
      · dsimp [isBigRet] at hbr
        rw [dif_pos hr] at hbr
        have hltg : (g ⟨r, by omega⟩).val < (g ⟨r + 1, hr⟩).val :=
          Fin.lt_def.mp (hg.2 ⟨r, by omega⟩ ⟨r + 1, hr⟩ rfl hbr)
        omega
      · omega
    have hlt_nat := fin_chain_rel
      (P := fun a b : Fin N =>
        (g a).val + a.val - bigRetCount σ a.val < (g b).val + b.val - bigRetCount σ b.val)
      (fun _ _ _ => lt_trans) hadj hlt
    exact Fin.lt_def.mpr hlt_nat
  · ext j
    have hval := congrArg (fun fn => (fn j).val) h
    dsimp only at hval
    have hc1 := bigRetCount_le σ j.val
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    let g : Fin N → Fin m := fun j =>
      ⟨(h j).val + bigRetCount σ j.val - j.val, by
        have hjle : j.val ≤ N - 1 := by omega
        have hcle : bigRetCount σ j.val ≤ k := by
          rw [← hk_eq]
          exact bigRetCount_mono σ hjle
        have hbound := strictMono_add_diff_le hN h hh j
        have htop : (h ⟨N - 1, by omega⟩).val < M := (h ⟨N - 1, by omega⟩).isLt
        omega⟩
    refine ⟨g, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro j₁ j₂ hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_rfl
        · have hadj : ∀ r : ℕ, (hr : r + 1 < N) →
              g ⟨r, by omega⟩ ≤ g ⟨r + 1, hr⟩ := by
            intro r hr
            dsimp [g]
            rw [Fin.le_def]
            dsimp only
            rw [bigRetCount_succ]
            have hle1 := strictMono_le_val h hh ⟨r, by omega⟩
            have hle2 := strictMono_le_val h hh ⟨r + 1, hr⟩
            dsimp only at hle1 hle2
            have hlt_h : (h ⟨r, by omega⟩).val < (h ⟨r + 1, hr⟩).val :=
              Fin.lt_def.mp (hh (Fin.lt_def.mpr (Nat.lt_succ_self r)))
            split_ifs <;> omega
          exact fin_chain_rel (P := fun a b => g a ≤ g b) (fun _ _ _ => le_trans) hadj hlt
      · intro j j' hjj' hret
        dsimp [g]
        rw [Fin.lt_def]
        dsimp only
        have hj1 : j.val + 1 < N := by rw [← hjj']; exact j'.isLt
        have hbr : isBigRet σ j.val := by
          dsimp [isBigRet]
          rw [dif_pos hj1]
          have hj'_eq : (⟨j.val + 1, hj1⟩ : Fin N) = j' := Fin.ext hjj'.symm
          rw [hj'_eq]
          exact hret
        have hj'_val : j'.val = j.val + 1 := hjj'
        have hc_eq : bigRetCount σ j'.val = bigRetCount σ j.val + 1 := by
          rw [hj'_val, bigRetCount_succ, if_pos hbr]
        have hlt_h : (h j).val < (h j').val := Fin.lt_def.mp (hh (Fin.lt_def.mpr (by omega)))
        have hle1 := strictMono_le_val h hh j
        have hle2 := strictMono_le_val h hh j'
        omega
    · ext j
      dsimp [g]
      have hle1 := strictMono_le_val h hh j
      have hcle := bigRetCount_le σ j.val
      omega

private lemma weakCount_eq_sum_T (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    myWeakCount N m =
      ∑ k ∈ Finset.range m, OMA.S_oeis_a205493.T N k * (m + N - 1 - k).choose N := by
  rw [weakCount_eq_sum_goodG N m]
  have hpart : ∀ σ ∈ Finset.univ.filter (OMA.S_oeis_a205493.IsUpDown (n := N)),
      (Finset.univ.filter fun g : Fin N → Fin m => IsGoodG σ g).card =
        (m + N - 1 - OMA.S_oeis_a205493.bigReturns σ).choose N :=
    fun σ _ => goodG_card_eq_choose hN hm σ
  rw [Finset.sum_congr rfl hpart]
  have hmaps : ∀ σ ∈ Finset.univ.filter (OMA.S_oeis_a205493.IsUpDown (n := N)),
      OMA.S_oeis_a205493.bigReturns σ ∈ Finset.range N := by
    intro σ _
    rw [Finset.mem_range, ← bigRetCount_pred_eq_bigReturns hN σ]
    have := bigRetCount_le σ (N - 1)
    omega
  have hfiber :
      ∑ σ ∈ Finset.univ.filter (OMA.S_oeis_a205493.IsUpDown (n := N)),
        (m + N - 1 - OMA.S_oeis_a205493.bigReturns σ).choose N =
      ∑ k ∈ Finset.range N,
        ∑ σ ∈ (Finset.univ.filter (OMA.S_oeis_a205493.IsUpDown (n := N))).filter
          (fun σ => OMA.S_oeis_a205493.bigReturns σ = k),
          (m + N - 1 - k).choose N := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun σ => (m + N - 1 - OMA.S_oeis_a205493.bigReturns σ).choose N)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun σ hσ => ?_)
    rw [(Finset.mem_filter.mp hσ).2]
  rw [hfiber]
  have hT : ∀ k : ℕ,
      ((Finset.univ.filter (OMA.S_oeis_a205493.IsUpDown (n := N))).filter
        (fun σ => OMA.S_oeis_a205493.bigReturns σ = k)).card =
      OMA.S_oeis_a205493.T N k := by
    intro k
    dsimp [OMA.S_oeis_a205493.T]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [Finset.sum_const, smul_eq_mul, hT]
  have hzero : ∀ k : ℕ, m ≤ k →
      OMA.S_oeis_a205493.T N k * (m + N - 1 - k).choose N = 0 := by
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  by_cases hmN : m ≤ N
  · rw [← Finset.sum_subset (Finset.range_mono hmN)]
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    exact hzero k (not_lt.mp hkn)
  · have hNm : N ≤ m := le_of_not_ge hmN
    symm
    rw [← Finset.sum_subset (Finset.range_mono hNm)]
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    have hT0 : OMA.S_oeis_a205493.T N k = 0 := by
      dsimp [OMA.S_oeis_a205493.T]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro σ _ ⟨_, hkσ⟩
      have : OMA.S_oeis_a205493.bigReturns σ ≤ N - 1 := by
        rw [← bigRetCount_pred_eq_bigReturns hN σ]
        exact bigRetCount_le σ (N - 1)
      omega
    rw [hT0, zero_mul]

private lemma choose_two_real (k : ℕ) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma choose_three_real (k : ℕ) :
    (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, choose_two_real]
    ring

theorem OMA.solution : OMA.R_oeis_a205493_R1.H2 := by
  change ∀ n : ℕ, (OMA.S_oeis_a205493.a n : ℝ) =
    (myWeakCount (n + 5) 4 : ℝ) - ((n + 6).choose 1 : ℝ) * myWeakCount (n + 5) 3 +
      ((n + 6).choose 2 : ℝ) * myWeakCount (n + 5) 2 -
      ((n + 6).choose 3 : ℝ) * myWeakCount (n + 5) 1
  intro n
  have h1 := weakCount_eq_sum_T (n + 5) 1 (by omega) (by omega)
  have h2 := weakCount_eq_sum_T (n + 5) 2 (by omega) (by omega)
  have h3 := weakCount_eq_sum_T (n + 5) 3 (by omega) (by omega)
  have h4 := weakCount_eq_sum_T (n + 5) 4 (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 h2 h3 h4
  have hc0 : (n + 5).choose (n + 5) = 1 := Nat.choose_self (n + 5)
  have hc1 : (n + 6).choose (n + 5) = n + 6 := by
    rw [show n + 6 = (n + 5) + 1 by omega, Nat.choose_succ_self_right]
  have hc2 : (n + 7).choose (n + 5) = (n + 7).choose 2 := by
    rw [← Nat.choose_symm (by omega : n + 5 ≤ n + 7)]
    congr 1
    omega
  have hc3 : (n + 8).choose (n + 5) = (n + 8).choose 3 := by
    rw [← Nat.choose_symm (by omega : n + 5 ≤ n + 8)]
    congr 1
    omega
  have hw1 : myWeakCount (n + 5) 1 = OMA.S_oeis_a205493.T (n + 5) 0 := by
    rw [show 1 + (n + 5) - 1 - 0 = n + 5 by omega, hc0, mul_one] at h1
    exact h1
  have hw2 : myWeakCount (n + 5) 2 =
      OMA.S_oeis_a205493.T (n + 5) 0 * (n + 6) + OMA.S_oeis_a205493.T (n + 5) 1 := by
    rw [show 2 + (n + 5) - 1 - 0 = n + 6 by omega,
        show 2 + (n + 5) - 1 - 1 = n + 5 by omega, hc1, hc0, mul_one] at h2
    exact h2
  have hw3 : myWeakCount (n + 5) 3 =
      OMA.S_oeis_a205493.T (n + 5) 0 * (n + 7).choose 2 +
        OMA.S_oeis_a205493.T (n + 5) 1 * (n + 6) +
        OMA.S_oeis_a205493.T (n + 5) 2 := by
    rw [show 3 + (n + 5) - 1 - 0 = n + 7 by omega,
        show 3 + (n + 5) - 1 - 1 = n + 6 by omega,
        show 3 + (n + 5) - 1 - 2 = n + 5 by omega, hc2, hc1, hc0, mul_one] at h3
    exact h3
  have hw4 : myWeakCount (n + 5) 4 =
      OMA.S_oeis_a205493.T (n + 5) 0 * (n + 8).choose 3 +
        OMA.S_oeis_a205493.T (n + 5) 1 * (n + 7).choose 2 +
        OMA.S_oeis_a205493.T (n + 5) 2 * (n + 6) +
        OMA.S_oeis_a205493.T (n + 5) 3 := by
    rw [show 4 + (n + 5) - 1 - 0 = n + 8 by omega,
        show 4 + (n + 5) - 1 - 1 = n + 7 by omega,
        show 4 + (n + 5) - 1 - 2 = n + 6 by omega,
        show 4 + (n + 5) - 1 - 3 = n + 5 by omega, hc3, hc2, hc1, hc0, mul_one] at h4
    exact h4
  rw [hw1, hw2, hw3, hw4, Nat.choose_one_right]
  dsimp [OMA.S_oeis_a205493.a]
  push_cast
  rw [choose_two_real (n + 6), choose_two_real (n + 7),
      choose_three_real (n + 6), choose_three_real (n + 8)]
  push_cast
  ring
