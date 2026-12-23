import OMAStatements.S_wpc_list_edge_colouring_conjecture

/-!
# Extending list colourings across a bipartite part

A proper precolouring of a smaller subgraph extends across the crossing edges
when all precoloured edges lie on the left and have lower reference colours
than their incident crossing edges. At each left vertex, their distinct
reference colours pay for every forbidden list colour in Galvin's orientation.
Every graph that becomes bipartite on deleting one edge satisfies the list
conjecture by this argument. The main reduction uses induction on edge count
and leaves the simple and parallel-edge cases that admit no such extension.

Kernel and stable matching lemmas adapted from @IvanWest33.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R1.lean (via LTS Wiki)
Credit: @sknowledge1
-/

namespace OMA.R_wpc_list_edge_colouring_conjecture_R2
open OMA.S_wpc_list_edge_colouring_conjecture
open scoped Classical

lemma adj_symm {V E : Type} {ends : E → Sym2 V} {e f : E} (h : Adj ends e f) :
    Adj ends f e :=
  ⟨h.1.symm, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩

lemma exists_optimal_coloring {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  have hne : {k : ℕ | ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < k}.Nonempty := by
    refine ⟨Fintype.card E, fun e => (Fintype.equivFin E e).1, ?_, fun e => (Fintype.equivFin E e).2⟩
    intro e f hef hEq
    exact hef.1 ((Fintype.equivFin E).injective (Fin.ext hEq))
  exact Nat.sInf_mem hne

lemma chromaticIndex_le_of_coloring {V E : Type} (ends : E → Sym2 V) {k : ℕ}
    {c : E → ℕ} (hc : IsProper ends c) (hbd : ∀ e, c e < k) :
    chromaticIndex ends ≤ k :=
  Nat.sInf_le ⟨c, hc, hbd⟩

lemma list_coloring_of_exact {V E : Type} [Fintype E] (ends : E → Sym2 V) {k : ℕ}
    (hexact : ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e)
    (L : E → Finset ℕ) (hge : ∀ e, k ≤ (L e).card) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  have hsub : ∀ e : E, ∃ s : Finset ℕ, s ⊆ L e ∧ s.card = k := fun e =>
    Finset.exists_subset_card_eq (hge e)
  choose L' hL'sub hL'card using hsub
  obtain ⟨c, hcprop, hcmem⟩ := hexact L' hL'card
  exact ⟨c, hcprop, fun e => hL'sub e (hcmem e)⟩

/-! ### Part 2: Bondy-Boppana-Siegel Kernel Lemma (1995) -/

lemma kernel_list_coloring_finset {V E : Type} {ends : E → Sym2 V}
    {arrow : E → E → Prop}
    (hcov : ∀ e f, Adj ends e f → arrow e f ∨ arrow f e)
    (hkp : ∀ S : Finset E, ∃ K : Finset E, (K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ arrow x y) ∧
      (∀ x ∈ S, x ∉ K → ∃ y ∈ K, arrow x y))) :
    ∀ (m : ℕ) (U : Finset E), U.card = m →
      ∀ L : E → Finset ℕ,
        (∀ e ∈ U, (U.filter (fun f => arrow e f)).card + 1 ≤ (L e).card) →
        ∃ c : E → ℕ,
          (∀ e ∈ U, ∀ f ∈ U, Adj ends e f → c e ≠ c f) ∧
          (∀ e ∈ U, c e ∈ L e) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hU L hL
    by_cases hUempty : U = ∅
    · subst hUempty
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
      have hLe₀_pos : 0 < (L e₀).card := by
        have := hL e₀ he₀
        omega
      obtain ⟨α, hα⟩ := Finset.card_pos.mp hLe₀_pos
      let S : Finset E := U.filter (fun e => α ∈ L e)
      have he₀S : e₀ ∈ S := Finset.mem_filter.mpr ⟨he₀, hα⟩
      obtain ⟨K, hKsub, hKind, hKabs⟩ := hkp S
      have hKne : K.Nonempty := by
        by_contra hKempty
        rw [Finset.not_nonempty_iff_eq_empty] at hKempty
        have he₀notK : e₀ ∉ K := by simp [hKempty]
        obtain ⟨y, hyK, _⟩ := hKabs e₀ he₀S he₀notK
        simp [hKempty] at hyK
      have hKU : K ⊆ U := hKsub.trans (Finset.filter_subset _ U)
      let U' : Finset E := U \ K
      have hU'lt : U'.card < m := by
        rw [← hU]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hKU hKne)
      let L' : E → Finset ℕ := fun e => (L e).erase α
      have hL' : ∀ e ∈ U', (U'.filter (fun f => arrow e f)).card + 1 ≤ (L' e).card := by
        intro e heU'
        have heU : e ∈ U := (Finset.mem_sdiff.mp heU').1
        have henotK : e ∉ K := (Finset.mem_sdiff.mp heU').2
        by_cases hαe : α ∈ L e
        · have heS : e ∈ S := Finset.mem_filter.mpr ⟨heU, hαe⟩
          obtain ⟨y, hyK, hey⟩ := hKabs e heS henotK
          have hyU : y ∈ U := hKU hyK
          have hsub : U'.filter (fun f => arrow e f) ⊆
              (U.filter (fun f => arrow e f)).erase y := by
            intro f hf
            have hfU' : f ∈ U' := (Finset.mem_filter.mp hf).1
            have hef : arrow e f := (Finset.mem_filter.mp hf).2
            have hfne : f ≠ y := fun hEq => (Finset.mem_sdiff.mp hfU').2 (hEq ▸ hyK)
            exact Finset.mem_erase.mpr ⟨hfne,
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hfU').1, hef⟩⟩
          have hyIn : y ∈ U.filter (fun f => arrow e f) := Finset.mem_filter.mpr ⟨hyU, hey⟩
          have hcard1 : (U'.filter (fun f => arrow e f)).card + 1 ≤
              (U.filter (fun f => arrow e f)).card := by
            have hle := Finset.card_le_card hsub
            have her := Finset.card_erase_add_one hyIn
            omega
          have hcard2 : (L' e).card + 1 = (L e).card := Finset.card_erase_add_one hαe
          have hLe := hL e heU
          omega
        · have hLeq : L' e = L e := Finset.erase_eq_of_notMem hαe
          have hsub : U'.filter (fun f => arrow e f) ⊆ U.filter (fun f => arrow e f) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          have hle := Finset.card_le_card hsub
          have hLe := hL e heU
          rw [hLeq]
          omega
      obtain ⟨c', hc'prop, hc'mem⟩ := ih U'.card hU'lt U' rfl L' hL'
      refine ⟨fun e => if e ∈ K then α else c' e, ?_, ?_⟩
      · intro e heU f hfU hef
        by_cases heK : e ∈ K
        · by_cases hfK : f ∈ K
          · exfalso
            rcases hcov e f hef with h1 | h2
            · exact hKind e heK f hfK h1
            · exact hKind f hfK e heK h2
          · simp only [heK, hfK, ↓reduceIte]
            have hfU' : f ∈ U' := Finset.mem_sdiff.mpr ⟨hfU, hfK⟩
            exact (Finset.mem_erase.mp (hc'mem f hfU')).1.symm
        · by_cases hfK : f ∈ K
          · simp only [heK, hfK, ↓reduceIte]
            have heU' : e ∈ U' := Finset.mem_sdiff.mpr ⟨heU, heK⟩
            exact (Finset.mem_erase.mp (hc'mem e heU')).1
          · simp only [heK, hfK, ↓reduceIte]
            exact hc'prop e (Finset.mem_sdiff.mpr ⟨heU, heK⟩)
              f (Finset.mem_sdiff.mpr ⟨hfU, hfK⟩) hef
      · intro e heU
        by_cases heK : e ∈ K
        · simp only [heK, ↓reduceIte]
          exact (Finset.mem_filter.mp (hKsub heK)).2
        · simp only [heK, ↓reduceIte]
          exact Finset.erase_subset α (L e) (hc'mem e (Finset.mem_sdiff.mpr ⟨heU, heK⟩))

lemma kernel_list_coloring {V E : Type} [Fintype E] {ends : E → Sym2 V}
    {arrow : E → E → Prop}
    (hcov : ∀ e f, Adj ends e f → arrow e f ∨ arrow f e)
    (hkp : ∀ S : Finset E, ∃ K : Finset E, (K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ arrow x y) ∧
      (∀ x ∈ S, x ∉ K → ∃ y ∈ K, arrow x y)))
    (L : E → Finset ℕ)
    (hL : ∀ e : E, (Finset.univ.filter (fun f => arrow e f)).card + 1 ≤ (L e).card) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  obtain ⟨c, hcprop, hcmem⟩ :=
    kernel_list_coloring_finset hcov hkp (Fintype.card E) Finset.univ rfl L (fun e _ => hL e)
  exact ⟨c, fun e f hef => hcprop e (Finset.mem_univ e) f (Finset.mem_univ f) hef,
    fun e => hcmem e (Finset.mem_univ e)⟩

lemma bipartite_exists_lr {V E : Type} {ends : E → Sym2 V}
    {side : V → Bool} (hside : ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) (e : E) :
    ∃ p : V × V, ends e = s(p.1, p.2) ∧ side p.1 = false ∧ side p.2 = true := by
  induction h : ends e using Sym2.ind with
  | _ u v =>
    have hne := hside e u v h
    cases hu : side u <;> cases hv : side v
    · exact (hne (by rw [hu, hv])).elim
    · exact ⟨(u, v), rfl, hu, hv⟩
    · exact ⟨(v, u), Sym2.eq_swap, hv, hu⟩
    · exact (hne (by rw [hu, hv])).elim

lemma gale_shapley_kernel {V E : Type} {ends : E → Sym2 V}
    (leftEnd rightEnd : E → V)
    (hleft : ∀ e f, e ≠ f → leftEnd e = leftEnd f → Adj ends e f)
    (hright : ∀ e f, e ≠ f → rightEnd e = rightEnd f → Adj ends e f)
    {c₀ : E → ℕ} (hc₀ : IsProper ends c₀)
    (S : Finset E) :
    let arrow := fun (e f : E) => e ≠ f ∧ ((leftEnd e = leftEnd f ∧ c₀ f < c₀ e) ∨
      (rightEnd e = rightEnd f ∧ c₀ e < c₀ f))
    let propose (R : Finset E) := (S \ R).filter (fun e => ∀ f ∈ S \ R, leftEnd f = leftEnd e → c₀ e ≤ c₀ f)
    let valid (R : Finset E) := R ⊆ S ∧ ∀ x ∈ R, ∃ y ∈ propose R, rightEnd y = rightEnd x ∧ c₀ x < c₀ y
    ∀ (m : ℕ) (R : Finset E), (S \ R).card = m → valid R → ∃ K : Finset E, (K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ arrow x y) ∧
      (∀ x ∈ S, x ∉ K → ∃ y ∈ K, arrow x y)) := by
  intro arrow propose valid m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro R hm ⟨hRS, hRej⟩
    let P : Finset E := propose R
    by_cases hcoll : ∃ e ∈ P, ∃ f ∈ P, rightEnd e = rightEnd f ∧ e ≠ f
    · obtain ⟨e, heP, f, hfP, hrf, hne⟩ := hcoll
      have hcne : c₀ e ≠ c₀ f := hc₀ e f (hright e f hne hrf)
      -- Pick the loser (smaller c₀) and winner (larger c₀)
      have hpair : ∃ loser ∈ P, ∃ winner ∈ P,
          rightEnd loser = rightEnd winner ∧ c₀ loser < c₀ winner := by
        rcases Nat.lt_or_gt_of_ne hcne with hlt | hgt
        · exact ⟨e, heP, f, hfP, hrf, hlt⟩
        · exact ⟨f, hfP, e, heP, hrf.symm, hgt⟩
      obtain ⟨lo, hloP, wi, hwiP, hr_lw, hclt⟩ := hpair
      have hlo_sr : lo ∈ S \ R := (Finset.mem_filter.mp hloP).1
      have hloS : lo ∈ S := (Finset.mem_sdiff.mp hlo_sr).1
      have hlonotR : lo ∉ R := (Finset.mem_sdiff.mp hlo_sr).2
      let R' : Finset E := insert lo R
      have hR'S : R' ⊆ S := Finset.insert_subset hloS hRS
      have hlt_card : (S \ R').card < m := by
        rw [← hm]
        have hsub : S \ R' ⊆ (S \ R).erase lo := by
          intro x hx
          have hxS := (Finset.mem_sdiff.mp hx).1
          have hxnotR' := (Finset.mem_sdiff.mp hx).2
          have hxne : x ≠ lo := fun hEq => hxnotR' (Finset.mem_insert.mpr (Or.inl hEq))
          have hxnotR : x ∉ R := fun hxR => hxnotR' (Finset.mem_insert.mpr (Or.inr hxR))
          exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_sdiff.mpr ⟨hxS, hxnotR⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hlo_sr
        omega
      -- Every element of P other than lo remains in proposals S R'
      have hP_mono : ∀ p ∈ P, p ≠ lo → p ∈ propose R' := by
        intro p hpP hpne
        have hp_sr : p ∈ S \ R := (Finset.mem_filter.mp hpP).1
        have hp_min := (Finset.mem_filter.mp hpP).2
        have hp_sr' : p ∈ S \ R' := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hp_sr).1, fun hpR' => by
            rcases Finset.mem_insert.mp hpR' with hEq | hpR
            · exact hpne hEq
            · exact (Finset.mem_sdiff.mp hp_sr).2 hpR⟩
        refine Finset.mem_filter.mpr ⟨hp_sr', fun q hq_sr' hql => hp_min q ?_ hql⟩
        exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hq_sr').1,
            fun hqR => (Finset.mem_sdiff.mp hq_sr').2 (Finset.mem_insert_of_mem hqR)⟩
      have hwi_ne : wi ≠ lo := fun hEq => by subst hEq; exact Nat.lt_irrefl _ hclt
      have hwiP' : wi ∈ propose R' := hP_mono wi hwiP hwi_ne
      have hRej' : valid R' := by
        refine ⟨hR'S, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxR
        · exact ⟨wi, hwiP', hr_lw.symm, hclt⟩
        · obtain ⟨y, hyP, hry, hcy⟩ := hRej x hxR
          by_cases hylo : y = lo
          · subst hylo
            exact ⟨wi, hwiP', hr_lw.symm.trans hry, lt_trans hcy hclt⟩
          · exact ⟨y, hP_mono y hyP hylo, hry, hcy⟩
      exact ih (S \ R').card hlt_card R' rfl hRej'
    · -- No right-endpoint collision in P: P is a kernel!
      push Not at hcoll
      refine ⟨P, ?_, ?_, ?_⟩
      · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      · intro x hxP y hyP harr
        rcases harr with ⟨hne, ⟨hl, _⟩ | ⟨hr, _⟩⟩
        · have hx_min := (Finset.mem_filter.mp hxP).2
          have hy_min := (Finset.mem_filter.mp hyP).2
          have hle1 : c₀ x ≤ c₀ y := hx_min y (Finset.mem_filter.mp hyP).1 hl.symm
          have hle2 : c₀ y ≤ c₀ x := hy_min x (Finset.mem_filter.mp hxP).1 hl
          exact hc₀ x y (hleft x y hne hl) (le_antisymm hle1 hle2)
        · exact hne (hcoll x hxP y hyP hr)
      · intro x hxS hxnotP
        by_cases hxR : x ∈ R
        · obtain ⟨y, hyP, hry, hcy⟩ := hRej x hxR
          have hne : x ≠ y := fun hEq => by subst hEq; exact Nat.lt_irrefl _ hcy
          exact ⟨y, hyP, hne, Or.inr ⟨hry.symm, hcy⟩⟩
        · have hx_sr : x ∈ S \ R := Finset.mem_sdiff.mpr ⟨hxS, hxR⟩
          let T : Finset E := (S \ R).filter (fun f => leftEnd f = leftEnd x)
          have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx_sr, rfl⟩
          obtain ⟨y, hyT, hymin⟩ := Finset.exists_min_image T c₀ ⟨x, hxT⟩
          have hy_sr : y ∈ S \ R := (Finset.mem_filter.mp hyT).1
          have hyl : leftEnd y = leftEnd x := (Finset.mem_filter.mp hyT).2
          have hyP : y ∈ P := Finset.mem_filter.mpr ⟨hy_sr, fun f hf_sr hfl =>
            hymin f (Finset.mem_filter.mpr ⟨hf_sr, hfl.trans hyl⟩)⟩
          have hne : x ≠ y := fun hEq => hxnotP (hEq ▸ hyP)
          have hle : c₀ y ≤ c₀ x := hymin x hxT
          have hcne : c₀ x ≠ c₀ y := hc₀ x y (hleft x y hne hyl.symm)
          exact ⟨y, hyP, hne, Or.inl ⟨hyl.symm, lt_of_le_of_ne hle hcne.symm⟩⟩


/-- Each lower reference colour missing at a left endpoint permits a one-colour list deficit. -/
theorem with_reserved {V E : Type} [Fintype E] (ends : E → Sym2 V) (side : V → Bool)
    (leftEnd rightEnd : E → V) (pair_eq : ∀ e, ends e = s(leftEnd e, rightEnd e))
    (side_l : ∀ e, side (leftEnd e) = false) (side_r : ∀ e, side (rightEnd e) = true)
    (k : ℕ) (c₀ : E → ℕ) (hc₀prop : IsProper ends c₀) (hc₀lt : ∀ e, c₀ e < k)
    (reserved : V → Finset ℕ) (hreserved : ∀ e, reserved (leftEnd e) ⊆ Finset.range (c₀ e))
    (L : E → Finset ℕ) (hL : ∀ e, k ≤ (L e).card + (reserved (leftEnd e)).card) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  have hleft_adj : ∀ e f, e ≠ f → leftEnd e = leftEnd f → Adj ends e f := fun e f hne hl =>
    ⟨hne, leftEnd e, by rw [pair_eq e]; simp,
      by rw [pair_eq f, hl]; simp⟩
  have hright_adj : ∀ e f, e ≠ f → rightEnd e = rightEnd f → Adj ends e f := fun e f hne hr =>
    ⟨hne, rightEnd e, by rw [pair_eq e]; simp,
      by rw [pair_eq f, hr]; simp⟩
  have hadj_lr : ∀ e f, Adj ends e f → leftEnd e = leftEnd f ∨ rightEnd e = rightEnd f := by
    intro e f ⟨_, v, hve, hvf⟩
    rw [pair_eq e] at hve
    rw [pair_eq f] at hvf
    simp only [Sym2.mem_iff] at hve hvf
    rcases hve with rfl | rfl <;> rcases hvf with hEq | hEq
    · exact Or.inl hEq
    · exfalso
      have h1 := side_l e
      have h2 := side_r f
      rw [hEq] at h1
      simp [h1] at h2
    · exfalso
      have h1 := side_r e
      have h2 := side_l f
      rw [hEq] at h1
      simp [h1] at h2
    · exact Or.inr hEq
  let arrow := fun (e f : E) => e ≠ f ∧ ((leftEnd e = leftEnd f ∧ c₀ f < c₀ e) ∨
      (rightEnd e = rightEnd f ∧ c₀ e < c₀ f))
  have hcov : ∀ e f, Adj ends e f → arrow e f ∨ arrow f e := by
    intro e f hef
    have hcne : c₀ e ≠ c₀ f := hc₀prop e f hef
    rcases hadj_lr e f hef with hl | hr
    · rcases Nat.lt_or_gt_of_ne hcne with hlt | hgt
      · exact Or.inr ⟨hef.1.symm, Or.inl ⟨hl.symm, hlt⟩⟩
      · exact Or.inl ⟨hef.1, Or.inl ⟨hl, hgt⟩⟩
    · rcases Nat.lt_or_gt_of_ne hcne with hlt | hgt
      · exact Or.inl ⟨hef.1, Or.inr ⟨hr, hlt⟩⟩
      · exact Or.inr ⟨hef.1.symm, Or.inr ⟨hr.symm, hgt⟩⟩
  have hkp : ∀ S : Finset E, ∃ K : Finset E, (K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ arrow x y) ∧
      (∀ x ∈ S, x ∉ K → ∃ y ∈ K, arrow x y)) := fun S =>
    gale_shapley_kernel leftEnd rightEnd hleft_adj hright_adj hc₀prop S
      (S \ ∅).card ∅ rfl ⟨Finset.empty_subset S, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hout : ∀ e : E, (Finset.univ.filter (fun f => arrow e f)).card + 1 ≤ (L e).card := by
    intro e
    let Lset := Finset.univ.filter (fun f => e ≠ f ∧ leftEnd e = leftEnd f ∧ c₀ f < c₀ e)
    let Rset := Finset.univ.filter (fun f => e ≠ f ∧ rightEnd e = rightEnd f ∧ c₀ e < c₀ f)
    have hsub : Finset.univ.filter (fun f => arrow e f) ⊆ Lset ∪ Rset := by
      intro f hf
      have harr := (Finset.mem_filter.mp hf).2
      rcases harr with ⟨hne, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, h2⟩)
    have hLcard : Lset.card + (reserved (leftEnd e)).card ≤ c₀ e := by
      have hle : Lset.card ≤ (Finset.range (c₀ e) \ reserved (leftEnd e)).card := by
        refine Finset.card_le_card_of_injOn c₀ ?_ ?_
        · intro f hf
          obtain ⟨_,same,lt⟩ := (Finset.mem_filter.mp hf).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr lt,?_⟩
          rw [same]
          exact fun bad => (Nat.lt_irrefl _) (Finset.mem_range.mp (hreserved f bad))
        · intro f₁ hf₁ f₂ hf₂ hEq
          by_contra hne
          have hl1 := (Finset.mem_filter.mp hf₁).2.2.1
          have hl2 := (Finset.mem_filter.mp hf₂).2.2.1
          exact hc₀prop f₁ f₂ (hleft_adj f₁ f₂ hne (hl1.symm.trans hl2)) hEq
      have hsize := Finset.card_sdiff_add_card_eq_card (hreserved e)
      rw [Finset.card_range] at hsize
      omega
    have hRcard : Rset.card ≤ k - (c₀ e + 1) := by
      have hle : Rset.card ≤ (Finset.Ico (c₀ e + 1) (k)).card := by
        refine Finset.card_le_card_of_injOn c₀ ?_ ?_
        · intro f hf
          have hgt := (Finset.mem_filter.mp hf).2.2.2
          exact Finset.mem_Ico.mpr ⟨hgt, hc₀lt f⟩
        · intro f₁ hf₁ f₂ hf₂ hEq
          by_contra hne
          have hr1 := (Finset.mem_filter.mp hf₁).2.2.1
          have hr2 := (Finset.mem_filter.mp hf₂).2.2.1
          exact hc₀prop f₁ f₂ (hright_adj f₁ f₂ hne (hr1.symm.trans hr2)) hEq
      simpa [Nat.card_Ico] using hle
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le Lset Rset
    have hlt := hc₀lt e
    have := hL e
    omega
  apply kernel_list_coloring (arrow := arrow) hcov hkp L
  intro e
  convert hout e using 1 <;> congr 1
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Extend a proper partial list colouring on the exceptional edges.  They lie entirely on the
left and precede all incident crossing edges in a reference colouring. -/
theorem extend_left {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (D : Finset E) (side : V → Bool) (k : ℕ) (ref : E → ℕ)
    (proper : IsProper ends ref) (bound : ∀ e, ref e < k)
    (left : ∀ d ∈ D, ∀ v ∈ ends d, side v = false)
    (cross : ∀ e ∉ D, ∀ x y, ends e = s(x,y) → side x ≠ side y)
    (earlier : ∀ d ∈ D, ∀ e ∉ D, Adj ends d e → ref d < ref e)
    (L : E → Finset ℕ) (size : ∀ e ∉ D, k ≤ (L e).card)
    (seed : E → ℕ) (ok : ∀ d ∈ D, seed d ∈ L d)
    (valid : ∀ d ∈ D, ∀ f ∈ D, Adj ends d f → seed d ≠ seed f) :
    ∃ c : E → ℕ, IsProper ends c ∧ (∀ e, c e ∈ L e) ∧ ∀ d ∈ D, c d = seed d := by
  classical
  let B := {e : E // e ∉ D}
  let bEnds (e : B) := ends e.val
  have bCross (e : B) (x y : V) (h : bEnds e = s(x,y)) : side x ≠ side y :=
    cross e.val e.property x y h
  choose pair pairEq lo hi using bipartite_exists_lr bCross
  let inc (v : V) := D.filter (fun d => v ∈ ends d)
  let saved (v : V) := (inc v).image ref
  let used (v : V) := (inc v).image seed
  have sizes (v : V) : (used v).card ≤ (saved v).card := by
    have inj : Set.InjOn ref (↑(inc v) : Set E) := by
      intro d hd f hf same
      by_contra ne
      exact proper d f ⟨ne,v,(Finset.mem_filter.mp hd).2,(Finset.mem_filter.mp hf).2⟩ same
    exact Finset.card_image_le.trans (Finset.card_image_iff.mpr inj).symm.le
  have lmem (e : B) : (pair e).1 ∈ ends e.val := by
    change (pair e).1 ∈ bEnds e
    rw [pairEq]; simp
  have badj {e f : B} (h : Adj bEnds e f) : Adj ends e.val f.val :=
    ⟨fun he => h.1 (Subtype.ext he),h.2⟩
  have below (e : B) : saved (pair e).1 ⊆ Finset.range (ref e.val) := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨dD,atv⟩ := Finset.mem_filter.mp hd
    have ne : d ≠ e.val := fun he => e.property (he ▸ dD)
    exact Finset.mem_range.mpr (earlier d dD e.val e.property ⟨ne,_,atv,lmem e⟩)
  let rem (e : B) := L e.val \ used (pair e).1
  have room (e : B) : k ≤ (rem e).card + (saved (pair e).1).card := by
    have hs := sizes (pair e).1
    have Lsize := size e.val e.property
    have sub : L e.val ⊆ rem e ∪ used (pair e).1 := by
      intro a ha
      by_cases useda : a ∈ used (pair e).1
      · exact Finset.mem_union_right _ useda
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,useda⟩)
    have h1 := Finset.card_le_card sub
    have h2 := Finset.card_union_le (rem e) (used (pair e).1)
    omega
  obtain ⟨finish,fp,fm⟩ := with_reserved bEnds side (fun e => (pair e).1)
    (fun e => (pair e).2) pairEq lo hi k (fun e => ref e.val)
    (fun e f h => proper _ _ (badj h)) (fun e => bound e.val) saved below rem room
  have mixed (d : E) (hd : d ∈ D) (e : B) (h : Adj ends d e.val) : seed d ≠ finish e := by
    obtain ⟨v,vd,ve⟩ := h.2
    change v ∈ bEnds e at ve
    rw [pairEq] at ve
    have eq : v = (pair e).1 := by
      rcases Sym2.mem_iff.mp ve with eq|eq
      · exact eq
      · have hfalse := left d hd v vd
        rw [eq,hi] at hfalse
        contradiction
    have mem : seed d ∈ used (pair e).1 :=
      Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,eq ▸ vd⟩,rfl⟩
    exact fun he => (Finset.mem_sdiff.mp (fm e)).2 (he ▸ mem)
  let c (e : E) := if he : e ∈ D then seed e else finish ⟨e,he⟩
  refine ⟨c,?_,?_,fun d hd => by simp [c,hd]⟩
  · intro e f h
    by_cases he : e ∈ D <;> by_cases hf : f ∈ D
    · simpa [c,he,hf] using valid e he f hf h
    · simpa [c,he,hf] using mixed e he ⟨f,hf⟩ h
    · simpa [c,he,hf] using (mixed f hf ⟨e,he⟩ (adj_symm h)).symm
    · have edge : Adj bEnds (⟨e,he⟩ : B) ⟨f,hf⟩ := ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩
      simpa [c,he,hf] using fp _ _ edge
  · intro e
    by_cases he : e ∈ D
    · simpa [c,he] using ok e he
    · simpa [c,he] using (Finset.mem_sdiff.mp (fm ⟨e,he⟩)).1

theorem one_edge {V E : Type} [Fintype E] (ends : E → Sym2 V) (e₀ : E)
    (side : V → Bool) (cross : ∀ e ≠ e₀, ∀ x y, ends e = s(x,y) → side x ≠ side y)
    (L : E → Finset ℕ) (size : ∀ e, chromaticIndex ends ≤ (L e).card) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  classical
  obtain ⟨base,pbase,bound⟩ := exists_optimal_coloring ends
  obtain ⟨x,y,exy⟩ : ∃ x y : V, ends e₀ = s(x,y) := by
    induction ends e₀ using Sym2.ind with | _ x y => exact ⟨x,y,rfl⟩
  by_cases xy : side x ≠ side y
  · have allcross (e : E) (u v : V) (eq : ends e = s(u,v)) : side u ≠ side v := by
      by_cases is0 : e = e₀
      · subst e
        rcases Sym2.eq_iff.mp (exy.symm.trans eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact xy
        · exact xy.symm
      · exact cross e is0 u v eq
    obtain ⟨c,hc,mem,_⟩ := extend_left ends ∅ side _ base pbase bound
      (by simp) (fun e _ => allcross e) (by simp) L (fun e _ => size e) base (by simp) (by simp)
    exact ⟨c,hc,mem⟩
  · have same := not_ne_iff.mp xy
    let part (v : V) := decide (side v ≠ side x)
    let R (e : E) : ℕ := Equiv.swap (base e₀) 0 (base e)
    have zero : R e₀ = 0 := Equiv.swap_apply_left _ _
    have rp : IsProper ends R := fun e f h eq => pbase e f h ((Equiv.swap (base e₀) 0).injective eq)
    have rb (e : E) : R e < chromaticIndex ends := by
      dsimp [R]
      rw [Equiv.swap_apply_def]
      have := bound e₀
      have := bound e
      split_ifs <;> omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_lt (bound e₀)) (size e₀))
    obtain ⟨c,hc,mem,_⟩ := extend_left ends {e₀} part _ R rp rb (L := L)
      (seed := fun _ => a) (size := fun e _ => size e)
      (left := by
        intro d hd v hv
        obtain rfl := Finset.mem_singleton.mp hd
        rw [exy] at hv
        rcases Sym2.mem_iff.mp hv with rfl|rfl <;> simp [part,same])
      (cross := by
        intro e he u v pair
        have h := cross e (by simpa using he) u v pair
        dsimp [part]
        cases U : side u <;> cases V' : side v <;> cases X : side x <;> simp_all)
      (earlier := by
        intro d hd e _ adj
        obtain rfl := Finset.mem_singleton.mp hd
        have n := rp _ _ adj
        rw [zero] at n ⊢
        omega)
      (ok := by intro d hd; simpa [Finset.mem_singleton.mp hd] using ha)
      (valid := by
        intro d hd f hf adj
        exact (adj.1 ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp hf).symm)).elim)
    exact ⟨c,hc,mem⟩

/-- Simple graphs without a smaller left subgraph from which the colouring extends. -/
def H1 : Prop := ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → (Function.Injective ends) →
    (¬ ∃ (D : Finset E) (side : V → Bool) (ref : E → ℕ),
      D ≠ Finset.univ ∧ IsProper ends ref ∧ (∀ e, ref e < chromaticIndex ends) ∧
      (∀ d ∈ D, ∀ v ∈ ends d, side v = false) ∧
      (∀ e ∉ D, ∀ x y, ends e = s(x,y) → side x ≠ side y) ∧
      (∀ d ∈ D, ∀ e ∉ D, Adj ends d e → ref d < ref e)) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

/-- Graphs with parallel edges without a smaller left subgraph from which the colouring extends. -/
def H2 : Prop := ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → (¬ Function.Injective ends) →
    (¬ ∃ (D : Finset E) (side : V → Bool) (ref : E → ℕ),
      D ≠ Finset.univ ∧ IsProper ends ref ∧ (∀ e, ref e < chromaticIndex ends) ∧
      (∀ d ∈ D, ∀ v ∈ ends d, side v = false) ∧
      (∀ e ∉ D, ∀ x y, ends e = s(x,y) → side x ≠ side y) ∧
      (∀ d ∈ D, ∀ e ∉ D, Adj ends d e → ref d < ref e)) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

theorem main : H1 → H2 → type_of% @OMA.S_wpc_list_edge_colouring_conjecture.main := by
  classical
  intro simple parallel
  have step (n : ℕ) : ∀ (V E : Type) [Fintype E], Fintype.card E = n →
      ∀ (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
      ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E fi card ends loop L size
      by_cases cut : ∃ (D : Finset E) (side : V → Bool) (ref : E → ℕ),
      D ≠ Finset.univ ∧ IsProper ends ref ∧ (∀ e, ref e < chromaticIndex ends) ∧
      (∀ d ∈ D, ∀ v ∈ ends d, side v = false) ∧
      (∀ e ∉ D, ∀ x y, ends e = s(x,y) → side x ≠ side y) ∧
      (∀ d ∈ D, ∀ e ∉ D, Adj ends d e → ref d < ref e)
      · obtain ⟨D,side,ref,sm,prop,bound,left,cross,earlier⟩ := cut
        let endsD (d : ↥D) := ends d.val
        have shrunk : Fintype.card (↥D) < n := by
          rw [← card,Fintype.card_coe]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr sm)
        have proj {d f : ↥D} (adj : Adj endsD d f) : Adj ends d.val f.val :=
          ⟨fun he => adj.1 (Subtype.ext he),adj.2⟩
        have chi : chromaticIndex endsD ≤ chromaticIndex ends :=
          chromaticIndex_le_of_coloring endsD (c := fun d => ref d.val)
            (fun _ _ h => prop _ _ (proj h)) (fun d => bound d.val)
        obtain ⟨sub,psub,msub⟩ := list_coloring_of_exact endsD
          (ih _ shrunk V (↥D) rfl endsD (fun d => loop d.val))
          (fun d => L d.val) (fun d => chi.trans_eq (size d.val).symm)
        let seed (e : E) := if h : e ∈ D then sub ⟨e,h⟩ else 0
        have ok (e : E) (h : e ∈ D) : seed e ∈ L e := by simpa [seed,h] using msub ⟨e,h⟩
        have valid (d : E) (hd : d ∈ D) (f : E) (hf : f ∈ D) (a : Adj ends d f) :
            seed d ≠ seed f := by
          have ad : Adj endsD ⟨d,hd⟩ ⟨f,hf⟩ := ⟨fun he => a.1 (congrArg Subtype.val he),a.2⟩
          simpa [seed,hd,hf] using psub _ _ ad
        obtain ⟨c,pc,mc,_⟩ := extend_left ends D side _ ref prop bound left cross earlier L
          (fun e _ => (size e).ge) seed ok valid
        exact ⟨c,pc,mc⟩
      · by_cases inj : Function.Injective ends
        · exact simple V E ends loop inj cut L size
        · exact parallel V E ends loop inj cut L size
  intro V E fi
  exact step _ V E rfl

end OMA.R_wpc_list_edge_colouring_conjecture_R2
