import OMAStatements.S_mo_471283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471283.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1 & Part 2: general locally finite cellular cochains
    intro Gamma _ G _ _ B d hd_equiv hd_sq hlf
    have hsupp_iff : ∀ i (φ : (Gamma × B i →₀ ℤ) →+ G),
        (∀ (g h : Gamma) (b : B i), φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)) →
        ((∃ C : Set (B i), C.Finite ∧ ∀ g b, b ∉ C → φ (Finsupp.single (g, b) 1) = 0) ↔
          {b | φ (Finsupp.single (1, b) 1) ≠ 0}.Finite) :=
      fun i φ hφ => ⟨fun ⟨C, hC, hz⟩ => hC.subset fun b => not_imp_comm.1 (hz 1 b),
        fun hf => ⟨_, hf, fun g b hb => by simpa [not_not.1 hb] using hφ g 1 b⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: characterization, Hc subgroup, iso to B i ->_0 G, finite case
      intro i isEquiv hasFinSupp
      exact ⟨hsupp_iff i, {
        carrier := {φ | isEquiv φ ∧ hasFinSupp φ}
        zero_mem' := ⟨fun _ _ _ => by simp, _, Set.finite_empty, fun _ _ _ => rfl⟩
        add_mem' := fun ⟨he₁, C₁, hC₁, hz₁⟩ ⟨he₂, C₂, hC₂, hz₂⟩ =>
          ⟨fun g h b => by simp [he₁ g h b, he₂ g h b, smul_add], _, hC₁.union hC₂,
            fun g b hb => by simp [hz₁ g b (hb ∘ Or.inl), hz₂ g b (hb ∘ Or.inr)]⟩
        neg_mem' := fun ⟨he, C, hC, hz⟩ =>
          ⟨fun g h b => by simp [he g h b, smul_neg], C, hC, fun g b hb => by simp [hz g b hb]⟩ },
        fun _ => Iff.rfl, ⟨{
          toFun := fun φ => Finsupp.ofSupportFinite (fun b => φ.1 (Finsupp.single (1, b) 1))
            (id ((hsupp_iff i φ.1 φ.2.1).1 φ.2.2))
          invFun := fun f => ⟨Finsupp.liftAddHom fun p => zmultiplesHom G (p.1 • f p.2),
            fun g h b => by simp [mul_smul], _, f.support.finite_toSet,
            fun g b hb => by simpa [smul_eq_zero_iff_eq] using hb⟩
          map_add' := fun _ _ => Finsupp.ext fun _ => rfl
          left_inv := fun φ => Subtype.ext <| Finsupp.addHom_ext' fun ⟨g, b⟩ =>
            AddMonoidHom.ext_int <| by simpa [Finsupp.ofSupportFinite_coe] using (φ.2.1 g 1 b).symm
          right_inv := fun f => Finsupp.ext fun b => by simp [Finsupp.ofSupportFinite_coe] }⟩,
        fun _ φ => ⟨And.left, fun he => ⟨he, (hsupp_iff i φ he).2 (Set.toFinite _)⟩⟩⟩
    · -- Part 1c: subcomplex closure & delta^2 = 0
      intro i φ hφ ⟨C, hC, hzero⟩
      have hs : ∀ p n, φ (Finsupp.single p n) = n • φ (Finsupp.single p 1) :=
        fun p n => (φ.comp (Finsupp.singleAddHom p)).apply_int _ n
      have hv : ∀ x : Gamma × B i →₀ ℤ, (∀ p ∈ x.support, p.2 ∉ C) → φ x = 0 := fun x hx => by
        rw [← x.sum_single, map_finsuppSum]
        exact Finset.sum_eq_zero fun ⟨g, b⟩ hp => (hs _ _).trans (by rw [hzero g b (hx _ hp), smul_zero])
      refine ⟨?q, (hsupp_iff _ _ ?q).2 ((hC.biUnion fun b _ => hlf i b).subset fun e he =>
        of_not_not fun hn => he (hv _ fun p hp hc =>
          hn (Set.mem_biUnion hc ⟨p.1, Finsupp.mem_support_iff.1 hp⟩))), by ext; simp [hd_sq]⟩
      intro g h e
      simp only [AddMonoidHom.comp_apply, hd_equiv]
      induction d i (Finsupp.single (h, e) 1) using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp [Finsupp.mapDomain_add, ha, hc, smul_add]
      | single p n => rw [Finsupp.mapDomain_single, hs, hs p, hφ, smul_comm g n]
    · -- Part 2: directed union over cofinite subcomplexes
      dsimp only
      refine ⟨fun L₁ L₂ h₁ h₂ hf₁ hf₂ => ⟨fun j e p ⟨he₁, he₂⟩ hne => ⟨h₁ j e p he₁ hne, h₂ j e p he₂ hne⟩,
        fun j => by rw [Set.compl_inter]; exact (hf₁ j).union (hf₂ j)⟩,
        fun i φ hφ => ⟨?_, fun ⟨L, _, hLfin, hvan⟩ => ⟨_, hLfin i, fun g b hb => hvan g b (not_not.1 hb)⟩⟩⟩
      rintro ⟨C, hC, hzero⟩
      let A : ∀ j, Set (B j) := fun j =>
        if h : i = j then cast (congrArg (fun t => Set (B t)) h) Cᶜ else Set.univ
      let L : ∀ j, Set (B j) := Nat.rec (A 0) fun j s =>
        A (j + 1) ∩ {e | ∀ p, d j (Finsupp.single (1, e) 1) p ≠ 0 → p.2 ∈ s}
      have hA : ∀ j, (A j)ᶜ.Finite := fun j => by
        by_cases h : i = j
        · subst h; simpa [A] using hC
        · simp [A, h]
      have hLA : ∀ j, L j ⊆ A j := fun j => by cases j; exacts [subset_rfl, Set.inter_subset_left]
      refine ⟨L, fun j e p he hne => (he : e ∈ _ ∩ _).2 p hne, fun j => ?_,
        fun g b hb => hzero g b (by simpa [A] using hLA i hb)⟩
      induction j with
      | zero => exact hA 0
      | succ k ih =>
        show Set.Finite (_ ∩ _)ᶜ
        rw [Set.compl_inter]
        refine (hA _).union ((ih.biUnion fun b _ => hlf k b).subset fun e he => ?_)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at he
        rcases he with ⟨p, hne, hpnot⟩
        exact Set.mem_biUnion hpnot ⟨p.1, by simpa [Prod.mk.eta] using hne⟩
  · -- Part 3: Counterexample without local finiteness
    let B : ℕ → Type
      | 0 => Bool
      | 1 => ℕ
      | _ + 2 => Empty
    let d0 : (PUnit × ℕ →₀ ℤ) →+ (PUnit × Bool →₀ ℤ) :=
      Finsupp.liftAddHom fun _ => zmultiplesHom _ (Finsupp.single (PUnit.unit, true) 1 - Finsupp.single (PUnit.unit, false) 1)
    let d : ∀ i, (PUnit × B (i + 1) →₀ ℤ) →+ (PUnit × B i →₀ ℤ)
      | 0 => d0
      | _ + 1 => 0
    let φ : (PUnit × Bool →₀ ℤ) →+ ℤ := Finsupp.applyAddHom (PUnit.unit, true)
    exact ⟨B, d, φ, fun i x => by cases i <;> simp [d],
      ⟨{true}, Set.finite_singleton true, fun g b hb => by cases b <;> simp_all [φ]⟩,
      fun ⟨C', hC', hz'⟩ => Set.infinite_univ (hC'.subset fun n _ =>
        of_not_not fun hn => by simpa [d, d0, φ] using hz' ⟨⟩ n hn)⟩
  · -- Part 4: H^0_c for connected locally finite 1-skeleton
    intro Gamma _ G _ _ B d0 _ hconn φ hφ hcocyc
    have hz : ∀ g b, φ (Finsupp.single (g, b) 1) = 0 ↔ φ (Finsupp.single (1, b) 1) = 0 :=
      fun g b => by rw [← mul_one g, hφ, smul_eq_zero_iff_eq]
    have hzero_prop : ∀ b₁ b₂ : B 0,
        φ (Finsupp.single (1, b₁) 1) = 0 ↔ φ (Finsupp.single (1, b₂) 1) = 0 := by
      intro b₁ b₂
      induction hconn b₁ b₂ with
      | refl => rfl
      | tail _ hxy ih =>
        obtain ⟨e, g₁, g₂, h⟩ := hxy
        have := DFunLike.congr_fun hcocyc (Finsupp.single (1, e) 1)
        rcases h with h | h <;> simp [h, sub_eq_zero] at this <;> rw [ih, ← hz g₁, ← hz g₂, this]
    have hvan_all : ∀ b₀ : B 0, φ (Finsupp.single (1, b₀) 1) = 0 → φ = 0 := fun b₀ hb₀ =>
      Finsupp.addHom_ext' fun ⟨g, b⟩ => AddMonoidHom.ext_int ((hz g b).2 ((hzero_prop b₀ b).1 hb₀))
    exact ⟨or_iff_not_imp_left.2 fun h b hb => h fun c => (hzero_prop b c).1 hb,
      fun _ ⟨C, hC, hz'⟩ => let ⟨b, hb⟩ := hC.infinite_compl.nonempty; hvan_all b (hz' 1 b hb), hvan_all⟩
  · -- Part 5: Real line calculation H^0_c = 0, H^1_c ≃+ Z, H^0 ≃+ Z, H^1 = 0
    dsimp only
    let δc : (ℤ →₀ ℤ) →+ (ℤ →₀ ℤ) :=
      { toFun := fun f =>
          f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) - f
        map_zero' := by simp
        map_add' := fun f g => by ext n; simp; ring }
    let δ : (ℤ → ℤ) →+ (ℤ → ℤ) :=
      { toFun := fun f n => f (n + 1) - f n
        map_zero' := by ext n; simp
        map_add' := fun f g => by ext n; simp; ring }
    have hconst_int : ∀ (f : ℤ → ℤ), (∀ n : ℤ, f (n + 1) = f n) → ∀ n : ℤ, f n = f 0 :=
      fun f hf n => by simpa using Function.Periodic.int_mul hf n 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- δc.ker = ⊥
      rw [eq_bot_iff]
      intro f hf
      have hc : ∀ n : ℤ, f n = f 0 := hconst_int f fun n => by
        have := congrArg (fun g : ℤ →₀ ℤ => g n) hf
        simp at this
        linarith
      have h0 : f 0 = 0 := by
        by_contra hne
        exact Set.infinite_univ (f.support.finite_toSet.subset fun n _ => by simp [hc n, hne])
      ext n
      rw [hc n, h0]
      simp
    · -- (ℤ →₀ ℤ) ⧸ δc.range ≃+ ℤ
      let S : (ℤ →₀ ℤ) →+ ℤ :=
        { toFun := fun f => f.sum (fun _ v => v)
          map_zero' := by simp
          map_add' := fun f g => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl) }
      have hker : δc.range = S.ker := by
        ext φ
        constructor
        · rintro ⟨f, rfl⟩
          change S (f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) - f) = 0
          rw [map_sub, sub_eq_zero]
          have he : f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) =
              f.equivMapDomain (Equiv.addRight 1).symm := by
            ext n; simp [Finsupp.equivMapDomain_apply]
          rw [he]
          exact Finsupp.sum_equivMapDomain (Equiv.addRight 1).symm f fun _ v => v
        · intro hφ
          change S φ = 0 at hφ
          by_cases hne : φ.support.Nonempty
          · let a : ℤ := φ.support.min' hne
            let b : ℤ := φ.support.max' hne
            let g : ℤ → ℤ := fun k => ∑ j ∈ Finset.Ico a k, φ j
            have hg_zero : ∀ k : ℤ, k ∉ Finset.Icc (a + 1) b → g k = 0 := by
              intro k hk
              rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
              rcases hk with hlt | hgt
              · have : Finset.Ico a k = ∅ := Finset.Ico_eq_empty (by omega)
                simp [g, this]
              · have hsub : φ.support ⊆ Finset.Ico a k := by
                  intro j hj
                  rw [Finset.mem_Ico]
                  exact ⟨Finset.min'_le _ _ hj, lt_of_le_of_lt (Finset.le_max' _ _ hj) hgt⟩
                have : g k = S φ := by
                  change ∑ j ∈ Finset.Ico a k, φ j = φ.sum (fun _ v => v)
                  rw [Finsupp.sum]
                  symm
                  exact Finset.sum_subset hsub (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
                rw [this, hφ]
            let f : ℤ →₀ ℤ :=
              { support := (Finset.Icc (a + 1) b).filter (fun k => g k ≠ 0)
                toFun := g
                mem_support_toFun := fun k => by
                  simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  intro hgk
                  by_contra hnot
                  exact hgk (hg_zero k hnot) }
            refine ⟨f, ?_⟩
            ext n
            change g (n + 1) - g n = φ n
            by_cases hna : n < a
            · have h1 : Finset.Ico a (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
              have h2 : Finset.Ico a n = ∅ := Finset.Ico_eq_empty (by omega)
              have hφn : φ n = 0 := by
                by_contra hz
                have := Finset.min'_le φ.support n (Finsupp.mem_support_iff.mpr hz)
                omega
              simp [g, h1, h2, hφn]
            · push Not at hna
              have hIco : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
                ext j; simp [Finset.mem_Ico]; omega
              have hnotin : n ∉ Finset.Ico a n := by simp
              simp [g, hIco, hnotin]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨0, ?_⟩
            rw [map_zero]
            symm
            exact Finsupp.support_eq_empty.mp hne
      rw [hker]
      exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective S fun z =>
        ⟨Finsupp.single 0 z, (Finsupp.sum_single_index rfl : (Finsupp.single (0 : ℤ) z).sum (fun _ v => v) = z)⟩⟩
    · -- δ.ker ≃+ ℤ
      refine ⟨{
        toFun := fun f => f.1 0
        invFun := fun z => ⟨fun _ => z, by ext n; simp⟩
        map_add' := fun _ _ => rfl
        left_inv := fun f => Subtype.ext <| funext fun n => (hconst_int f.1 (fun k => by
          have := congrArg (fun g : ℤ → ℤ => g k) f.2
          simp at this
          linarith) n).symm
        right_inv := fun _ => rfl
      }⟩
    · -- δ.range = ⊤
      rw [eq_top_iff]
      intro g _
      let f : ℤ → ℤ := fun n =>
        if 0 ≤ n then ∑ k ∈ Finset.range n.toNat, g (k : ℤ)
        else - ∑ k ∈ Finset.range (-n).toNat, g (-(k : ℤ) - 1)
      refine ⟨f, ?_⟩
      ext n
      change f (n + 1) - f n = g n
      by_cases h0 : 0 ≤ n
      · have h1 : 0 ≤ n + 1 := by omega
        have ht : (n + 1).toNat = n.toNat + 1 := by omega
        simp only [f, h0, h1, ↓reduceIte, ht, Finset.sum_range_succ, add_sub_cancel_left]
        congr 1
        omega
      · by_cases hm : n = -1
        · subst hm
          simp [f]
        · have h1 : ¬ 0 ≤ n + 1 := by omega
          have ht : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
          simp only [f, h0, h1, ↓reduceIte, ht, Finset.sum_range_succ]
          have heq : -(((-(n + 1)).toNat : ℤ)) - 1 = n := by omega
          rw [heq]
          ring
