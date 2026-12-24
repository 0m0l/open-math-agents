import OMAStatements.S_mo_471283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471283.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1 & Part 2: general locally finite cellular cochains
    intro Gamma _ G _ _ B d hd_equiv hd_sq hlf
    have hsupp_iff : ∀ (i : ℕ) (φ : (Gamma × B i →₀ ℤ) →+ G),
        (∀ (g h : Gamma) (b : B i),
          φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)) →
        ((∃ C : Set (B i), C.Finite ∧ ∀ (g : Gamma) (b : B i), b ∉ C → φ (Finsupp.single (g, b) 1) = 0) ↔
          {b : B i | φ (Finsupp.single (1, b) 1) ≠ 0}.Finite) := by
      intro i φ hφ
      constructor
      · rintro ⟨C, hC, hzero⟩
        refine hC.subset ?_
        intro b hb
        by_contra hnot
        exact hb (hzero 1 b hnot)
      · intro hfin
        refine ⟨{b : B i | φ (Finsupp.single (1, b) 1) ≠ 0}, hfin, ?_⟩
        intro g b hb
        have h1 : φ (Finsupp.single (1, b) 1) = 0 := not_not.mp hb
        have := hφ g 1 b
        rw [mul_one, h1, smul_zero] at this
        exact this
    have heval_eq : ∀ (i : ℕ) (φ : (Gamma × B i →₀ ℤ) →+ G),
        (∀ (g h : Gamma) (b : B i),
          φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)) →
        ∀ (x : Gamma × B i →₀ ℤ),
          φ x = x.sum (fun p n => n • (p.1 • φ (Finsupp.single (1, p.2) 1))) := by
      intro i φ hφ x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, ha, hb, Finsupp.sum_add_index']
        · intro p; simp
        · intro p n₁ n₂; simp [add_zsmul]
      | single p n =>
        rw [Finsupp.sum_single_index (by simp)]
        have h1 : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by
          ext q; simp
        rw [h1, map_zsmul]
        congr 1
        have hp := hφ p.1 1 p.2
        rw [mul_one] at hp
        simpa [Prod.mk.eta] using hp
    have hd_single_equiv : ∀ (i : ℕ) (g h : Gamma) (b : B (i + 1)) (φ : (Gamma × B i →₀ ℤ) →+ G),
        (∀ (g' h' : Gamma) (c : B i),
          φ (Finsupp.single (g' * h', c) 1) = g' • φ (Finsupp.single (h', c) 1)) →
        (φ.comp (d i)) (Finsupp.single (g * h, b) 1) = g • (φ.comp (d i)) (Finsupp.single (h, b) 1) := by
      intro i g h b φ hφ
      change φ (d i (Finsupp.single (g * h, b) 1)) = g • φ (d i (Finsupp.single (h, b) 1))
      rw [hd_equiv i g h b]
      set y := d i (Finsupp.single (h, b) 1)
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp [Finsupp.mapDomain_add, map_add, ha, hc, smul_add]
      | single p n =>
        rw [Finsupp.mapDomain_single]
        have hs : ∀ (q : Gamma × B i), Finsupp.single q n = n • Finsupp.single q (1 : ℤ) := by
          intro q; ext r; simp
        rw [hs, hs, map_zsmul, map_zsmul, smul_comm g n]
        congr 1
        exact hφ g p.1 p.2
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: characterization, Hc subgroup, iso to B i ->_0 G, finite case
      intro i
      dsimp only
      let isEquiv (φ : (Gamma × B i →₀ ℤ) →+ G) : Prop :=
        ∀ (g h : Gamma) (b : B i),
          φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)
      let hasFinSupp (φ : (Gamma × B i →₀ ℤ) →+ G) : Prop :=
        ∃ C : Set (B i), C.Finite ∧ ∀ (g : Gamma) (b : B i), b ∉ C → φ (Finsupp.single (g, b) 1) = 0
      refine ⟨hsupp_iff i, ?_⟩
      let Hc : AddSubgroup ((Gamma × B i →₀ ℤ) →+ G) :=
        { carrier := {φ | isEquiv φ ∧ hasFinSupp φ}
          zero_mem' := ⟨fun _ _ _ => by simp, ∅, Set.finite_empty, fun _ _ _ => rfl⟩
          add_mem' := fun {φ₁ φ₂} ⟨he₁, C₁, hC₁, hz₁⟩ ⟨he₂, C₂, hC₂, hz₂⟩ =>
            ⟨fun g h b => by simp [he₁ g h b, he₂ g h b, smul_add],
             C₁ ∪ C₂, hC₁.union hC₂,
             fun g b hb => by
               have h1 : b ∉ C₁ := fun h => hb (Or.inl h)
               have h2 : b ∉ C₂ := fun h => hb (Or.inr h)
               simp [hz₁ g b h1, hz₂ g b h2]⟩
          neg_mem' := fun {φ} ⟨he, C, hC, hz⟩ =>
            ⟨fun g h b => by simp [he g h b, smul_neg],
             C, hC, fun g b hb => by simp [hz g b hb]⟩ }
      refine ⟨Hc, fun _ => Iff.rfl, ?_, ?_⟩
      · -- Hc ≃+ (B i →₀ G)
        let toFun (φ : Hc) : B i →₀ G :=
          Finsupp.ofSupportFinite
            (fun b => φ.1 (Finsupp.single (1, b) 1))
            ((hsupp_iff i φ.1 φ.2.1).mp φ.2.2)
        let invHom (f : B i →₀ G) : (Gamma × B i →₀ ℤ) →+ G :=
          Finsupp.liftAddHom fun p =>
            { toFun := fun n => n • (p.1 • f p.2)
              map_zero' := zero_zsmul _
              map_add' := fun n₁ n₂ => add_zsmul _ n₁ n₂ }
        have hinv_single : ∀ f p n, invHom f (Finsupp.single p n) = n • (p.1 • f p.2) := by
          intro f p n; simp [invHom]
        have hinv_mem : ∀ f : B i →₀ G, invHom f ∈ Hc := by
          intro f
          refine ⟨?_, (f.support : Set (B i)), f.support.finite_toSet, ?_⟩
          · intro g h b
            rw [hinv_single, hinv_single, one_zsmul, one_zsmul, mul_smul]
          · intro g b hb
            rw [hinv_single, one_zsmul]
            have : f b = 0 := Finsupp.notMem_support_iff.mp (by simpa using hb)
            rw [this, smul_zero]
        refine ⟨{
          toFun := toFun
          invFun := fun f => ⟨invHom f, hinv_mem f⟩
          map_add' := fun φ ψ => by ext b; simp only [toFun, Finsupp.coe_add, Pi.add_apply, AddSubgroup.coe_add, AddMonoidHom.add_apply]; rfl
          left_inv := fun φ => by
            apply Subtype.ext
            apply Finsupp.addHom_ext
            intro p n
            rw [hinv_single]
            have h1 : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by ext q; simp
            rw [h1, map_zsmul]
            congr 1
            change p.1 • φ.1 (Finsupp.single (1, p.2) 1) = φ.1 (Finsupp.single p 1)
            have := φ.2.1 p.1 1 p.2
            rw [mul_one] at this
            simpa [Prod.mk.eta] using this.symm
          right_inv := fun f => by
            ext b
            change invHom f (Finsupp.single (1, b) 1) = f b
            rw [hinv_single, one_zsmul, one_smul]
        }⟩
      · intro hfin φ
        constructor
        · exact fun h => h.1
        · intro he
          exact ⟨he, (hsupp_iff i φ he).mpr (Set.toFinite _)⟩
    · -- Part 1c: subcomplex closure & delta^2 = 0
      intro i φ hφ ⟨C, hC, hzero⟩
      refine ⟨fun g h e => hd_single_equiv i g h e φ hφ, ?_, ?_⟩
      · refine ⟨⋃ b ∈ C, {e : B (i + 1) | ∃ g : Gamma, d i (Finsupp.single (1, e) 1) (g, b) ≠ 0},
          hC.biUnion (fun b _ => hlf i b), ?_⟩
        intro g e he
        have h1 : (φ.comp (d i)) (Finsupp.single (1, e) 1) = 0 := by
          change φ (d i (Finsupp.single (1, e) 1)) = 0
          rw [heval_eq i φ hφ]
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero ?_
          intro p hp
          have hne : d i (Finsupp.single (1, e) 1) p ≠ 0 := Finsupp.mem_support_iff.mp hp
          have hp2 : p.2 ∉ C := by
            intro hmem
            apply he
            exact Set.mem_biUnion hmem ⟨p.1, by simpa [Prod.mk.eta] using hne⟩
          rw [hzero 1 p.2 hp2, smul_zero, smul_zero]
        have := hd_single_equiv i g 1 e φ hφ
        rw [mul_one, h1, smul_zero] at this
        exact this
      · apply Finsupp.addHom_ext
        intro p n
        change φ (d i (d (i + 1) (Finsupp.single p n))) = 0
        rw [hd_sq, map_zero]
    · -- Part 2: directed union over cofinite subcomplexes
      dsimp only
      refine ⟨?_, ?_⟩
      · intro L₁ L₂ h₁ h₂ hf₁ hf₂
        refine ⟨fun j e p ⟨he₁, he₂⟩ hne => ⟨h₁ j e p he₁ hne, h₂ j e p he₂ hne⟩, ?_⟩
        intro j
        rw [Set.compl_inter]
        exact (hf₁ j).union (hf₂ j)
      · intro i φ hφ
        constructor
        · rintro ⟨C, hC, hzero⟩
          let L : ∀ j, Set (B j) :=
            Nat.rec (if h : i = 0 then cast (congrArg (fun t => Set (B t)) h) Cᶜ else Set.univ)
              (fun j prev =>
                if j + 1 < i then Set.univ
                else if h : i = j + 1 then cast (congrArg (fun t => Set (B t)) h) Cᶜ
                else {e : B (j + 1) | ∀ p, d j (Finsupp.single (1, e) 1) p ≠ 0 → p.2 ∈ prev})
          have hL_lt : ∀ j, j < i → L j = Set.univ := by
            intro j hj
            cases j with
            | zero =>
              have hne : i ≠ 0 := by omega
              simp [L, hne]
            | succ k =>
              simp [L, hj]
          have hL_eq : L i = Cᶜ := by
            cases i with
            | zero => simp [L]
            | succ k => simp [L]
          have hL_gt : ∀ j, i ≤ j →
              L (j + 1) = {e : B (j + 1) | ∀ p, d j (Finsupp.single (1, e) 1) p ≠ 0 → p.2 ∈ L j} := by
            intro j hj
            have h1 : ¬ j + 1 < i := by omega
            have h2 : i ≠ j + 1 := by omega
            simp [L, h1, h2]
          have hL_sub : ∀ j (e : B (j + 1)) (p : Gamma × B j),
              e ∈ L (j + 1) → d j (Finsupp.single (1, e) 1) p ≠ 0 → p.2 ∈ L j := by
            intro j e p he hne
            by_cases hlt : j < i
            · rw [hL_lt j hlt]; trivial
            · push Not at hlt
              rw [hL_gt j hlt] at he
              exact he p hne
          have hL_fin : ∀ j, (L j)ᶜ.Finite := by
            intro j
            induction j with
            | zero =>
              by_cases h : i = 0
              · subst h; rw [hL_eq]; simpa using hC
              · have hlt : 0 < i := by omega
                rw [hL_lt 0 hlt]; simp
            | succ k ih =>
              by_cases h1 : k + 1 < i
              · rw [hL_lt (k + 1) h1]; simp
              · by_cases h2 : i = k + 1
                · subst h2; rw [hL_eq]; simpa using hC
                · have hge : i ≤ k := by omega
                  rw [hL_gt k hge]
                  refine (ih.biUnion (fun b _ => hlf k b)).subset ?_
                  intro e he
                  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at he
                  rcases he with ⟨p, hne, hpnot⟩
                  exact Set.mem_biUnion hpnot ⟨p.1, by simpa [Prod.mk.eta] using hne⟩
          refine ⟨L, hL_sub, hL_fin, ?_⟩
          intro g b hb
          rw [hL_eq] at hb
          exact hzero g b hb
        · rintro ⟨L, _, hLfin, hvan⟩
          exact ⟨(L i)ᶜ, hLfin i, fun g b hb => hvan g b (by simpa using hb)⟩
  · -- Part 3: Counterexample without local finiteness
    let B : ℕ → Type
      | 0 => Bool
      | 1 => ℕ
      | _ + 2 => Empty
    let d0 : (PUnit × ℕ →₀ ℤ) →+ (PUnit × Bool →₀ ℤ) :=
      Finsupp.liftAddHom fun _ =>
        { toFun := fun n => n • (Finsupp.single (PUnit.unit, true) 1 - Finsupp.single (PUnit.unit, false) 1)
          map_zero' := zero_zsmul _
          map_add' := fun a b => add_zsmul _ a b }
    let d : ∀ i, (PUnit × B (i + 1) →₀ ℤ) →+ (PUnit × B i →₀ ℤ)
      | 0 => d0
      | _ + 1 => 0
    let φ : (PUnit × Bool →₀ ℤ) →+ ℤ :=
      Finsupp.liftAddHom fun p =>
        { toFun := fun n => if p.2 then n else 0
          map_zero' := by simp
          map_add' := fun a b => by split_ifs <;> simp }
    refine ⟨B, d, φ, ?_, ?_, ?_⟩
    · intro i x
      cases i <;> simp [d]
    · refine ⟨{true}, Set.finite_singleton true, ?_⟩
      intro g b hb
      cases b
      · simp [φ]
      · exact absurd rfl hb
    · rintro ⟨C', hC', hz'⟩
      have hsub : Set.univ ⊆ C' := by
        intro n _
        by_contra hnot
        have h0 := hz' PUnit.unit n hnot
        change φ (d0 (Finsupp.single (PUnit.unit, n) 1)) = 0 at h0
        simp only [d0, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul, map_sub, φ] at h0
        norm_num at h0
      exact Set.infinite_univ (hC'.subset hsub)
  · -- Part 4: H^0_c for connected locally finite 1-skeleton
    intro Gamma _ G _ _ B d0 hbdry hconn φ hφ hcocyc
    have hstep : ∀ x y : B 0,
        (∃ (e : B 1) (g₁ g₂ : Gamma),
          d0 (Finsupp.single (1, e) 1) = Finsupp.single (g₂, y) 1 - Finsupp.single (g₁, x) 1 ∨
          d0 (Finsupp.single (1, e) 1) = Finsupp.single (g₁, x) 1 - Finsupp.single (g₂, y) 1) →
        (φ (Finsupp.single (1, x) 1) = 0 ↔ φ (Finsupp.single (1, y) 1) = 0) := by
      rintro x y ⟨e, g₁, g₂, h | h⟩
      · have hc : φ (d0 (Finsupp.single (1, e) 1)) = 0 := by
          have := congrArg (fun f => f (Finsupp.single (1, e) 1)) hcocyc
          simpa using this
        rw [h, map_sub, sub_eq_zero] at hc
        have h1 : φ (Finsupp.single (g₁, x) 1) = g₁ • φ (Finsupp.single (1, x) 1) := by
          simpa [mul_one] using hφ g₁ 1 x
        have h2 : φ (Finsupp.single (g₂, y) 1) = g₂ • φ (Finsupp.single (1, y) 1) := by
          simpa [mul_one] using hφ g₂ 1 y
        rw [h1, h2] at hc
        constructor
        · intro hx
          rw [hx, smul_zero] at hc
          exact (smul_eq_zero_iff_eq g₂).mp hc
        · intro hy
          rw [hy, smul_zero] at hc
          exact (smul_eq_zero_iff_eq g₁).mp hc.symm
      · have hc : φ (d0 (Finsupp.single (1, e) 1)) = 0 := by
          have := congrArg (fun f => f (Finsupp.single (1, e) 1)) hcocyc
          simpa using this
        rw [h, map_sub, sub_eq_zero] at hc
        have h1 : φ (Finsupp.single (g₁, x) 1) = g₁ • φ (Finsupp.single (1, x) 1) := by
          simpa [mul_one] using hφ g₁ 1 x
        have h2 : φ (Finsupp.single (g₂, y) 1) = g₂ • φ (Finsupp.single (1, y) 1) := by
          simpa [mul_one] using hφ g₂ 1 y
        rw [h1, h2] at hc
        constructor
        · intro hx
          rw [hx, smul_zero] at hc
          exact (smul_eq_zero_iff_eq g₂).mp hc.symm
        · intro hy
          rw [hy, smul_zero] at hc
          exact (smul_eq_zero_iff_eq g₁).mp hc
    have hzero_prop : ∀ b₁ b₂ : B 0,
        φ (Finsupp.single (1, b₁) 1) = 0 ↔ φ (Finsupp.single (1, b₂) 1) = 0 := by
      intro b₁ b₂
      induction hconn b₁ b₂ with
      | refl => rfl
      | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
    have hvan_all : ∀ b₀ : B 0, φ (Finsupp.single (1, b₀) 1) = 0 → φ = 0 := by
      intro b₀ hb₀
      apply Finsupp.addHom_ext
      intro p n
      have h1 : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by ext q; simp
      rw [h1, map_zsmul]
      have hp := hφ p.1 1 p.2
      rw [mul_one] at hp
      have hp0 : φ (Finsupp.single (1, p.2) 1) = 0 := (hzero_prop b₀ p.2).mp hb₀
      have hpeq : φ (Finsupp.single p 1) = 0 := by
        have : φ (Finsupp.single (p.1, p.2) 1) = 0 := by rw [hp, hp0, smul_zero]
        simpa [Prod.mk.eta] using this
      rw [hpeq, smul_zero]
      simp
    refine ⟨?_, ?_, hvan_all⟩
    · by_cases h : ∃ b : B 0, φ (Finsupp.single (1, b) 1) = 0
      · left; rcases h with ⟨b₀, hb₀⟩; exact fun b => (hzero_prop b₀ b).mp hb₀
      · right; push Not at h; exact h
    · intro hinf ⟨C, hC, hz⟩
      by_contra hne
      have hnot : ¬ Set.univ ⊆ C := fun hsub => Set.infinite_univ (hC.subset hsub)
      rcases Set.not_subset.mp hnot with ⟨b₀, _, hb₀⟩
      exact hne (hvan_all b₀ (hz 1 b₀ hb₀))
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
    have hconst_int : ∀ (f : ℤ → ℤ), (∀ n : ℤ, f (n + 1) = f n) → ∀ n : ℤ, f n = f 0 := by
      intro f hf n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [hf k, ih]
      | pred k ih =>
        have := hf (-(k : ℤ) - 1)
        have heq : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
        rw [heq] at this
        rw [← this, ih]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- δc.ker = ⊥
      rw [eq_bot_iff]
      intro f hf
      have hstep : ∀ n : ℤ, f (n + 1) = f n := by
        intro n
        have := congrArg (fun g : ℤ →₀ ℤ => g n) hf
        simp at this
        linarith
      have hc : ∀ n : ℤ, f n = f 0 := hconst_int f hstep
      have h0 : f 0 = 0 := by
        by_contra hne
        have hsub : Set.univ ⊆ (f.support : Set ℤ) := by
          intro n _
          rw [Finset.mem_coe, Finsupp.mem_support_iff, hc n]
          exact hne
        exact Set.infinite_univ (f.support.finite_toSet.subset hsub)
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
          change S (δc f) = 0
          change (f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) - f).sum (fun _ v => v) = 0
          have hsub : ∀ a b : ℤ →₀ ℤ, S (a - b) = S a - S b := map_sub S
          change S (f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) - f) = 0
          rw [hsub, sub_eq_zero]
          have hshift : (f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1))).sum (fun _ v => v) =
              f.sum (fun _ v => v) := by
            let e : ℤ ≃ ℤ := Equiv.addRight 1
            have he : f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) =
                f.equivMapDomain e.symm := by
              ext n; simp [e, Finsupp.equivMapDomain_apply]
            rw [he, Finsupp.sum_equivMapDomain]
          exact hshift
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
      have hsurj : Function.Surjective S := by
        intro z
        refine ⟨Finsupp.single 0 z, ?_⟩
        change (Finsupp.single (0 : ℤ) z).sum (fun _ v => v) = z
        exact Finsupp.sum_single_index rfl
      rw [hker]
      exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective S hsurj⟩
    · -- δ.ker ≃+ ℤ
      refine ⟨{
        toFun := fun f => f.1 0
        invFun := fun z => ⟨fun _ => z, by ext n; simp⟩
        map_add' := fun _ _ => rfl
        left_inv := fun f => by
          apply Subtype.ext
          ext n
          exact (hconst_int f.1 (fun k => by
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
