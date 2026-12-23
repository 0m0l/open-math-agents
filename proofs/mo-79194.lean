import OMAStatements.S_mo_79194
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_79194

theorem x79_part2 (E₁ B₁ E₂ B₂ N L : Type)
       [TopologicalSpace E₁] [TopologicalSpace B₁]
       [TopologicalSpace E₂] [TopologicalSpace B₂]
       [TopologicalSpace N] [TopologicalSpace L]
       (p₁ : E₁ → B₁) (p₂ : E₂ → B₂) (pN : N → L)
       (f₁ : E₁ → N) (fB₁ : B₁ → L) (f₂ : E₂ → N) (fB₂ : B₂ → L)
       (hf₁ : IsBundleHom p₁ pN f₁ fB₁) (hf₂ : IsBundleHom p₂ pN f₂ fB₂)
       (hc₁ : Continuous p₁) (hc₂ : Continuous p₂) :
       Continuous (bundlePullbackProj hf₁.2.2 hf₂.2.2) ∧
       ∀ (W C : Type) [TopologicalSpace W] [TopologicalSpace C]
         (q : W → C) (g₁ : W → E₁) (gB₁ : C → B₁) (g₂ : W → E₂) (gB₂ : C → B₂),
         IsBundleHom q p₁ g₁ gB₁ → IsBundleHom q p₂ g₂ gB₂ →
         (∀ w, f₁ (g₁ w) = f₂ (g₂ w)) → (∀ c, fB₁ (gB₁ c) = fB₂ (gB₂ c)) →
         ∃! (h : (W → PullbackSpace f₁ f₂) × (C → PullbackSpace fB₁ fB₂)),
           IsBundleHom q (bundlePullbackProj hf₁.2.2 hf₂.2.2) h.1 h.2 ∧
           (∀ w, (h.1 w).1.1 = g₁ w) ∧ (∀ w, (h.1 w).1.2 = g₂ w) ∧
           (∀ c, (h.2 c).1.1 = gB₁ c) ∧ (∀ c, (h.2 c).1.2 = gB₂ c) := by
  refine ⟨?_, ?_⟩
  · unfold bundlePullbackProj
    exact Continuous.subtype_mk ((hc₁.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hc₂.comp (continuous_snd.comp continuous_subtype_val))) _
  intro W C _ _ q g₁ gB₁ g₂ gB₂ hg₁ hg₂ hw hc
  refine ⟨(fun w => ⟨(g₁ w, g₂ w), hw w⟩, fun c => ⟨(gB₁ c, gB₂ c), hc c⟩), ⟨⟨?_, ?_, ?_⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  · exact Continuous.subtype_mk (hg₁.1.prodMk hg₂.1) _
  · exact Continuous.subtype_mk (hg₁.2.1.prodMk hg₂.2.1) _
  · intro w
    apply Subtype.ext
    simp only [bundlePullbackProj]
    rw [hg₁.2.2 w, hg₂.2.2 w]
  · rintro ⟨h1, h2⟩ ⟨_, e1, e2, e3, e4⟩
    simp only at e1 e2 e3 e4
    refine Prod.ext (funext fun w => Subtype.ext (Prod.ext (e1 w) (e2 w)))
      (funext fun c => Subtype.ext (Prod.ext (e3 c) (e4 c)))

theorem x79_univ1 (M₁ M₂ N : Type)
       [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
       (p₁ : M₁ → N) (p₂ : M₂ → N) :
       (∀ (T : Type) [TopologicalSpace T] (g₁ : T → M₁) (g₂ : T → M₂),
         Continuous g₁ → Continuous g₂ → (∀ t, p₁ (g₁ t) = p₂ (g₂ t)) →
         ∃! (h : T → PullbackSpace p₁ p₂),
           Continuous h ∧ (∀ t, (h t).1.1 = g₁ t) ∧ (∀ t, (h t).1.2 = g₂ t)) := by
  intro T _ g₁ g₂ hg₁ hg₂ ht
  refine ⟨fun t => ⟨(g₁ t, g₂ t), ht t⟩, ⟨Continuous.subtype_mk (hg₁.prodMk hg₂) _,
    fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro h ⟨_, e1, e2⟩
  exact funext fun t => Subtype.ext (Prod.ext (e1 t) (e2 t))

theorem x79_part3a (K : Type) [CommRing K] [TopologicalSpace K]
       (h01 : (0 : K) ≠ 1) (hdom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
       (hmul : Continuous (fun p : K × K => p.1 * p.2)) (hopen : ¬ IsOpen ({(0 : K)} : Set K)) :
       let f₁ : K × K → K × K := fun p => (p.1, p.1 * p.2)
       let f₂ : K × Unit → K × K := fun p => (p.1, 0)
       IsBundleHom Prod.fst Prod.fst f₁ id ∧ IsBundleHom Prod.fst Prod.fst f₂ id ∧
       ∀ (F : Type) [TopologicalSpace F],
         ¬ IsLocTrivBundle (F := F) (fun q : PullbackSpace f₁ f₂ => q.1.1.1) := by
  intro f₁ f₂
  refine ⟨⟨continuous_fst.prodMk hmul, continuous_id, fun _ => rfl⟩,
    ⟨continuous_fst.prodMk continuous_const, continuous_id, fun _ => rfl⟩, ?_⟩
  intro F _ hloc
  obtain ⟨U, hU, h0U, φ, ψ, _, _, hl, hr, hp⟩ := hloc.2 0
  have hx : ∃ x ∈ U, x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hopen
    have : U = {0} := by
      ext y; constructor
      · intro hy; exact hcon y hy
      · intro hy; rw [Set.mem_singleton_iff.1 hy]; exact h0U
    rw [← this]; exact hU
  obtain ⟨x, hxU, hx0⟩ := hx
  -- fiber over x is a singleton
  have hfib : ∀ y : U × F, y.1.1 = x →
      (ψ y).1.1.1.1 = x ∧ (ψ y).1.1.1.2 = 0 ∧ (ψ y).1.1.2.1 = x := by
    intro y hy
    have h1 : (φ (ψ y)).1.1 = (ψ y).1.1.1.1 := hp (ψ y)
    rw [hr] at h1
    have hb : (ψ y).1.1.1.1 = x := by rw [← h1, hy]
    have hq := (ψ y).1.2
    simp only [f₁, f₂, Prod.mk.injEq] at hq
    refine ⟨hb, ?_, ?_⟩
    · rcases hdom _ _ hq.2 with h | h
      · exact absurd (hb ▸ h) hx0
      · exact h
    · rw [← hq.1, hb]
  have hsub : ∀ a b : F, a = b := by
    intro a b
    have ha := hfib (⟨x, hxU⟩, a) rfl
    have hb := hfib (⟨x, hxU⟩, b) rfl
    have heq : ψ (⟨x, hxU⟩, a) = ψ (⟨x, hxU⟩, b) := by
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext (Prod.ext (ha.1.trans hb.1.symm) (ha.2.1.trans hb.2.1.symm))
        (Prod.ext (ha.2.2.trans hb.2.2.symm) rfl)
    have := congrArg φ heq
    rw [hr, hr] at this
    exact (Prod.mk.inj this).2
  let q : K → {e : PullbackSpace f₁ f₂ // e.1.1.1 ∈ U} := fun v =>
    ⟨⟨((0, v), (0, ())), by simp [f₁, f₂]⟩, h0U⟩
  have hq : φ (q 0) = φ (q 1) := by
    refine Prod.ext (Subtype.ext ?_) (hsub _ _)
    exact (hp (q 0)).trans (hp (q 1)).symm
  have := congrArg ψ hq
  rw [hl, hl] at this
  have h2 := congrArg (fun e => e.1.1.1.2) this
  exact h01 h2

theorem x79_part3b : ∃ (K : Type) (_ : CommRing K) (_ : TopologicalSpace K),
       (0 : K) ≠ 1 ∧ (∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) ∧
       Continuous (fun p : K × K => p.1 * p.2) ∧ ¬ IsOpen ({(0 : K)} : Set K) := by
  refine ⟨ℤ, inferInstance, ⊤, by norm_num, fun x y h => mul_eq_zero.mp h, continuous_top, ?_⟩
  intro h
  rw [TopologicalSpace.isOpen_top_iff] at h
  rcases h with h | h
  · exact (Set.singleton_ne_empty (0 : ℤ)) h
  · have : (1 : ℤ) ∈ ({0} : Set ℤ) := by rw [h]; trivial
    simp at this

theorem x79_fp {M₁ M₂ N F₁ F₂ : Type}
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    {p₁ : M₁ → N} {p₂ : M₂ → N} (hc₁ : Continuous p₁) {U₁ U₂ : Set N}
    (φ₁ : {e // p₁ e ∈ U₁} → U₁ × F₁) (ψ₁ : U₁ × F₁ → {e // p₁ e ∈ U₁})
    (hφ₁ : Continuous φ₁) (hψ₁ : Continuous ψ₁) (hl₁ : ∀ x, ψ₁ (φ₁ x) = x)
    (hr₁ : ∀ y, φ₁ (ψ₁ y) = y) (hp₁ : ∀ x, (φ₁ x).1.1 = p₁ x.1)
    (φ₂ : {e // p₂ e ∈ U₂} → U₂ × F₂) (ψ₂ : U₂ × F₂ → {e // p₂ e ∈ U₂})
    (hφ₂ : Continuous φ₂) (hψ₂ : Continuous ψ₂) (hl₂ : ∀ x, ψ₂ (φ₂ x) = x)
    (hr₂ : ∀ y, φ₂ (ψ₂ y) = y) (hp₂ : ∀ x, (φ₂ x).1.1 = p₂ x.1) :
    ∃ (φ : {q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂} → ↥(U₁ ∩ U₂) × (F₁ × F₂))
      (ψ : ↥(U₁ ∩ U₂) × (F₁ × F₂) → {q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂}),
      Continuous φ ∧ Continuous ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      (∀ x, (φ x).1.1 = pullbackProj x.1) ∧
      (∀ y, (ψ y).1.1 = ((ψ₁ (Set.inclusion Set.inter_subset_left y.1, y.2.1)).1,
        (ψ₂ (Set.inclusion Set.inter_subset_right y.1, y.2.2)).1)) := by
  have hb₁ : ∀ z, p₁ (ψ₁ z).1 = z.1.1 := fun z => by rw [← hp₁, hr₁]
  have hb₂ : ∀ z, p₂ (ψ₂ z).1 = z.1.1 := fun z => by rw [← hp₂, hr₂]
  let φ : {q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂} → ↥(U₁ ∩ U₂) × (F₁ × F₂) :=
    fun x => (⟨pullbackProj x.1, x.2⟩, ((φ₁ ⟨x.1.1.1, x.2.1⟩).2,
      (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2))
  let ψ : ↥(U₁ ∩ U₂) × (F₁ × F₂) → {q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂} :=
    fun y => ⟨⟨((ψ₁ (Set.inclusion Set.inter_subset_left y.1, y.2.1)).1,
      (ψ₂ (Set.inclusion Set.inter_subset_right y.1, y.2.2)).1), by rw [hb₁, hb₂]⟩,
      by
        show p₁ (ψ₁ (Set.inclusion Set.inter_subset_left y.1, y.2.1)).1 ∈ U₁ ∩ U₂
        rw [hb₁]; exact y.1.2⟩
  have hcP : Continuous (fun x : {q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂} =>
      pullbackProj x.1) :=
    hc₁.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, fun x => rfl, fun y => rfl⟩
  · refine Continuous.prodMk (Continuous.subtype_mk hcP _) (Continuous.prodMk ?_ ?_)
    · exact continuous_snd.comp (hφ₁.comp (Continuous.subtype_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
    · exact continuous_snd.comp (hφ₂.comp (Continuous.subtype_mk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact continuous_subtype_val.comp (hψ₁.comp (Continuous.prodMk
        ((continuous_inclusion (Set.inter_subset_left (s := U₁) (t := U₂))).comp continuous_fst)
        (continuous_fst.comp continuous_snd)))
    · exact continuous_subtype_val.comp (hψ₂.comp (Continuous.prodMk
        ((continuous_inclusion (Set.inter_subset_right (s := U₁) (t := U₂))).comp continuous_fst)
        (continuous_snd.comp continuous_snd)))
  · intro x
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ ?_
    · show (ψ₁ (Set.inclusion Set.inter_subset_left ⟨pullbackProj x.1, x.2⟩,
        (φ₁ ⟨x.1.1.1, x.2.1⟩).2)).1 = x.1.1.1
      have e : (Set.inclusion Set.inter_subset_left ⟨pullbackProj x.1, x.2⟩,
          (φ₁ ⟨x.1.1.1, x.2.1⟩).2) = φ₁ ⟨x.1.1.1, x.2.1⟩ :=
        Prod.ext (Subtype.ext (by rw [hp₁]; rfl)) rfl
      rw [e, hl₁]
    · show (ψ₂ (Set.inclusion Set.inter_subset_right ⟨pullbackProj x.1, x.2⟩,
        (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2)).1 = x.1.1.2
      have e : (Set.inclusion Set.inter_subset_right ⟨pullbackProj x.1, x.2⟩,
          (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2) =
          φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩ :=
        Prod.ext (Subtype.ext (by rw [hp₂]; exact x.1.2)) rfl
      rw [e, hl₂]
  · intro y
    refine Prod.ext (Subtype.ext (hb₁ _)) (Prod.ext ?_ ?_)
    · show (φ₁ ⟨(ψ₁ (Set.inclusion Set.inter_subset_left y.1, y.2.1)).1, _⟩).2 = y.2.1
      rw [hr₁]
    · show (φ₂ ⟨(ψ₂ (Set.inclusion Set.inter_subset_right y.1, y.2.2)).1, _⟩).2 = y.2.2
      rw [hr₂]

theorem x79_part1 (M₁ M₂ N F₁ F₂ : Type)
       [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
       [TopologicalSpace F₁] [TopologicalSpace F₂]
       (p₁ : M₁ → N) (p₂ : M₂ → N)
       (h₁ : IsLocTrivBundle (F := F₁) p₁) (h₂ : IsLocTrivBundle (F := F₂) p₂) :
       IsLocTrivBundle (F := F₁ × F₂) (pullbackProj (f := p₁) (g := p₂)) := by
  refine ⟨h₁.1.comp (continuous_fst.comp continuous_subtype_val), fun b => ?_⟩
  obtain ⟨U₁, hU₁, hb₁, φ₁, ψ₁, a1, a2, a3, a4, a5⟩ := h₁.2 b
  obtain ⟨U₂, hU₂, hb₂, φ₂, ψ₂, c1, c2, c3, c4, c5⟩ := h₂.2 b
  obtain ⟨φ, ψ, d1, d2, d3, d4, d5, -⟩ :=
    x79_fp h₁.1 φ₁ ψ₁ a1 a2 a3 a4 a5 φ₂ ψ₂ c1 c2 c3 c4 c5
  exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hb₁, hb₂⟩, φ, ψ, d1, d2, d3, d4, d5⟩

theorem x79_part5 (K : Type) [CommRing K]
       (M₁ M₂ N L V₁ V₂ : Type)
       [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
       [TopologicalSpace V₁] [TopologicalSpace V₂]
       [AddCommMonoid V₁] [Module K V₁]
       [AddCommMonoid V₂] [Module K V₂]
       (p₁ : M₁ → N) (zero₁ : N → M₁) (add₁ : M₁ → M₁ → M₁) (smul₁ : K → M₁ → M₁)
       (p₂ : M₂ → N) (zero₂ : N → M₂) (add₂ : M₂ → M₂ → M₂) (smul₂ : K → M₂ → M₂)
       (pN : N → L)
       (hp₁ : IsLocTrivVecBundle K (V := V₁) p₁ zero₁ add₁ smul₁)
       (hp₂ : IsLocTrivVecBundle K (V := V₂) p₂ zero₂ add₂ smul₂) :
       (∃ (addW : PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂),
         (∀ q₁ q₂, pullbackProj q₁ = pullbackProj q₂ →
           (addW q₁ q₂).1 = (add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2)) ∧
         IsLocTrivVecBundle K (V := V₁ × V₂) (pullbackProj (f := p₁) (g := p₂))
           (whitneyZero zero₁ zero₂ hp₁.2.1 hp₂.2.1)
           addW
           (whitneySmul smul₁ smul₂ hp₁.2.2.2.1 hp₂.2.2.2.1)) ∧
       ∀ (ℓ : L) (n₁ n₂ : N), pN n₁ = ℓ → pN n₂ = ℓ → n₁ ≠ n₂ →
         ¬ ∃ (z : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ }),
           ∀ (x : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ }),
             whitneySmul smul₁ smul₂ hp₁.2.2.2.1 hp₂.2.2.2.1 (0 : K) x.1 = z.1 := by
  classical
  refine ⟨?_, ?_⟩
  · have hadd : ∀ q₁ q₂ : PullbackSpace p₁ p₂, pullbackProj q₁ = pullbackProj q₂ →
        p₁ (add₁ q₁.1.1 q₂.1.1) = p₂ (add₂ q₁.1.2 q₂.1.2) := by
      intro q₁ q₂ h
      have h' : p₁ q₁.1.1 = p₁ q₂.1.1 := h
      rw [hp₁.2.2.1 _ _ h', hp₂.2.2.1 _ _ (by rw [← q₁.2, ← q₂.2]; exact h'), q₁.2]
    let addW : PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ :=
      fun q₁ q₂ => if h : pullbackProj q₁ = pullbackProj q₂ then
        ⟨(add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2), hadd q₁ q₂ h⟩ else q₁
    have haddW : ∀ q₁ q₂, pullbackProj q₁ = pullbackProj q₂ →
        (addW q₁ q₂).1 = (add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2) := by
      intro q₁ q₂ h
      simp only [addW, dif_pos h]
    refine ⟨addW, haddW, ?_, ?_, ?_, ?_, ?_⟩
    · exact hp₁.1.comp (continuous_fst.comp continuous_subtype_val)
    · intro b; show p₁ (zero₁ b) = b; exact hp₁.2.1 b
    · intro e₁ e₂ h
      show p₁ (addW e₁ e₂).1.1 = p₁ e₁.1.1
      rw [haddW _ _ h]
      exact hp₁.2.2.1 _ _ h
    · intro c e
      show p₁ (smul₁ c e.1.1) = p₁ e.1.1
      exact hp₁.2.2.2.1 c e.1.1
    · intro b
      obtain ⟨U₁, hU₁, hb₁, φ₁, ψ₁, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hp₁.2.2.2.2 b
      obtain ⟨U₂, hU₂, hb₂, φ₂, ψ₂, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hp₂.2.2.2.2 b
      obtain ⟨φ, ψ, d1, d2, d3, d4, d5, d6⟩ :=
        x79_fp hp₁.1 φ₁ ψ₁ a1 a2 a3 a4 a5 φ₂ ψ₂ c1 c2 c3 c4 c5
      refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hb₁, hb₂⟩, φ, ψ, d1, d2, d3, d4, d5, ?_, ?_, ?_⟩
      · intro u
        apply Subtype.ext
        rw [d6]
        exact Prod.ext (a6 _) (c6 _)
      · intro u v₁ v₂
        have hpr : pullbackProj (ψ (u, v₁)).1 = pullbackProj (ψ (u, v₂)).1 := by
          rw [← d5, ← d5, d4, d4]
        apply Subtype.ext
        rw [haddW _ _ hpr, d6, d6, d6]
        exact Prod.ext (a7 _ _ _) (c7 _ _ _)
      · intro u c v
        apply Subtype.ext
        show (ψ (u, c • v)).1.1 = (smul₁ c (ψ (u, v)).1.1.1, smul₂ c (ψ (u, v)).1.1.2)
        rw [d6, d6]
        exact Prod.ext (a8 _ _ _) (c8 _ _ _)
  · intro ℓ n₁ n₂ h₁ h₂ hne
    rintro ⟨z, hz⟩
    have key : ∀ n, pN n = ℓ → pullbackProj z.1 = n := by
      intro n hn
      let x : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ } :=
        ⟨whitneyZero zero₁ zero₂ hp₁.2.1 hp₂.2.1 n, by
          show pN (p₁ (zero₁ n)) = ℓ
          rw [hp₁.2.1]; exact hn⟩
      have := hz x
      rw [← this]
      show p₁ (smul₁ 0 (zero₁ n)) = n
      rw [hp₁.2.2.2.1, hp₁.2.1]
    exact hne ((key n₁ h₁).symm.trans (key n₂ h₂))

end OMA.S_mo_79194

namespace OMA.S_mo_79194

theorem x79_part4 (K : Type) [CommRing K]
       (E₁ B₁ E₂ B₂ N L V_N W₁ V₂ : Type)
       [TopologicalSpace E₁] [TopologicalSpace B₁]
       [TopologicalSpace E₂] [TopologicalSpace B₂]
       [TopologicalSpace N] [TopologicalSpace L]
       [TopologicalSpace V_N] [TopologicalSpace W₁] [TopologicalSpace V₂]
       [AddCommMonoid V_N] [Module K V_N]
       [AddCommMonoid W₁] [Module K W₁]
       [AddCommMonoid V₂] [Module K V₂]
       (p₁ : E₁ → B₁) (zero₁ : B₁ → E₁) (add₁ : E₁ → E₁ → E₁) (smul₁ : K → E₁ → E₁)
       (p₂ : E₂ → B₂) (zero₂ : B₂ → E₂) (add₂ : E₂ → E₂ → E₂) (smul₂ : K → E₂ → E₂)
       (pN : N → L) (zeroN : L → N) (addN : N → N → N) (smulN : K → N → N)
       (f₁ : E₁ → N) (fB₁ : B₁ → L) (f₂ : E₂ → N) (fB₂ : B₂ → L)
       (hf₁ : IsLocallySplitSubmersion K (V_N := V_N) (W₁ := W₁)
         p₁ zero₁ add₁ smul₁ pN zeroN addN smulN f₁ fB₁)
       (hp₂ : IsLocTrivVecBundle K (V := V₂) p₂ zero₂ add₂ smul₂)
       (hf₂ : IsVecBundleHom K p₂ zero₂ add₂ smul₂ pN zeroN addN smulN f₂ fB₂) :
       ∃ (addP : PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂),
         (∀ q₁ q₂ (hp₁ : p₁ q₁.1.1 = p₁ q₂.1.1) (hp₂ : p₂ q₁.1.2 = p₂ q₂.1.2),
           addP q₁ q₂ = pullbackAdd add₁ add₂ addN hf₁.1.2.2.1 hf₂.2.2.1 q₁ q₂ hp₁ hp₂) ∧
         IsLocTrivVecBundle K (V := W₁ × V₂)
           (bundlePullbackProj hf₁.1.1.2.2 hf₂.1.2.2)
           (pullbackZero zero₁ zero₂ zeroN hf₁.1.2.1 hf₂.2.1)
           addP
           (pullbackSmul smul₁ smul₂ smulN hf₁.1.2.2.2 hf₂.2.2.2) := by
  classical
  set P := bundlePullbackProj (p₁ := p₁) (p₂ := p₂) hf₁.1.1.2.2 hf₂.1.2.2 with hPdef
  let addP : PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ :=
    fun q₁ q₂ => if h : p₁ q₁.1.1 = p₁ q₂.1.1 ∧ p₂ q₁.1.2 = p₂ q₂.1.2 then
      pullbackAdd add₁ add₂ addN hf₁.1.2.2.1 hf₂.2.2.1 q₁ q₂ h.1 h.2 else q₁
  have haddP : ∀ q₁ q₂ (hp₁ : p₁ q₁.1.1 = p₁ q₂.1.1) (hp₂ : p₂ q₁.1.2 = p₂ q₂.1.2),
      addP q₁ q₂ = pullbackAdd add₁ add₂ addN hf₁.1.2.2.1 hf₂.2.2.1 q₁ q₂ hp₁ hp₂ := by
    intro q₁ q₂ h1 h2
    simp only [addP, dif_pos (And.intro h1 h2)]
  have hc₁ : Continuous p₁ := hf₁.2.1.1
  have hc₂ : Continuous p₂ := hp₂.1
  have hPc : Continuous P := by
    rw [hPdef]; unfold bundlePullbackProj
    exact Continuous.subtype_mk ((hc₁.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hc₂.comp (continuous_snd.comp continuous_subtype_val))) _
  have hPeq : ∀ q₁ q₂ : PullbackSpace f₁ f₂, P q₁ = P q₂ →
      p₁ q₁.1.1 = p₁ q₂.1.1 ∧ p₂ q₁.1.2 = p₂ q₂.1.2 := by
    intro q₁ q₂ h
    have h' := congrArg Subtype.val h
    exact Prod.mk.inj h'
  refine ⟨addP, haddP, hPc, ?_, ?_, ?_, ?_⟩
  · intro b
    apply Subtype.ext
    exact Prod.ext (hf₁.2.1.2.1 _) (hp₂.2.1 _)
  · intro e₁ e₂ h
    obtain ⟨h1, h2⟩ := hPeq e₁ e₂ h
    rw [haddP _ _ h1 h2]
    apply Subtype.ext
    exact Prod.ext (hf₁.2.1.2.2.1 _ _ h1) (hp₂.2.2.1 _ _ h2)
  · intro c e
    apply Subtype.ext
    exact Prod.ext (hf₁.2.1.2.2.2.1 _ _) (hp₂.2.2.2.1 _ _)
  intro b
  obtain ⟨U₁, U_L, hU₁, hbU₁, hU_L, hbU_L, hMap, φ₁, ψ₁, φN, ψN, a1, a2, a3, a4, a5, a6, a7, a8,
    n1, n2, n3, n4, n5, n6, n7, n8, hf⟩ := hf₁.2.2.2 b.1.1
  obtain ⟨U₂, hU₂, hbU₂, φ₂, ψ₂, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hp₂.2.2.2.2 b.1.2
  have hcomm₂ : ∀ e, pN (f₂ e) = fB₂ (p₂ e) := hf₂.1.2.2
  have hcf₂ : Continuous f₂ := hf₂.1.1
  let U : Set (PullbackSpace fB₁ fB₂) := {c | c.1.1 ∈ U₁ ∧ c.1.2 ∈ U₂}
  have hUo : IsOpen U :=
    (hU₁.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hU₂.preimage (continuous_snd.comp continuous_subtype_val))
  have hbU : b ∈ U := ⟨hbU₁, hbU₂⟩
  -- basic lemmas
  have hb₁ : ∀ z, p₁ (ψ₁ z).1 = z.1.1 := fun z => by rw [← a5, a4]
  have hb₂ : ∀ z, p₂ (ψ₂ z).1 = z.1.1 := fun z => by rw [← c5, c4]
  have hbN : ∀ z, pN (ψN z).1 = z.1.1 := fun z => by rw [← n5, n4]
  have lemA : ∀ (z : U_L × V_N) (h : pN (ψN z).1 ∈ U_L), (φN ⟨(ψN z).1, h⟩).2 = z.2 := by
    intro z h
    have : (⟨(ψN z).1, h⟩ : {n // pN n ∈ U_L}) = ψN z := rfl
    rw [this, n4]
  have lemB : ∀ (n : N) (h : pN n ∈ U_L) (uL : U_L), uL.1 = pN n →
      (ψN (uL, (φN ⟨n, h⟩).2)).1 = n := by
    intro n h uL huL
    have : (uL, (φN ⟨n, h⟩).2) = φN ⟨n, h⟩ := Prod.ext (Subtype.ext (by rw [n5]; exact huL)) rfl
    rw [this, n3]
  -- membership facts
  have hmemL : ∀ (c : U) (e : {e // p₂ e ∈ U₂}), p₂ e.1 = c.1.1.2 → pN (f₂ e.1) ∈ U_L := by
    intro c e he
    rw [hcomm₂, he, ← c.1.2]
    exact hMap _ c.2.1
  let uL : U → U_L := fun c => ⟨fB₁ c.1.1.1, hMap _ c.2.1⟩
  let e₂ : U × (W₁ × V₂) → {e // p₂ e ∈ U₂} := fun y => ψ₂ (⟨y.1.1.1.2, y.1.2.2⟩, y.2.2)
  have he₂ : ∀ y, p₂ (e₂ y).1 = y.1.1.1.2 := fun y => hb₂ _
  let ν : U × (W₁ × V₂) → V_N := fun y => (φN ⟨f₂ (e₂ y).1, hmemL y.1 (e₂ y) (he₂ y)⟩).2
  let e₁ : U × (W₁ × V₂) → {e // p₁ e ∈ U₁} := fun y => ψ₁ (⟨y.1.1.1.1, y.1.2.1⟩, (ν y, y.2.1))
  have he₁ : ∀ y, p₁ (e₁ y).1 = y.1.1.1.1 := fun y => hb₁ _
  have hf₂e : ∀ y, f₂ (e₂ y).1 = (ψN (uL y.1, ν y)).1 := by
    intro y
    refine (lemB _ _ _ ?_).symm
    show fB₁ y.1.1.1.1 = pN (f₂ (e₂ y).1)
    rw [hcomm₂, he₂]
    exact y.1.1.2
  have hf₁e : ∀ y, f₁ (e₁ y).1 = f₂ (e₂ y).1 := by
    intro y
    rw [hf₂e, hf]
  let ψ : U × (W₁ × V₂) → {q : PullbackSpace f₁ f₂ // P q ∈ U} := fun y =>
    ⟨⟨((e₁ y).1, (e₂ y).1), hf₁e y⟩, by
      show (p₁ (e₁ y).1, p₂ (e₂ y).1) ∈ {x : B₁ × B₂ | x.1 ∈ U₁ ∧ x.2 ∈ U₂}
      rw [he₁, he₂]
      exact y.1.2⟩
  have hPψ : ∀ y, P (ψ y).1 = y.1.1 := by
    intro y
    apply Subtype.ext
    exact Prod.ext (he₁ y) (he₂ y)
  let φ : {q : PullbackSpace f₁ f₂ // P q ∈ U} → U × (W₁ × V₂) := fun x =>
    (⟨P x.1, x.2⟩, ((φ₁ ⟨x.1.1.1, x.2.1⟩).2.2, (φ₂ ⟨x.1.1.2, x.2.2⟩).2))
  -- continuity
  have hce₂ : Continuous e₂ := c2.comp (Continuous.prodMk (Continuous.subtype_mk
    (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_fst))) _) (continuous_snd.comp continuous_snd))
  have hcν : Continuous ν := continuous_snd.comp (n1.comp (Continuous.subtype_mk
    (hcf₂.comp (continuous_subtype_val.comp hce₂)) _))
  have hce₁ : Continuous e₁ := a2.comp (Continuous.prodMk (Continuous.subtype_mk
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_fst))) _) (Continuous.prodMk hcν (continuous_fst.comp continuous_snd)))
  have hcψ : Continuous ψ := Continuous.subtype_mk (Continuous.subtype_mk
    (Continuous.prodMk (continuous_subtype_val.comp hce₁)
      (continuous_subtype_val.comp hce₂)) _) _
  have hcφ : Continuous φ := by
    refine Continuous.prodMk (Continuous.subtype_mk (hPc.comp continuous_subtype_val) _)
      (Continuous.prodMk ?_ ?_)
    · exact continuous_snd.comp (continuous_snd.comp (a1.comp (Continuous.subtype_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _)))
    · exact continuous_snd.comp (c1.comp (Continuous.subtype_mk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
  refine ⟨U, hUo, hbU, φ, ψ, hcφ, hcψ, ?_, ?_, fun x => rfl, ?_, ?_, ?_⟩
  · -- left inverse
    intro x
    have hx2 : e₂ (φ x) = ⟨x.1.1.2, x.2.2⟩ := by
      show ψ₂ (⟨(P x.1).1.2, _⟩, (φ₂ ⟨x.1.1.2, x.2.2⟩).2) = _
      have : ((⟨(P x.1).1.2, x.2.2⟩ : U₂), (φ₂ ⟨x.1.1.2, x.2.2⟩).2) = φ₂ ⟨x.1.1.2, x.2.2⟩ :=
        Prod.ext (Subtype.ext (by rw [c5]; rfl)) rfl
      rw [this, c3]
    have hx1 : e₁ (φ x) = ⟨x.1.1.1, x.2.1⟩ := by
      have hν : ν (φ x) = (φ₁ ⟨x.1.1.1, x.2.1⟩).2.1 := by
        have k1 := hf₂e (φ x)
        rw [hx2] at k1
        have k2 := hf (φ₁ ⟨x.1.1.1, x.2.1⟩).1 (φ₁ ⟨x.1.1.1, x.2.1⟩).2
        rw [a3] at k2
        have k3 : (ψN (uL (φ x).1, ν (φ x))).1 =
            (ψN (⟨fB₁ (φ₁ ⟨x.1.1.1, x.2.1⟩).1.1, hMap _ (φ₁ ⟨x.1.1.1, x.2.1⟩).1.2⟩,
              (φ₁ ⟨x.1.1.1, x.2.1⟩).2.1)).1 := by
          rw [← k1, ← k2]
          exact x.1.2.symm
        have k4 := congrArg (fun n => (φN n).2)
          (Subtype.ext k3 : ψN (uL (φ x).1, ν (φ x)) = ψN (⟨fB₁ (φ₁ ⟨x.1.1.1, x.2.1⟩).1.1,
            hMap _ (φ₁ ⟨x.1.1.1, x.2.1⟩).1.2⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2.1))
        simp only [n4] at k4
        exact k4
      show ψ₁ (⟨(P x.1).1.1, _⟩, (ν (φ x), (φ₁ ⟨x.1.1.1, x.2.1⟩).2.2)) = _
      have : ((⟨(P x.1).1.1, x.2.1⟩ : U₁), (ν (φ x), (φ₁ ⟨x.1.1.1, x.2.1⟩).2.2)) =
          φ₁ ⟨x.1.1.1, x.2.1⟩ :=
        Prod.ext (Subtype.ext (by rw [a5]; rfl)) (Prod.ext hν rfl)
      rw [this, a3]
    apply Subtype.ext; apply Subtype.ext
    show ((e₁ (φ x)).1, (e₂ (φ x)).1) = x.1.1
    rw [hx1, hx2]
  · -- right inverse
    intro y
    refine Prod.ext (Subtype.ext (hPψ y)) (Prod.ext ?_ ?_)
    · show (φ₁ ⟨(e₁ y).1, _⟩).2.2 = y.2.1
      have : (⟨(e₁ y).1, (ψ y).2.1⟩ : {e // p₁ e ∈ U₁}) = e₁ y := rfl
      rw [this]
      show (φ₁ (ψ₁ _)).2.2 = y.2.1
      rw [a4]
    · show (φ₂ ⟨(e₂ y).1, _⟩).2 = y.2.2
      have : (⟨(e₂ y).1, (ψ y).2.2⟩ : {e // p₂ e ∈ U₂}) = e₂ y := rfl
      rw [this]
      show (φ₂ (ψ₂ _)).2 = y.2.2
      rw [c4]
  · -- zero
    intro u
    have hz2 : (e₂ (u, 0)).1 = zero₂ u.1.1.2 := c6 _
    have hν0 : ν (u, 0) = 0 := by
      have k1 := hf₂e (u, 0)
      rw [hz2, hf₂.2.1, ← u.1.2] at k1
      have k2 := n6 (uL u)
      have k3 : ψN (uL u, ν (u, 0)) = ψN (uL u, 0) := Subtype.ext (k1.symm.trans k2.symm)
      have k4 := congrArg (fun n => (φN n).2) k3
      simp only [n4] at k4
      exact k4
    apply Subtype.ext
    show ((e₁ (u, 0)).1, (e₂ (u, 0)).1) = (zero₁ u.1.1.1, zero₂ u.1.1.2)
    refine Prod.ext ?_ hz2
    show (ψ₁ (⟨u.1.1.1, u.2.1⟩, (ν (u, 0), (0 : W₁)))).1 = _
    rw [hν0, show ((0 : V_N), (0 : W₁)) = (0 : V_N × W₁) from rfl, a6]
  · -- add
    intro u v w
    have hpe : P (ψ (u, v)).1 = P (ψ (u, w)).1 := by rw [hPψ, hPψ]
    obtain ⟨h1, h2⟩ := hPeq _ _ hpe
    rw [haddP _ _ h1 h2]
    have ha2 : (e₂ (u, v + w)).1 = add₂ (e₂ (u, v)).1 (e₂ (u, w)).1 := c7 _ _ _
    have hνa : ν (u, v + w) = ν (u, v) + ν (u, w) := by
      have k1 := hf₂e (u, v + w)
      rw [ha2, hf₂.2.2.1 _ _ h2, hf₂e, hf₂e, ← n7] at k1
      have k3 : ψN (uL u, ν (u, v + w)) = ψN (uL u, ν (u, v) + ν (u, w)) := Subtype.ext k1.symm
      have k4 := congrArg (fun n => (φN n).2) k3
      simp only [n4] at k4
      exact k4
    apply Subtype.ext
    show ((e₁ (u, v + w)).1, (e₂ (u, v + w)).1) =
      (add₁ (e₁ (u, v)).1 (e₁ (u, w)).1, add₂ (e₂ (u, v)).1 (e₂ (u, w)).1)
    refine Prod.ext ?_ ha2
    show (ψ₁ (⟨u.1.1.1, u.2.1⟩, (ν (u, v + w), (v + w).1))).1 = _
    rw [hνa, show (ν (u, v) + ν (u, w), (v + w).1) = (ν (u, v), v.1) + (ν (u, w), w.1) from rfl,
      a7]
  · -- smul
    intro u c v
    have hs2 : (e₂ (u, c • v)).1 = smul₂ c (e₂ (u, v)).1 := c8 _ _ _
    have hνs : ν (u, c • v) = c • ν (u, v) := by
      have k1 := hf₂e (u, c • v)
      rw [hs2, hf₂.2.2.2, hf₂e, ← n8] at k1
      have k3 : ψN (uL u, ν (u, c • v)) = ψN (uL u, c • ν (u, v)) := Subtype.ext k1.symm
      have k4 := congrArg (fun n => (φN n).2) k3
      simp only [n4] at k4
      exact k4
    apply Subtype.ext
    show ((e₁ (u, c • v)).1, (e₂ (u, c • v)).1) =
      (smul₁ c (e₁ (u, v)).1, smul₂ c (e₂ (u, v)).1)
    refine Prod.ext ?_ hs2
    show (ψ₁ (⟨u.1.1.1, u.2.1⟩, (ν (u, c • v), (c • v).1))).1 = _
    rw [hνs, show (c • ν (u, v), (c • v).1) = c • (ν (u, v), v.1) from rfl, a8]

theorem x79_all : type_of% @OMA.S_mo_79194.main := by
  refine ⟨fun M₁ M₂ N F₁ F₂ _ _ _ _ _ p₁ p₂ h₁ h₂ =>
      ⟨x79_part1 M₁ M₂ N F₁ F₂ p₁ p₂ h₁ h₂, x79_univ1 M₁ M₂ N p₁ p₂⟩,
    fun E₁ B₁ E₂ B₂ N L _ _ _ _ _ _ p₁ p₂ pN f₁ fB₁ f₂ fB₂ hf₁ hf₂ hc₁ hc₂ =>
      x79_part2 E₁ B₁ E₂ B₂ N L p₁ p₂ pN f₁ fB₁ f₂ fB₂ hf₁ hf₂ hc₁ hc₂,
    ⟨fun K _ _ h01 hdom hmul hopen => x79_part3a K h01 hdom hmul hopen, x79_part3b⟩,
    fun K _ E₁ B₁ E₂ B₂ N L V_N W₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p₁ zero₁ add₁ smul₁
      p₂ zero₂ add₂ smul₂ pN zeroN addN smulN f₁ fB₁ f₂ fB₂ hf₁ hp₂ hf₂ =>
      x79_part4 K E₁ B₁ E₂ B₂ N L V_N W₁ V₂ p₁ zero₁ add₁ smul₁ p₂ zero₂ add₂ smul₂
        pN zeroN addN smulN f₁ fB₁ f₂ fB₂ hf₁ hp₂ hf₂,
    fun K _ M₁ M₂ N L V₁ V₂ _ _ _ _ _ _ _ _ _ p₁ zero₁ add₁ smul₁ p₂ zero₂ add₂ smul₂ pN hp₁ hp₂ =>
      x79_part5 K M₁ M₂ N L V₁ V₂ p₁ zero₁ add₁ smul₁ p₂ zero₂ add₂ smul₂ pN hp₁ hp₂⟩

end OMA.S_mo_79194

theorem OMA.solution : type_of% @OMA.S_mo_79194.main := OMA.S_mo_79194.x79_all
