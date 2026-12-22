import OMAStatements.S_mo_428999
import Mathlib

-- Problem: Subsets of $\mathbb{S}^n$ fixed by an orientation-reversing self-homeomorphism — Part 2
-- Upstream: formal-conjectures statements/mo-428999.lean:0 (declaration OMA.S_mo_428999.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

-- part 0
open Set Filter Topology

namespace OMA.W

/-! ### Local systems -/

section LSbasic
variable {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]

/-- `t` is a local system over `U`: near the diagonal it has local potentials. -/
def LS (t : X → X → G) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ φ : X → G, ∀ᶠ p in 𝓝 (x, x), t p.1 p.2 = (φ p.1)⁻¹ * φ p.2

/-- agreement near the diagonal over `U` -/
def LE (t s : X → X → G) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ᶠ p in 𝓝 (x, x), t p.1 p.2 = s p.1 p.2

/-- gauge transformation -/
def gau (g : X → G) (t : X → X → G) : X → X → G := fun a b => (g a)⁻¹ * t a b * g b

/-- coboundary -/
def cob (φ : X → G) : X → X → G := fun a b => (φ a)⁻¹ * φ b

/-- triviality -/
def Triv (t : X → X → G) (U : Set X) : Prop := ∃ φ : X → G, LE t (cob φ) U

omit [Group G] [Group H] [TopologicalSpace Y] in
theorem ev_mem {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∀ᶠ p in 𝓝 (x, x), p.1 ∈ U ∧ p.2 ∈ U := by
  rw [nhds_prod_eq]
  exact prod_mem_prod (hU.mem_nhds hx) (hU.mem_nhds hx)

theorem diag_iff {P : X → X → Prop} {x : X} :
    (∀ᶠ p : X × X in 𝓝 (x, x), P p.1 p.2) ↔ ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, P a b := by
  rw [nhds_prod_eq]
  constructor
  · intro h
    obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.1 h
    exact ⟨s ∩ t, inter_mem hs ht, fun a ha b hb => h (mk_mem_prod ha.1 hb.2)⟩
  · rintro ⟨s, hs, h⟩
    filter_upwards [prod_mem_prod hs hs] with p hp using h _ hp.1 _ hp.2

theorem LE.symm {t s : X → X → G} {U : Set X} (h : LE t s U) : LE s t U := fun x hx =>
  (h x hx).mono fun _ hp => hp.symm

theorem LE.trans {t s r : X → X → G} {U : Set X} (h : LE t s U) (h' : LE s r U) : LE t r U :=
  fun x hx => by
    filter_upwards [h x hx, h' x hx] with p h1 h2 using h1.trans h2

theorem LE.refl (t : X → X → G) (U : Set X) : LE t t U := fun _ _ => Eventually.of_forall fun _ => rfl

theorem LE.mono {t s : X → X → G} {U V : Set X} (h : LE t s U) (hV : V ⊆ U) : LE t s V :=
  fun x hx => h x (hV hx)

theorem LS.mono {t : X → X → G} {U V : Set X} (h : LS t U) (hV : V ⊆ U) : LS t V :=
  fun x hx => h x (hV hx)

theorem LS.union {t : X → X → G} {U V : Set X} (h : LS t U) (h' : LS t V) : LS t (U ∪ V) :=
  fun x hx => hx.elim (h x) (h' x)

theorem LE.union {t s : X → X → G} {U V : Set X} (h : LE t s U) (h' : LE t s V) : LE t s (U ∪ V) :=
  fun x hx => hx.elim (h x) (h' x)

theorem LS.congr {t s : X → X → G} {U : Set X} (h : LS t U) (h' : LE t s U) : LS s U :=
  fun x hx => by
    obtain ⟨φ, hφ⟩ := h x hx
    refine ⟨φ, ?_⟩
    filter_upwards [hφ, h' x hx] with p h1 h2 using h2.symm.trans h1

theorem LS_cob (φ : X → G) (U : Set X) : LS (cob φ) U :=
  fun _ _ => ⟨φ, Eventually.of_forall fun _ => rfl⟩

theorem Triv.LS {t : X → X → G} {U : Set X} (h : Triv t U) : LS t U := by
  obtain ⟨φ, hφ⟩ := h
  exact (LS_cob φ U).congr hφ.symm

theorem Triv.mono {t : X → X → G} {U V : Set X} (h : Triv t U) (hV : V ⊆ U) : Triv t V := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, hφ.mono hV⟩

theorem Triv.congr {t s : X → X → G} {U : Set X} (h : Triv t U) (h' : LE t s U) : Triv s U := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, h'.symm.trans hφ⟩

theorem LS.gau {t : X → X → G} {U : Set X} (h : LS t U) (g : X → G) : LS (gau g t) U :=
  fun x hx => by
    obtain ⟨φ, hφ⟩ := h x hx
    refine ⟨fun a => φ a * g a, ?_⟩
    filter_upwards [hφ] with p h1
    simp only [W.gau, h1]; group

theorem LE.gau {t s : X → X → G} {U : Set X} (h : LE t s U) (g : X → G) : LE (gau g t) (gau g s) U :=
  fun x hx => by
    filter_upwards [h x hx] with p h1
    simp only [W.gau, h1]

theorem gau_gau (g h : X → G) (t : X → X → G) : gau h (gau g t) = gau (fun a => g a * h a) t := by
  funext a b; simp only [gau]; group

theorem gau_cob (g φ : X → G) : gau g (cob φ) = cob (fun a => φ a * g a) := by
  funext a b; simp only [gau, cob]; group

theorem gau_inv (g : X → G) (t : X → X → G) : gau (fun a => (g a)⁻¹) (gau g t) = t := by
  funext a b; simp only [gau]; group

theorem gau_inv' (g : X → G) (t : X → X → G) : gau g (gau (fun a => (g a)⁻¹) t) = t := by
  funext a b; simp only [gau]; group

theorem Triv.gau {t : X → X → G} {U : Set X} (h : Triv t U) (g : X → G) : Triv (W.gau g t) U := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun a => φ a * g a, by simpa [gau_cob] using hφ.gau g⟩

theorem Triv.of_gau {t : X → X → G} {U : Set X} (g : X → G) (h : Triv (W.gau g t) U) : Triv t U := by
  simpa [gau_inv] using h.gau (fun a => (g a)⁻¹)

/-- pullback -/
def pb (f : Y → X) (t : X → X → G) : Y → Y → G := fun a b => t (f a) (f b)

theorem tendsto_diag {f : Y → X} {y : Y} (hf : ContinuousAt f y) :
    Tendsto (fun p : Y × Y => (f p.1, f p.2)) (𝓝 (y, y)) (𝓝 (f y, f y)) := by
  rw [nhds_prod_eq, nhds_prod_eq]
  exact Filter.Tendsto.prodMap hf hf

theorem LS.pb {t : X → X → G} {U : Set X} (h : LS t U) {f : Y → X} {W : Set Y}
    (hf : ∀ y ∈ W, ContinuousAt f y) (hW : ∀ y ∈ W, f y ∈ U) : LS (pb f t) W := fun y hy => by
  obtain ⟨φ, hφ⟩ := h (f y) (hW y hy)
  exact ⟨fun a => φ (f a), (tendsto_diag (hf y hy)).eventually hφ⟩

theorem LE.pb {t s : X → X → G} {U : Set X} (h : LE t s U) {f : Y → X} {W : Set Y}
    (hf : ∀ y ∈ W, ContinuousAt f y) (hW : ∀ y ∈ W, f y ∈ U) : LE (pb f t) (pb f s) W :=
  fun y hy => (tendsto_diag (hf y hy)).eventually (h (f y) (hW y hy))

theorem Triv.pb {t : X → X → G} {U : Set X} (h : Triv t U) {f : Y → X} {W : Set Y}
    (hf : ∀ y ∈ W, ContinuousAt f y) (hW : ∀ y ∈ W, f y ∈ U) : Triv (pb f t) W := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun a => φ (f a), hφ.pb hf hW⟩

theorem LS.map {t : X → X → G} {U : Set X} (h : LS t U) (f : G →* H) :
    LS (fun a b => f (t a b)) U := fun x hx => by
  obtain ⟨φ, hφ⟩ := h x hx
  exact ⟨fun a => f (φ a), hφ.mono fun p hp => by simp [hp]⟩

theorem LE.map {t s : X → X → G} {U : Set X} (h : LE t s U) (f : G →* H) :
    LE (fun a b => f (t a b)) (fun a b => f (s a b)) U := fun x hx =>
  (h x hx).mono fun p hp => by simp [hp]

theorem Triv.map {t : X → X → G} {U : Set X} (h : Triv t U) (f : G →* H) :
    Triv (fun a b => f (t a b)) U := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun a => f (φ a), (hφ.map f).trans (by intro x _; simp [cob])⟩

/-- two potentials of the same system differ by a locally constant function -/
theorem pot_unique {φ ψ : X → G} {U : Set X} (hU : IsOpen U)
    (h : LE (cob φ) (cob ψ) U) : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, φ y * (ψ y)⁻¹ = φ x * (ψ x)⁻¹ := by
  intro x hx
  have h1 := h x hx
  have h2 : Tendsto (fun y : X => (x, y)) (𝓝 x) (𝓝 (x, x)) := by
    rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk tendsto_id
  filter_upwards [h2.eventually h1] with y hy
  simp only [cob] at hy
  have : φ y = φ x * ((ψ x)⁻¹ * ψ y) := by rw [← hy]; group
  rw [this]; group

theorem eq_of_preconn {α : Type*} {f : X → α} {U : Set X} (hU : IsPreconnected U)
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : f y = f x := by
  have : ∀ z ∈ U, z ∈ U → ∀ᶠ y in 𝓝[U] z, f y = f z := fun z hz _ =>
    (h z hz).filter_mono nhdsWithin_le_nhds
  let _ : TopologicalSpace α := ⊥
  have hd : DiscreteTopology α := ⟨rfl⟩
  have hc : ContinuousOn f U := fun z hz => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact this z hz hz
  exact (hU.constant hc hy hx)

/-- van Kampen for triviality -/
theorem Triv.union {t : X → X → G} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : IsPreconnected (U ∩ V)) (h : Triv t U) (h' : Triv t V) : Triv t (U ∪ V) := by
  classical
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  by_cases hne : (U ∩ V).Nonempty
  · obtain ⟨z, hz⟩ := hne
    set c := φ z * (ψ z)⁻¹
    have key : ∀ y ∈ U ∩ V, φ y = c * ψ y := by
      intro y hy
      have := eq_of_preconn (f := fun y => φ y * (ψ y)⁻¹) hUV
        (fun x hx => pot_unique (hU.inter hV)
          ((hφ.mono inter_subset_left).symm.trans (hψ.mono inter_subset_right)) x hx) hz hy
      have h2 : φ y * (ψ y)⁻¹ = c := this
      rw [← h2]; group
    refine ⟨fun x => if x ∈ U then φ x else c * ψ x, ?_⟩
    rintro x (hx | hx)
    · have hU' : ∀ᶠ p in 𝓝 (x, x), p.1 ∈ U ∧ p.2 ∈ U := by
        exact ev_mem hU hx
      filter_upwards [hφ x hx, hU'] with p hp hp'
      simp [cob, hp, hp'.1, hp'.2]
    · have hV' : ∀ᶠ p in 𝓝 (x, x), p.1 ∈ V ∧ p.2 ∈ V := by
        exact ev_mem hV hx
      have e : ∀ y ∈ V, (if y ∈ U then φ y else c * ψ y) = c * ψ y := by
        intro y hy; split_ifs with h
        · exact key y ⟨h, hy⟩
        · rfl
      filter_upwards [hψ x hx, hV'] with p hp hp'
      simp only [cob, e _ hp'.1, e _ hp'.2, hp]; group
  · refine ⟨fun x => if x ∈ U then φ x else ψ x, ?_⟩
    rintro x (hx | hx)
    · have hU' : ∀ᶠ p in 𝓝 (x, x), p.1 ∈ U ∧ p.2 ∈ U := by
        exact ev_mem hU hx
      filter_upwards [hφ x hx, hU'] with p hp hp'
      simp [cob, hp, hp'.1, hp'.2]
    · have hV' : ∀ᶠ p in 𝓝 (x, x), p.1 ∈ V ∧ p.2 ∈ V := by
        exact ev_mem hV hx
      have e : ∀ y ∈ V, y ∉ U := fun y hy hy' => hne ⟨y, hy', hy⟩
      filter_upwards [hψ x hx, hV'] with p hp hp'
      simp [cob, hp, e _ hp'.1, e _ hp'.2]

/-- gluing: use `s` near the closed set `C`, `t` away from it; they agree on `V` minus `C` -/
theorem glue [NormalSpace X] {t s : X → X → G} {V C : Set X} (hV : IsOpen V) (hC : IsClosed C)
    (hCV : C ⊆ V) (h : LE t s (V \ C)) :
    ∃ r : X → X → G, LE r s V ∧ LE r t Cᶜ := by
  classical
  obtain ⟨V', hV', hCV', hcl⟩ := normal_exists_closure_subset hC hV hCV
  have key : ∀ x ∈ V \ C, ∀ᶠ p in 𝓝 (x, x),
      (if p.1 ∈ V' ∧ p.2 ∈ V' then s p.1 p.2 else t p.1 p.2) = s p.1 p.2 := by
    intro x hx
    filter_upwards [h x hx] with p hp
    split_ifs <;> simp [hp]
  refine ⟨fun a b => if a ∈ V' ∧ b ∈ V' then s a b else t a b, ?_, ?_⟩
  · intro x hx
    by_cases hxV : x ∈ V'
    · filter_upwards [ev_mem hV' hxV] with p hp
      simp [hp]
    · exact key x ⟨hx, fun h => hxV (hCV' h)⟩
  · intro x hx
    by_cases hxV : x ∈ closure V'
    · filter_upwards [h x ⟨hcl hxV, hx⟩, key x ⟨hcl hxV, hx⟩] with p hp h2
      exact h2.trans hp.symm
    · filter_upwards [ev_mem isClosed_closure.isOpen_compl hxV] with p hp
      have : ¬ (p.1 ∈ V' ∧ p.2 ∈ V') := fun hh => hp.1 (subset_closure hh.1)
      simp only [if_neg this]

/-- products of commuting systems -/
theorem LS.mul {t s : X → X → G} {U : Set X} (ht : LS t U) (hs : LS s U)
    (hc : ∀ x ∈ U, (∀ᶠ p in 𝓝 (x, x), t p.1 p.2 = 1) ∨ (∀ᶠ p in 𝓝 (x, x), s p.1 p.2 = 1) ∨
      ∃ (φ ψ : X → G), (∀ a b, Commute (φ a) (ψ b)) ∧
        ∀ᶠ p in 𝓝 (x, x), t p.1 p.2 = cob φ p.1 p.2 ∧ s p.1 p.2 = cob ψ p.1 p.2) :
    LS (fun a b => t a b * s a b) U := by
  intro x hx
  rcases hc x hx with h | h | ⟨φ, ψ, hcm, h⟩
  · obtain ⟨ψ, hψ⟩ := hs x hx
    exact ⟨ψ, by filter_upwards [h, hψ] with p h1 h2 using by rw [h1, h2, one_mul]⟩
  · obtain ⟨ψ, hψ⟩ := ht x hx
    exact ⟨ψ, by filter_upwards [h, hψ] with p h1 h2 using by rw [h1, h2, mul_one]⟩
  · refine ⟨fun a => φ a * ψ a, ?_⟩
    filter_upwards [h] with p hp
    rw [hp.1, hp.2, cob, cob, mul_inv_rev]
    have h1 := (hcm p.2 p.1).inv_right.eq
    have h2 := (hcm p.1 p.1).inv_inv.eq
    calc (φ p.1)⁻¹ * φ p.2 * ((ψ p.1)⁻¹ * ψ p.2)
        = (φ p.1)⁻¹ * (φ p.2 * (ψ p.1)⁻¹) * ψ p.2 := by group
      _ = ((φ p.1)⁻¹ * (ψ p.1)⁻¹) * φ p.2 * ψ p.2 := by rw [h1]; group
      _ = _ := by rw [h2]; group

/-- a decreasing limit of compatible systems -/
theorem LS_limit {L : ℕ → Set X} (hL : ∀ k, IsClosed (L k)) (hanti : Antitone L)
    (t : ℕ → X → X → G) (ht : ∀ k, LS (t k) (L k)ᶜ)
    (hstep : ∀ k a b, a ∉ L k → b ∉ L k → t (k+1) a b = t k a b) :
    ∃ r : X → X → G, (∀ k, LE r (t k) (L k)ᶜ) ∧ LS r (⋂ k, L k)ᶜ := by
  classical
  have h2 : ∀ k j a b, a ∉ L k → b ∉ L k → t (k+j) a b = t k a b := by
    intro k j a b ha hb
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      exact hstep (k+j) a b (fun h => ha (hanti (Nat.le_add_right _ _) h))
        (fun h => hb (hanti (Nat.le_add_right _ _) h))
  have h3 : ∀ k l a b, a ∉ L k → b ∉ L k → a ∉ L l → b ∉ L l → t k a b = t l a b := by
    intro k l a b h1 h2' h3 h4
    rcases le_total k l with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (h2 k j a b h1 h2').symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact h2 l j a b h3 h4
  set r : X → X → G := fun a b => if h : ∃ k, a ∉ L k ∧ b ∉ L k then t h.choose a b else 1
  have hr : ∀ k, LE r (t k) (L k)ᶜ := by
    intro k x hx
    filter_upwards [ev_mem (hL k).isOpen_compl hx] with p hp
    have h : ∃ k, p.1 ∉ L k ∧ p.2 ∉ L k := ⟨k, hp⟩
    simp only [r, dif_pos h]
    exact h3 _ _ _ _ h.choose_spec.1 h.choose_spec.2 hp.1 hp.2
  refine ⟨r, hr, ?_⟩
  intro x hx
  simp only [mem_compl_iff, mem_iInter, not_forall] at hx
  obtain ⟨k, hk⟩ := hx
  exact ((ht k).congr (hr k).symm) x hk

end LSbasic
end OMA.W

-- part 1
open Set Filter Topology

namespace OMA.W

section cover
variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- A local system on a simply connected space is trivial. -/
theorem triv_of_sc [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {t : X → X → G}
    (ht : LS t univ) : Triv t univ := by
  classical
  let _ : TopologicalSpace G := ⊥
  have hd : DiscreteTopology G := ⟨rfl⟩
  choose φ hφ using fun x => ht x (mem_univ x)
  have hV : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, t a b = (φ x a)⁻¹ * φ x b := by
    intro x
    obtain ⟨s, hs, h⟩ := (diag_iff (P := fun a b => t a b = (φ x a)⁻¹ * φ x b)).1 (hφ x)
    obtain ⟨V, hVs, hVo, hx⟩ := mem_nhds_iff.1 hs
    exact ⟨V, hVo, hx, fun a ha b hb => h a (hVs ha) b (hVs hb)⟩
  choose V hVo hxV hVt using hV
  have hcst : ∀ i j, ∀ a ∈ V i ∩ V j, ∀ b ∈ V i ∩ V j,
      φ i a * (φ j a)⁻¹ = φ i b * (φ j b)⁻¹ := by
    intro i j a ha b hb
    have h1 := hVt i a ha.1 b hb.1
    have h2 := hVt j a ha.2 b hb.2
    have h3 : φ i b = φ i a * ((φ j a)⁻¹ * φ j b) := by rw [← h2, h1]; group
    rw [h3]; group
  let Z : FiberBundleCore X X G :=
    { baseSet := V
      isOpen_baseSet := hVo
      indexAt := id
      mem_baseSet_at := hxV
      coordChange := fun i j x v => v * (φ i x * (φ j x)⁻¹)
      coordChange_self := by intro i x _ v; simp
      continuousOn_coordChange := by
        intro i j
        by_cases hne : (V i ∩ V j).Nonempty
        · obtain ⟨a, ha⟩ := hne
          have : ContinuousOn (fun p : X × G => p.2 * (φ i a * (φ j a)⁻¹))
              ((V i ∩ V j) ×ˢ univ) :=
            ((continuous_of_discreteTopology (f := fun v : G => v * (φ i a * (φ j a)⁻¹))).comp
              continuous_snd).continuousOn
          refine this.congr ?_
          rintro ⟨x, v⟩ hx
          simp only [hcst i j x hx.1 a ha]
        · rw [not_nonempty_iff_eq_empty.1 hne, empty_prod]
          exact continuousOn_empty _
      coordChange_comp := by
        intro i j k x _ v; group }
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : Bundle.TotalSpace G Z.Fiber → X) :=
    FiberBundle.isCoveringMap
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x0
    (⟨x0, (1 : G)⟩ : Bundle.TotalSpace G Z.Fiber) rfl
  have hF' : ∀ x, (F x).proj = x := fun x => congrFun hF x
  let e : X → G := fun x => HMul.hMul (α := G) (β := G) (F x).2 (φ (F x).proj (F x).proj)
  refine ⟨e, ?_⟩
  intro x _
  have hc : ContinuousAt (fun y => ((Z.localTriv x) (F y)).2) x := by
    have h1 : ContinuousAt (Z.localTriv x) (F x) :=
      (Z.localTriv x).continuousAt (by
        rw [Z.mem_localTriv_source]
        show (F x).proj ∈ V x
        rw [hF' x]; exact hxV x)
    exact continuousAt_snd.comp (ContinuousAt.comp (f := F) (g := Z.localTriv x) h1 F.continuous.continuousAt)
  have hc2 : ∀ᶠ y in 𝓝 x, ((Z.localTriv x) (F y)).2 = ((Z.localTriv x) (F x)).2 := by
    have := hc.tendsto
    rw [nhds_discrete G, tendsto_pure] at this
    exact this
  have hval : ∀ y ∈ V x, ((Z.localTriv x) (F y)).2 = e y * (φ x y)⁻¹ := by
    intro y hy
    rw [Z.localTriv_apply]
    show HMul.hMul (α := G) (β := G) (F y).2 (φ (F y).proj (F y).proj * (φ x (F y).proj)⁻¹) = _
    simp only [e, hF' y]
    exact (mul_assoc (G := G) _ _ _).symm
  have h3 : ∀ᶠ y in 𝓝 x, y ∈ V x ∧ e y * (φ x y)⁻¹ = e x * (φ x x)⁻¹ := by
    filter_upwards [hc2, (hVo x).mem_nhds (hxV x)] with y h1 h2
    exact ⟨h2, by rw [← hval y h2, ← hval x (hxV x), h1]⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod h3 h3] with p hp
  have h1 := hp.1
  have h2 := hp.2
  simp only [mem_setOf_eq] at h1 h2
  rw [hVt x _ h1.1 _ h2.1]
  have h4 : φ x p.1 = (e x * (φ x x)⁻¹)⁻¹ * e p.1 := by rw [← h1.2]; group
  have h5 : φ x p.2 = (e x * (φ x x)⁻¹)⁻¹ * e p.2 := by rw [← h2.2]; group
  rw [h4, h5]; simp only [cob]; group

/-- version for an open simply connected subset -/
theorem triv_of_sc_set {U : Set X} (hU : IsOpen U) [LocallyPathConnectedSpace X]
    (hsc : SimplyConnectedSpace U) {t : X → X → G} (ht : LS t U) : Triv t U := by
  classical
  have hl : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have h1 : LS (pb (Subtype.val : U → X) t) univ :=
    ht.pb (fun y _ => continuous_subtype_val.continuousAt) (fun y _ => y.2)
  obtain ⟨φ, hφ⟩ := triv_of_sc h1
  refine ⟨fun x => if h : x ∈ U then φ ⟨x, h⟩ else 1, ?_⟩
  intro x hx
  have h2 := hφ ⟨x, hx⟩ (mem_univ _)
  obtain ⟨s, hs, h3⟩ := (diag_iff (P := fun a b => pb Subtype.val t a b = cob φ a b)).1 h2
  rw [nhds_subtype_eq_comap] at hs
  obtain ⟨s', hs', h4⟩ := mem_comap.1 hs
  refine (diag_iff (P := fun a b => t a b = _)).2 ⟨s' ∩ U, inter_mem hs' (hU.mem_nhds hx), ?_⟩
  intro a ha b hb
  have := h3 ⟨a, ha.2⟩ (h4 ha.1) ⟨b, hb.2⟩ (h4 hb.1)
  simp only [cob, dif_pos ha.2, dif_pos hb.2]
  exact this

theorem triv_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) (hc : Convex ℝ U) {t : E → E → G} (ht : LS t U) :
    Triv t U := by
  have : ContractibleSpace U := hc.contractibleSpace hne
  exact triv_of_sc_set hU inferInstance ht

end cover
end OMA.W

-- part 2
open Set Filter Topology

namespace OMA.W

section shadow
open scoped Pointwise
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]

/-- complement of the shadow of a compact set in direction `-e` is contractible -/
theorem contractible_up {C : Set E} (hC : IsCompact C) {e : E} (ℓ : E →L[ℝ] ℝ) (he : ℓ e = 1) :
    IsOpen {x : E | ∀ s : ℝ, 0 ≤ s → x + s • e ∉ C} ∧
    ContractibleSpace {x : E | ∀ s : ℝ, 0 ≤ s → x + s • e ∉ C} := by
  set U := {x : E | ∀ s : ℝ, 0 ≤ s → x + s • e ∉ C} with hU
  have hopen : IsOpen U := by
    have h1 : IsClosed ((fun s : ℝ => -(s • e)) '' Ici (0:ℝ)) := by
      have : IsClosedEmbedding (fun s : ℝ => -(s • e)) := by
        have hh : (fun s : ℝ => -(s • e)) = (fun s : ℝ => s • (-e)) := by funext s; simp
        rw [hh]
        exact isClosedEmbedding_smul_left (by intro h; rw [neg_eq_zero] at h; rw [h] at he; simp at he)
      exact this.isClosedMap _ isClosed_Ici
    have h2 : IsClosed (C + (fun s : ℝ => -(s • e)) '' Ici (0:ℝ)) := h1.add_left_of_isCompact hC
    have h3 : U = (C + (fun s : ℝ => -(s • e)) '' Ici (0:ℝ))ᶜ := by
      ext x
      simp only [hU, mem_setOf_eq, mem_compl_iff, Set.mem_add, not_exists]
      constructor
      · rintro h c ⟨hc, _, ⟨s, hs, rfl⟩, rfl⟩
        exact h s hs (by simpa using hc)
      · intro h s hs hx
        exact h _ ⟨hx, -(s • e), ⟨s, hs, rfl⟩, by abel⟩
    rw [h3]; exact h2.isOpen_compl
  refine ⟨hopen, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ C, ℓ x ≤ M := by
    obtain ⟨M, hM⟩ := (hC.image ℓ.continuous).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  have hhigh : ∀ x : E, M < ℓ x → x ∈ U := by
    intro x hx s hs hc
    have := hM _ hc
    simp [he] at this
    linarith
  have hup : ∀ x ∈ U, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ U := by
    intro x hx s hs s' hs'
    have := hx (s + s') (by linarith)
    rwa [add_smul, ← add_assoc] at this
  let lam : E → ℝ := fun x => |ℓ x| + |M| + 1
  have hlam : ∀ x, 0 ≤ lam x := fun x => by positivity
  have hlamc : Continuous lam := by fun_prop
  have hf : ∀ x : E, M < ℓ (x + lam x • e) := by
    intro x
    simp only [map_add, map_smul, he, smul_eq_mul, mul_one, lam]
    have := neg_abs_le (ℓ x); have := le_abs_self M; linarith
  let p0 : U := ⟨(0:E) + lam 0 • e, hhigh _ (hf 0)⟩
  rw [contractible_iff_id_nullhomotopic]
  let f : C(U, U) := ⟨fun x => ⟨x.1 + lam x.1 • e, hhigh _ (hf x.1)⟩, by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.add ((hlamc.comp continuous_subtype_val).smul continuous_const)⟩
  refine ⟨p0, ContinuousMap.Homotopic.trans (g := f) ?_ ?_⟩
  · refine ⟨⟨⟨fun p => ⟨p.2.1 + ((p.1 : ℝ) * lam p.2.1) • e, hup _ p.2.2 _ (mul_nonneg p.1.2.1 (hlam _))⟩, ?_⟩, ?_, ?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      have : Continuous fun p : unitInterval × U => lam p.2.1 := hlamc.comp (by fun_prop)
      fun_prop
    · intro x; ext; simp
    · intro x; ext; simp [f]
  · refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • p0.1, hhigh _ ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · have h1 : M < ℓ (f p.2).1 := hf p.2.1
      have h2 : M < ℓ p0.1 := hf 0
      simp only [map_add, map_smul, smul_eq_mul]
      have h3 := p.1.2.1; have h4 := p.1.2.2
      by_cases h : (p.1 : ℝ) = 1
      · rw [h]; linarith
      · have : 0 < 1 - (p.1 : ℝ) := by
          rcases lt_or_eq_of_le h4 with h5 | h5
          · linarith
          · exact absurd h5 h
        nlinarith
    · refine Continuous.subtype_mk ?_ _
      have : Continuous fun p : unitInterval × U => (f p.2).1 := by fun_prop
      fun_prop
    · intro x; ext; simp
    · intro x; ext; simp

/-- Main lemma: local systems off an `e`-convex compact set are trivial. -/
theorem triv_compl {C : Set E} (hC : IsCompact C) {e : E} (ℓ : E →L[ℝ] ℝ) (he : ℓ e = 1)
    (hconv : ∀ x : E, ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → x + s • e ∈ C → x - s' • e ∈ C → x ∈ C)
    (hpre : IsPreconnected {x : E | ∀ s : ℝ, x + s • e ∉ C})
    {t : E → E → G} (ht : LS t Cᶜ) : Triv t Cᶜ := by
  obtain ⟨o1, c1⟩ := contractible_up hC ℓ he
  obtain ⟨o2, c2⟩ := contractible_up (e := -e) hC (-ℓ) (by simp [he])
  have hun : Cᶜ = {x : E | ∀ s : ℝ, 0 ≤ s → x + s • e ∉ C} ∪
      {x : E | ∀ s : ℝ, 0 ≤ s → x + s • (-e) ∉ C} := by
    ext x
    simp only [mem_compl_iff, mem_union, mem_setOf_eq]
    constructor
    · intro hx
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩ := hcon
      exact hx (hconv x s s' hs hs' h1 (by simpa [sub_eq_add_neg] using h2))
    · rintro (h | h)
      · simpa using h 0 le_rfl
      · simpa using h 0 le_rfl
  have hin : {x : E | ∀ s : ℝ, x + s • e ∉ C} = {x : E | ∀ s : ℝ, 0 ≤ s → x + s • e ∉ C} ∩
      {x : E | ∀ s : ℝ, 0 ≤ s → x + s • (-e) ∉ C} := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨fun s _ => h s, fun s _ => by simpa using h (-s)⟩
    · rintro ⟨h1, h2⟩ s
      rcases le_total 0 s with hs | hs
      · exact h1 s hs
      · simpa using h2 (-s) (by linarith)
  rw [hun] at ht ⊢
  refine Triv.union o1 o2 (hin ▸ hpre) ?_ ?_
  · exact triv_of_sc_set o1 inferInstance (ht.mono subset_union_left)
  · exact triv_of_sc_set o2 inferInstance (ht.mono subset_union_right)

end shadow

section coords
variable {G : Type*} [Group G] {n : ℕ}

theorem convex_gt (i : Fin n) (r : ℝ) : Convex ℝ {x : Fin n → ℝ | r < x i} :=
  convex_halfSpace_gt (f := fun x : Fin n → ℝ => x i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ r
theorem convex_lt (i : Fin n) (r : ℝ) : Convex ℝ {x : Fin n → ℝ | x i < r} :=
  convex_halfSpace_lt (f := fun x : Fin n → ℝ => x i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ r

/-- complement of a cube -/
theorem triv_compl_box (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) {t : (Fin n → ℝ) → (Fin n → ℝ) → G}
    (ht : LS t (Metric.closedBall 0 r)ᶜ) : Triv t (Metric.closedBall 0 r)ᶜ := by
  have hmem : ∀ x : Fin n → ℝ, x ∈ Metric.closedBall 0 r ↔ ∀ i, |x i| ≤ r := by
    intro x; rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]; rfl
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  refine triv_compl (isCompact_closedBall 0 r) (e := Pi.single i0 1)
    (ContinuousLinearMap.proj i0) (by simp) ?_ ?_ ht
  · intro x s s' hs hs' h1 h2
    rw [hmem] at h1 h2 ⊢
    intro i
    have a := h1 i; have b := h2 i
    by_cases hi : i = i0
    · subst hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at a b
      rw [abs_le] at a b ⊢; constructor <;> linarith
    · simpa [hi] using a
  · have hset : {x : Fin n → ℝ | ∀ s : ℝ, x + s • Pi.single i0 1 ∉ Metric.closedBall 0 r} =
        {x : Fin n → ℝ | ∃ i, i ≠ i0 ∧ r < |x i|} := by
      ext x
      simp only [mem_setOf_eq, hmem, not_forall, not_le]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := h (-(x i0))
        by_cases h0 : i = i0
        · subst h0; simp at hi; linarith
        · exact ⟨i, h0, by simpa [h0] using hi⟩
      · rintro ⟨i, h0, hi⟩ s
        exact ⟨i, by simpa [h0] using hi⟩
    rw [hset]
    have pre2 : ∀ (P Q : Set (Fin n → ℝ)), Convex ℝ P → Convex ℝ Q → (P ∩ Q).Nonempty →
        IsPreconnected (P ∪ Q) := fun P Q hP hQ hne =>
      IsPreconnected.union' hne hP.isPreconnected hQ.isPreconnected
    have s1 : ∀ i, i ≠ i0 → {x : Fin n → ℝ | r < x i} ⊆ {x | ∃ i, i ≠ i0 ∧ r < |x i|} :=
      fun i hi x hx => ⟨i, hi, lt_of_lt_of_le hx (le_abs_self _)⟩
    have s2 : ∀ i, i ≠ i0 → {x : Fin n → ℝ | x i < -r} ⊆ {x | ∃ i, i ≠ i0 ∧ r < |x i|} :=
      fun i hi x hx => ⟨i, hi, by have : x i < -r := hx; rw [lt_abs]; right; linarith⟩
    have base : (fun _ => r + 1 : Fin n → ℝ) ∈ {x : Fin n → ℝ | r < x i1} := by simp
    refine isPreconnected_of_forall (fun _ => r + 1) ?_
    rintro y ⟨i, hi, hy⟩
    rcases lt_abs.1 hy with hy | hy
    · refine ⟨_, union_subset (s1 i1 h01) (s1 i hi), Or.inl base, Or.inr hy,
        pre2 _ _ (convex_gt _ _) (convex_gt _ _) ⟨fun _ => r + 1, by simp⟩⟩
    · by_cases h1 : i = i1
      · subst h1
        have hy' : y ∈ {x : Fin n → ℝ | x i1 < -r} := by simp; linarith
        refine ⟨_, union_subset (union_subset (s1 i1 h01) (s1 i2 h02)) (s2 i1 h01),
          Or.inl (Or.inl base), Or.inr hy', ?_⟩
        refine IsPreconnected.union' ?_ (pre2 _ _ (convex_gt _ _) (convex_gt _ _) ⟨fun _ => r + 1, by simp⟩)
          (convex_lt _ _).isPreconnected
        exact ⟨Function.update (fun _ => r + 1) i1 (-r-1), Or.inr (by simp [h12.symm]), by simp⟩
      · have hy' : y ∈ {x : Fin n → ℝ | x i < -r} := by simp; linarith
        refine ⟨_, union_subset (s1 i1 h01) (s2 i hi), Or.inl base, Or.inr hy',
          pre2 _ _ (convex_gt _ _) (convex_lt _ _) ⟨Function.update (fun _ => r + 1) i (-r-1), ?_, ?_⟩⟩
        · simp [Ne.symm h1]
        · simp

/-- complement of a compact subset of the first axis with nonempty... -/
theorem triv_compl_axis (hn : 3 ≤ n) {K : Set ℝ} (hK : IsCompact K)
    {t : (Fin n → ℝ) → (Fin n → ℝ) → G}
    (ht : LS t ((fun s : ℝ => (fun i : Fin n => if i.val = 0 then s else 0)) '' K)ᶜ) :
    Triv t ((fun s : ℝ => (fun i : Fin n => if i.val = 0 then s else 0)) '' K)ᶜ := by
  set f : ℝ → (Fin n → ℝ) := fun s : ℝ => (fun i : Fin n => if i.val = 0 then s else 0) with hf
  have hfc : Continuous f := by
    refine continuous_pi fun i => ?_
    by_cases h : i.val = 0 <;> simp [hf, h] <;> fun_prop
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hmem : ∀ x : Fin n → ℝ, x ∈ f '' K ↔ x i0 ∈ K ∧ ∀ i, i ≠ i0 → x i = 0 := by
    intro x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by simpa [hf, i0] using hs, fun i hi => ?_⟩
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hf, this]
    · rintro ⟨h1, h2⟩
      refine ⟨_, h1, ?_⟩
      funext i
      by_cases h : i.val = 0
      · have : i = i0 := Fin.ext h
        subst this; simp [hf, i0]
      · simp only [hf, if_neg h]; exact (h2 i (fun h' => h (by rw [h']))).symm
  refine triv_compl (hK.image hfc) (e := Pi.single i1 1)
    (ContinuousLinearMap.proj i1) (by simp) ?_ ?_ ht
  · intro x s s' hs hs' h1 h2
    rw [hmem] at h1 h2 ⊢
    refine ⟨by simpa [h01.symm] using h1.1, fun i hi => ?_⟩
    have a := h1.2 i hi; have b := h2.2 i hi
    by_cases hi1 : i = i1
    · subst hi1; simp at a b; linarith
    · simpa [hi1] using a
  · have hset : {x : Fin n → ℝ | ∀ s : ℝ, x + s • Pi.single i1 1 ∉ f '' K} =
        {x : Fin n → ℝ | x i0 ∉ K ∨ ∃ i, i ≠ i0 ∧ i ≠ i1 ∧ x i ≠ 0} := by
      ext x
      simp only [mem_setOf_eq, hmem, not_and_or, not_forall]
      constructor
      · intro h
        rcases h (-(x i1)) with h | ⟨i, hi, h⟩
        · left; simpa [h01.symm] using h
        · right
          by_cases h1 : i = i1
          · subst h1; simp at h
          · exact ⟨i, hi, h1, by simpa [h1] using h⟩
      · rintro (h | ⟨i, hi, h1, h⟩) s
        · left; simpa [h01.symm] using h
        · right; exact ⟨i, hi, by simpa [h1] using h⟩
    rw [hset]
    obtain ⟨c, hc⟩ : ∃ c, c ∉ K := by
      by_contra hcon
      push Not at hcon
      have : K = univ := eq_univ_of_forall hcon
      rw [this] at hK
      exact noncompact_univ ℝ hK
    set S := {x : Fin n → ℝ | x i0 ∉ K ∨ ∃ i, i ≠ i0 ∧ i ≠ i1 ∧ x i ≠ 0} with hS
    have hslice : ∀ c, Convex ℝ {x : Fin n → ℝ | x i0 = c} := fun c =>
      convex_hyperplane (f := fun x : Fin n → ℝ => x i0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c
    have pre2 : ∀ (P Q : Set (Fin n → ℝ)), Convex ℝ P → Convex ℝ Q → (P ∩ Q).Nonempty →
        IsPreconnected (P ∪ Q) := fun P Q hP hQ hne =>
      IsPreconnected.union' hne hP.isPreconnected hQ.isPreconnected
    have t1 : ∀ c, c ∉ K → {x : Fin n → ℝ | x i0 = c} ⊆ S := fun c hc x hx => by
      left; simpa [show x i0 = c from hx] using hc
    have t2 : ∀ i, i ≠ i0 → i ≠ i1 → {x : Fin n → ℝ | 0 < x i} ⊆ S := fun i h0 h1 x hx =>
      Or.inr ⟨i, h0, h1, ne_of_gt hx⟩
    have t3 : ∀ i, i ≠ i0 → i ≠ i1 → {x : Fin n → ℝ | x i < 0} ⊆ S := fun i h0 h1 x hx =>
      Or.inr ⟨i, h0, h1, ne_of_lt hx⟩
    refine isPreconnected_of_forall (fun _ => c) ?_
    rintro y (hy | ⟨i, h0, h1, hy⟩)
    · refine ⟨_, union_subset (union_subset (t1 c hc) (t2 i2 h02 h12.symm)) (t1 _ hy),
        Or.inl (Or.inl rfl), Or.inr rfl, ?_⟩
      refine IsPreconnected.union' ?_ (pre2 _ _ (hslice _) (convex_gt _ _)
        ⟨Function.update (fun _ => 1) i0 c, by simp, by simp [h02]⟩) (hslice _).isPreconnected
      exact ⟨Function.update (fun _ => 1) i0 (y i0), Or.inr (by simp [h02]), by simp⟩
    · rcases lt_or_gt_of_ne hy with hy | hy
      · refine ⟨_, union_subset (t1 c hc) (t3 i h0 h1), Or.inl rfl, Or.inr hy,
          pre2 _ _ (hslice _) (convex_lt _ _) ⟨Function.update (fun _ => -1) i0 c, by simp, by simp [h0]⟩⟩
      · refine ⟨_, union_subset (t1 c hc) (t2 i h0 h1), Or.inl rfl, Or.inr hy,
          pre2 _ _ (hslice _) (convex_gt _ _) ⟨Function.update (fun _ => 1) i0 c, by simp, by simp [h0]⟩⟩

end coords
end OMA.W

-- part 3
open Set Filter Topology

namespace OMA.W

/-! ### the circle of length four -/
abbrev T4 := AddCircle (4:ℝ)

noncomputable def Cc (x : T4) : ℝ := 1 - ‖x‖
noncomputable def Ss (x : T4) : ℝ := 1 - ‖x - ((1:ℝ) : T4)‖

instance fact4 : Fact ((0:ℝ) < 4) := ⟨by norm_num⟩

theorem norm_coe {r : ℝ} (h : |r| ≤ 2) : ‖(r : T4)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff (4:ℝ) (by norm_num)).2 (by rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith)

theorem coe_add4 (r : ℝ) : ((r + 4 : ℝ) : T4) = r := by
  have := AddCircle.coe_add_period (4:ℝ) r
  simpa using this

theorem exists_rep (x : T4) : ∃ r : ℝ, -2 < r ∧ r ≤ 2 ∧ (r : T4) = x := by
  have h : x ∈ (fun r : ℝ => (r : T4)) '' Ioc (-2) (-2 + 4) := by
    have := AddCircle.coe_image_Ioc_eq (4:ℝ) (-2)
    rw [this]; trivial
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨r, h1, by linarith, h3⟩

theorem Cc_coe {r : ℝ} (h1 : -2 ≤ r) (h2 : r ≤ 2) : Cc (r : T4) = 1 - |r| := by
  rw [Cc, norm_coe (abs_le.2 ⟨h1, h2⟩)]

theorem Ss_coe {r : ℝ} (h1 : -1 ≤ r) (h2 : r ≤ 3) : Ss (r : T4) = 1 - |r - 1| := by
  rw [Ss, ← AddCircle.coe_sub, norm_coe (abs_le.2 ⟨by linarith, by linarith⟩)]

theorem Ss_coe' {r : ℝ} (h1 : -3 ≤ r) (h2 : r ≤ -1) : Ss (r : T4) = -2 - r := by
  rw [← coe_add4 r, Ss_coe (by linarith) (by linarith), abs_of_nonneg (by linarith)]; ring

/-- the main case analysis -/
theorem CS_cases (x : T4) : ∃ r : ℝ, (r : T4) = x ∧
    ((-2 < r ∧ r ≤ -1 ∧ Cc x = 1 + r ∧ Ss x = -2 - r) ∨
     (-1 ≤ r ∧ r ≤ 0 ∧ Cc x = 1 + r ∧ Ss x = r) ∨
     (0 ≤ r ∧ r ≤ 1 ∧ Cc x = 1 - r ∧ Ss x = r) ∨
     (1 ≤ r ∧ r ≤ 2 ∧ Cc x = 1 - r ∧ Ss x = 2 - r)) := by
  obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
  refine ⟨r, rfl, ?_⟩
  rcases le_total r (-1) with h | h
  · left
    refine ⟨h1, h, ?_, Ss_coe' (by linarith) h⟩
    rw [Cc_coe h1.le h2, abs_of_nonpos (by linarith)]; ring
  rcases le_total r 0 with h' | h'
  · right; left
    refine ⟨h, h', ?_, ?_⟩
    · rw [Cc_coe h1.le h2, abs_of_nonpos (by linarith)]; ring
    · rw [Ss_coe h (by linarith), abs_of_nonpos (by linarith)]; ring
  rcases le_total r 1 with h'' | h''
  · right; right; left
    refine ⟨h', h'', ?_, ?_⟩
    · rw [Cc_coe h1.le h2, abs_of_nonneg (by linarith)]
    · rw [Ss_coe h (by linarith), abs_of_nonpos (by linarith)]; ring
  · right; right; right
    refine ⟨h'', h2, ?_, ?_⟩
    · rw [Cc_coe h1.le h2, abs_of_nonneg (by linarith)]
    · rw [Ss_coe h (by linarith), abs_of_nonneg (by linarith)]; ring

theorem absCS (x : T4) : |Cc x| + |Ss x| = 1 := by
  obtain ⟨r, -, h | h | h | h⟩ := CS_cases x <;> obtain ⟨h1, h2, h3, h4⟩ := h <;> rw [h3, h4]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

theorem CS_inj {x y : T4} (h1 : Cc x = Cc y) (h2 : Ss x = Ss y) : x = y := by
  obtain ⟨r, rfl, h⟩ := CS_cases x
  obtain ⟨s, rfl, h'⟩ := CS_cases y
  have : r = s := by
    rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;>
      obtain ⟨a1, a2, a3, a4⟩ := h <;> obtain ⟨b1, b2, b3, b4⟩ := h' <;>
      rw [a3, b3] at h1 <;> rw [a4, b4] at h2 <;> linarith
  rw [this]

theorem CS_surj {a b : ℝ} (h : |a| + |b| = 1) : ∃ x : T4, Cc x = a ∧ Ss x = b := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at h
    have ha := abs_le.1 (show |a| ≤ 1 by linarith)
    refine ⟨((1 - a : ℝ) : T4), ?_, ?_⟩
    · rw [Cc_coe (by linarith) (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [Ss_coe (by linarith) (by linarith)]
      have : 1 - a - 1 = -a := by ring
      rw [this, abs_neg]; linarith
  · rw [abs_of_nonpos hb] at h
    have ha := abs_le.1 (show |a| ≤ 1 by linarith)
    refine ⟨((a - 1 : ℝ) : T4), ?_, ?_⟩
    · rw [Cc_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)]; ring
    · rcases le_total a 0 with h0 | h0
      · rw [Ss_coe' (by linarith) (by linarith)]
        rw [abs_of_nonpos h0] at h; linarith
      · rw [Ss_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)]
        rw [abs_of_nonneg h0] at h; linarith

theorem continuous_Cc : Continuous Cc := by unfold Cc; fun_prop
theorem continuous_Ss : Continuous Ss := by unfold Ss; fun_prop

theorem Cc_lip (x y : T4) : |Cc x - Cc y| ≤ dist x y := by
  have : Cc x - Cc y = ‖y‖ - ‖x‖ := by simp [Cc]
  rw [this, dist_comm, dist_eq_norm]; exact abs_norm_sub_norm_le _ _

theorem Ss_lip (x y : T4) : |Ss x - Ss y| ≤ dist x y := by
  have : Ss x - Ss y = ‖y - ((1:ℝ):T4)‖ - ‖x - ((1:ℝ):T4)‖ := by simp [Ss]
  rw [this, dist_comm, dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans (by simp)

theorem abs_Cc_le (x : T4) : |Cc x| ≤ 1 := by have := absCS x; have := abs_nonneg (Ss x); linarith
theorem abs_Ss_le (x : T4) : |Ss x| ≤ 1 := by have := absCS x; have := abs_nonneg (Cc x); linarith

theorem Cc_of_Ss_zero {x : T4} (h : Ss x = 0) : Cc x = 1 ∨ Cc x = -1 := by
  have := absCS x; rw [h] at this; simp at this
  rcases abs_cases (Cc x) with h | h
  · left; linarith
  · right; linarith

theorem eq_zero_of_Cc {x : T4} (h : Cc x = 1) : x = 0 := by
  have : ‖x‖ = 0 := by have : 1 - ‖x‖ = 1 := h; linarith
  exact norm_eq_zero.1 this

theorem Cc_zero : Cc 0 = 1 := by simp [Cc]
theorem Ss_zero : Ss 0 = 0 := by
  have := absCS 0; rw [Cc_zero] at this; simp at this; exact this

/-- diamond polar coordinates -/
theorem polar_exists (a b : ℝ) (h : 0 < |a| + |b|) :
    ∃ x : T4, a = (|a| + |b|) * Cc x ∧ b = (|a| + |b|) * Ss x := by
  obtain ⟨x, h1, h2⟩ := CS_surj (a := a / (|a| + |b|)) (b := b / (|a| + |b|)) (by
    rw [abs_div, abs_div, abs_of_pos h, ← add_div, div_self h.ne'])
  refine ⟨x, ?_, ?_⟩
  · rw [h1]; field_simp
  · rw [h2]; field_simp

theorem polar_abs {R : ℝ} (hR : 0 ≤ R) (x : T4) : |R * Cc x| + |R * Ss x| = R := by
  rw [abs_mul, abs_mul, ← mul_add, absCS, mul_one, abs_of_nonneg hR]

theorem Cc_neg_two (x : T4) : Cc (((2:ℝ):T4) - x) = -Cc x ∧ Ss (((2:ℝ):T4) - x) = Ss x := by
  constructor
  · obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
    rw [← AddCircle.coe_sub, Cc_coe h1.le h2]
    rcases le_total 0 r with h | h
    · rw [Cc_coe (by linarith) (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg h]; ring
    · rw [show (2 - r : ℝ) = (-2 - r) + 4 by ring, coe_add4, Cc_coe (by linarith) (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos h]; ring
  · simp only [Ss]
    have : ((2:ℝ):T4) - x - ((1:ℝ):T4) = -(x - ((1:ℝ):T4)) := by
      have h : ((2:ℝ):T4) = ((1:ℝ):T4) + ((1:ℝ):T4) := by rw [← AddCircle.coe_add]; norm_num
      rw [h]; abel
    rw [this, norm_neg]

theorem Cc_neg (x : T4) : Cc (-x) = Cc x ∧ Ss (-x) = -Ss x := by
  constructor
  · simp [Cc]
  · have h := absCS x
    obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
    rw [← AddCircle.coe_neg]
    rcases le_total r (-1) with h | h
    · rw [Ss_coe (by linarith) (by linarith), Ss_coe' (by linarith) h, abs_of_nonneg (by linarith)]; ring
    · rcases le_total r 1 with h' | h'
      · rw [Ss_coe (by linarith) (by linarith), Ss_coe h (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; ring
      · rw [Ss_coe' (by linarith) (by linarith), Ss_coe h (by linarith), abs_of_nonneg (by linarith)]; ring

end OMA.W

-- part 4
open Set Filter Topology

namespace OMA.W

section openemb
variable {A B C G : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [Group G]

/-- open embedding on an open set -/
def OpEmb (f : A → B) (O : Set A) : Prop :=
  IsOpen O ∧ (∀ x ∈ O, ContinuousAt f x) ∧ InjOn f O ∧ ∀ x ∈ O, 𝓝 (f x) ≤ map f (𝓝 x)

/-- explicit local inverse data -/
def InvAt (f : A → B) (g : B → A) (x : A) : Prop :=
  ContinuousAt f x ∧ ContinuousAt g (f x) ∧ g (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y

theorem OpEmb.of_inv {f : A → B} {O : Set A} (hO : IsOpen O) (g : B → A)
    (h : ∀ x ∈ O, InvAt f g x) : OpEmb f O := by
  refine ⟨hO, fun x hx => (h x hx).1, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← (h x hx).2.2.1, hxy, (h y hy).2.2.1]
  · intro x hx s hs
    obtain ⟨-, h1, h2, h3⟩ := h x hx
    have h4 : ∀ᶠ y in 𝓝 (f x), f (g y) ∈ s := by
      have : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa [ContinuousAt, h2] using h1
      exact this.eventually (mem_map.1 hs)
    filter_upwards [h3, h4] with y h5 h6
    rwa [h5] at h6

theorem OpEmb.map_nhds {f : A → B} {O : Set A} (h : OpEmb f O) {x : A} (hx : x ∈ O) :
    map f (𝓝 x) = 𝓝 (f x) := le_antisymm (h.2.1 x hx) (h.2.2.2 x hx)

theorem OpEmb.mono {f : A → B} {O O' : Set A} (h : OpEmb f O) (hO : IsOpen O') (hs : O' ⊆ O) :
    OpEmb f O' :=
  ⟨hO, fun x hx => h.2.1 x (hs hx), h.2.2.1.mono hs, fun x hx => h.2.2.2 x (hs hx)⟩

theorem OpEmb.comp {f : A → B} {g : B → C} {O : Set A} {O' : Set B} (hf : OpEmb f O) (hg : OpEmb g O')
    (hs : ∀ x ∈ O, f x ∈ O') : OpEmb (g ∘ f) O := by
  refine ⟨hf.1, fun x hx => (hg.2.1 _ (hs x hx)).comp (hf.2.1 x hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hf.2.2.1 hx hy (hg.2.2.1 (hs x hx) (hs y hy) hxy)
  · intro x hx
    rw [← Filter.map_map, hf.map_nhds hx, Function.comp_apply, hg.map_nhds (hs x hx)]

theorem OpEmb.isOpen_image {f : A → B} {O U : Set A} (h : OpEmb f O) (hU : IsOpen U) (hs : U ⊆ O) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← h.map_nhds (hs hx)]
  exact image_mem_map (hU.mem_nhds hx)

theorem OpEmb.map_diag {f : A → B} {O : Set A} (h : OpEmb f O) {x : A} (hx : x ∈ O) :
    map (fun p : A × A => (f p.1, f p.2)) (𝓝 (x, x)) = 𝓝 (f x, f x) := by
  rw [nhds_prod_eq, nhds_prod_eq, ← h.map_nhds hx, Filter.prod_map_map_eq]

end openemb

/-! ### polar inverse -/
noncomputable def rep (x : T4) : ℝ := (AddCircle.equivIoc (4:ℝ) (-2) x : ℝ)

theorem rep_coe {r : ℝ} (h1 : -2 < r) (h2 : r ≤ 2) : rep (r : T4) = r :=
  AddCircle.equivIoc_coe_of_mem (p := (4:ℝ)) (a := -2) ⟨h1, by linarith⟩

theorem coe_rep (x : T4) : ((rep x : ℝ) : T4) = x := AddCircle.coe_equivIoc (p := (4:ℝ)) (a := -2)

theorem two_eq : (((-2:ℝ)) : T4) = ((2:ℝ) : T4) := by
  rw [← coe_add4 (-2)]; norm_num

theorem rep_cont {x : T4} (h : x ≠ ((2:ℝ):T4)) : ContinuousAt rep x := by
  rw [← two_eq] at h
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIoc (4:ℝ) (-2) h)

theorem ne_two {r : ℝ} (h1 : -2 < r) (h2 : r < 2) : (r : T4) ≠ ((2:ℝ):T4) := by
  intro h
  have := congrArg rep h
  rw [rep_coe h1 h2.le, rep_coe (by norm_num) le_rfl] at this
  linarith

noncomputable def ang (a b : ℝ) : T4 :=
  if 0 ≤ b then ((1 - a / (|a| + |b|) : ℝ) : T4) else ((a / (|a| + |b|) - 1 : ℝ) : T4)

theorem ang_spec {a b : ℝ} (h : 0 < |a| + |b|) :
    (|a| + |b|) * Cc (ang a b) = a ∧ (|a| + |b|) * Ss (ang a b) = b := by
  set R := |a| + |b| with hR
  have h1 : |a / R| + |b / R| = 1 := by
    rw [abs_div, abs_div, abs_of_pos h, ← add_div, ← hR, div_self h.ne']
  have ea : R * (a / R) = a := by field_simp
  have eb : R * (b / R) = b := by field_simp
  have ha := abs_le.1 (show |a / R| ≤ 1 by have := abs_nonneg (b / R); linarith)
  suffices Cc (ang a b) = a / R ∧ Ss (ang a b) = b / R by rw [this.1, this.2]; exact ⟨ea, eb⟩
  unfold ang
  rw [← hR]
  split_ifs with hb
  · have hb' : 0 ≤ b / R := div_nonneg hb h.le
    rw [abs_of_nonneg hb'] at h1
    constructor
    · rw [Cc_coe (by linarith) (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [Ss_coe (by linarith) (by linarith)]
      have : 1 - a / R - 1 = -(a / R) := by ring
      rw [this, abs_neg]; linarith
  · have hb' : b / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
    rw [abs_of_nonpos hb'] at h1
    constructor
    · rw [Cc_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)]; ring
    · rcases le_total (a / R) 0 with h0 | h0
      · rw [Ss_coe' (by linarith) (by linarith)]
        rw [abs_of_nonpos h0] at h1; linarith
      · rw [Ss_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)]
        rw [abs_of_nonneg h0] at h1; linarith

theorem ang_polar {R : ℝ} (hR : 0 < R) (x : T4) : ang (R * Cc x) (R * Ss x) = x := by
  have h := polar_abs hR.le x
  obtain ⟨h1, h2⟩ := ang_spec (a := R * Cc x) (b := R * Ss x) (by rw [h]; exact hR)
  rw [h] at h1 h2
  exact CS_inj (mul_left_cancel₀ hR.ne' h1) (mul_left_cancel₀ hR.ne' h2)

theorem ang_cont {a b : ℝ} (h : 0 < |a| + |b|) :
    ContinuousAt (fun p : ℝ × ℝ => ang p.1 p.2) (a, b) := by
  have hq : ContinuousAt (fun p : ℝ × ℝ => p.1 / (|p.1| + |p.2|)) (a, b) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) h.ne'
  have c1 : ContinuousAt (fun p : ℝ × ℝ => ((1 - p.1 / (|p.1| + |p.2|) : ℝ) : T4)) (a, b) :=
    (AddCircle.continuous_mk' (4:ℝ)).continuousAt.comp (continuousAt_const.sub hq)
  have c2 : ContinuousAt (fun p : ℝ × ℝ => ((p.1 / (|p.1| + |p.2|) - 1 : ℝ) : T4)) (a, b) :=
    (AddCircle.continuous_mk' (4:ℝ)).continuousAt.comp (hq.sub continuousAt_const)
  rcases lt_trichotomy b 0 with hb | hb | hb
  · refine c2.congr ?_
    have : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), p.2 < 0 := (continuous_snd.tendsto (a, b)).eventually (gt_mem_nhds hb)
    filter_upwards [this] with p hp
    rw [ang, if_neg (not_le.2 hp)]
  · subst hb
    have e : ((1 - a / (|a| + |(0:ℝ)|) : ℝ) : T4) = ((a / (|a| + |(0:ℝ)|) - 1 : ℝ) : T4) := by
      simp only [abs_zero, add_zero] at h ⊢
      rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h ⊢; have h5 : a / a = 1 := div_self h.ne'; rw [h5]
      · rw [h1] at h ⊢
        have : a ≠ 0 := by linarith
        have h3 : a / -a = -1 := by field_simp
        rw [h3]
        have := two_eq
        norm_num at this ⊢
        exact this.symm
    have v : ang a 0 = ((1 - a / (|a| + |(0:ℝ)|) : ℝ) : T4) := by rw [ang, if_pos le_rfl]
    unfold ContinuousAt at c1 c2 ⊢
    simp only at c1 c2 ⊢
    rw [v]
    rw [← e] at c2
    exact Filter.Tendsto.if' c1 c2
  · refine c1.congr ?_
    have : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), 0 < p.2 := (continuous_snd.tendsto (a, b)).eventually (lt_mem_nhds hb)
    filter_upwards [this] with p hp
    rw [ang, if_pos hp.le]

/-! ### ring maps -/
abbrev C3 := T4 × (ℝ × ℝ)

/-- parameters -/
structure RP where
  s : ℝ
  ρ : ℝ
  δ : ℝ
  k : ℝ
  hs : 0 < s
  hδ : 0 < δ
  hk : 0 < k
  hk1 : k ≤ 1/2
  h1 : 1/2 + 4*δ < ρ
  h2 : s*(ρ + 2*δ) < 2
  h3 : ρ + 2*δ < 1

noncomputable def ring3 (r : RP) (c : T4) (o : Bool) : C3 → C3 := fun z =>
  (c + ((r.s * ((r.ρ + r.δ * z.2.1) * Cc z.1) : ℝ) : T4),
    if o then (r.k * (r.δ * z.2.2), r.k * ((r.ρ + r.δ * z.2.1) * Ss z.1))
    else (r.k * ((r.ρ + r.δ * z.2.1) * Ss z.1), r.k * (r.δ * z.2.2)))

noncomputable def iring3 (r : RP) (c : T4) (o : Bool) : C3 → C3 := fun y =>
  let a := rep (y.1 - c) / r.s
  let u := (if o then y.2.2 else y.2.1) / r.k
  let v := (if o then y.2.1 else y.2.2) / r.k
  (ang a u, ((|a| + |u| - r.ρ) / r.δ, v / r.δ))

theorem continuous_ring3 (r : RP) (c : T4) (o : Bool) : Continuous (ring3 r c o) := by
  have h : Continuous fun z : C3 => ((r.s * ((r.ρ + r.δ * z.2.1) * Cc z.1) : ℝ) : T4) :=
    (AddCircle.continuous_mk' (4:ℝ)).comp (by fun_prop [Cc, Ss])
  unfold ring3
  cases o <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop [Cc, Ss]

def Ot (r : ℝ) : Set (ℝ × ℝ) := {w | ‖w‖ < r}

theorem norm_lt_iff' {w : ℝ × ℝ} {r : ℝ} : ‖w‖ < r ↔ |w.1| < r ∧ |w.2| < r := by
  rw [Prod.norm_def, max_lt_iff]; rfl
theorem norm_le_iff' {w : ℝ × ℝ} {r : ℝ} : ‖w‖ ≤ r ↔ |w.1| ≤ r ∧ |w.2| ≤ r := by
  rw [Prod.norm_def, max_le_iff]; rfl

theorem RP.R_bd (r : RP) {w : ℝ × ℝ} (hw : ‖w‖ < 2) :
    r.ρ - 2*r.δ < r.ρ + r.δ * w.1 ∧ r.ρ + r.δ * w.1 < r.ρ + 2*r.δ := by
  have h := abs_lt.1 (norm_lt_iff'.1 hw).1
  have := r.hδ
  constructor <;> nlinarith

theorem RP.R_pos (r : RP) {w : ℝ × ℝ} (hw : ‖w‖ < 2) : 0 < r.ρ + r.δ * w.1 := by
  have := r.R_bd hw; have := r.h1; have := r.hδ; linarith

theorem RP.x_bd (r : RP) {w : ℝ × ℝ} (hw : ‖w‖ < 2) (x : T4) :
    |r.s * ((r.ρ + r.δ * w.1) * Cc x)| < 2 := by
  have h1 := r.R_bd hw; have h2 := r.R_pos hw; have h3 := r.h2; have h4 := r.hs
  rw [abs_mul, abs_mul, abs_of_pos h4, abs_of_pos h2]
  have := abs_Cc_le x
  have h5 := abs_nonneg (Cc x)
  calc r.s * ((r.ρ + r.δ * w.1) * |Cc x|) ≤ r.s * ((r.ρ + r.δ * w.1) * 1) := by gcongr
    _ ≤ r.s * (r.ρ + 2*r.δ) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1.2.le h4.le
    _ < 2 := h3

theorem ring3_inv (r : RP) (c : T4) (o : Bool) {z : C3} (hz : ‖z.2‖ < 2) :
    InvAt (ring3 r c o) (iring3 r c o) z := by
  obtain ⟨x, w1, w2⟩ := z
  simp only at hz
  have hR := r.R_pos hz
  have hx := abs_lt.1 (r.x_bd hz x)
  have hs := r.hs; have hk := r.hk; have hd := r.hδ
  simp only at hR hx
  set R := r.ρ + r.δ * w1 with hRdef
  have e1 : ((ring3 r c o (x, w1, w2)).1 - c) = ((r.s * (R * Cc x) : ℝ) : T4) := by
    simp [ring3, hRdef]
  have e2 : rep ((ring3 r c o (x, w1, w2)).1 - c) = r.s * (R * Cc x) := by
    rw [e1, rep_coe hx.1 hx.2.le]
  have hab : |R * Cc x| + |R * Ss x| = R := polar_abs hR.le x
  have eu : (if o then (ring3 r c o (x, w1, w2)).2.2 else (ring3 r c o (x, w1, w2)).2.1) / r.k = R * Ss x := by
    cases o <;> simp [ring3, ← hRdef] <;> field_simp
  have ev : (if o then (ring3 r c o (x, w1, w2)).2.1 else (ring3 r c o (x, w1, w2)).2.2) / r.k = r.δ * w2 := by
    cases o <;> simp [ring3] <;> field_simp
  have ea : rep ((ring3 r c o (x, w1, w2)).1 - c) / r.s = R * Cc x := by rw [e2]; field_simp
  have crep : ContinuousAt (fun y : C3 => rep (y.1 - c) / r.s) (ring3 r c o (x, w1, w2)) := by
    refine ContinuousAt.div_const ?_ _
    refine ContinuousAt.comp (f := fun y : C3 => y.1 - c) (g := rep) ?_ (by fun_prop)
    simp only [e1]
    exact rep_cont (ne_two hx.1 hx.2)
  have cu : ContinuousAt (fun y : C3 => (if o then y.2.2 else y.2.1) / r.k) (ring3 r c o (x, w1, w2)) := by
    cases o <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop
  have cv : ContinuousAt (fun y : C3 => (if o then y.2.1 else y.2.2) / r.k) (ring3 r c o (x, w1, w2)) := by
    cases o <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop
  refine ⟨(continuous_ring3 r c o).continuousAt, ?_, ?_, ?_⟩
  · have h1 : ContinuousAt (fun y : C3 => ang (rep (y.1 - c) / r.s) ((if o then y.2.2 else y.2.1) / r.k))
        (ring3 r c o (x, w1, w2)) := by
      refine ContinuousAt.comp (f := fun y : C3 => (rep (y.1 - c) / r.s, (if o then y.2.2 else y.2.1) / r.k))
        (g := fun p : ℝ × ℝ => ang p.1 p.2) ?_ (crep.prodMk cu)
      refine ang_cont ?_
      rw [ea, eu, hab]; exact hR
    unfold iring3
    exact h1.prodMk ((((crep.abs.add cu.abs).sub continuousAt_const).div_const _).prodMk (cv.div_const _))
  · unfold iring3
    simp only
    rw [ea, eu, ev, hab, ang_polar hR]
    ext
    · rfl
    · simp only [hRdef]; field_simp; ring
    · simp only; field_simp
  · have h1 : ∀ᶠ y in 𝓝 (ring3 r c o (x, w1, w2)),
        0 < |rep (y.1 - c) / r.s| + |(if o then y.2.2 else y.2.1) / r.k| := by
      have := (crep.abs.add cu.abs).tendsto.eventually (lt_mem_nhds (a := 0) (by
        show 0 < |rep ((ring3 r c o (x, w1, w2)).1 - c) / r.s| + |(if o then (ring3 r c o (x, w1, w2)).2.2 else (ring3 r c o (x, w1, w2)).2.1) / r.k|
        rw [ea, eu, hab]; exact hR))
      exact this
    filter_upwards [h1] with y hy
    obtain ⟨h3, h4⟩ := ang_spec hy
    have h5 : r.ρ + r.δ * ((|rep (y.1 - c) / r.s| + |(if o then y.2.2 else y.2.1) / r.k| - r.ρ) / r.δ) =
        |rep (y.1 - c) / r.s| + |(if o then y.2.2 else y.2.1) / r.k| := by field_simp; ring
    have h6 : r.s * (rep (y.1 - c) / r.s) = rep (y.1 - c) := by field_simp
    unfold iring3 ring3
    simp only
    rw [h5, h3, h4, h6, coe_rep]
    obtain ⟨y1, y2, y3⟩ := y
    cases o <;> simp <;> constructor <;> field_simp

/-! ### the direction operator -/
abbrev Mo (d : ℕ) := (Fin d → T4) × (ℝ × ℝ)

def tb (d : ℕ) (r : ℝ) : Set (Mo d) := {z | ‖z.2‖ < r}
def tc (d : ℕ) (r : ℝ) : Set (Mo d) := {z | ‖z.2‖ ≤ r}

theorem isOpen_tb (d : ℕ) (r : ℝ) : IsOpen (tb d r) := isOpen_lt (by fun_prop) continuous_const
theorem isCompact_tc (d : ℕ) (r : ℝ) : IsCompact (tc d r) := by
  have : tc d r = univ ×ˢ Metric.closedBall (0 : ℝ × ℝ) r := by
    ext z; simp [tc]
  rw [this]
  exact isCompact_univ.prod (isCompact_closedBall _ _)
theorem tb_sub_tc {d : ℕ} {r r' : ℝ} (h : r ≤ r') : tb d r ⊆ tc d r' := fun z hz => le_trans (le_of_lt hz) h
theorem tc_sub_tb {d : ℕ} {r r' : ℝ} (h : r < r') : tc d r ⊆ tb d r' := fun z hz => lt_of_le_of_lt hz h

def dm {d : ℕ} (i : Fin d) (f : C3 → C3) : Mo d → Mo d := fun z =>
  (Function.update z.1 i (f (z.1 i, z.2)).1, (f (z.1 i, z.2)).2)

theorem dm_cont {d : ℕ} (i : Fin d) {f : C3 → C3} {z : Mo d} (hf : ContinuousAt f (z.1 i, z.2)) :
    ContinuousAt (dm i f) z := by
  have h : ContinuousAt (fun z : Mo d => f (z.1 i, z.2)) z :=
    ContinuousAt.comp (f := fun z : Mo d => ((z.1 i, z.2) : C3)) (g := f) hf (by fun_prop)
  exact (ContinuousAt.update continuousAt_fst i (continuousAt_fst.comp h)).prodMk (continuousAt_snd.comp h)

theorem dm_inv {d : ℕ} (i : Fin d) {f g : C3 → C3} {z : Mo d} (h : InvAt f g (z.1 i, z.2)) :
    InvAt (dm i f) (dm i g) z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ((dm i f z).1 i, (dm i f z).2) = f (z.1 i, z.2) := by simp [dm]
  refine ⟨dm_cont i h1, dm_cont i (by rw [e]; exact h2), ?_, ?_⟩
  · unfold dm; simp only [Function.update_self, Prod.mk.eta, h3, Function.update_idem, Function.update_eq_self]
  · have : Tendsto (fun y : Mo d => ((y.1 i, y.2) : C3)) (𝓝 (dm i f z)) (𝓝 (f (z.1 i, z.2))) := by
      rw [← e]; exact ((continuous_apply i).comp continuous_fst |>.prodMk continuous_snd).tendsto _
    filter_upwards [this.eventually h4] with y hy
    unfold dm; simp only [Function.update_self, Prod.mk.eta, hy, Function.update_idem, Function.update_eq_self]

theorem dm_ring_opEmb {d : ℕ} (i : Fin d) (r : RP) (c : T4) (o : Bool) :
    OpEmb (dm i (ring3 r c o)) (tb d 2) :=
  OpEmb.of_inv (isOpen_tb d 2) (dm i (iring3 r c o)) fun z hz => dm_inv i (ring3_inv r c o hz)

theorem ring3_in (r : RP) (c : T4) (o : Bool) {z : C3} (hz : ‖z.2‖ < 2) :
    ‖(ring3 r c o z).2‖ < 1/2 := by
  have h1 := r.R_bd hz; have h2 := r.R_pos hz; have h3 := r.h3; have h4 := r.hk; have h5 := r.hk1
  have h6 := r.hδ; have h7 := r.h1
  have h8 := (norm_lt_iff'.1 hz).2
  have a1 : |r.k * ((r.ρ + r.δ * z.2.1) * Ss z.1)| < 1/2 := by
    rw [abs_mul, abs_mul, abs_of_pos h4, abs_of_pos h2]
    have := abs_Ss_le z.1
    have h9 : (r.ρ + r.δ * z.2.1) * |Ss z.1| ≤ (r.ρ + r.δ * z.2.1) * 1 := by gcongr
    nlinarith [abs_nonneg (Ss z.1)]
  have a2 : |r.k * (r.δ * z.2.2)| < 1/2 := by
    rw [abs_mul, abs_mul, abs_of_pos h4, abs_of_pos h6]
    have : r.δ * |z.2.2| < r.δ * 2 := by gcongr
    have h10 : 0 ≤ r.δ * |z.2.2| := by positivity
    nlinarith
  rw [norm_lt_iff']
  cases o <;> simp only [ring3, if_true, Bool.false_eq_true, if_false]
  · exact ⟨a1, a2⟩
  · exact ⟨a2, a1⟩

end OMA.W

-- part 5
open Set Filter Topology

namespace OMA.W

section disc
variable {G : Type*} [Group G]

def jmp (L : G) (s s' : Bool) : G := (if s then L else 1)⁻¹ * (if s' then L else 1)

@[simp] theorem jmp_self (L : G) (s : Bool) : jmp L s s = 1 := by unfold jmp; exact inv_mul_cancel _
@[simp] theorem jmp_one (s s' : Bool) : jmp (1 : G) s s' = 1 := by simp [jmp]

theorem jmp_comm {L q : G} (h : Commute L q) (s s' : Bool) : Commute (jmp L s s') q := by
  unfold jmp
  cases s <;> cases s' <;> simp [h, h.inv_left]

/-- quadrant pattern -/
def pB (a b p : G) (O E : Bool) (su sv su' sv' : Bool) : G :=
  jmp (if O then (if sv then a⁻¹ * b * a else b) else 1) su su' *
    jmp (if E then a else if su' then 1 else p) sv sv'

theorem pB_LS (a b : G) (O E : Bool) (h : O = true ∨ E = true) (su sv su' sv' : Bool) :
    pB a b (b * a⁻¹ * b⁻¹ * a) O E su sv su' sv' =
      (pB a b (b * a⁻¹ * b⁻¹ * a) O E false false su sv)⁻¹ *
        pB a b (b * a⁻¹ * b⁻¹ * a) O E false false su' sv' := by
  cases O <;> cases E <;> simp at h <;> cases su <;> cases sv <;> cases su' <;> cases sv' <;>
    simp [pB, jmp] <;> group

def gE (a b : G) (σ τ : Bool) : G := if σ then 1 else if τ then a⁻¹ * b⁻¹ * a else b⁻¹
def gO (a : G) (σ : Bool) : G := if σ then a else 1

theorem pB_even (a b : G) (O E σ τ σ' τ' : Bool) (h : σ = σ' ∨ O = true) :
    pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ' τ' =
      (gE a b σ τ)⁻¹ * jmp (if E then a else 1) τ τ' * gE a b σ' τ' := by
  cases O <;> cases E <;> cases σ <;> cases σ' <;> simp at h <;> cases τ <;> cases τ' <;>
    simp [pB, jmp, gE] <;> group

theorem pB_odd (a b p : G) (O E σ τ σ' τ' : Bool) (h : σ = σ' ∨ E = true) :
    pB a b p O E τ σ τ' σ' =
      (gO a σ)⁻¹ * jmp (if O then b else 1) τ τ' * gO a σ' := by
  cases O <;> cases E <;> cases σ <;> cases σ' <;> simp at h <;> cases τ <;> cases τ' <;>
    simp [pB, jmp, gO] <;> group

/-- with an extra commuting wall -/
theorem pB_even0 {a b l l2 : G} (hl2 : l2 = b⁻¹ * l * b * l⁻¹) (h1 : Commute a l) (h2 : Commute a l2)
    (h3 : Commute (b * a⁻¹ * b⁻¹ * a) l) (O E σ τ σ' τ' χ χ' : Bool)
    (h : σ = σ' ∨ O = true) (hχ : χ = χ' ∨ σ = σ') :
    pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ' τ' * jmp l χ χ' =
      (gE a b σ τ * (if χ then l else 1))⁻¹ *
        (jmp (if E then a else 1) τ τ' * (if χ then jmp l2 σ σ' else 1)) *
        (gE a b σ' τ' * (if χ' then l else 1)) := by
  have hE : pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ' τ' =
      (gE a b σ τ)⁻¹ * jmp (if E then a else 1) τ τ' * gE a b σ' τ' := pB_even a b O E σ τ σ' τ' h
  by_cases hs : σ = σ'
  · subst hs
    have hc : Commute (pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ τ') l := by
      have : pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ τ' =
          jmp (if E then a else if σ then 1 else (b * a⁻¹ * b⁻¹ * a)) τ τ' := by simp [pB]
      rw [this]
      apply jmp_comm
      cases E <;> cases σ <;> simp [h1, h3]
    have e1 : (if χ then jmp l2 σ σ else 1) = 1 := by simp
    rw [e1, mul_one]
    have hc2 : Commute (pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ τ') (if χ then l else 1) := by
      split_ifs; exacts [hc, Commute.one_right _]
    calc _ = (if χ then l else 1)⁻¹ * pB a b (b * a⁻¹ * b⁻¹ * a) O E σ τ σ τ' * (if χ' then l else 1) := by
            rw [jmp, ← mul_assoc, hc2.inv_right.eq]
      _ = _ := by rw [hE]; group
  · have hx : χ = χ' := hχ.resolve_right hs
    subst hx
    rw [jmp_self, mul_one, hE]
    cases χ
    · simp
    · simp only [if_true]
      set K : Bool → G := fun σ => if σ then l else l2 * l with hK
      have key : ∀ σ τ, gE a b σ τ * l = K σ * gE a b σ τ := by
        intro σ τ
        have e : l2 * l = b⁻¹ * l * b := by rw [hl2]; group
        have hal : Commute a (b⁻¹ * l * b) := by rw [← e]; exact h2.mul_right h1
        cases σ <;> cases τ <;> simp only [gE, hK, if_true, Bool.false_eq_true, if_false, one_mul, mul_one, e]
        · group
        · have h4 := hal.inv_left.eq
          have h5 := h1.eq
          calc a⁻¹ * b⁻¹ * a * l = a⁻¹ * b⁻¹ * (a * l) := by group
            _ = a⁻¹ * (b⁻¹ * l * b) * (b⁻¹ * a) := by rw [h5]; group
            _ = _ := by rw [h4]; group
      have hM : ∀ σ, Commute (jmp (if E then a else 1) τ τ') (K σ) := by
        intro σ
        apply jmp_comm
        cases E <;> cases σ <;> simp [hK, h1, h2.mul_right h1]
      have hJ : jmp l2 σ σ' = K σ * (K σ')⁻¹ := by
        cases σ <;> cases σ' <;> simp [jmp, hK] at hs ⊢
      rw [key, key, hJ]
      have := (hM σ).eq
      calc (gE a b σ τ)⁻¹ * jmp (if E then a else 1) τ τ' * gE a b σ' τ'
          = (gE a b σ τ)⁻¹ * (K σ)⁻¹ * (K σ * jmp (if E then a else 1) τ τ') * gE a b σ' τ' := by group
        _ = _ := by rw [← this]; group

end disc

section evs
variable {X : Type*} [TopologicalSpace X]

theorem sgn_ev {f : X → ℝ} {x : X} (hf : ContinuousAt f x) (h : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, decide (0 < f y) = decide (0 < f x) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.tendsto.eventually (gt_mem_nhds h)] with y hy
    simp [not_lt.2 h.le, not_lt.2 hy.le]
  · filter_upwards [hf.tendsto.eventually (lt_mem_nhds h)] with y hy
    simp [h, hy]

theorem lt_ev {f : X → ℝ} {x : X} {r : ℝ} (hf : ContinuousAt f x) (h : f x ≠ r) :
    ∀ᶠ y in 𝓝 x, decide (f y < r) = decide (f x < r) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.tendsto.eventually (gt_mem_nhds h)] with y hy
    simp [h, hy]
  · filter_upwards [hf.tendsto.eventually (lt_mem_nhds h)] with y hy
    simp [not_lt.2 h.le, not_lt.2 hy.le]

theorem dup {x : X} {Q : X → Prop} (h : ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ p : X × X in 𝓝 (x, x), Q p.1 ∧ Q p.2 := by
  rw [nhds_prod_eq]; exact h.prod_mk h

end evs

/-! ### basic systems -/
section basic
variable {G : Type*} [Group G]

/-- meridian system on the punctured plane -/
noncomputable def mer (p : G) : ℝ × ℝ → ℝ × ℝ → G := fun w w' =>
  jmp (if w'.1 < 0 then p else 1) (decide (0 < w.2)) (decide (0 < w'.2))

theorem mer_LS (p : G) : LS (mer p) {w | w ≠ 0} := by
  intro w hw
  by_cases h : w.2 = 0
  · have h1 : w.1 ≠ 0 := fun h1 => hw (Prod.ext h1 h)
    refine ⟨fun z => if decide (0 < z.2) then (if w.1 < 0 then p else 1) else 1, ?_⟩
    filter_upwards [dup (lt_ev (r := 0) (f := fun z : ℝ × ℝ => z.1) (by fun_prop) h1)] with q hq
    have := hq.2
    simp only [decide_eq_decide] at this
    simp only [mer, jmp, this]
  · refine ⟨fun _ => 1, ?_⟩
    filter_upwards [dup (sgn_ev (f := fun z : ℝ × ℝ => z.2) (by fun_prop) h)] with q hq
    simp [mer, hq.1, hq.2]

/-- wall at the point zero of the circle -/
noncomputable def lam (l : G) : T4 → T4 → G := fun x x' =>
  if 0 < Cc x then jmp l (decide (0 < Ss x)) (decide (0 < Ss x')) else 1

theorem lam_near (l : G) {x : T4} (h : x ≠ 0) : ∀ᶠ p in 𝓝 (x, x), lam l p.1 p.2 = 1 := by
  by_cases hS : Ss x = 0
  · have hC : Cc x < 0 := by
      rcases Cc_of_Ss_zero hS with h1 | h1
      · exact absurd (eq_zero_of_Cc h1) h
      · rw [h1]; norm_num
    filter_upwards [dup (sgn_ev (f := Cc) continuous_Cc.continuousAt hC.ne)] with q hq
    have := hq.1
    simp only [decide_eq_decide] at this
    rw [lam, if_neg]
    rw [this]; exact not_lt.2 hC.le
  · filter_upwards [dup (sgn_ev (f := Ss) continuous_Ss.continuousAt hS)] with q hq
    simp [lam, hq.1, hq.2]

theorem lam_at0 (l : G) : ∀ᶠ p in 𝓝 ((0 : T4), (0 : T4)),
    lam l p.1 p.2 = jmp l (decide (0 < Ss p.1)) (decide (0 < Ss p.2)) := by
  have : Cc 0 ≠ 0 := by rw [Cc_zero]; norm_num
  filter_upwards [dup (sgn_ev (f := Cc) continuous_Cc.continuousAt this)] with q hq
  have := hq.1
  simp only [decide_eq_decide, Cc_zero] at this
  rw [lam, if_pos]; rw [this]; norm_num

theorem lam_LS (l : G) (U : Set T4) : LS (lam l) U := by
  intro x _
  by_cases h : x = 0
  · subst h
    exact ⟨fun x => if decide (0 < Ss x) then l else 1, lam_at0 l⟩
  · exact ⟨fun _ => 1, (lam_near l h).mono fun p hp => by simp [hp]⟩

end basic

/-! ### ring families -/
structure Fam (N : ℕ) where
  s : ℝ
  hs : 0 < s
  D : T4 → ℝ
  D_cont : Continuous D
  c : Fin N → T4
  odd : Fin N → Bool
  De : ∀ κ, odd κ = false → ∀ r : ℝ, |r| ≤ 1 → D (c κ + ((s * r : ℝ) : T4)) = |r|
  Do : ∀ κ, odd κ = true → ∀ r : ℝ, |r| ≤ 1 → 1 - D (c κ + ((s * r : ℝ) : T4)) = |r|
  cov_e : ∀ x, D x < 1 → ∃ κ, odd κ = false ∧ ∃ r : ℝ, |r| = D x ∧ x = c κ + ((s * r : ℝ) : T4)
  cov_o : ∀ x, 0 < D x → ∃ κ, odd κ = true ∧ ∃ r : ℝ, |r| = 1 - D x ∧ x = c κ + ((s * r : ℝ) : T4)
  sep : ∀ κ κ' (r r' : ℝ), odd κ = odd κ' → |r| < 1 → |r'| < 1 →
    c κ + ((s * r : ℝ) : T4) = c κ' + ((s * r' : ℝ) : T4) → κ = κ'
  z0 : Fin N
  hz0 : c z0 = 0
  hodd0 : odd z0 = false

section pat
variable {G : Type*} [Group G] {N : ℕ}

theorem Fam.ne_zero (F : Fam N) {κ : Fin N} (h : κ ≠ F.z0) {r : ℝ} (hr : |r| < 1) :
    F.c κ + ((F.s * r : ℝ) : T4) ≠ 0 := by
  intro h0
  have hD0 : F.D 0 = 0 := by
    have := F.De F.z0 F.hodd0 0 (by simp)
    simpa [F.hz0] using this
  cases ho : F.odd κ
  · refine h (F.sep κ F.z0 r 0 (by rw [ho, F.hodd0]) hr (by simp) ?_)
    rw [h0, F.hz0]; simp
  · have := F.Do κ ho r hr.le
    rw [h0, hD0] at this
    linarith

noncomputable def Ez (F : Fam N) (r : RP) (z : C3) : Bool := decide (F.D z.1 + |z.2.1| / r.k < r.ρ)
noncomputable def Oz (F : Fam N) (r : RP) (z : C3) : Bool := decide (1 - F.D z.1 + |z.2.2| / r.k < r.ρ)

noncomputable def pat (F : Fam N) (r : RP) (a b p : G) : C3 → C3 → G := fun z z' =>
  pB a b p (Oz F r z) (Ez F r z') (decide (0 < z.2.1)) (decide (0 < z.2.2))
    (decide (0 < z'.2.1)) (decide (0 < z'.2.2))

def cores (F : Fam N) (r : RP) : Set C3 :=
  {z | (z.2.2 = 0 ∧ F.D z.1 + |z.2.1| / r.k = r.ρ) ∨ (z.2.1 = 0 ∧ 1 - F.D z.1 + |z.2.2| / r.k = r.ρ)}

theorem Ez_ev (F : Fam N) (r : RP) {z : C3} (h : F.D z.1 + |z.2.1| / r.k ≠ r.ρ) :
    ∀ᶠ y in 𝓝 z, Ez F r y = Ez F r z := by
  have := F.D_cont
  exact lt_ev (f := fun z : C3 => F.D z.1 + |z.2.1| / r.k) (by fun_prop) h

theorem Oz_ev (F : Fam N) (r : RP) {z : C3} (h : 1 - F.D z.1 + |z.2.2| / r.k ≠ r.ρ) :
    ∀ᶠ y in 𝓝 z, Oz F r y = Oz F r z := by
  have := F.D_cont
  exact lt_ev (f := fun z : C3 => 1 - F.D z.1 + |z.2.2| / r.k) (by fun_prop) h

theorem su_ev {z : C3} (h : z.2.1 ≠ 0) : ∀ᶠ y : C3 in 𝓝 z, decide (0 < y.2.1) = decide (0 < z.2.1) :=
  sgn_ev (f := fun z : C3 => z.2.1) (by fun_prop) h
theorem sv_ev {z : C3} (h : z.2.2 ≠ 0) : ∀ᶠ y : C3 in 𝓝 z, decide (0 < y.2.2) = decide (0 < z.2.2) :=
  sgn_ev (f := fun z : C3 => z.2.2) (by fun_prop) h

theorem pat_LS (F : Fam N) (r : RP) (a b : G) :
    LS (pat F r a b (b * a⁻¹ * b⁻¹ * a)) (cores F r)ᶜ := by
  intro z hz
  simp only [cores, mem_compl_iff, mem_setOf_eq, not_or, not_and] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hρ : 1/2 < r.ρ := by have := r.h1; have := r.hδ; linarith
  by_cases hu : z.2.1 = 0
  · by_cases hv : z.2.2 = 0
    · have hE := Ez_ev F r (hz1 hv)
      have hO := Oz_ev F r (hz2 hu)
      have hor : Oz F r z = true ∨ Ez F r z = true := by
        simp only [Oz, Ez, hu, hv, abs_zero, zero_div, add_zero, decide_eq_true_eq]
        by_contra hcon
        push Not at hcon
        linarith
      refine ⟨fun y => pB a b (b * a⁻¹ * b⁻¹ * a) (Oz F r z) (Ez F r z) false false
        (decide (0 < y.2.1)) (decide (0 < y.2.2)), ?_⟩
      filter_upwards [dup hE, dup hO] with q h1 h2
      rw [pat, h1.2, h2.1]
      exact pB_LS a b _ _ hor _ _ _ _
    · refine ⟨fun y => if decide (0 < y.2.1) then
        (if Oz F r z then (if decide (0 < z.2.2) then a⁻¹ * b * a else b) else 1) else 1, ?_⟩
      filter_upwards [dup (Oz_ev F r (hz2 hu)), dup (sv_ev hv)] with q h1 h2
      rw [pat, h1.1, h2.1, h2.2]
      simp only [pB, jmp_self, mul_one]; rfl
  · by_cases hv : z.2.2 = 0
    · refine ⟨fun y => if decide (0 < y.2.2) then
        (if Ez F r z then a else if decide (0 < z.2.1) then 1 else (b * a⁻¹ * b⁻¹ * a)) else 1, ?_⟩
      filter_upwards [dup (Ez_ev F r (hz1 hv)), dup (su_ev hu)] with q h1 h2
      rw [pat, h1.2, h2.1, h2.2]
      simp only [pB, jmp_self, one_mul]; rfl
    · refine ⟨fun y => 1, ?_⟩
      filter_upwards [dup (su_ev hu), dup (sv_ev hv)] with q h1 h2
      rw [pat, h1.1, h1.2, h2.1, h2.2]
      simp [pB]

/-- far from the axis the pattern is the meridian system -/
theorem pat_far (F : Fam N) (r : RP) (a b p : G) :
    LE (pat F r a b p) (pb Prod.snd (mer p)) {z : C3 | 1/2 ≤ ‖z.2‖} := by
  intro z hz
  have hD0 : ∀ x, F.D x < 1 → 0 ≤ F.D x := fun x hx => by
    obtain ⟨κ, -, t, ht, -⟩ := F.cov_e x hx
    rw [← ht]; exact abs_nonneg _
  have hD0' : ∀ x, 0 ≤ F.D x := fun x => by
    by_cases h : F.D x < 1
    · exact hD0 x h
    · linarith
  have hD1 : ∀ x, 0 ≤ 1 - F.D x := fun x => by
    by_cases h : 0 < F.D x
    · obtain ⟨κ, -, t, ht, -⟩ := F.cov_o x h
      rw [← ht]; exact abs_nonneg _
    · linarith
  have hρ1 : r.ρ < 1 := by have := r.h3; have := r.hδ; linarith
  have hk := r.hk
  have hk1 := r.hk1
  have hbig : ∀ t : ℝ, 1/2 ≤ |t| → r.ρ < |t| / r.k := fun t ht => by
    have : 1 ≤ |t| / r.k := by rw [le_div_iff₀ hk]; linarith
    linarith
  simp only [mem_setOf_eq, Prod.norm_def, le_max_iff, Real.norm_eq_abs] at hz
  by_cases hu : z.2.1 = 0
  · have hv : 1/2 ≤ |z.2.2| := by
      rcases hz with h | h
      · rw [hu] at h; norm_num at h
      · exact h
    have hv0 : z.2.2 ≠ 0 := by rintro h; rw [h] at hv; norm_num at hv
    have h3 := hbig _ hv
    have h4 := hD1 z.1
    have hO : Oz F r z = false := by simp only [Oz, decide_eq_false_iff_not, not_lt]; linarith
    filter_upwards [dup (Oz_ev F r (z := z) (by linarith)), dup (sv_ev hv0)] with q h1 h2
    rw [pat, h1.1, h2.1, h2.2, hO]
    simp [pB, pb, mer, h2.1, h2.2]
  · by_cases hv : z.2.2 = 0
    · have hu' : 1/2 ≤ |z.2.1| := by
        rcases hz with h | h
        · exact h
        · rw [hv] at h; norm_num at h
      have h3 := hbig _ hu'
      have h4 := hD0' z.1
      have hE : Ez F r z = false := by simp only [Ez, decide_eq_false_iff_not, not_lt]; linarith
      have hl : ∀ᶠ y : C3 in 𝓝 z, decide (y.2.1 < 0) = decide (z.2.1 < 0) :=
        lt_ev (f := fun z : C3 => z.2.1) (by fun_prop) hu
      filter_upwards [dup (Ez_ev F r (z := z) (by linarith)), dup (su_ev hu), dup hl] with q h1 h2 h3
      have h5 := h3.2
      simp only [decide_eq_decide] at h5
      rw [pat, h1.2, h2.1, h2.2, hE]
      simp only [pB, jmp_self, one_mul, pb, mer, Bool.false_eq_true, if_false, h5, decide_eq_true_eq]
      congr 1
      rcases lt_or_gt_of_ne hu with h | h
      · simp [h, not_lt.2 h.le]
      · simp [h, not_lt.2 h.le]
    · filter_upwards [dup (su_ev hu), dup (sv_ev hv)] with q h1 h2
      rw [pat, h1.1, h1.2, h2.1, h2.2]
      simp [pB, pb, mer, h2.1, h2.2]

end pat
end OMA.W

-- part 6
open Set Filter Topology

namespace OMA.W

section compat
variable {G : Type*} [Group G] {N : ℕ}

theorem ring_t (r : RP) {z : C3} (hz : ‖z.2‖ < 2) : |(r.ρ + r.δ * z.2.1) * Cc z.1| < 1 := by
  have h1 := r.R_bd hz; have h2 := r.R_pos hz; have h3 := r.h3
  rw [abs_mul, abs_of_pos h2]
  have := abs_Cc_le z.1
  nlinarith [abs_nonneg (Cc z.1)]

theorem kabs {k t : ℝ} (hk : 0 < k) : |k * t| / k = |t| := by
  rw [abs_mul, abs_of_pos hk]; field_simp

theorem R_lt (r : RP) (t : ℝ) : (r.ρ + r.δ * t < r.ρ) ↔ t < 0 := by
  have := r.hδ
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem ring_D_e (F : Fam N) (r : RP) (hrs : r.s = F.s) {κ : Fin N} (ho : F.odd κ = false) {z : C3}
    (hz : ‖z.2‖ < 2) : F.D (ring3 r (F.c κ) (F.odd κ) z).1 = |(r.ρ + r.δ * z.2.1) * Cc z.1| := by
  have := F.De κ ho _ (ring_t r hz).le
  rw [← this, ring3, hrs]

theorem ring_D_o (F : Fam N) (r : RP) (hrs : r.s = F.s) {κ : Fin N} (ho : F.odd κ = true) {z : C3}
    (hz : ‖z.2‖ < 2) : 1 - F.D (ring3 r (F.c κ) (F.odd κ) z).1 = |(r.ρ + r.δ * z.2.1) * Cc z.1| := by
  have := F.Do κ ho _ (ring_t r hz).le
  rw [← this, ring3, hrs]

theorem dec_mul_pos {a b : ℝ} (ha : 0 < a) : decide (0 < a * b) = decide (0 < b) := by
  rw [decide_eq_decide]; exact mul_pos_iff_of_pos_left ha

theorem ev_lt2 {z : C3} (hz : ‖z.2‖ < 2) : ∀ᶠ y : C3 in 𝓝 z, ‖y.2‖ < 2 :=
  (IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) hz)

theorem ev_mid (r : RP) {z : C3} (hz : ‖z.2‖ < 2) (hS : Ss z.1 = 0) :
    ∀ᶠ y : C3 in 𝓝 z, 1 - |(r.ρ + r.δ * y.2.1) * Cc y.1| + |r.δ * y.2.2| < r.ρ := by
  have hc : Continuous fun y : C3 => 1 - |(r.ρ + r.δ * y.2.1) * Cc y.1| + |r.δ * y.2.2| := by fun_prop [Cc, Ss]
  refine hc.continuousAt.tendsto.eventually (gt_mem_nhds ?_)
  have h1 := r.R_bd hz; have h2 := r.R_pos hz; have h3 := r.h1; have h4 := r.hδ
  have h5 : |Cc z.1| = 1 := by have := absCS z.1; rw [hS] at this; simpa using this
  have h6 := (norm_lt_iff'.1 hz).2
  rw [abs_mul, h5, abs_of_pos h2, abs_mul, abs_of_pos h4]
  nlinarith

theorem lam_one (x x' : T4) : lam (1 : G) x x' = 1 := by simp [lam]

theorem ring_compat (F : Fam N) (r : RP) (hrs : r.s = F.s) {a b l l2 : G}
    (hl2 : l2 = b⁻¹ * l * b * l⁻¹) (h1 : Commute a l) (h2 : Commute a l2)
    (h3 : Commute (b * a⁻¹ * b⁻¹ * a) l) (κ : Fin N) :
    ∃ g : C3 → G, (∀ q, Commute a q → Commute b q → Commute l q → ∀ z, Commute (g z) q) ∧
      LE (pb (ring3 r (F.c κ) (F.odd κ))
          (fun z z' => pat F r a b (b * a⁻¹ * b⁻¹ * a) z z' * lam l z.1 z'.1))
        (gau g (fun z z' => mer (if F.odd κ then b else a) z.2 z'.2 *
          lam (if κ = F.z0 then l2 else 1) z.1 z'.1)) {z | ‖z.2‖ < 2 ∧ z.2 ≠ 0} := by
  have hk := r.hk
  have hd := r.hδ
  -- the wall is invisible in all children but one
  have hlam : κ ≠ F.z0 → ∀ z : C3, ‖z.2‖ < 2 → ∀ᶠ p in 𝓝 (z, z),
      lam l (ring3 r (F.c κ) (F.odd κ) p.1).1 (ring3 r (F.c κ) (F.odd κ) p.2).1 = 1 := by
    intro hκ z hz
    have hne : (ring3 r (F.c κ) (F.odd κ) z).1 ≠ 0 := by
      have := F.ne_zero hκ (ring_t r hz)
      rw [ring3, hrs]; exact this
    exact (tendsto_diag (f := fun y => (ring3 r (F.c κ) (F.odd κ) y).1)
      (continuous_fst.comp (continuous_ring3 r _ _)).continuousAt).eventually (lam_near l hne)
  cases ho : F.odd κ
  · -- even ring
    have sE : ∀ y : C3, ‖y.2‖ < 2 → Ez F r (ring3 r (F.c κ) false y) = decide (y.2.1 < 0) := by
      intro y hy
      have e1 := ring_D_e F r hrs ho hy
      rw [ho] at e1
      unfold Ez; rw [e1]
      simp only [ring3, Bool.false_eq_true, if_false]
      rw [kabs hk, polar_abs (r.R_pos hy).le, decide_eq_decide]
      exact R_lt r _
    have sO : ∀ y : C3, ‖y.2‖ < 2 → 1 - |(r.ρ + r.δ * y.2.1) * Cc y.1| + |r.δ * y.2.2| < r.ρ →
        Oz F r (ring3 r (F.c κ) false y) = true := by
      intro y hy h
      have e1 := ring_D_e F r hrs ho hy
      rw [ho] at e1
      unfold Oz; rw [e1]
      simp only [ring3, Bool.false_eq_true, if_false]
      rw [kabs hk, decide_eq_true_eq]; exact h
    have su : ∀ y : C3, ‖y.2‖ < 2 → decide (0 < (ring3 r (F.c κ) false y).2.1) = decide (0 < Ss y.1) := by
      intro y hy
      simp only [ring3, Bool.false_eq_true, if_false]
      rw [dec_mul_pos hk, dec_mul_pos (r.R_pos hy)]
    have sv : ∀ y : C3, decide (0 < (ring3 r (F.c κ) false y).2.2) = decide (0 < y.2.2) := by
      intro y
      simp only [ring3, Bool.false_eq_true, if_false]
      rw [dec_mul_pos hk, dec_mul_pos hd]
    have hσ : ∀ z : C3, ‖z.2‖ < 2 → ∀ᶠ p in 𝓝 (z, z),
        decide (0 < Ss p.1.1) = decide (0 < Ss p.2.1) ∨ Oz F r (ring3 r (F.c κ) false p.1) = true := by
      intro z hz
      by_cases hS : Ss z.1 = 0
      · filter_upwards [dup (ev_mid r hz hS), dup (ev_lt2 hz)] with q h4 h5
        right; exact sO _ h5.1 h4.1
      · filter_upwards [dup (sgn_ev (f := fun y : C3 => Ss y.1) (by fun_prop [Cc, Ss]) hS)] with q h4
        left; rw [h4.1, h4.2]
    by_cases hκ : κ = F.z0
    · subst hκ
      refine ⟨fun z => gE a b (decide (0 < Ss z.1)) (decide (0 < z.2.2)) *
        (if decide (0 < Cc z.1) then l else 1), ?_, ?_⟩
      · intro q ha hb hl z
        refine Commute.mul_left ?_ (by split_ifs; exacts [hl, Commute.one_left _])
        unfold gE
        split_ifs
        · exact Commute.one_left _
        · exact ((ha.inv_left.mul_left hb.inv_left).mul_left ha)
        · exact hb.inv_left
      · rintro z ⟨hz, hz0⟩
        have hx : ∀ᶠ p in 𝓝 (z, z), lam l (ring3 r (F.c F.z0) false p.1).1 (ring3 r (F.c F.z0) false p.2).1 =
            jmp l (decide (0 < Cc p.1.1)) (decide (0 < Cc p.2.1)) ∧
            (decide (0 < Cc p.1.1) = decide (0 < Cc p.2.1) ∨ decide (0 < Ss p.1.1) = decide (0 < Ss p.2.1)) := by
          have ct := (continuous_fst.comp (continuous_ring3 r (F.c F.z0) false)).continuousAt (x := z)
          have hxz : ∀ y : C3, (ring3 r (F.c F.z0) false y).1 =
              ((r.s * ((r.ρ + r.δ * y.2.1) * Cc y.1) : ℝ) : T4) := by
            intro y; simp [ring3, F.hz0]
          by_cases hC : Cc z.1 = 0
          · have hS : Ss z.1 ≠ 0 := by
              intro h; have := absCS z.1; rw [hC, h] at this; simp at this
            have h0 : (ring3 r (F.c F.z0) false z).1 = 0 := by rw [hxz, hC]; simp
            have t1 := (tendsto_diag ct).eventually (by
              simp only [Function.comp]; rw [h0]; exact lam_at0 l)
            have t2 : ∀ᶠ y : C3 in 𝓝 z, |r.s * ((r.ρ + r.δ * y.2.1) * Cc y.1)| < 1 := by
              have hc : Continuous fun y : C3 => |r.s * ((r.ρ + r.δ * y.2.1) * Cc y.1)| := by fun_prop [Cc, Ss]
              refine hc.continuousAt.tendsto.eventually (gt_mem_nhds ?_)
              rw [hC]; simp
            have t3 : ∀ y : C3, ‖y.2‖ < 2 → |r.s * ((r.ρ + r.δ * y.2.1) * Cc y.1)| < 1 →
                decide (0 < Ss (ring3 r (F.c F.z0) false y).1) = decide (0 < Cc y.1) := by
              intro y hy h
              have h' := abs_lt.1 h
              rw [hxz, Ss_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)]
              have : 1 - -(r.s * ((r.ρ + r.δ * y.2.1) * Cc y.1) - 1) = r.s * ((r.ρ + r.δ * y.2.1) * Cc y.1) := by ring
              rw [this, dec_mul_pos r.hs, dec_mul_pos (r.R_pos hy)]
            filter_upwards [t1, dup t2, dup (ev_lt2 hz), dup (sgn_ev (f := fun y : C3 => Ss y.1) (by fun_prop [Cc, Ss]) hS)] with q h4 h5 h6 h7
            simp only [Function.comp] at h4
            rw [h4, t3 _ h6.1 h5.1, t3 _ h6.2 h5.2]
            exact ⟨rfl, Or.inr (by rw [h7.1, h7.2])⟩
          · have hne : (ring3 r (F.c F.z0) false z).1 ≠ 0 := by
              rw [hxz]
              intro h
              have hb := abs_lt.1 (r.x_bd hz z.1)
              have := congrArg rep h
              rw [rep_coe hb.1 hb.2.le] at this
              have r0 : rep 0 = 0 := by simpa using rep_coe (r := 0) (by norm_num) (by norm_num)
              rw [r0] at this
              have hp := r.R_pos hz; have hs := r.hs
              exact hC (by
                rcases mul_eq_zero.1 this with h | h
                · exact absurd h hs.ne'
                · exact (mul_eq_zero.1 h).resolve_left hp.ne')
            have t1 := (tendsto_diag ct).eventually (lam_near l hne)
            filter_upwards [t1, dup (sgn_ev (f := fun y : C3 => Cc y.1) (by fun_prop [Cc, Ss]) hC)] with q h4 h5
            simp only [Function.comp] at h4
            rw [h4, h5.1, h5.2]
            exact ⟨by simp, Or.inl rfl⟩
        filter_upwards [hx, hσ z hz, dup (ev_lt2 hz)] with q h4 h5 h6
        simp only [pb, gau, pat]
        rw [h4.1, sE _ h6.2, su _ h6.1, su _ h6.2, sv, sv]
        have := pB_even0 hl2 h1 h2 h3 (Oz F r (ring3 r (F.c F.z0) false q.1)) (decide (q.2.2.1 < 0))
          (decide (0 < Ss q.1.1)) (decide (0 < q.1.2.2)) (decide (0 < Ss q.2.1)) (decide (0 < q.2.2.2))
          (decide (0 < Cc q.1.1)) (decide (0 < Cc q.2.1)) h5 h4.2
        rw [this]
        simp only [mer, lam, decide_eq_true_eq, if_true, Bool.false_eq_true, if_false]
    · refine ⟨fun z => gE a b (decide (0 < Ss z.1)) (decide (0 < z.2.2)), ?_, ?_⟩
      · intro q ha hb hl z
        unfold gE
        beta_reduce
        split_ifs
        · exact Commute.one_left _
        · exact ((ha.inv_left.mul_left hb.inv_left).mul_left ha)
        · exact hb.inv_left
      · rintro z ⟨hz, hz0⟩
        have hl := hlam hκ z hz
        rw [ho] at hl
        filter_upwards [hl, hσ z hz, dup (ev_lt2 hz)] with q h4 h5 h6
        simp only [pb, gau, pat]
        rw [h4, sE _ h6.2, su _ h6.1, su _ h6.2, sv, sv, mul_one,
          pB_even a b _ _ _ _ _ _ h5]
        simp only [mer, if_neg hκ, lam_one, mul_one, decide_eq_true_eq, Bool.false_eq_true, if_false]
  · -- odd ring
    have hκ : κ ≠ F.z0 := by rintro rfl; rw [F.hodd0] at ho; exact absurd ho (by simp)
    have sO : ∀ y : C3, ‖y.2‖ < 2 → Oz F r (ring3 r (F.c κ) true y) = decide (y.2.1 < 0) := by
      intro y hy
      have e1 := ring_D_o F r hrs ho hy
      rw [ho] at e1
      unfold Oz; rw [e1]
      simp only [ring3, if_true]
      rw [kabs hk, polar_abs (r.R_pos hy).le, decide_eq_decide]
      exact R_lt r _
    have sE : ∀ y : C3, ‖y.2‖ < 2 → 1 - |(r.ρ + r.δ * y.2.1) * Cc y.1| + |r.δ * y.2.2| < r.ρ →
        Ez F r (ring3 r (F.c κ) true y) = true := by
      intro y hy h
      have e1 := ring_D_o F r hrs ho hy
      rw [ho] at e1
      unfold Ez
      simp only [ring3, if_true] at e1 ⊢
      rw [kabs hk, decide_eq_true_eq]; linarith
    have sv : ∀ y : C3, ‖y.2‖ < 2 → decide (0 < (ring3 r (F.c κ) true y).2.2) = decide (0 < Ss y.1) := by
      intro y hy
      simp only [ring3, if_true]
      rw [dec_mul_pos hk, dec_mul_pos (r.R_pos hy)]
    have su : ∀ y : C3, decide (0 < (ring3 r (F.c κ) true y).2.1) = decide (0 < y.2.2) := by
      intro y
      simp only [ring3, if_true]
      rw [dec_mul_pos hk, dec_mul_pos hd]
    have hσ : ∀ z : C3, ‖z.2‖ < 2 → ∀ᶠ p in 𝓝 (z, z),
        decide (0 < Ss p.1.1) = decide (0 < Ss p.2.1) ∨ Ez F r (ring3 r (F.c κ) true p.2) = true := by
      intro z hz
      by_cases hS : Ss z.1 = 0
      · filter_upwards [dup (ev_mid r hz hS), dup (ev_lt2 hz)] with q h4 h5
        right; exact sE _ h5.2 h4.2
      · filter_upwards [dup (sgn_ev (f := fun y : C3 => Ss y.1) (by fun_prop [Cc, Ss]) hS)] with q h4
        left; rw [h4.1, h4.2]
    refine ⟨fun z => gO a (decide (0 < Ss z.1)), ?_, ?_⟩
    · intro q ha hb hl z
      unfold gO; beta_reduce; split_ifs
      · exact ha
      · exact Commute.one_left _
    · rintro z ⟨hz, hz0⟩
      have hl := hlam hκ z hz
      rw [ho] at hl
      have hw : ∀ᶠ p in 𝓝 (z, z), decide (0 < p.1.2.2) = decide (0 < p.2.2.2) ∨
          decide (p.1.2.1 < 0) = decide (p.2.2.1 < 0) := by
        by_cases hv : z.2.2 = 0
        · have hu : z.2.1 ≠ 0 := fun h => hz0 (Prod.ext h hv)
          filter_upwards [dup (lt_ev (r := 0) (f := fun y : C3 => y.2.1) (by fun_prop) hu)] with q h4
          right; rw [h4.1, h4.2]
        · filter_upwards [dup (sv_ev hv)] with q h4
          left; rw [h4.1, h4.2]
      filter_upwards [hl, hσ z hz, dup (ev_lt2 hz), hw] with q h4 h5 h6 h7
      simp only [pb, gau, pat]
      rw [h4, sO _ h6.1, sv _ h6.1, sv _ h6.2, su, su, mul_one, pB_odd a b _ _ _ _ _ _ _ h5]
      simp only [mer, if_neg hκ, lam_one, mul_one, decide_eq_true_eq, if_true]
      rcases h7 with h7 | h7
      · rw [h7]; simp
      · simp only [decide_eq_decide] at h7
        simp only [h7]

/-- rings are disjoint -/
theorem ring_disj (F : Fam N) (r : RP) (hrs : r.s = F.s) {κ κ' : Fin N} {z z' : C3}
    (hz : ‖z.2‖ < 2) (hz' : ‖z'.2‖ < 2)
    (h : ring3 r (F.c κ) (F.odd κ) z = ring3 r (F.c κ') (F.odd κ') z') : κ = κ' := by
  by_cases hp : F.odd κ = F.odd κ'
  · refine F.sep κ κ' _ _ hp (ring_t r hz) (ring_t r hz') ?_
    have := congrArg Prod.fst h
    simpa only [ring3, hrs] using this
  · exfalso
    wlog ho : F.odd κ = false generalizing κ κ' z z'
    · refine this hz' hz h.symm (fun h => hp h.symm) ?_
      cases h5 : F.odd κ' <;> cases h6 : F.odd κ <;> simp_all
    have ho' : F.odd κ' = true := by cases h5 : F.odd κ' <;> simp_all
    have e1 := ring_D_e F r hrs ho hz
    have e2 := ring_D_o F r hrs ho' hz'
    have hk := r.hk
    rw [← h, e1] at e2
    rw [ho, ho'] at h
    have h1 := congrArg (fun y : C3 => |y.2.1| / r.k) h
    have h2 := congrArg (fun y : C3 => |y.2.2| / r.k) h
    simp only [ring3, if_true, Bool.false_eq_true, if_false] at h1 h2
    rw [kabs hk, kabs hk] at h1 h2
    have p1 := polar_abs (r.R_pos hz).le z.1
    have p2 := polar_abs (r.R_pos hz').le z'.1
    have b1 := r.R_bd hz; have b2 := r.R_bd hz'
    have c1 := (norm_lt_iff'.1 hz).2; have c2 := (norm_lt_iff'.1 hz').2
    have hd := r.hδ
    rw [abs_mul r.δ, abs_of_pos hd] at h1 h2
    have := r.h1
    nlinarith

/-- the cores of the pattern lie on the cores of the rings -/
theorem cores_cov (F : Fam N) (r : RP) (hrs : r.s = F.s) {y : C3} (hy : y ∈ cores F r) :
    ∃ κ, ∃ z : C3, z.2 = 0 ∧ ring3 r (F.c κ) (F.odd κ) z = y := by
  have hk := r.hk
  have hρ : 1/2 < r.ρ := by have := r.h1; have := r.hδ; linarith
  have hρ1 : r.ρ < 1 := by have := r.h3; have := r.hδ; linarith
  have key : ∀ t u : ℝ, |t| + |u| / r.k = r.ρ → ∃ x : T4, r.ρ * Cc x = t ∧ r.k * (r.ρ * Ss x) = u := by
    intro t u h
    obtain ⟨x, h1, h2⟩ := CS_surj (a := t / r.ρ) (b := u / (r.k * r.ρ)) (by
      rw [abs_div, abs_div, abs_of_pos (show 0 < r.ρ by linarith), abs_mul, abs_of_pos hk,
        abs_of_pos (show 0 < r.ρ by linarith), ← div_div, ← add_div, h, div_self (by linarith)])
    have : r.ρ ≠ 0 := by linarith
    exact ⟨x, by rw [h1]; field_simp, by rw [h2]; field_simp⟩
  obtain ⟨y1, y2, y3⟩ := y
  rcases hy with ⟨h0, h⟩ | ⟨h0, h⟩
  · simp only at h0 h
    have : 0 ≤ |y2| / r.k := by positivity
    obtain ⟨κ, ho, t, ht, hx⟩ := F.cov_e y1 (by linarith)
    obtain ⟨x, h1, h2⟩ := key t y2 (by rw [ht]; exact h)
    refine ⟨κ, (x, 0), rfl, ?_⟩
    simp only [ring3, ho, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Bool.false_eq_true, if_false]
    rw [h1, h2, hrs, ← hx, h0]
  · simp only at h0 h
    have : 0 ≤ |y3| / r.k := by positivity
    obtain ⟨κ, ho, t, ht, hx⟩ := F.cov_o y1 (by linarith)
    obtain ⟨x, h1, h2⟩ := key t y3 (by rw [ht]; exact h)
    refine ⟨κ, (x, 0), rfl, ?_⟩
    simp only [ring3, ho, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, if_true]
    rw [h1, h2, hrs, ← hx, h0]

end compat

/-! ### the two concrete families -/
theorem nz {r : ℝ} (h : |r| ≤ 2) : ‖(r : T4)‖ = |r| := norm_coe h

theorem n2 {r : ℝ} (h : |r| ≤ 2) : ‖((2:ℝ):T4) + ((r:ℝ):T4)‖ = 2 - |r| := by
  rw [← AddCircle.coe_add]
  have h' := abs_le.1 h
  rcases le_total 0 r with h0 | h0
  · rw [show (2 + r : ℝ) = (r - 2) + 4 by ring, coe_add4, norm_coe (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith), abs_of_nonneg h0]; ring
  · rw [norm_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith), abs_of_nonpos h0]; ring

noncomputable def fam2 : Fam 2 where
  s := 2
  hs := by norm_num
  D := fun x => ‖x‖ / 2
  D_cont := by fun_prop
  c := ![0, ((2:ℝ):T4)]
  odd := ![false, true]
  De := by
    intro κ ho r hr
    fin_cases κ
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, zero_add]
      rw [nz (by rw [abs_mul]; norm_num; linarith), abs_mul]; norm_num
    · simp at ho
  Do := by
    intro κ ho r hr
    fin_cases κ
    · simp at ho
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [n2 (by rw [abs_mul]; norm_num; linarith), abs_mul]; norm_num; ring
  cov_e := by
    intro x _
    obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
    refine ⟨0, by simp, r / 2, ?_, ?_⟩
    · rw [nz (abs_le.2 ⟨h1.le, h2⟩), abs_div]; norm_num
    · simp; congr 1; ring
  cov_o := by
    intro x _
    obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
    refine ⟨1, by simp, ?_⟩
    rcases le_total 0 r with h | h
    · refine ⟨(r - 2) / 2, ?_, ?_⟩
      · rw [nz (abs_le.2 ⟨h1.le, h2⟩), abs_of_nonneg h, abs_of_nonpos (by linarith)]; ring
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← AddCircle.coe_add]; congr 1; ring
    · refine ⟨(r + 2) / 2, ?_, ?_⟩
      · rw [nz (abs_le.2 ⟨h1.le, h2⟩), abs_of_nonpos h, abs_of_nonneg (by linarith)]; ring
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← AddCircle.coe_add, ← coe_add4 r]; congr 1; ring
  sep := by
    intro κ κ' r r' ho _ _ _
    fin_cases κ <;> fin_cases κ' <;> simp at ho ⊢
  z0 := 0
  hz0 := by simp
  hodd0 := by simp

end OMA.W

-- part 7
open Set Filter Topology

namespace OMA.W

theorem n1 {r : ℝ} (h : |r| ≤ 1) : ‖((1:ℝ):T4) + ((r:ℝ):T4)‖ = 1 + r := by
  have h' := abs_le.1 h
  rw [← AddCircle.coe_add, norm_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith)]
theorem nm1 {r : ℝ} (h : |r| ≤ 1) : ‖((-1:ℝ):T4) + ((r:ℝ):T4)‖ = 1 - r := by
  have h' := abs_le.1 h
  rw [← AddCircle.coe_add, norm_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith)]; ring

noncomputable def fam4 : Fam 4 where
  s := 1
  hs := by norm_num
  D := fun x => 1 - |1 - ‖x‖|
  D_cont := by fun_prop
  c := ![0, ((1:ℝ):T4), ((2:ℝ):T4), ((-1:ℝ):T4)]
  odd := ![false, true, false, true]
  De := by
    intro κ ho r hr
    have h0 := abs_nonneg r
    fin_cases κ
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, zero_add, one_mul]
      rw [nz (by linarith), abs_of_nonneg (by linarith)]; ring
    · simp at ho
    · show 1 - |1 - ‖((2:ℝ):T4) + ((1 * r : ℝ) : T4)‖| = |r|
      rw [one_mul, n2 (by linarith), abs_of_nonpos (by linarith)]; ring
    · simp at ho
  Do := by
    intro κ ho r hr
    fin_cases κ
    · simp at ho
    · show 1 - (1 - |1 - ‖((1:ℝ):T4) + ((1 * r : ℝ) : T4)‖|) = |r|
      rw [one_mul, n1 hr, show 1 - (1 + r) = -r by ring, abs_neg]; ring
    · simp at ho
    · show 1 - (1 - |1 - ‖((-1:ℝ):T4) + ((1 * r : ℝ) : T4)‖|) = |r|
      rw [one_mul, nm1 hr, show 1 - (1 - r) = r by ring]; ring
  cov_e := by
    intro x _
    obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
    rw [nz (abs_le.2 ⟨h1.le, h2⟩)]
    rcases le_total |r| 1 with h | h
    · refine ⟨0, by simp, r, ?_, by simp⟩
      rw [abs_of_nonneg (show (0:ℝ) ≤ 1 - |r| by linarith)]; ring
    · rw [abs_of_nonpos (show 1 - |r| ≤ 0 by linarith)]
      rcases le_total 0 r with h0 | h0
      · refine ⟨2, by simp, r - 2, ?_, ?_⟩
        · rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]; ring
        · show (r : T4) = ((2:ℝ):T4) + ((1 * (r-2) : ℝ) : T4)
          rw [← AddCircle.coe_add]; congr 1; ring
      · refine ⟨2, by simp, r + 2, ?_, ?_⟩
        · rw [abs_of_nonpos h0, abs_of_nonneg (by linarith)]; ring
        · show (r : T4) = ((2:ℝ):T4) + ((1 * (r+2) : ℝ) : T4)
          rw [← AddCircle.coe_add, ← coe_add4 r]; congr 1; ring
  cov_o := by
    intro x _
    obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
    rw [nz (abs_le.2 ⟨h1.le, h2⟩)]
    rcases le_total 0 r with h0 | h0
    · refine ⟨1, by simp, r - 1, ?_, ?_⟩
      · rw [abs_of_nonneg h0, abs_sub_comm]; ring
      · show (r : T4) = ((1:ℝ):T4) + ((1 * (r-1) : ℝ) : T4)
        rw [← AddCircle.coe_add]; congr 1; ring
    · refine ⟨3, by simp, r + 1, ?_, ?_⟩
      · rw [abs_of_nonpos h0]; ring_nf
      · show (r : T4) = ((-1:ℝ):T4) + ((1 * (r+1) : ℝ) : T4)
        rw [← AddCircle.coe_add]; congr 1; ring
  sep := by
    have key : ∀ r r' : ℝ, |r| < 1 → |r'| < 1 → ((r:ℝ):T4) ≠ ((2:ℝ):T4) + ((r':ℝ):T4) := by
      intro r r' h h' he
      have := congrArg norm he
      rw [nz (by linarith), n2 (by linarith)] at this
      linarith
    have k2 : ∀ r r' : ℝ, |r| < 1 → |r'| < 1 → ((1:ℝ):T4) + ((r:ℝ):T4) ≠ ((-1:ℝ):T4) + ((r':ℝ):T4) := by
      intro r r' h h' he
      apply key r' r h' h
      have : ((r':ℝ):T4) = ((1:ℝ):T4) + (((-1:ℝ):T4) + ((r':ℝ):T4)) := by
        rw [← AddCircle.coe_add, ← AddCircle.coe_add]; congr 1; ring
      rw [this, ← he, ← AddCircle.coe_add, ← AddCircle.coe_add, ← AddCircle.coe_add]; congr 1; ring
    intro κ κ' r r' ho h h' he
    fin_cases κ <;> fin_cases κ' <;> first | rfl | (exfalso; simp at ho; done) | exfalso
    · exact key r r' h h' (by simpa using he)
    · exact k2 r r' h h' (by simpa using he)
    · exact key r' r h' h (by simpa using he.symm)
    · exact k2 r' r h' h (by simpa using he.symm)
  z0 := 0
  hz0 := by simp
  hodd0 := by simp

section LSmul
variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- product of systems whose local values commute -/
theorem LS.mul' {t s : X → X → G} {U : Set X} (ht : LS t U) (hs : LS s U)
    (hc : ∀ x ∈ U, ∀ᶠ p in 𝓝 (x, x), Commute (t x p.1) (s x p.2)) :
    LS (fun a b => t a b * s a b) U := by
  intro x hx
  obtain ⟨φ, hφ⟩ := ht x hx
  obtain ⟨ψ, hψ⟩ := hs x hx
  obtain ⟨V1, hV1, h1⟩ := (diag_iff (P := fun a b => t a b = (φ a)⁻¹ * φ b)).1 hφ
  obtain ⟨V2, hV2, h2⟩ := (diag_iff (P := fun a b => s a b = (ψ a)⁻¹ * ψ b)).1 hψ
  obtain ⟨V3, hV3, h3⟩ := (diag_iff (P := fun a b => Commute (t x a) (s x b))).1 (hc x hx)
  refine ⟨fun a => t x a * s x a, (diag_iff (P := fun a b => t a b * s a b = (t x a * s x a)⁻¹ * (t x b * s x b))).2
    ⟨V1 ∩ V2 ∩ V3, inter_mem (inter_mem hV1 hV2) hV3, ?_⟩⟩
  rintro a ⟨⟨a1, a2⟩, a3⟩ b ⟨⟨b1, b2⟩, b3⟩
  have x1 := mem_of_mem_nhds hV1
  have x2 := mem_of_mem_nhds hV2
  have e1 : t a b = (t x a)⁻¹ * t x b := by rw [h1 a a1 b b1, h1 x x1 a a1, h1 x x1 b b1]; group
  have e2 : s a b = (s x a)⁻¹ * s x b := by rw [h2 a a2 b b2, h2 x x2 a a2, h2 x x2 b b2]; group
  rw [e1, e2, mul_inv_rev]
  have c1 := (h3 b b3 a a3).inv_right.eq
  have c2 := (h3 a a3 a a3).inv_inv.eq
  calc (t x a)⁻¹ * t x b * ((s x a)⁻¹ * s x b)
      = (t x a)⁻¹ * (t x b * (s x a)⁻¹) * s x b := by group
    _ = ((t x a)⁻¹ * (s x a)⁻¹) * t x b * s x b := by rw [c1]; group
    _ = _ := by rw [c2]; group

end LSmul

section Mopat
variable {G N : Type*} [Group G] [AddCommGroup N] {d : ℕ}

noncomputable def cr (x x' : T4) : ℤ :=
  if 0 < Cc x then (if 0 < Ss x' then 1 else 0) - (if 0 < Ss x then 1 else 0) else 0

noncomputable def Wl (f : Fin d → N) (θ θ' : Fin d → T4) : N := ∑ j, cr (θ j) (θ' j) • f j

variable (ι : Multiplicative N →* G)

def io (n : N) : G := ι (Multiplicative.ofAdd n)

theorem io_add (n m : N) : io ι (n + m) = io ι n * io ι m := by simp [io, ofAdd_add]
theorem io_zero : io ι (0 : N) = 1 := by simp [io]
theorem io_neg (n : N) : io ι (-n) = (io ι n)⁻¹ := by simp [io, ofAdd_neg]
theorem io_zsmul (k : ℤ) (n : N) : io ι (k • n) = io ι n ^ k := by simp [io, ofAdd_zsmul]
theorem io_comm (n m : N) : Commute (io ι n) (io ι m) := by
  show _ * _ = _ * _; rw [← io_add, ← io_add, add_comm]

theorem comm_sum {q : G} (n : Fin d → ℤ) (f : Fin d → N) (h : ∀ j, n j = 0 ∨ Commute q (io ι (f j))) :
    Commute q (io ι (∑ j, n j • f j)) := by
  classical
  have : ∀ s : Finset (Fin d), Commute q (io ι (∑ j ∈ s, n j • f j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, io_zero]; exact Commute.one_right _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, io_add]
      refine Commute.mul_right ?_ ih
      rcases h a with h | h
      · rw [h, zero_smul, io_zero]; exact Commute.one_right _
      · rw [io_zsmul]; exact h.zpow_right _
  exact this _

theorem lam_io (n : N) (x x' : T4) : lam (io ι n) x x' = io ι (cr x x' • n) := by
  rw [io_zsmul]
  unfold lam cr jmp
  by_cases h1 : 0 < Cc x <;> by_cases h2 : 0 < Ss x <;> by_cases h3 : 0 < Ss x' <;> simp [h1, h2, h3]

theorem cr_near {x : T4} (h : x ≠ 0) : ∀ᶠ p in 𝓝 (x, x), cr p.1 p.2 = 0 := by
  have := lam_near (G := Multiplicative ℤ) (io (MonoidHom.id _) (1:ℤ)) h
  filter_upwards [this] with p hp
  rw [lam_io] at hp
  simpa [io] using hp

theorem Wl_split (f : Fin d → N) (i : Fin d) (θ θ' : Fin d → T4) :
    Wl f θ θ' = cr (θ i) (θ' i) • f i + Wl (Function.update f i 0) θ θ' := by
  classical
  unfold Wl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, smul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem Wl_LS (f : Fin d → N) (U : Set (Mo d)) :
    LS (fun z z' : Mo d => io ι (Wl f z.1 z'.1)) U := by
  classical
  have : ∀ s : Finset (Fin d), LS (fun z z' : Mo d => io ι (∑ j ∈ s, cr (z.1 j) (z'.1 j) • f j)) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x _; exact ⟨fun _ => 1, Eventually.of_forall fun p => by simp [io_zero]⟩
    | insert a s ha ih =>
      have h1 : LS (pb (fun z : Mo d => z.1 a) (lam (io ι (f a)))) U :=
        (lam_LS (io ι (f a)) univ).pb (fun y _ => by fun_prop) (fun y _ => mem_univ _)
      have h2 := h1.mul' ih (fun x _ => Eventually.of_forall fun p => by
        simp only [pb, lam_io]; exact io_comm ι _ _)
      refine h2.congr fun x _ => Eventually.of_forall fun p => ?_
      simp only [pb, lam_io, Finset.sum_insert ha, io_add]
  exact this _

/-- standard system on the tube -/
noncomputable def stdM (p : G) (f : Fin d → N) : Mo d → Mo d → G := fun z z' =>
  mer p z.2 z'.2 * io ι (Wl f z.1 z'.1)

theorem stdM_LS {p : G} {f : Fin d → N} (h : ∀ j, Commute p (io ι (f j))) :
    LS (stdM ι p f) {z | z.2 ≠ 0} := by
  refine LS.mul' (t := pb Prod.snd (mer p)) ((mer_LS p).pb (fun y _ => by fun_prop) (fun y hy => hy))
    (Wl_LS ι f _) ?_
  intro x _
  refine Eventually.of_forall fun q => ?_
  refine jmp_comm ?_ _ _
  split_ifs
  · exact comm_sum ι _ _ fun j => Or.inr (h j)
  · exact Commute.one_left _

theorem pat_comm {M : ℕ} (F : Fam M) (r : RP) {a b q : G} (ha : Commute a q) (hb : Commute b q) (z z' : C3) :
    Commute (pat F r a b (b * a⁻¹ * b⁻¹ * a) z z') q := by
  have h1 : Commute (a⁻¹ * b * a) q := (ha.inv_left.mul_left hb).mul_left ha
  have h2 : Commute (b * a⁻¹ * b⁻¹ * a) q := ((hb.mul_left ha.inv_left).mul_left hb.inv_left).mul_left ha
  unfold pat pB
  refine Commute.mul_left (jmp_comm ?_ _ _) (jmp_comm ?_ _ _)
  · split_ifs <;> first | assumption | exact Commute.one_left _
  · split_ifs <;> first | assumption | exact Commute.one_left _

theorem Fam.D_zero {M : ℕ} (F : Fam M) : F.D 0 = 0 := by
  have := F.De F.z0 F.hodd0 0 (by simp)
  simpa [F.hz0] using this

theorem pat_comm0 {M : ℕ} (F : Fam M) (r : RP) {a b p q : G} (ha : Commute a q) (hb : Commute p q)
    {z : C3} (hz : z.1 = 0) (z' : C3) : Commute (pat F r a b p z z') q := by
  have hO : Oz F r z = false := by
    have := r.h3; have := r.hδ; have := r.hk
    have h4 : 0 ≤ |z.2.2| / r.k := by positivity
    simp only [Oz, hz, F.D_zero, decide_eq_false_iff_not, not_lt]; linarith
  unfold pat pB
  rw [hO]
  simp only [Bool.false_eq_true, if_false, jmp_one, one_mul]
  refine jmp_comm ?_ _ _
  split_ifs <;> first | assumption | exact Commute.one_left _

/-- rotation of the active coordinate -/
def prC (i : Fin d) (β : T4) : Mo d → C3 := fun z => (z.1 i - β, z.2)

theorem prC_cont (i : Fin d) (β : T4) : Continuous (prC i β) := by unfold prC; fun_prop

/-- the pattern on the tube -/
noncomputable def patM {M : ℕ} (F : Fam M) (r : RP) (i : Fin d) (β : T4) (a b p : G) (f : Fin d → N) :
    Mo d → Mo d → G := fun z z' =>
  open Classical in
  if ‖z.2‖ < 1 ∧ ‖z'.2‖ < 1 then pat F r a b p (prC i β z) (prC i β z') * io ι (Wl f z.1 z'.1)
  else stdM ι p f z z'

noncomputable def ringM {M : ℕ} (F : Fam M) (r : RP) (i : Fin d) (β : T4) (κ : Fin M) : Mo d → Mo d :=
  dm i (ring3 r (F.c κ + β) (F.odd κ))

theorem prC_ringM {M : ℕ} (F : Fam M) (r : RP) (i : Fin d) (β : T4) (κ : Fin M) (z : Mo d) :
    prC i β (ringM F r i β κ z) = ring3 r (F.c κ) (F.odd κ) (z.1 i, z.2) := by
  simp only [prC, ringM, dm, Function.update_self, ring3]
  ext
  · simp only; abel
  · rfl
  · rfl

theorem ringM_opEmb {M : ℕ} (F : Fam M) (r : RP) (i : Fin d) (β : T4) (κ : Fin M) :
    OpEmb (ringM F r i β κ) (tb d 2) := dm_ring_opEmb i r _ _

theorem ringM_disj {M : ℕ} (F : Fam M) (r : RP) (hrs : r.s = F.s) (i : Fin d) (β : T4) {κ κ' : Fin M}
    {z z' : Mo d} (hz : z ∈ tb d 2) (hz' : z' ∈ tb d 2) (h : ringM F r i β κ z = ringM F r i β κ' z') : κ = κ' := by
  have := congrArg (prC i β) h
  rw [prC_ringM, prC_ringM] at this
  exact ring_disj F r hrs (z := (z.1 i, z.2)) (z' := (z'.1 i, z'.2)) hz hz' this

theorem ringM_in {M : ℕ} (F : Fam M) (r : RP) (i : Fin d) (β : T4) (κ : Fin M) {z : Mo d} (hz : z ∈ tb d 2) :
    ringM F r i β κ z ∈ tb d (1/2) := ring3_in r (F.c κ + β) (F.odd κ) (z := (z.1 i, z.2)) hz

theorem patM_far {M : ℕ} (F : Fam M) (r : RP) (i : Fin d) (β : T4) (a b p : G) (f : Fin d → N) :
    LE (patM ι F r i β a b p f) (stdM ι p f) {z | 1/2 ≤ ‖z.2‖} := by
  intro z hz
  have h1 := (tendsto_diag (prC_cont i β).continuousAt).eventually (pat_far F r a b p (prC i β z) hz)
  filter_upwards [h1] with q hq
  unfold patM
  split_ifs
  · rw [hq]; rfl
  · rfl

theorem patM_LS {M : ℕ} (F : Fam M) (r : RP) (hrs : r.s = F.s) (i : Fin d) (β : T4) (a b : G) (f : Fin d → N)
    (hβ : β = 0 ∨ f i = 0) (ha : ∀ j, Commute a (io ι (f j))) (hb : ∀ j, j ≠ i → Commute b (io ι (f j)))
    (hp : ∀ j, Commute (b * a⁻¹ * b⁻¹ * a) (io ι (f j))) :
    LS (patM ι F r i β a b (b * a⁻¹ * b⁻¹ * a) f) (⋃ κ, ringM F r i β κ '' tc d 1)ᶜ := by
  intro z hz
  by_cases hf : 1/2 ≤ ‖z.2‖
  · have hls : LS (stdM ι (b * a⁻¹ * b⁻¹ * a) f) {z : Mo d | 1/2 ≤ ‖z.2‖} := by
      refine (stdM_LS ι hp).mono ?_
      intro y hy h; simp only [mem_setOf_eq] at hy; rw [h] at hy; norm_num at hy
    exact (hls.congr (patM_far ι F r i β a b _ f).symm) z hf
  push Not at hf
  have hcore : prC i β z ∉ cores F r := by
    intro hc
    obtain ⟨κ, y, hy, hyz⟩ := cores_cov F r hrs hc
    refine hz (mem_iUnion.2 ⟨κ, (Function.update z.1 i y.1, y.2), ?_, ?_⟩)
    · show ‖y.2‖ ≤ 1; rw [hy]; simp
    · have h1 : prC i β (ringM F r i β κ (Function.update z.1 i y.1, y.2)) = prC i β z := by
        rw [prC_ringM]; simpa using hyz
      ext j
      · by_cases hj : j = i
        · subst hj
          have := congrArg Prod.fst h1
          simp only [prC] at this
          exact sub_left_injective this
        · simp [ringM, dm, Function.update_of_ne hj]
      · exact congrArg (fun y : C3 => y.2.1) h1
      · exact congrArg (fun y : C3 => y.2.2) h1
  have key : LS (fun z z' : Mo d => pb (prC i β) (pat F r a b (b * a⁻¹ * b⁻¹ * a)) z z' * io ι (Wl f z.1 z'.1)) {z} := by
    refine LS.mul' ((pat_LS F r a b).pb (fun y _ => (prC_cont i β).continuousAt) ?_) (Wl_LS ι f _) ?_
    · rintro y rfl; exact hcore
    · rintro y rfl
      by_cases h0 : y.1 i = 0
      · rcases hβ with hβ | hβ
        · refine Eventually.of_forall fun q => ?_
          refine comm_sum ι _ _ fun j => Or.inr ?_
          exact pat_comm0 F r (ha j) (hp j) (by simp [prC, h0, hβ]) _
        · refine Eventually.of_forall fun q => ?_
          refine comm_sum ι _ _ fun j => ?_
          by_cases hj : j = i
          · right; rw [hj, hβ, io_zero]; exact Commute.one_right _
          · right; exact pat_comm F r (ha j) (hb j hj) _ _
      · have h1 := (tendsto_diag (f := fun z : Mo d => z.1 i) (y := y) (by fun_prop)).eventually (cr_near h0)
        obtain ⟨V, hV, h2⟩ := (diag_iff (P := fun a b : Mo d => cr (a.1 i) (b.1 i) = 0)).1 h1
        refine (diag_iff (P := fun a' b' : Mo d => Commute (pb (prC i β) (pat F r a b (b * a⁻¹ * b⁻¹ * a)) y a')
          (io ι (Wl f y.1 b'.1)))).2 ⟨V, hV, fun q _ q' hq' => ?_⟩
        refine comm_sum ι _ _ fun j => ?_
        by_cases hj : j = i
        · left; rw [hj]; exact h2 y (mem_of_mem_nhds hV) q' hq'
        · right; exact pat_comm F r (ha j) (hb j hj) _ _
  obtain ⟨φ, hφ⟩ := key z rfl
  refine ⟨φ, ?_⟩
  have hin : z ∈ tb d 1 := by show ‖z.2‖ < 1; linarith
  filter_upwards [hφ, ev_mem (isOpen_tb d 1) hin] with q h1 h2
  rw [← h1, patM, if_pos (show ‖q.1.2‖ < 1 ∧ ‖q.2.2‖ < 1 from h2)]; rfl

theorem patM_compat {M : ℕ} (F : Fam M) (r : RP) (hrs : r.s = F.s) (i : Fin d) (β : T4) (a b : G) (f : Fin d → N)
    (f2 : N) (hβ : β = 0 ∨ f i = 0) (hf2 : io ι f2 = b⁻¹ * io ι (f i) * b * (io ι (f i))⁻¹)
    (ha : ∀ j, Commute a (io ι (f j))) (hb : ∀ j, j ≠ i → Commute b (io ι (f j)))
    (ha2 : Commute a (io ι f2))
    (hp : ∀ j, Commute (b * a⁻¹ * b⁻¹ * a) (io ι (f j))) (κ : Fin M) :
    ∃ g : Mo d → G, LE (pb (ringM F r i β κ) (patM ι F r i β a b (b * a⁻¹ * b⁻¹ * a) f))
      (gau g (stdM ι (if F.odd κ then b else a) (Function.update f i (if κ = F.z0 then f2 else 0))))
      {z | ‖z.2‖ < 2 ∧ z.2 ≠ 0} := by
  obtain ⟨g, hg, hle⟩ := ring_compat F r hrs hf2 (ha i) ha2 (hp i) κ
  refine ⟨fun z => g (z.1 i, z.2), ?_⟩
  rintro z ⟨hz, hz0⟩
  have h1 := (tendsto_diag (f := fun z : Mo d => ((z.1 i, z.2) : C3)) (y := z) (by fun_prop)).eventually
    (hle (z.1 i, z.2) ⟨hz, hz0⟩)
  filter_upwards [h1, ev_mem (isOpen_tb d 2) hz] with q h2 h3
  have in1 : ∀ y ∈ tb d 2, ‖(ringM F r i β κ y).2‖ < 1 := fun y hy => by
    have : ‖(ringM F r i β κ y).2‖ < 1/2 := ringM_in F r i β κ hy
    linarith
  have hrest : Wl (Function.update f i 0) (ringM F r i β κ q.1).1 (ringM F r i β κ q.2).1 =
      Wl (Function.update f i 0) q.1.1 q.2.1 := by
    unfold Wl
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [ringM, dm, Function.update_of_ne hj]
  have hcg : ∀ y, Commute (g y) (io ι (Wl (Function.update f i 0) q.1.1 q.2.1)) := by
    intro y
    refine comm_sum ι _ _ fun j => Or.inr ?_
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, io_zero]; exact Commute.one_right _
    · rw [Function.update_of_ne hj]
      exact hg _ (ha j) (hb j hj) (io_comm ι _ _) y
  have hW : io ι (Wl f (ringM F r i β κ q.1).1 (ringM F r i β κ q.2).1) =
      lam (io ι (f i)) (ring3 r (F.c κ) (F.odd κ) (q.1.1 i, q.1.2)).1 (ring3 r (F.c κ) (F.odd κ) (q.2.1 i, q.2.2)).1 *
        io ι (Wl (Function.update f i 0) q.1.1 q.2.1) := by
    rw [Wl_split f i, io_add, hrest, ← lam_io]
    congr 1
    rcases hβ with hβ | hβ
    · simp [ringM, dm, hβ]
    · rw [hβ, io_zero, lam_one, lam_one]
  have hW2 : io ι (Wl (Function.update f i (if κ = F.z0 then f2 else 0)) q.1.1 q.2.1) =
      lam (if κ = F.z0 then io ι f2 else 1) (q.1.1 i) (q.2.1 i) *
        io ι (Wl (Function.update f i 0) q.1.1 q.2.1) := by
    rw [Wl_split _ i, io_add, Function.update_idem, Function.update_self, ← lam_io]
    congr 2
    split_ifs
    · rfl
    · exact io_zero ι
  simp only [pb, gau] at h2 ⊢
  rw [patM, if_pos ⟨in1 _ h3.1, in1 _ h3.2⟩, prC_ringM, prC_ringM, hW, ← mul_assoc, h2, stdM, hW2,
    mul_assoc, (hcg _).eq]
  group

end Mopat
end OMA.W

-- part 8
open Set Filter Topology

namespace OMA.W

section fillsec
variable {X Y G κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

open Classical in
noncomputable def fill (t : Y → Y → G) (e : κ → X → Y) (O : Set X) (g : κ → X → G) (s : κ → X → X → G) :
    Y → Y → G := fun a b =>
  if h : ∃ k : κ, ∃ p q : X, p ∈ O ∧ q ∈ O ∧ e k p = a ∧ e k q = b then
    gau (g h.choose) (s h.choose) h.choose_spec.choose h.choose_spec.choose_spec.choose else t a b

structure FillOK (e : κ → X → Y) (K O C O2 : Set X) : Prop where
  emb : ∀ k, OpEmb (e k) O2
  disj : ∀ k k' p q, p ∈ O2 → q ∈ O2 → e k p = e k' q → k = k'
  hO : IsOpen O
  hKO : K ⊆ O
  hOC : O ⊆ C
  hC : IsCompact C
  hC2 : C ⊆ O2

variable {t : Y → Y → G} {e : κ → X → Y} {K O C O2 : Set X} {g : κ → X → G} {s : κ → X → X → G}

theorem fill_eq (H : FillOK e K O C O2) {k : κ} {p q : X} (hp : p ∈ O) (hq : q ∈ O) :
    fill t e O g s (e k p) (e k q) = gau (g k) (s k) p q := by
  have h : ∃ k' : κ, ∃ p' q' : X, p' ∈ O ∧ q' ∈ O ∧ e k' p' = e k p ∧ e k' q' = e k q :=
    ⟨k, p, q, hp, hq, rfl, rfl⟩
  have hs := H.hOC.trans H.hC2
  have key : ∀ k' p' q', p' ∈ O → q' ∈ O → e k' p' = e k p → e k' q' = e k q →
      gau (g k') (s k') p' q' = gau (g k) (s k) p q := by
    intro k' p' q' a1 a2 a3 a4
    have e1 := H.disj _ _ _ _ (hs a1) (hs hp) a3
    subst e1
    rw [(H.emb k').2.2.1 (hs a1) (hs hp) a3, (H.emb k').2.2.1 (hs a2) (hs hq) a4]
  unfold fill
  rw [dif_pos h]
  have h3 := h.choose_spec.choose_spec.choose_spec
  exact key _ _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2

theorem fill_out {a b : Y} (h : ∀ k, a ∉ e k '' O ∨ b ∉ e k '' O) : fill t e O g s a b = t a b := by
  unfold fill
  rw [dif_neg]
  rintro ⟨k, p, q, hp, hq, rfl, rfl⟩
  rcases h k with h | h
  · exact h ⟨p, hp, rfl⟩
  · exact h ⟨q, hq, rfl⟩

theorem fill_LE [T2Space Y] [Finite κ] (H : FillOK e K O C O2)
    (hc : ∀ k, LE (pb (e k) t) (gau (g k) (s k)) (O2 \ K)) :
    LE (fill t e O g s) t (⋃ k, e k '' K)ᶜ := by
  intro y hy
  by_cases h2 : ∃ k, ∃ p ∈ O2, e k p = y
  · obtain ⟨k, p, hp, rfl⟩ := h2
    have hpK : p ∉ K := fun h => hy (mem_iUnion.2 ⟨k, p, h, rfl⟩)
    rw [← (H.emb k).map_diag hp, eventually_map]
    filter_upwards [hc k p ⟨hp, hpK⟩, ev_mem (H.emb k).1 hp] with q h3 h4
    by_cases h5 : q.1 ∈ O ∧ q.2 ∈ O
    · rw [fill_eq H h5.1 h5.2, ← h3]; rfl
    · refine fill_out fun k' => ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
      have hs := H.hOC.trans H.hC2
      have e1 := H.disj _ _ _ _ (hs ha) h4.1 ha'
      subst e1
      apply h5
      rw [← (H.emb k').2.2.1 (hs ha) h4.1 ha', ← (H.emb k').2.2.1 (hs hb) h4.2 hb']
      exact ⟨ha, hb⟩
  · push Not at h2
    have hcl : IsClosed (⋃ k, e k '' C) := isClosed_iUnion_of_finite fun k =>
      (H.hC.image_of_continuousOn fun x hx => ((H.emb k).2.1 x (H.hC2 hx)).continuousWithinAt).isClosed
    have hy' : y ∈ (⋃ k, e k '' C)ᶜ := by
      intro h
      obtain ⟨k, p, hp, h⟩ := mem_iUnion.1 h
      exact h2 k p (H.hC2 hp) h
    filter_upwards [ev_mem hcl.isOpen_compl hy'] with q hq
    refine fill_out fun k' => Or.inl fun h => hq.1 (mem_iUnion.2 ⟨k', image_mono H.hOC h⟩)

theorem fill_LS [T2Space Y] [Finite κ] (H : FillOK e K O C O2) {U : Set Y} {L : κ → Set X}
    (ht : LS t (U \ ⋃ k, e k '' K)) (hs : ∀ k, LS (s k) (L k)ᶜ)
    (hc : ∀ k, LE (pb (e k) t) (gau (g k) (s k)) (O2 \ K)) :
    LS (fill t e O g s) (U \ ⋃ k, e k '' L k) := by
  rintro y ⟨hyU, hy⟩
  by_cases h1 : ∃ k, y ∈ e k '' O
  · obtain ⟨k, p, hp, rfl⟩ := h1
    have hO := H.hOC.trans H.hC2
    have hpL : p ∈ (L k)ᶜ := fun h => hy (mem_iUnion.2 ⟨k, p, h, rfl⟩)
    obtain ⟨φ, hφ⟩ := ((hs k).gau (g k)) p hpL
    haveI : Nonempty X := ⟨p⟩
    have hinv := (H.emb k).2.2.1.leftInvOn_invFunOn
    refine ⟨fun y' => φ (Function.invFunOn (e k) O2 y'), ?_⟩
    rw [← (H.emb k).map_diag (hO hp), eventually_map]
    filter_upwards [hφ, ev_mem H.hO hp] with q h3 h4
    rw [fill_eq H h4.1 h4.2, h3, hinv (hO h4.1), hinv (hO h4.2)]
  · have hyK : y ∉ ⋃ k, e k '' K := by
      intro h
      obtain ⟨k, h⟩ := mem_iUnion.1 h
      exact h1 ⟨k, image_mono H.hKO h⟩
    obtain ⟨φ, hφ⟩ := ht y ⟨hyU, hyK⟩
    refine ⟨φ, ?_⟩
    filter_upwards [hφ, fill_LE H hc y hyK] with q h3 h4
    rw [h4, h3]

end fillsec

/-! ### trees -/
section tree
variable {M d : ℕ}

structure Prm (F : Fam M) (B : Set T4) (d : ℕ) where
  r : RP
  hrs : r.s = F.s
  i : Fin d
  β : T4
  hβ : β ∈ B

variable {F : Fam M} {B : Set T4}

noncomputable def rg (P : Prm F B d) (κ : Fin M) : Mo d → Mo d := ringM F P.r P.i P.β κ

abbrev sh1 (P : ℕ → Prm F B d) : ℕ → Prm F B d := fun j => P (j + 1)

def Lv : ℕ → (ℕ → Prm F B d) → Set (Mo d)
  | 0, _ => tc d 1
  | k + 1, P => ⋃ κ, rg (P 0) κ '' Lv k (sh1 P)

theorem rg_opEmb (P : Prm F B d) (κ : Fin M) : OpEmb (rg P κ) (tb d 2) := ringM_opEmb _ _ _ _ _

theorem rg_in (P : Prm F B d) (κ : Fin M) {z : Mo d} (hz : z ∈ tb d 2) : rg P κ z ∈ tb d (1/2) :=
  ringM_in _ _ _ _ _ hz

theorem rg_disj (P : Prm F B d) {κ κ' : Fin M} {z z' : Mo d} (hz : z ∈ tb d 2) (hz' : z' ∈ tb d 2)
    (h : rg P κ z = rg P κ' z') : κ = κ' := ringM_disj F P.r P.hrs P.i P.β hz hz' h

theorem rg_inj (P : Prm F B d) {κ κ' : Fin M} {z z' : Mo d} (hz : z ∈ tb d 2) (hz' : z' ∈ tb d 2)
    (h : rg P κ z = rg P κ' z') : κ = κ' ∧ z = z' := by
  have := rg_disj P hz hz' h
  subst this
  exact ⟨rfl, (rg_opEmb P κ).2.2.1 hz hz' h⟩

theorem tb_mono {d : ℕ} {r r' : ℝ} (h : r ≤ r') : tb d r ⊆ tb d r' := fun z hz => lt_of_lt_of_le hz h

theorem tc12 : tc d 1 ⊆ tb d 2 := tc_sub_tb (by norm_num)

theorem rg_fill (P : Prm F B d) :
    FillOK (fun κ => rg P κ) (tc d 1) (tb d (3/2)) (tc d (3/2)) (tb d 2) where
  emb := rg_opEmb P
  disj := fun k k' p q hp hq h => rg_disj P hp hq h
  hO := isOpen_tb _ _
  hKO := tc_sub_tb (by norm_num)
  hOC := tb_sub_tc le_rfl
  hC := isCompact_tc _ _
  hC2 := tc_sub_tb (by norm_num)

theorem Lv_sub (k : ℕ) (P : ℕ → Prm F B d) : Lv k P ⊆ tc d 1 := by
  induction k generalizing P with
  | zero => exact subset_rfl
  | succ k ih =>
    refine iUnion_subset fun κ => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact tb_sub_tc (by norm_num) (rg_in (P 0) κ (tc12 (ih _ hz)))

theorem Lv_compact (k : ℕ) (P : ℕ → Prm F B d) : IsCompact (Lv k P) := by
  induction k generalizing P with
  | zero => exact isCompact_tc _ _
  | succ k ih =>
    exact isCompact_iUnion fun κ => (ih (sh1 P)).image_of_continuousOn fun x hx =>
      ((rg_opEmb (P 0) κ).2.1 x (tc12 (Lv_sub _ _ hx))).continuousWithinAt

theorem Lv_succ (k : ℕ) (P : ℕ → Prm F B d) : Lv (k+1) P ⊆ Lv k P := by
  induction k generalizing P with
  | zero => exact Lv_sub 1 P
  | succ k ih =>
    refine iUnion_mono fun κ => image_mono (ih _)

theorem Lv_anti (P : ℕ → Prm F B d) : Antitone fun k => Lv k P := antitone_nat_of_succ_le fun k => Lv_succ k P

def Zt (P : ℕ → Prm F B d) : Set (Mo d) := ⋂ k, Lv k P

theorem Zt_eq (P : ℕ → Prm F B d) : Zt P = ⋃ κ, rg (P 0) κ '' Zt (sh1 P) := by
  apply Subset.antisymm
  · intro x hx
    have hx' := mem_iInter.1 hx
    obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 (hx' 1)
    refine mem_iUnion.2 ⟨κ, z, mem_iInter.2 fun k => ?_, rfl⟩
    obtain ⟨κ', z', hz', h⟩ := mem_iUnion.1 (hx' (k+1))
    obtain ⟨-, h2⟩ := rg_inj (P 0) (tc12 (Lv_sub _ _ hz')) (tc12 (Lv_sub _ _ hz)) h
    rwa [← h2]
  · refine iUnion_subset fun κ => ?_
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iInter.2 fun k => Lv_succ k P (mem_iUnion.2 ⟨κ, z, mem_iInter.1 hz k, rfl⟩)

theorem Zt_compact (P : ℕ → Prm F B d) : IsCompact (Zt P) :=
  (isCompact_tc d 1).of_isClosed_subset (isClosed_iInter fun k => (Lv_compact k P).isClosed) (iInter_subset _ 0)

theorem Zt_sub (P : ℕ → Prm F B d) : Zt P ⊆ tc d 1 := iInter_subset _ 0

theorem Lv_nonempty (k : ℕ) (P : ℕ → Prm F B d) : (Lv k P).Nonempty := by
  induction k generalizing P with
  | zero => exact ⟨0, by simp [Lv, tc]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih (sh1 P)
    exact ⟨_, mem_iUnion.2 ⟨F.z0, z, hz, rfl⟩⟩

theorem Zt_nonempty (P : ℕ → Prm F B d) : (Zt P).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun k => Lv_succ k P)
    (fun k => Lv_nonempty k P) (Lv_compact 0 P) (fun k => (Lv_compact k P).isClosed)

/-- composition along a word -/
noncomputable def tub : List (Fin M) → (ℕ → Prm F B d) → Mo d → Mo d
  | [], _ => id
  | κ :: w, P => fun z => rg (P 0) κ (tub w (sh1 P) z)

abbrev shn (k : ℕ) (P : ℕ → Prm F B d) : ℕ → Prm F B d := fun j => P (j + k)

theorem tub_opEmb (w : List (Fin M)) (P : ℕ → Prm F B d) :
    OpEmb (tub w P) (tb d 2) ∧ ∀ z ∈ tb d 2, tub w P z ∈ tb d 2 := by
  induction w generalizing P with
  | nil => exact ⟨⟨isOpen_tb _ _, fun x _ => continuousAt_id, fun x _ y _ h => h, fun x _ => by simp [tub]⟩, fun z hz => hz⟩
  | cons κ w ih =>
    exact ⟨(ih _).1.comp (rg_opEmb (P 0) κ) (ih _).2, fun z hz =>
      tb_mono (by norm_num) (rg_in (P 0) κ ((ih (sh1 P)).2 z hz))⟩

theorem tub_disj {w w' : List (Fin M)} (h : w.length = w'.length) (P : ℕ → Prm F B d) {z z' : Mo d}
    (hz : z ∈ tb d 2) (hz' : z' ∈ tb d 2) (he : tub w P z = tub w' P z') : w = w' := by
  induction w generalizing P w' with
  | nil => cases w' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons κ w ih => cases w' with
    | nil => simp at h
    | cons κ' w' =>
      obtain ⟨h1, h2⟩ := rg_inj (P 0) ((tub_opEmb w _).2 z hz) ((tub_opEmb w' _).2 z' hz') he
      rw [h1, ih (by simpa using h) _ h2]

theorem mem_Lv {k : ℕ} {P : ℕ → Prm F B d} {x : Mo d} :
    x ∈ Lv k P ↔ ∃ w : List (Fin M), w.length = k ∧ ∃ z ∈ tc d 1, tub w P z = x := by
  induction k generalizing P x with
  | zero =>
    constructor
    · intro h; exact ⟨[], rfl, x, h, rfl⟩
    · rintro ⟨w, h, z, hz, rfl⟩
      rw [List.length_eq_zero_iff] at h; subst h; exact hz
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨κ, y, hy, rfl⟩ := mem_iUnion.1 h
      obtain ⟨w, hw, z, hz, rfl⟩ := ih.1 hy
      exact ⟨κ :: w, by rw [List.length_cons, hw], z, hz, rfl⟩
    · rintro ⟨w, h, z, hz, rfl⟩
      cases w with
      | nil => simp at h
      | cons κ w =>
        have h' : w.length = k := by simpa using h
        exact mem_iUnion.2 ⟨κ, _, ih.2 ⟨w, h', z, hz, rfl⟩, rfl⟩

theorem mem_Zt_word (k : ℕ) {P : ℕ → Prm F B d} {x : Mo d} (hx : x ∈ Zt P) :
    ∃ w : List (Fin M), w.length = k ∧ ∃ z ∈ Zt (shn k P), tub w P z = x := by
  induction k generalizing P x with
  | zero => exact ⟨[], rfl, x, hx, rfl⟩
  | succ k ih =>
    rw [Zt_eq] at hx
    obtain ⟨κ, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨w, h, z, hz, rfl⟩ := ih hy
    refine ⟨κ :: w, by rw [List.length_cons, h], z, ?_, rfl⟩
    have : shn k (sh1 P) = shn (k+1) P := by funext j; simp [shn, sh1, add_assoc]
    rwa [← this]

theorem tub_Zt (w : List (Fin M)) {P : ℕ → Prm F B d} {z : Mo d} (hz : z ∈ Zt (shn w.length P)) :
    tub w P z ∈ Zt P := by
  induction w generalizing P with
  | nil => exact hz
  | cons κ w ih =>
    rw [Zt_eq]
    refine mem_iUnion.2 ⟨κ, _, ih (P := sh1 P) ?_, rfl⟩
    have : shn w.length (sh1 P) = shn (κ :: w).length P := by funext j; simp [shn, sh1, add_assoc]
    rwa [this]

def Contr (P : ℕ → Prm F B d) : Prop := ∀ ε > 0, ∃ k, ∀ w : List (Fin M), w.length = k →
  ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1, dist (tub w P z) (tub w P z') ≤ ε

theorem Zt_td {P : ℕ → Prm F B d} (hP : Contr P) : IsTotallyDisconnected (Zt P) := by
  intro S hS hSc x hx y hy
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨k, hk⟩ := hP ε hε
  let f : Mo d → Set (List (Fin M)) := fun x => {w | w.length = k ∧ x ∈ tub w P '' tb d 2}
  have hf : ∀ x w, w.length = k → x ∈ tub w P '' tb d 2 → f x = {w} := by
    rintro _ w hw ⟨z, hz, rfl⟩
    ext w'
    constructor
    · rintro ⟨h1, z', hz', h2⟩
      exact tub_disj (by rw [h1, hw]) P hz' hz h2
    · rintro rfl; exact ⟨hw, z, hz, rfl⟩
  have hloc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x hx
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_Lv.1 (mem_iInter.1 (hS hx) k)
    have ho := (tub_opEmb w P).1.isOpen_image (isOpen_tb d 2) subset_rfl
    have hm : tub w P z ∈ tub w P '' tb d 2 := ⟨z, tc12 hz, rfl⟩
    filter_upwards [ho.mem_nhds hm] with y hy
    rw [hf _ w hw hy, hf _ w hw hm]
  have h1 := eq_of_preconn hSc hloc hx hy
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_Lv.1 (mem_iInter.1 (hS hx) k)
  obtain ⟨w', hw', z', hz', rfl⟩ := mem_Lv.1 (mem_iInter.1 (hS hy) k)
  rw [hf _ w hw ⟨z, tc12 hz, rfl⟩, hf _ w' hw' ⟨z', tc12 hz', rfl⟩] at h1
  have := singleton_injective h1
  subst this
  exact hk _ hw z hz z' hz'

theorem Zt_two (hM : 2 ≤ M) (P : ℕ → Prm F B d) (x : Mo d) : ∃ y ∈ Zt P, y ≠ x := by
  obtain ⟨z, hz⟩ := Zt_nonempty (sh1 P)
  have h1 : ∀ κ, rg (P 0) κ z ∈ Zt P := fun κ => by rw [Zt_eq]; exact mem_iUnion.2 ⟨κ, z, hz, rfl⟩
  by_cases h : rg (P 0) ⟨0, by omega⟩ z = x
  · refine ⟨_, h1 ⟨1, by omega⟩, fun h2 => ?_⟩
    have := rg_disj (P 0) (tc12 (Zt_sub _ hz)) (tc12 (Zt_sub _ hz)) (h.trans h2.symm)
    simp at this
  · exact ⟨_, h1 _, h⟩

theorem Zt_perf (hM : 2 ≤ M) {P : ℕ → Prm F B d} (hP : Contr P) : Preperfect (Zt P) := by
  intro x hx
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨k, hk⟩ := hP (ε/2) (by linarith)
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_Zt_word k hx
  obtain ⟨y, hy, hyz⟩ := Zt_two hM (shn k P) z
  subst hw
  refine ⟨tub w P y, ⟨hU ?_, tub_Zt w hy⟩, fun h => hyz ?_⟩
  · have := hk _ rfl y (Zt_sub _ hy) z (Zt_sub _ hz)
    rw [Metric.mem_ball]; linarith
  · exact (tub_opEmb w P).1.2.2.1 (tc12 (Zt_sub _ hy)) (tc12 (Zt_sub _ hz)) h

end tree

/-! ### systems on trees -/
section treesys
variable {G N : Type*} [Group G] [AddCommGroup N] {M d : ℕ} {F : Fam M} {B : Set T4}

structure Sta (ι : Multiplicative N →* G) (B : Set T4) (𝒮 : Set (G × (Fin d → N))) : Prop where
  comm : ∀ σ ∈ 𝒮, ∀ j, Commute σ.1 (io ι (σ.2 j))
  beta : ∀ β ∈ B, ∀ σ ∈ 𝒮, ∀ i, β = 0 ∨ σ.2 i = 0
  split : ∀ σ ∈ 𝒮, ∀ i, ∃ a b : G, ∃ f2 : N, b * a⁻¹ * b⁻¹ * a = σ.1 ∧
    (∀ j, Commute a (io ι (σ.2 j))) ∧ (∀ j, j ≠ i → Commute b (io ι (σ.2 j))) ∧
    Commute a (io ι f2) ∧ io ι f2 = b⁻¹ * io ι (σ.2 i) * b * (io ι (σ.2 i))⁻¹ ∧
    (a, Function.update σ.2 i f2) ∈ 𝒮 ∧ (a, Function.update σ.2 i 0) ∈ 𝒮 ∧ (b, Function.update σ.2 i 0) ∈ 𝒮

variable {ι : Multiplicative N →* G} {𝒮 : Set (G × (Fin d → N))}

theorem step_ex (H : Sta ι B 𝒮) (P : Prm F B d) (σ : 𝒮) :
    ∃ (pt : Mo d → Mo d → G) (g : Fin M → Mo d → G) (ch : Fin M → 𝒮),
      (∀ a b, ¬ (‖a.2‖ < 1 ∧ ‖b.2‖ < 1) → pt a b = stdM ι σ.1.1 σ.1.2 a b) ∧
      LS pt (⋃ κ, rg P κ '' tc d 1)ᶜ ∧
      ∀ κ, LE (pb (rg P κ) pt) (gau (g κ) (stdM ι (ch κ).1.1 (ch κ).1.2)) {z | ‖z.2‖ < 2 ∧ z.2 ≠ 0} := by
  obtain ⟨a, b, f2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H.split σ.1 σ.2 P.i
  have hp : ∀ j, Commute (b * a⁻¹ * b⁻¹ * a) (io ι (σ.1.2 j)) := by rw [h1]; exact H.comm _ σ.2
  have hβ := H.beta _ P.hβ _ σ.2 P.i
  have h9 := fun κ => patM_compat ι F P.r P.hrs P.i P.β a b σ.1.2 f2 hβ h5 h2 h3 h4 hp κ
  choose g hg using h9
  refine ⟨patM ι F P.r P.i P.β a b (b * a⁻¹ * b⁻¹ * a) σ.1.2, g, fun κ =>
    ⟨(if F.odd κ then b else a, Function.update σ.1.2 P.i (if κ = F.z0 then f2 else 0)), ?_⟩, ?_, ?_, hg⟩
  · by_cases h : κ = F.z0
    · rw [if_pos h, h, F.hodd0]; simpa using h6
    · rw [if_neg h]
      split_ifs
      · exact h8
      · exact h7
  · intro x y hxy
    rw [patM, if_neg hxy, h1]
  · exact patM_LS ι F P.r P.hrs P.i P.β a b σ.1.2 hβ h2 h3 hp

noncomputable def spt (H : Sta ι B 𝒮) (P : Prm F B d) (σ : 𝒮) : Mo d → Mo d → G := (step_ex H P σ).choose
noncomputable def sgg (H : Sta ι B 𝒮) (P : Prm F B d) (σ : 𝒮) : Fin M → Mo d → G :=
  (step_ex H P σ).choose_spec.choose
noncomputable def sch (H : Sta ι B 𝒮) (P : Prm F B d) (σ : 𝒮) : Fin M → 𝒮 :=
  (step_ex H P σ).choose_spec.choose_spec.choose
theorem s_spec (H : Sta ι B 𝒮) (P : Prm F B d) (σ : 𝒮) :
      (∀ a b, ¬ (‖a.2‖ < 1 ∧ ‖b.2‖ < 1) → spt H P σ a b = stdM ι σ.1.1 σ.1.2 a b) ∧
      LS (spt H P σ) (⋃ κ, rg P κ '' tc d 1)ᶜ ∧
      ∀ κ, LE (pb (rg P κ) (spt H P σ)) (gau (sgg H P σ κ) (stdM ι (sch H P σ κ).1.1 (sch H P σ κ).1.2))
        {z | ‖z.2‖ < 2 ∧ z.2 ≠ 0} := (step_ex H P σ).choose_spec.choose_spec.choose_spec

noncomputable def Tr (H : Sta ι B 𝒮) : ℕ → (ℕ → Prm F B d) → 𝒮 → Mo d → Mo d → G
  | 0, _, σ => stdM ι σ.1.1 σ.1.2
  | k + 1, P, σ => fill (spt H (P 0) σ) (fun κ => rg (P 0) κ) (tb d (3/2)) (sgg H (P 0) σ)
      (fun κ => Tr H k (sh1 P) (sch H (P 0) σ κ))

theorem Tr_out (H : Sta ι B 𝒮) (k : ℕ) (P : ℕ → Prm F B d) (σ : 𝒮) {a b : Mo d}
    (h : ¬ (‖a.2‖ < 1 ∧ ‖b.2‖ < 1)) : Tr H k P σ a b = stdM ι σ.1.1 σ.1.2 a b := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Tr, fill_out, (s_spec H (P 0) σ).1 a b h]
    intro κ
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩ := hcon
    have h32 : tb d (3/2) ⊆ tb d 2 := tb_mono (by norm_num)
    have h33 : tb d (1/2) ⊆ tb d 1 := tb_mono (by norm_num)
    exact h ⟨h33 (rg_in (P 0) κ (h32 hp)), h33 (rg_in (P 0) κ (h32 hq))⟩

theorem Tr_LS (H : Sta ι B 𝒮) (k : ℕ) (P : ℕ → Prm F B d) (σ : 𝒮) : LS (Tr H k P σ) (Lv k P)ᶜ := by
  induction k generalizing P σ with
  | zero =>
    refine (stdM_LS ι (H.comm _ σ.2)).mono fun z hz h => hz ?_
    show ‖z.2‖ ≤ 1
    rw [h]; simp
  | succ k ih =>
    have h1 := fill_LS (rg_fill (P 0)) (U := univ) (t := spt H (P 0) σ) (g := sgg H (P 0) σ)
      (s := fun κ => Tr H k (sh1 P) (sch H (P 0) σ κ)) (L := fun κ => Lv k (sh1 P))
      ((s_spec H (P 0) σ).2.1.mono fun x hx => hx.2) (fun κ => ih _ _) ?_
    · exact h1.mono fun x hx => ⟨trivial, hx⟩
    · intro κ z hz
      have hz1 : 1 < ‖z.2‖ := not_le.1 hz.2
      have hz0 : z.2 ≠ 0 := fun h => by rw [h] at hz1; simp at hz1; linarith
      have ho : IsOpen {z : Mo d | 1 < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [(s_spec H (P 0) σ).2.2 κ z ⟨hz.1, hz0⟩, ev_mem ho hz1] with q h1 h2
      rw [h1]
      simp only [gau]
      rw [Tr_out H k _ _ (fun h => absurd h.1 (not_lt.2 h2.1.le))]

theorem Tr_step (H : Sta ι B 𝒮) (k : ℕ) (P : ℕ → Prm F B d) (σ : 𝒮) {a b : Mo d}
    (ha : a ∉ Lv k P) (hb : b ∉ Lv k P) : Tr H (k+1) P σ a b = Tr H k P σ a b := by
  induction k generalizing P σ a b with
  | zero =>
    rw [Tr_out H 1 P σ]; · rfl
    exact fun h => ha h.1.le
  | succ k ih =>
    rw [Tr, Tr.eq_def H (k+1)]
    simp only
    by_cases h : ∃ κ, ∃ p ∈ tb d (3/2), ∃ q ∈ tb d (3/2), rg (P 0) κ p = a ∧ rg (P 0) κ q = b
    · obtain ⟨κ, p, hp, q, hq, rfl, rfl⟩ := h
      have e1 := fill_eq (rg_fill (P 0)) (t := spt H (P 0) σ) (g := sgg H (P 0) σ)
        (s := fun κ => Tr H (k+1) (sh1 P) (sch H (P 0) σ κ)) (k := κ) hp hq
      have e2 := fill_eq (rg_fill (P 0)) (t := spt H (P 0) σ) (g := sgg H (P 0) σ)
        (s := fun κ => Tr H k (sh1 P) (sch H (P 0) σ κ)) (k := κ) hp hq
      rw [e1, e2]
      simp only [gau]
      rw [ih (sh1 P) _ (fun h => ha (mem_iUnion.2 ⟨κ, p, h, rfl⟩)) (fun h => hb (mem_iUnion.2 ⟨κ, q, h, rfl⟩))]
    · have h' : ∀ κ, a ∉ (fun κ => rg (P 0) κ) κ '' tb d (3/2) ∨ b ∉ (fun κ => rg (P 0) κ) κ '' tb d (3/2) := by
        intro κ
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨p, hp, h1⟩, ⟨q, hq, h2⟩⟩ := hcon
        exact h ⟨κ, p, hp, q, hq, h1, h2⟩
      rw [fill_out h', fill_out h']

theorem tree_ex (H : Sta ι B 𝒮) (P : ℕ → Prm F B d) {σ : G × (Fin d → N)} (hσ : σ ∈ 𝒮) :
    ∃ R : Mo d → Mo d → G, LS R (Zt P)ᶜ ∧
      ∀ a b, ¬ (‖a.2‖ < 1 ∧ ‖b.2‖ < 1) → R a b = stdM ι σ.1 σ.2 a b := by
  classical
  have key : ∀ k j a b, a ∉ Lv k P → b ∉ Lv k P → Tr H (k+j) P ⟨σ, hσ⟩ a b = Tr H k P ⟨σ, hσ⟩ a b := by
    intro k j a b ha hb
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      have hs := Lv_anti P (Nat.le_add_right k j)
      exact Tr_step H (k+j) P _ (fun h => ha (hs h)) (fun h => hb (hs h))
  let R : Mo d → Mo d → G := fun a b =>
    if h : ∃ k, a ∉ Lv k P ∧ b ∉ Lv k P then Tr H (Nat.find h) P ⟨σ, hσ⟩ a b else stdM ι σ.1 σ.2 a b
  have hR : ∀ k a b, a ∉ Lv k P → b ∉ Lv k P → R a b = Tr H k P ⟨σ, hσ⟩ a b := by
    intro k a b ha hb
    have h : ∃ k, a ∉ Lv k P ∧ b ∉ Lv k P := ⟨k, ha, hb⟩
    have h1 := Nat.find_min' h ⟨ha, hb⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
    simp only [R]
    rw [dif_pos h, ← key (Nat.find h) j a b (Nat.find_spec h).1 (Nat.find_spec h).2, ← hj]
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    simp only [Zt, mem_compl_iff, mem_iInter, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    obtain ⟨φ, hφ⟩ := Tr_LS H k P ⟨σ, hσ⟩ x hk
    refine ⟨φ, ?_⟩
    filter_upwards [hφ, ev_mem (Lv_compact k P).isClosed.isOpen_compl hk] with q h1 h2
    rw [hR k _ _ h2.1 h2.2, h1]
  · intro a b hab
    by_cases h : ∃ k, a ∉ Lv k P ∧ b ∉ Lv k P
    · obtain ⟨k, h1, h2⟩ := h
      rw [hR k _ _ h1 h2, Tr_out H k P _ hab]
    · simp only [R]; rw [dif_neg h]

end treesys
end OMA.W

-- part 9
open Set Filter Topology

namespace OMA.W

section brouwer
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [SecondCountableTopology X]

theorem bsplit (hiso : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x) (U A : Set X) (hU : IsClopen U)
    (hA : IsClopen A) (hne : A.Nonempty) :
    ∃ V : Set X, IsClopen V ∧ (A ∩ V).Nonempty ∧ (A \ V).Nonempty ∧ (A ∩ U = ∅ ∨ A ⊆ U ∨ V = U) := by
  by_cases h1 : (A ∩ U).Nonempty
  · by_cases h2 : (A \ U).Nonempty
    · exact ⟨U, hU, h1, h2, Or.inr (Or.inr rfl)⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy, hxy⟩ := hiso x A (hA.isOpen.mem_nhds hx)
      obtain ⟨V, hV, hxV, hVs⟩ := compact_exists_isClopen_in_isOpen (isOpen_compl_singleton (x := y)) (show x ∈ ({y}ᶜ : Set X) from hxy.symm)
      refine ⟨V, hV, ⟨x, hx, hxV⟩, ⟨y, hy, fun h => hVs h rfl⟩, Or.inr (Or.inl ?_)⟩
      rw [not_nonempty_iff_eq_empty, diff_eq_empty] at h2; exact h2
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hxy⟩ := hiso x A (hA.isOpen.mem_nhds hx)
    obtain ⟨V, hV, hxV, hVs⟩ := compact_exists_isClopen_in_isOpen (isOpen_compl_singleton (x := y)) (show x ∈ ({y}ᶜ : Set X) from hxy.symm)
    exact ⟨V, hV, ⟨x, hx, hxV⟩, ⟨y, hy, fun h => hVs h rfl⟩, Or.inl (not_nonempty_iff_eq_empty.1 h1)⟩

theorem brouwer [Nonempty X] (hiso : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x) :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  classical
  haveI : Countable (TopologicalSpace.Clopens X) :=
    TopologicalSpace.Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨U, hU⟩ := exists_surjective_nat (TopologicalSpace.Clopens X)
  let 𝒜 := {A : Set X // IsClopen A ∧ A.Nonempty}
  have h1 := fun (n : ℕ) (A : 𝒜) => bsplit hiso (U n : Set X) A.1 (U n).isClopen A.2.1 A.2.2
  choose V hV1 hV2 hV3 hV4 using h1
  let st : ℕ → 𝒜 → Bool → 𝒜 := fun n A b => if b then ⟨A.1 ∩ V n A, A.2.1.inter (hV1 n A), hV2 n A⟩
    else ⟨A.1 \ V n A, A.2.1.diff (hV1 n A), hV3 n A⟩
  obtain ⟨C, hC0, hCs⟩ : ∃ C : (ℕ → Bool) → ℕ → 𝒜, (∀ f, C f 0 = ⟨univ, isClopen_univ, univ_nonempty⟩) ∧
      ∀ f n, C f (n+1) = st n (C f n) (f n) :=
    ⟨fun f n => Nat.rec ⟨univ, isClopen_univ, univ_nonempty⟩ (fun n A => st n A (f n)) n, fun _ => rfl, fun _ _ => rfl⟩
  have hst : ∀ n A b, (st n A b).1 ⊆ A.1 := by
    intro n A b
    cases b
    · exact diff_subset
    · exact inter_subset_left
  have hCsub : ∀ f n, (C f (n+1)).1 ⊆ (C f n).1 := fun f n => by rw [hCs]; exact hst n _ _
  have hne : ∀ f, (⋂ n, (C f n).1).Nonempty := fun f =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => hCsub f n)
      (fun n => (C f n).2.2) (C f 0).2.1.isClosed.isCompact (fun n => (C f n).2.1.isClosed)
  choose ψ hψ using hne
  have hmem : ∀ f n, ψ f ∈ (C f n).1 := fun f n => mem_iInter.1 (hψ f) n
  -- after step n the piece is on one side of U n
  have hside : ∀ f n, (C f (n+1)).1 ∩ (U n : Set X) = ∅ ∨ (C f (n+1)).1 ⊆ U n := by
    intro f n
    rcases hV4 n (C f n) with h | h | h
    · left; exact subset_empty_iff.1 (h ▸ inter_subset_inter_left _ (hCsub f n))
    · right; exact (hCsub f n).trans h
    · rw [hCs]
      cases f n
      · left
        show ((C f n).1 \ V n (C f n)) ∩ (U n : Set X) = ∅
        rw [h]; exact diff_inter_self
      · right
        show ((C f n).1 ∩ V n (C f n)) ⊆ (U n : Set X)
        rw [h]; exact inter_subset_right
  have hsep : ∀ f x, (∀ n, x ∈ (C f n).1) → x = ψ f := by
    intro f x hx
    by_contra hne
    obtain ⟨W, hW, hxW, hWs⟩ := compact_exists_isClopen_in_isOpen (isOpen_compl_singleton (x := ψ f)) (show x ∈ ({ψ f}ᶜ : Set X) from hne)
    obtain ⟨n, hn⟩ := hU ⟨W, hW⟩
    have hn' : (U n : Set X) = W := by rw [hn]; rfl
    rcases hside f n with h | h
    · have : x ∈ (C f (n+1)).1 ∩ (U n : Set X) := ⟨hx _, by rw [hn']; exact hxW⟩
      rw [h] at this; exact this
    · have := h (hmem f (n+1))
      rw [hn'] at this
      exact hWs this rfl
  have hagree : ∀ f f' n, (∀ i < n, f i = f' i) → C f n = C f' n := by
    intro f f' n
    induction n with
    | zero => intro _; rw [hC0, hC0]
    | succ n ih =>
      intro h
      rw [hCs, hCs, ih fun i hi => h i (by omega), h n (by omega)]
  have hcont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, tendsto_def]
    intro S hS
    obtain ⟨W, hWS, hWo, hfW⟩ := mem_nhds_iff.1 hS
    obtain ⟨W', hW', hxW', hWs'⟩ := compact_exists_isClopen_in_isOpen hWo hfW
    obtain ⟨n, hn⟩ := hU ⟨W', hW'⟩
    have hn' : (U n : Set X) = W' := by rw [hn]; rfl
    have hsub : (C f (n+1)).1 ⊆ W' := by
      rcases hside f n with h | h
      · have : ψ f ∈ (C f (n+1)).1 ∩ (U n : Set X) := ⟨hmem _ _, by rw [hn']; exact hxW'⟩
        rw [h] at this; exact this.elim
      · rwa [hn'] at h
    have ho : ∀ᶠ f' in 𝓝 f, ∀ i ∈ Finset.range (n+1), f' i = f i := by
      rw [Finset.eventually_all]
      intro i _
      have h1 : ∀ᶠ b in 𝓝 (f i), b = f i := by rw [nhds_discrete]; exact rfl
      exact (continuous_apply (A := fun _ : ℕ => Bool) i).continuousAt.eventually h1
    filter_upwards [ho] with f' hf'
    refine hWS (hWs' (hsub ?_))
    rw [← hagree f' f (n+1) fun i hi => hf' i (Finset.mem_range.2 hi)]
    exact hmem _ _
  have hinj : Function.Injective ψ := by
    intro f f' h
    by_contra hne
    have hex : ∃ n, f n ≠ f' n := Function.ne_iff.1 hne
    have h1 := Nat.find_spec hex
    have h2 := hagree f f' (Nat.find hex) fun i hi => not_not.1 (Nat.find_min hex hi)
    have m1 := hmem f (Nat.find hex + 1)
    have m2 := hmem f' (Nat.find hex + 1)
    rw [← h] at m2
    rw [hCs] at m1 m2
    rw [← h2] at m2
    rcases h3 : f (Nat.find hex) with _ | _ <;> rcases h4 : f' (Nat.find hex) with _ | _ <;> rw [h3] at m1 <;> rw [h4] at m2
    · exact h1 (h3.trans h4.symm)
    · exact m1.2 m2.2
    · exact m2.2 m1.2
    · exact h1 (h3.trans h4.symm)
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨D, hD0, hDs⟩ : ∃ D : ℕ → 𝒜, D 0 = ⟨univ, isClopen_univ, univ_nonempty⟩ ∧
        ∀ n, D (n+1) = st n (D n) (decide (x ∈ V n (D n))) :=
      ⟨fun n => Nat.rec ⟨univ, isClopen_univ, univ_nonempty⟩ (fun n A => st n A (decide (x ∈ V n A))) n, rfl, fun _ => rfl⟩
    have hxD : ∀ n, x ∈ (D n).1 := by
      intro n
      induction n with
      | zero => rw [hD0]; exact mem_univ x
      | succ n ih =>
        rw [hDs]
        by_cases h : x ∈ V n (D n)
        · rw [decide_eq_true h]; exact ⟨ih, h⟩
        · rw [decide_eq_false h]; exact ⟨ih, h⟩
    have hCD : ∀ n, C (fun n => decide (x ∈ V n (D n))) n = D n := by
      intro n
      induction n with
      | zero => rw [hC0, hD0]
      | succ n ih => rw [hCs, hDs, ih]
    exact ⟨_, (hsep (fun n => decide (x ∈ V n (D n))) x fun n => by rw [hCD]; exact hxD n).symm⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hinj, hsurj⟩) hcont).symm⟩

end brouwer

section CS
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

def CS (Z : Set Y) : Prop := IsCompact Z ∧ IsTotallyDisconnected Z ∧ Preperfect Z ∧ Z.Nonempty

theorem CS.cantor [SecondCountableTopology Y] {Z : Set Y} (h : CS Z) : Nonempty (Z ≃ₜ cantorSet) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  haveI := isCompact_iff_compactSpace.1 h1
  haveI := totallyDisconnectedSpace_subtype_iff.2 h2
  haveI := h4.to_subtype
  have : ∀ x : Z, ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x := by
    intro x U hU
    obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    obtain ⟨y, hy, hyx⟩ := (accPt_iff_nhds.1 (h3 x x.2)) V hV
    exact ⟨⟨y, hy.2⟩, hVU hy.1, fun h => hyx (congrArg Subtype.val h)⟩
  obtain ⟨φ⟩ := brouwer this
  exact ⟨φ.trans cantorSetHomeomorphNatToBool.symm⟩

theorem td_union {A B : Set Y} (hA : IsCompact A) (hB : IsCompact B) (hA' : IsTotallyDisconnected A)
    (hB' : IsTotallyDisconnected B) : IsTotallyDisconnected (A ∪ B) := by
  intro S hS hSc
  by_cases h : S ⊆ A
  · exact hA' S h hSc
  · obtain ⟨x, hxS, hxA⟩ := not_subset.1 h
    have hxB : x ∈ B := (hS hxS).resolve_left hxA
    haveI := isCompact_iff_compactSpace.1 hB
    haveI := totallyDisconnectedSpace_subtype_iff.2 hB'
    obtain ⟨V, hV, hxV, hVs⟩ := compact_exists_isClopen_in_isOpen (X := B)
      (hA.isClosed.isOpen_compl.preimage continuous_subtype_val) (show (⟨x, hxB⟩ : B) ∈ _ from hxA)
    have c1 : IsClosed (Subtype.val '' V) := (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
    have c2 : IsClosed (Subtype.val '' Vᶜ ∪ A) :=
      (hV.compl.isClosed.isCompact.image continuous_subtype_val).isClosed.union hA.isClosed
    have hdis : (Subtype.val '' V) ∩ (Subtype.val '' Vᶜ ∪ A) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨y, hy, rfl⟩ (⟨z, hz, h⟩ | h)
      · exact hz (Subtype.ext h ▸ hy)
      · exact hVs hy h
    have hcov : S ⊆ (Subtype.val '' V) ∪ (Subtype.val '' Vᶜ ∪ A) := by
      intro y hy
      rcases hS hy with h | h
      · exact Or.inr (Or.inr h)
      · by_cases hy' : (⟨y, h⟩ : B) ∈ V
        · exact Or.inl ⟨_, hy', rfl⟩
        · exact Or.inr (Or.inl ⟨_, hy', rfl⟩)
    have h2 : S ⊆ B := by
      by_contra hcon
      obtain ⟨y, hyS, hyB⟩ := not_subset.1 hcon
      have h3 := isPreconnected_closed_iff.1 hSc _ _ c1 c2 hcov ⟨x, hxS, ⟨⟨x, hxB⟩, hxV, rfl⟩⟩
        ⟨y, hyS, Or.inr ((hS hyS).resolve_right hyB)⟩
      rw [hdis, inter_empty] at h3
      exact not_nonempty_empty h3
    exact hB' S h2 hSc

theorem CS.union {A B : Set Y} (hA : CS A) (hB : CS B) : CS (A ∪ B) := by
  refine ⟨hA.1.union hB.1, td_union hA.1 hB.1 hA.2.1 hB.2.1, ?_, hA.2.2.2.inl⟩
  rintro x (hx | hx)
  · exact (hA.2.2.1 x hx).mono (principal_mono.2 subset_union_left)
  · exact (hB.2.2.1 x hx).mono (principal_mono.2 subset_union_right)

theorem CS.biUnion {α : Type*} {s : Finset α} (hs : s.Nonempty) {A : α → Set Y} (h : ∀ a ∈ s, CS (A a)) :
    CS (⋃ a ∈ s, A a) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha hs ih =>
    have : (⋃ b ∈ Finset.cons a s ha, A b) = A a ∪ ⋃ b ∈ s, A b := by
      ext x; simp
    rw [this]
    exact (h a (by simp)).union (ih fun b hb => h b (by simp [hb]))

theorem CS.iUnion {α : Type*} [Fintype α] [Nonempty α] {A : α → Set Y} (h : ∀ a, CS (A a)) :
    CS (⋃ a, A a) := by
  have := CS.biUnion (s := Finset.univ) Finset.univ_nonempty (A := A) fun a _ => h a
  simpa using this

theorem CS.image {A : Type*} [TopologicalSpace A] [T2Space A] {Z : Set A} (h : CS Z) {f : A → Y}
    (hf : ∀ x ∈ Z, ContinuousAt f x) (hi : InjOn f Z) : CS (f '' Z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : ContinuousOn f Z := fun x hx => (hf x hx).continuousWithinAt
  refine ⟨h1.image_of_continuousOn hc, ?_, ?_, h4.image f⟩
  · haveI := isCompact_iff_compactSpace.1 h1
    haveI := totallyDisconnectedSpace_subtype_iff.2 h2
    have he : IsClosedEmbedding (Z.restrict f) :=
      (continuousOn_iff_continuous_restrict.1 hc).isClosedEmbedding hi.injective
    have : f '' Z = Z.restrict f '' univ := by
      ext y; simp [Set.restrict]
    rw [this, he.isEmbedding.isTotallyDisconnected_image]
    exact isTotallyDisconnected_of_totallyDisconnectedSpace _
  · rintro _ ⟨x, hx, rfl⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨y, ⟨hy, hyZ⟩, hyx⟩ := (accPt_iff_nhds.1 (h3 x hx)) _ (hf x hx hU)
    exact ⟨f y, ⟨hy, y, hyZ, rfl⟩, fun h => hyx (hi hyZ hx h)⟩

theorem Zt_CS {M d : ℕ} {F : Fam M} {B : Set T4} (hM : 2 ≤ M) {P : ℕ → Prm F B d} (hP : Contr P) :
    CS (Zt P) := ⟨Zt_compact P, Zt_td hP, Zt_perf hM hP, Zt_nonempty P⟩

theorem Zt_CS' {M d : ℕ} {F : Fam M} {B : Set T4} (hM : 2 ≤ M) {P : ℕ → Prm F B d} (hP : Contr P)
    {f : Mo d → Y} (hf : OpEmb f (tb d 2)) : CS (f '' Zt P) :=
  (Zt_CS hM hP).image (fun x hx => hf.2.1 x (tc12 (Zt_sub _ hx)))
    (hf.2.2.1.mono fun x hx => tc12 (Zt_sub _ hx))

end CS
end OMA.W

-- part 10
open Set Filter Topology

namespace OMA.W

/-! ### the iterated torus embedding -/

/-- one step: polar coordinates in the first coordinate -/
noncomputable def pst {m : ℕ} (c : ℝ) (x : T4) (y : Fin (m+1) → ℝ) : Fin (m+2) → ℝ :=
  Fin.cons ((y 0 + c) * Cc x) (Fin.cons ((y 0 + c) * Ss x) (Fin.tail y))

noncomputable def ipst {m : ℕ} (c : ℝ) (x : Fin (m+2) → ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (|x 0| + |x 1| - c) (Fin.tail (Fin.tail x))

theorem pst_0 {m : ℕ} (c : ℝ) (x : T4) (y : Fin (m+1) → ℝ) : pst c x y 0 = (y 0 + c) * Cc x := rfl
theorem pst_1 {m : ℕ} (c : ℝ) (x : T4) (y : Fin (m+1) → ℝ) : pst c x y 1 = (y 0 + c) * Ss x := rfl

theorem ipst_pst {m : ℕ} {c : ℝ} (x : T4) {y : Fin (m+1) → ℝ} (h : 0 < y 0 + c) :
    ipst c (pst c x y) = y ∧ ang (pst c x y 0) (pst c x y 1) = x := by
  constructor
  · unfold ipst
    rw [pst_0, pst_1, polar_abs h.le]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [pst, Fin.tail]
  · rw [pst_0, pst_1]; exact ang_polar h x

theorem pst_ipst {m : ℕ} {c : ℝ} {x : Fin (m+2) → ℝ} (h : 0 < |x 0| + |x 1|) :
    pst c (ang (x 0) (x 1)) (ipst c x) = x := by
  have h1 := ang_spec h
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · show (|x 0| + |x 1| - c + c) * _ = _
    rw [sub_add_cancel]; exact h1.1
  · refine Fin.cases ?_ (fun j => ?_) j
    · show (|x 0| + |x 1| - c + c) * _ = _
      rw [sub_add_cancel]; exact h1.2
    · simp [pst, ipst, Fin.tail]

theorem ipst_cont {m : ℕ} (c : ℝ) : Continuous (ipst (m := m) c) := by
  unfold ipst
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ, Fin.tail]; fun_prop

theorem pst_cont {m : ℕ} (c : ℝ) : Continuous fun p : T4 × (Fin (m+1) → ℝ) => pst c p.1 p.2 := by
  unfold pst
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; fun_prop [Cc, Ss]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_succ, Fin.cons_zero]; fun_prop [Cc, Ss]
    · simp only [Fin.cons_succ, Fin.tail]; fun_prop

noncomputable def Ph (R : ℝ) : (d : ℕ) → Mo d → (Fin (d+2) → ℝ)
  | 0, z => Fin.cons z.2.1 (Fin.cons z.2.2 Fin.elim0)
  | d+1, z => pst (R * 2^d) (z.1 0) (Ph R d (Fin.tail z.1, z.2))

noncomputable def qq (R : ℝ) : (d : ℕ) → (Fin (d+2) → ℝ) → ℝ × ℝ
  | 0, x => (x 0, x 1)
  | d+1, x => qq R d (ipst (R * 2^d) x)

noncomputable def aa (R : ℝ) : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin d → T4)
  | 0, _ => Fin.elim0
  | d+1, x => Fin.cons (ang (x 0) (x 1)) (aa R d (ipst (R * 2^d) x))

theorem Ph_cont (R : ℝ) (d : ℕ) : Continuous (Ph R d) := by
  induction d with
  | zero =>
    show Continuous fun z : Mo 0 => (Fin.cons z.2.1 (Fin.cons z.2.2 Fin.elim0) : Fin 2 → ℝ)
    refine continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]; fun_prop
    · refine Fin.cases ?_ (fun j => j.elim0) j
      simp only [Fin.cons_succ, Fin.cons_zero]; fun_prop
  | succ d ih =>
    have h1 : Continuous fun z : Mo (d+1) => ((Fin.tail z.1, z.2) : Mo d) := by
      refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_snd
      simp only [Fin.tail]; fun_prop
    exact (pst_cont _).comp (Continuous.prodMk (by fun_prop : Continuous fun z : Mo (d+1) => z.1 0) (ih.comp h1))

theorem qq_cont (R : ℝ) (d : ℕ) : Continuous (qq R d) := by
  induction d with
  | zero => show Continuous fun x : Fin 2 → ℝ => (x 0, x 1); fun_prop
  | succ d ih => exact ih.comp (ipst_cont _)

theorem Ph_0_bd {R : ℝ} (hR : 0 < R) (d : ℕ) {z : Mo d} (hz : ‖z.2‖ < R) : |Ph R d z 0| < R * 2^d := by
  induction d with
  | zero =>
    have := (norm_lt_iff'.1 hz).1
    simpa [Ph] using this
  | succ d ih =>
    have h1 := abs_lt.1 (ih (z := (Fin.tail z.1, z.2)) hz)
    show |(Ph R d (Fin.tail z.1, z.2) 0 + R * 2^d) * Cc (z.1 0)| < _
    rw [abs_mul, abs_of_pos (by linarith)]
    calc _ ≤ (Ph R d (Fin.tail z.1, z.2) 0 + R * 2^d) * 1 :=
          mul_le_mul_of_nonneg_left (abs_Cc_le _) (by linarith)
      _ < R * 2^(d+1) := by rw [pow_succ]; linarith

theorem Ph_pos {R : ℝ} (hR : 0 < R) (d : ℕ) {z : Mo d} (hz : ‖z.2‖ < R) : 0 < Ph R d z 0 + R * 2^d := by
  have := abs_lt.1 (Ph_0_bd hR d hz); linarith

theorem qq_Ph {R : ℝ} (hR : 0 < R) (d : ℕ) {z : Mo d} (hz : ‖z.2‖ < R) :
    qq R d (Ph R d z) = z.2 ∧ aa R d (Ph R d z) = z.1 := by
  induction d with
  | zero => exact ⟨by simp [qq, Ph], funext fun j => j.elim0⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih (z := (Fin.tail z.1, z.2)) hz
    obtain ⟨h3, h4⟩ := ipst_pst (z.1 0) (Ph_pos hR d (z := (Fin.tail z.1, z.2)) hz)
    constructor
    · show qq R d (ipst _ (pst _ _ _)) = _
      rw [h3, h1]
    · show (Fin.cons (ang (pst (R*2^d) (z.1 0) (Ph R d (Fin.tail z.1, z.2)) 0) (pst (R*2^d) (z.1 0) (Ph R d (Fin.tail z.1, z.2)) 1))
        (aa R d (ipst (R*2^d) (pst (R*2^d) (z.1 0) (Ph R d (Fin.tail z.1, z.2))))) : Fin (d+1) → T4) = z.1
      rw [h3, h4, h2]
      exact Fin.cons_self_tail z.1

theorem Ph_qq {R : ℝ} (hR : 0 < R) (d : ℕ) {x : Fin (d+2) → ℝ} (hx : ‖qq R d x‖ < R) :
    Ph R d (aa R d x, qq R d x) = x := by
  induction d with
  | zero =>
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Ph, qq]
    · refine Fin.cases ?_ (fun j => j.elim0) j
      simp [Ph, qq]
  | succ d ih =>
    have h1 := ih (x := ipst (R * 2^d) x) hx
    have h2 : 0 < |x 0| + |x 1| := by
      have := Ph_pos hR d (z := (aa R d (ipst (R*2^d) x), qq R d (ipst (R*2^d) x))) hx
      rw [h1] at this
      have h3 : ipst (R*2^d) x 0 = |x 0| + |x 1| - R*2^d := rfl
      rw [h3] at this; linarith
    show pst _ (ang (x 0) (x 1)) (Ph R d (aa R d (ipst (R*2^d) x), qq R d (ipst (R*2^d) x))) = x
    rw [h1, pst_ipst h2]

theorem aa_cont {R : ℝ} (hR : 0 < R) (d : ℕ) {x : Fin (d+2) → ℝ} (hx : ‖qq R d x‖ < R) :
    ContinuousAt (aa R d) x := by
  induction d with
  | zero => exact continuousAt_const
  | succ d ih =>
    have h1 := Ph_qq hR d (x := ipst (R * 2^d) x) hx
    have h2 : 0 < |x 0| + |x 1| := by
      have := Ph_pos hR d (z := (aa R d (ipst (R*2^d) x), qq R d (ipst (R*2^d) x))) hx
      rw [h1] at this
      have h3 : ipst (R*2^d) x 0 = |x 0| + |x 1| - R*2^d := rfl
      rw [h3] at this; linarith
    have h3 : ContinuousAt (fun x : Fin (d+3) → ℝ => aa R d (ipst (R * 2^d) x)) x :=
      ContinuousAt.comp (g := aa R d) (ih hx) (ipst_cont _).continuousAt
    have h4 : ContinuousAt (fun x : Fin (d+3) → ℝ => ang (x 0) (x 1)) x :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => ang p.1 p.2) (f := fun x : Fin (d+3) → ℝ => (x 0, x 1))
        (ang_cont h2) (by fun_prop)
    show ContinuousAt (fun x : Fin (d+3) → ℝ => (Fin.cons (ang (x 0) (x 1)) (aa R d (ipst (R * 2^d) x)) : Fin (d+1) → T4)) x
    rw [continuousAt_pi]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h4
    · simpa using (continuousAt_pi.1 h3 j)

theorem Ph_opEmb {R : ℝ} (hR : 0 < R) (d : ℕ) : OpEmb (Ph R d) (tb d R) := by
  refine OpEmb.of_inv (isOpen_tb d R) (fun x => (aa R d x, qq R d x)) fun z hz => ?_
  have h1 := qq_Ph hR d (z := z) hz
  have h2 : ‖qq R d (Ph R d z)‖ < R := by rw [h1.1]; exact hz
  refine ⟨(Ph_cont R d).continuousAt, (aa_cont hR d h2).prodMk (qq_cont R d).continuousAt,
    Prod.ext h1.2 h1.1, ?_⟩
  filter_upwards [(isOpen_lt (by have := qq_cont R d; fun_prop) continuous_const :
    IsOpen {x : Fin (d+2) → ℝ | ‖qq R d x‖ < R}).mem_nhds h2] with y hy
  exact Ph_qq hR d hy

/-- the first normal coordinate grows -/
theorem qq_bd {R : ℝ} (hR : 0 < R) (d : ℕ) {x : Fin (d+2) → ℝ} {B : ℝ} (hB : 0 ≤ B) (h1 : (qq R d x).1 ≤ B)
    (h2 : |(qq R d x).2| ≤ B) (h0 : -(R * 2^d) ≤ x 0) : ‖x‖ ≤ B + R * 2^(d+1) := by
  induction d with
  | zero =>
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    simp only [qq] at h1 h2
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> norm_num at h0 ⊢ <;> linarith
    · refine Fin.cases ?_ (fun j => j.elim0) j
      have := abs_le.1 h2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> norm_num at * <;> linarith
  | succ d ih =>
    have h3 : ipst (R*2^d) x 0 = |x 0| + |x 1| - R*2^d := rfl
    have h4 := ih (x := ipst (R*2^d) x) h1 h2 (by rw [h3]; have := abs_nonneg (x 0); have := abs_nonneg (x 1); linarith)
    rw [pi_norm_le_iff_of_nonneg (by positivity)] at h4 ⊢
    have h5 := h4 0
    rw [h3, Real.norm_eq_abs, abs_le] at h5
    have e : R * 2^(d+1+1) = 2 * (R * 2^(d+1)) := by ring
    have e' : R * 2^(d+1) = 2 * (R * 2^d) := by ring
    have hp : 0 < R * 2^d := by positivity
    have := abs_nonneg (x 0); have := abs_nonneg (x 1)
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Real.norm_eq_abs]; linarith
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Real.norm_eq_abs]
        show |x 1| ≤ _
        linarith
      · have := h4 j.succ
        have e2 : ipst (R*2^d) x j.succ = x j.succ.succ := rfl
        rw [e2] at this; linarith

theorem qq_last (R : ℝ) (d : ℕ) (x : Fin (d+2) → ℝ) : (qq R d x).2 = x (Fin.last (d+1)) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [qq, ih]; rfl

/-- reflection of the first coordinate -/
def rfx {n : ℕ} (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := Fin.cons (-x 0) (Fin.tail x)

theorem rfx_Ph (R : ℝ) (d : ℕ) (z : Mo (d+1)) :
    rfx (Ph R (d+1) z) = Ph R (d+1) (Function.update z.1 0 (((2:ℝ):T4) - z.1 0), z.2) := by
  have h1 : Fin.tail (Function.update z.1 0 (((2:ℝ):T4) - z.1 0)) = Fin.tail z.1 := by
    funext j; simp [Fin.tail]
  simp only [Ph, h1, Function.update_self]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [rfx, Fin.cons_zero, pst_0, (Cc_neg_two _).1]; ring
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [rfx, pst, Fin.tail, (Cc_neg_two _).2]
    · simp [rfx, pst, Fin.tail]

theorem qq_rfx (R : ℝ) (d : ℕ) (x : Fin (d+3) → ℝ) : qq R (d+1) (rfx x) = qq R (d+1) x := by
  simp only [qq]; congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · show |(-x 0)| + |x 1| - _ = |x 0| + |x 1| - _
    rw [abs_neg]
  · rfl

end OMA.W

-- part 11
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999

section hol
variable {G : Type*} [Group G]

theorem hol_jump {Λ : ℝ → G} {A l : G} {x0 : ℝ} (hper : ∀ s, Λ (s+4) = A * Λ s)
    (hloc : ∀ s ∈ Ioo x0 (x0+4), ∀ᶠ s' in 𝓝 s, Λ s' = Λ s)
    (hj : ∀ᶠ q : ℝ × ℝ in 𝓝 (x0, x0), q.1 < x0 → x0 < q.2 → (Λ q.1)⁻¹ * Λ q.2 = l) :
    A = Λ (x0+2) * l * (Λ (x0+2))⁻¹ := by
  have hc : ∀ s ∈ Ioo x0 (x0+4), Λ s = Λ (x0+2) := fun s hs =>
    eq_of_preconn isPreconnected_Ioo hloc (x := x0+2) ⟨by linarith, by linarith⟩ hs
  obtain ⟨V, hV, h⟩ := (diag_iff (P := fun a b : ℝ => a < x0 → x0 < b → (Λ a)⁻¹ * Λ b = l)).1 hj
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  let e := min (ε/2) 1
  have he : 0 < e := lt_min (by linarith) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have he2 : e ≤ ε/2 := min_le_left _ _
  have h1 := h (x0-e) (hεV (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    (x0+e) (hεV (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) (by linarith) (by linarith)
  have h2 := hper (x0 - e)
  rw [hc (x0+e) ⟨by linarith, by linarith⟩] at h1
  rw [hc (x0-e+4) ⟨by linarith, by linarith⟩] at h2
  have h3 : Λ (x0-e) = A⁻¹ * Λ (x0+2) := by rw [h2]; group
  rw [← h1, h3]; group

theorem coe_sub4 (r : ℝ) : ((r - 4 : ℝ) : T4) = r := by
  have := coe_add4 (r-4); rw [sub_add_cancel] at this; exact this.symm

theorem coe_ne_zero {s : ℝ} (hs : s ∈ Ioo (0:ℝ) (0+4)) : ((s:ℝ):T4) ≠ 0 := by
  intro h
  rcases le_total s 2 with h1 | h1
  · have := norm_coe (r := s) (abs_le.2 ⟨by linarith [hs.1], h1⟩)
    rw [h, norm_zero] at this
    have := hs.1; rw [abs_of_pos this] at *; linarith
  · have h2 : (((s-4 : ℝ)):T4) = 0 := by rw [coe_sub4]; exact h
    have := norm_coe (r := s-4) (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)
    rw [h2, norm_zero] at this
    have h3 := hs.2; rw [abs_of_neg (by linarith)] at this; linarith

theorem hol_lam {Λ : ℝ → G} {A l : G} (hper : ∀ s, Λ (s+4) = A * Λ s)
    (h : LE (cob Λ) (pb (fun s : ℝ => (s : T4)) (lam l)) univ) : A = Λ (0+2) * l * (Λ (0+2))⁻¹ := by
  refine hol_jump hper ?_ ?_
  · intro s hs
    have h1 := (tendsto_diag (f := fun s : ℝ => (s:T4)) (y := s) (by fun_prop)).eventually (lam_near l (coe_ne_zero hs))
    obtain ⟨V, hV, h2⟩ := (diag_iff (P := fun a b : ℝ => (Λ a)⁻¹ * Λ b = 1)).1
      (by filter_upwards [h s trivial, h1] with q h2 h3; exact h2.trans h3)
    filter_upwards [hV] with s' hs'
    have := h2 s (mem_of_mem_nhds hV) s' hs'
    exact (inv_mul_eq_one.1 this).symm
  · have h1 := (tendsto_diag (f := fun s : ℝ => (s:T4)) (y := 0) (by fun_prop)).eventually (lam_at0 l)
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), q.1 ∈ Ioo (-1:ℝ) 1 ∧ q.2 ∈ Ioo (-1:ℝ) 1 :=
      ev_mem isOpen_Ioo (by constructor <;> norm_num)
    filter_upwards [h 0 trivial, h1, h2] with q h3 h4 h5 h6 h7
    have h8 : Ss ((q.1:ℝ):T4) = q.1 := by
      rw [Ss_coe h5.1.1.le (by linarith [h5.1.2]), abs_of_neg (by linarith [h5.1.2])]; ring
    have h9 : Ss ((q.2:ℝ):T4) = q.2 := by
      rw [Ss_coe h5.2.1.le (by linarith [h5.2.2]), abs_of_neg (by linarith [h5.2.2])]; ring
    have h10 : (Λ q.1)⁻¹ * Λ q.2 = lam l (q.1:T4) (q.2:T4) := h3
    rw [h10, h4, h8, h9]
    simp [jmp, h7, not_lt.2 h6.le]

noncomputable def lp (r : ℝ) (x : T4) : ℝ × ℝ := (r * Cc x, r * Ss x)

theorem lp_cont (r : ℝ) : Continuous (lp r) := by unfold lp; fun_prop [Cc, Ss]

theorem hol_mer {Λ : ℝ → G} {A p : G} {r : ℝ} (hr : 0 < r) (hper : ∀ s, Λ (s+4) = A * Λ s)
    (h : LE (cob Λ) (pb (fun s : ℝ => lp r (s : T4)) (mer p)) univ) : A = Λ (2+2) * p⁻¹ * (Λ (2+2))⁻¹ := by
  have hct : Continuous fun s : ℝ => lp r (s : T4) := (lp_cont r).comp (by fun_prop)
  refine hol_jump hper ?_ ?_
  · intro s hs
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, s), mer p (lp r q.1) (lp r q.2) = 1 := by
      have hc1 : Continuous fun s : ℝ => r * Ss (s:T4) := by fun_prop [Cc, Ss]
      have hc2 : Continuous fun s : ℝ => r * Cc (s:T4) := by fun_prop [Cc, Ss]
      by_cases h0 : Ss (s:T4) = 0
      · have h2 : Cc (s:T4) = 1 := by
          have h3 : Ss (((s-4:ℝ)):T4) = 0 := by rw [coe_sub4]; exact h0
          have h4 : Cc (((s-4:ℝ)):T4) = Cc (s:T4) := by rw [coe_sub4]
          rcases le_total s 3 with h5 | h5
          · rw [Ss_coe' (by linarith [hs.1]) (by linarith)] at h3; linarith [hs.1]
          · rcases le_total s 5 with h6 | h6
            · rw [Ss_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)] at h3
              rw [← h4, Cc_coe (by linarith) (by linarith)]
              have : s - 4 = 0 := by linarith
              rw [this]; simp
            · rw [Ss_coe (by linarith) (by linarith [hs.2]), abs_of_nonneg (by linarith)] at h3
              linarith [hs.2]
        have h3 : ∀ᶠ s' : ℝ in 𝓝 s, 0 < r * Cc (s':T4) :=
          hc2.continuousAt.eventually (lt_mem_nhds (show 0 < r * Cc (s:T4) by rw [h2]; linarith))
        filter_upwards [dup h3] with q hq
        have : ¬ (lp r (q.2:T4)).1 < 0 := not_lt.2 hq.2.le
        simp [mer, this]
      · have := sgn_ev (f := fun s : ℝ => r * Ss (s:T4)) (x := s) hc1.continuousAt (mul_ne_zero hr.ne' h0)
        filter_upwards [dup this] with q hq
        have : decide (0 < (lp r (q.1:T4)).2) = decide (0 < (lp r (q.2:T4)).2) := hq.1.trans hq.2.symm
        rw [mer, this, jmp_self]
    obtain ⟨V, hV, h2⟩ := (diag_iff (P := fun a b : ℝ => (Λ a)⁻¹ * Λ b = 1)).1
      (by filter_upwards [h s trivial, h1] with q h2 h3; exact h2.trans h3)
    filter_upwards [hV] with s' hs'
    have := h2 s (mem_of_mem_nhds hV) s' hs'
    exact (inv_mul_eq_one.1 this).symm
  · have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (2,2), q.1 ∈ Ioo (3/2:ℝ) (5/2) ∧ q.2 ∈ Ioo (3/2:ℝ) (5/2) :=
      ev_mem isOpen_Ioo (by constructor <;> norm_num)
    filter_upwards [h 2 trivial, h2] with q h3 h5 h6 h7
    have h8 : Ss ((q.1:ℝ):T4) = 2 - q.1 := by
      rw [Ss_coe (by linarith [h5.1.1]) (by linarith [h5.1.2]), abs_of_nonneg (by linarith [h5.1.1])]; ring
    have h9 : Ss ((q.2:ℝ):T4) = 2 - q.2 := by
      rw [Ss_coe (by linarith [h5.2.1]) (by linarith [h5.2.2]), abs_of_nonneg (by linarith [h5.2.1])]; ring
    have h11 : Cc ((q.2:ℝ):T4) = q.2 - 3 := by
      have : ((q.2:ℝ):T4) = ((q.2 - 4 : ℝ) : T4) := (coe_sub4 _).symm
      rw [this, Cc_coe (by linarith) (by linarith [h5.2.2]), abs_of_neg (by linarith [h5.2.2])]; ring
    have h10 : (Λ q.1)⁻¹ * Λ q.2 = mer p (lp r (q.1:T4)) (lp r (q.2:T4)) := h3
    have a1 : 0 < r * (2 - q.1) := mul_pos hr (by linarith)
    have a2 : ¬ 0 < r * (2 - q.2) := by
      rw [not_lt]; exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
    have a3 : r * (q.2 - 3) < 0 := mul_neg_of_pos_of_neg hr (by linarith [h5.2.2])
    rw [h10]
    simp [mer, jmp, lp, h8, h9, h11, a1, a2, a3]

theorem mer_nontriv {p : G} (hp : p ≠ 1) {r : ℝ} (hr : 0 < r) : ¬ Triv (pb (lp r) (mer p)) univ := by
  rintro ⟨φ, hφ⟩
  have h1 : LE (cob fun s : ℝ => φ (s:T4)) (pb (fun s : ℝ => lp r (s : T4)) (mer p)) univ :=
    (hφ.symm.pb (f := fun s : ℝ => (s:T4)) (W := univ) (fun _ _ => by fun_prop) (fun _ _ => trivial))
  have h2 := hol_mer (A := 1) hr (fun s => by rw [coe_add4, one_mul]) h1
  apply hp
  have h3 : φ ((2+2:ℝ):T4) * p⁻¹ = φ ((2+2:ℝ):T4) := by
    rw [eq_mul_inv_iff_mul_eq, one_mul] at h2; exact h2.symm
  exact inv_eq_one.1 (mul_eq_left.1 h3)

end hol

section wild
variable {G : Type*} [Group G]

theorem preconn_out {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {x : Fin n → ℝ | r < ‖x‖} := by
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have h1 : IsPreconnected (Metric.sphere (0 : Fin n → ℝ) 1) := isPreconnected_sphere hrank 0 1
  have h2 := (isPreconnected_Ioi (a := r)).prod h1
  have h3 := h2.image (fun q : ℝ × (Fin n → ℝ) => q.1 • q.2) (by fun_prop)
  convert h3 using 1
  ext x
  constructor
  · intro hx
    have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hr hx
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
    · simp [norm_smul, hx0.ne']
    · simp [smul_smul, hx0.ne']
  · rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
    have ha' : r < a := ha
    have : ‖y‖ = 1 := by simpa using hy
    show r < ‖a • y‖
    rw [norm_smul, this, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact ha'

theorem inf_nhds {n : ℕ} (r : ℝ) : ({x : OnePoint (Fin n → ℝ) | ∀ y : Fin n → ℝ, x = (y : OnePoint (Fin n → ℝ)) → r < ‖y‖}) ∈ 𝓝 (OnePoint.infty : OnePoint (Fin n → ℝ))
    ∧ IsOpen {x : OnePoint (Fin n → ℝ) | ∀ y : Fin n → ℝ, x = (y : OnePoint (Fin n → ℝ)) → r < ‖y‖} := by
  have h : {x : OnePoint (Fin n → ℝ) | ∀ y : Fin n → ℝ, x = (y : OnePoint (Fin n → ℝ)) → r < ‖y‖} =
      ((fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) '' (Metric.closedBall 0 r))ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, not_exists, not_and, mem_closedBall_zero_iff]
    constructor
    · intro h y hy he; exact absurd (h y he.symm) (not_lt.2 hy)
    · intro h y he; by_contra hc; exact h y (not_lt.1 hc) he.symm
  have ho : IsOpen (((fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) '' (Metric.closedBall 0 r))ᶜ) :=
    ((isCompact_closedBall (0 : Fin n → ℝ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  rw [h]
  exact ⟨ho.mem_nhds (by simp), ho⟩

theorem coe_opEmb {n : ℕ} : OpEmb (fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) univ := by
  refine ⟨isOpen_univ, fun x _ => OnePoint.continuous_coe.continuousAt, OnePoint.coe_injective.injOn, fun x _ => ?_⟩
  rw [OnePoint.isOpenEmbedding_coe.map_nhds_eq]

/-- push forward of triviality along an open embedding -/
theorem triv_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {t : Y → Y → G} {f : X → Y} {U : Set X}
    (hf : OpEmb f U) (h : Triv (pb f t) U) : Triv t (f '' U) := by
  classical
  obtain ⟨φ, hφ⟩ := h
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => 1, ?_⟩
    rintro _ ⟨x, _, _⟩; exact (hX.false x).elim
  have hinv := hf.2.2.1.leftInvOn_invFunOn
  refine ⟨fun y => φ (Function.invFunOn f U y), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hf.map_diag hx, eventually_map]
  filter_upwards [hφ x hx, ev_mem hf.1 hx] with q h1 h2
  rw [cob, hinv h2.1, hinv h2.2]; exact h1

theorem triv_std {n : ℕ} (hn : 3 ≤ n) {T : SphereModel n → SphereModel n → G}
    (h : LS T (standardCantor n)ᶜ) : Triv T (standardCantor n)ᶜ := by
  have hcpt : IsCompact ((fun (s : ℝ) (i : Fin n) => if i.val = 0 then s else 0) '' cantorSet) :=
    isCompact_cantorSet.image (continuous_pi fun i => by split_ifs <;> fun_prop)
  set S0 := ((fun (s : ℝ) (i : Fin n) => if i.val = 0 then s else 0) '' cantorSet) with hS0
  have hstd : standardCantor n = (fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) '' S0 := by
    rw [hS0, image_image]; rfl
  have h1 : Triv (pb (fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) T) S0ᶜ := by
    refine triv_compl_axis hn isCompact_cantorSet (h.pb (fun y _ => OnePoint.continuous_coe.continuousAt) ?_)
    intro y hy hc
    rw [hstd] at hc
    obtain ⟨y', hy', he⟩ := hc
    exact hy (OnePoint.coe_injective he ▸ hy')
  have h2 := triv_push (coe_opEmb.mono hcpt.isClosed.isOpen_compl (subset_univ _)) h1
  have hinf : (OnePoint.infty : SphereModel n) ∈ (standardCantor n)ᶜ := by rw [hstd]; simp
  obtain ⟨ψ, hψ⟩ := h _ hinf
  obtain ⟨V, hV, hVψ⟩ := (diag_iff (P := fun a b => T a b = (ψ a)⁻¹ * ψ b)).1 hψ
  obtain ⟨r, hr⟩ := hcpt.isBounded.exists_norm_le
  -- a ball around infinity inside V
  obtain ⟨r', hr'0, hr'1, hr'2⟩ : ∃ r', 0 ≤ r' ∧ r ≤ r' ∧ ∀ y : Fin n → ℝ, r' < ‖y‖ → (y : SphereModel n) ∈ V := by
    obtain ⟨W, hWV, hWo, hWi⟩ := mem_nhds_iff.1 hV
    have hc := ((OnePoint.isOpen_iff_of_mem hWi).1 hWo).2
    obtain ⟨r1, hr1⟩ := hc.isBounded.exists_norm_le
    refine ⟨max 0 (max r r1), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), fun y hy => ?_⟩
    by_contra hcon
    have := hr1 y (fun hm => hcon (hWV hm))
    have := (le_max_right r r1).trans (le_max_right 0 (max r r1))
    linarith
  set N := {x : OnePoint (Fin n → ℝ) | ∀ y : Fin n → ℝ, x = (y : OnePoint (Fin n → ℝ)) → r' < ‖y‖} with hN
  have hNo : IsOpen N := (inf_nhds r').2
  have hNV : N ⊆ V := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact mem_of_mem_nhds hV
    | coe y => exact hr'2 y (hx y rfl)
  have h3 : Triv T N := ⟨ψ, fun x hx => by
    filter_upwards [ev_mem hNo hx] with q hq
    exact hVψ _ (hNV hq.1) _ (hNV hq.2)⟩
  have h4 : Triv T ((fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) '' S0ᶜ ∪ N) := by
    refine h2.union ((coe_opEmb.mono hcpt.isClosed.isOpen_compl (subset_univ _)).isOpen_image hcpt.isClosed.isOpen_compl subset_rfl) hNo ?_ h3
    have h5 := (preconn_out (n := n) (by omega) hr'0).image (fun y : Fin n → ℝ => (y : OnePoint (Fin n → ℝ))) OnePoint.continuous_coe.continuousOn
    convert h5 using 1
    ext x
    constructor
    · rintro ⟨⟨y, _, rfl⟩, h2⟩; exact ⟨y, h2 y rfl, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, fun hc => ?_, rfl⟩, fun y' he => ?_⟩
      · have := hr y hc; have : r' < ‖y‖ := hy; linarith
      · rw [← OnePoint.coe_injective he]; exact hy
  refine h4.mono fun x hx => ?_
  induction x using OnePoint.rec with
  | infty => exact Or.inr fun y hy => absurd hy.symm (OnePoint.coe_ne_infty y)
  | coe y => exact Or.inl ⟨y, fun hc => hx (by rw [hstd]; exact ⟨y, hc, rfl⟩), rfl⟩

theorem not_std {n : ℕ} (hn : 3 ≤ n) {Z : Set (SphereModel n)} {T : SphereModel n → SphereModel n → G}
    (h : LS T Zᶜ) (hT : ¬ Triv T Zᶜ) : ¬ ∃ h : SphereModel n ≃ₜ SphereModel n, h '' Z = standardCantor n := by
  rintro ⟨f, hf⟩
  apply hT
  have h1 : LS (pb f.symm T) (standardCantor n)ᶜ := h.pb (fun y _ => f.symm.continuous.continuousAt) fun y hy hc =>
    hy (by rw [← hf]; exact ⟨_, hc, by simp⟩)
  have h2 := (triv_std hn h1).pb (f := f) (W := Zᶜ) (fun y _ => f.continuous.continuousAt) fun y hy hc => by
    rw [← hf] at hc
    obtain ⟨y', hy', he⟩ := hc
    exact hy (f.injective he ▸ hy')
  convert h2 using 1
  funext a b; simp [pb]

/-- criterion of wildness -/
theorem wild_of {n : ℕ} (hn : 3 ≤ n) {Z0 : Set (Fin n → ℝ)} (hZ : CS Z0) {T : SphereModel n → SphereModel n → G}
    (h : LS T ((fun y : Fin n → ℝ => (y : SphereModel n)) '' Z0)ᶜ) {p : G} (hp : p ≠ 1) {r : ℝ} (hr : 0 < r)
    {γ : T4 → SphereModel n} (hγ : Continuous γ) (hγZ : ∀ x, γ x ∉ (fun y : Fin n → ℝ => (y : SphereModel n)) '' Z0)
    (hT : LE (pb γ T) (pb (lp r) (mer p)) univ) :
    IsWildCantor ((fun y : Fin n → ℝ => (y : SphereModel n)) '' Z0) := by
  constructor
  · obtain ⟨φ⟩ := hZ.cantor
    have he : IsEmbedding (fun y : Fin n → ℝ => (y : SphereModel n)) := OnePoint.isOpenEmbedding_coe.isEmbedding
    exact ⟨(he.homeomorphImage Z0).symm.trans φ⟩
  · refine not_std hn h fun h1 => mer_nontriv hp hr ?_
    exact (h1.pb (f := γ) (W := univ) (fun _ _ => hγ.continuousAt) (fun x _ => hγZ x)).congr hT

end wild
end OMA.W

-- part 12
open Set Filter Topology

namespace OMA.W

/-! ### labels -/
abbrev S5 := Equiv.Perm (Fin 5)
def r1 : S5 := ⟨![1,2,0,3,4], ![2,0,1,3,4], by decide, by decide⟩
def r2 : S5 := ⟨![1,0,3,2,4], ![1,0,3,2,4], by decide, by decide⟩
def r3 : S5 := ⟨![1,2,3,4,0], ![4,0,1,2,3], by decide, by decide⟩
def g1a : S5 := ⟨![1,2,3,4,0], ![4,0,1,2,3], by decide, by decide⟩
def g1b : S5 := ⟨![0,2,1,3,4], ![0,2,1,3,4], by decide, by decide⟩
def g2a : S5 := ⟨![1,2,3,0,4], ![3,0,1,2,4], by decide, by decide⟩
def g2b : S5 := ⟨![0,3,1,2,4], ![0,2,3,1,4], by decide, by decide⟩
def g3a : S5 := ⟨![2,3,4,0,1], ![3,4,0,1,2], by decide, by decide⟩
def g3b : S5 := ⟨![0,4,1,3,2], ![0,2,4,3,1], by decide, by decide⟩

def Lab : Set S5 := {p | ∃ g : S5, p = g * r1 * g⁻¹ ∨ p = g * r2 * g⁻¹ ∨ p = g * r3 * g⁻¹}

theorem Lab_conj {p : S5} (h : p ∈ Lab) (g : S5) : g * p * g⁻¹ ∈ Lab := by
  obtain ⟨k, rfl | rfl | rfl⟩ := h
  · exact ⟨g * k, Or.inl (by group)⟩
  · exact ⟨g * k, Or.inr (Or.inl (by group))⟩
  · exact ⟨g * k, Or.inr (Or.inr (by group))⟩

theorem r2_mem : r2 ∈ Lab := ⟨1, Or.inr (Or.inl (by group))⟩
theorem r2_ne : r2 ≠ 1 := by decide
theorem r2_sq : r2 * r2 = 1 := by decide

theorem Lab_split {p : S5} (h : p ∈ Lab) : ∃ a ∈ Lab, ∃ b ∈ Lab, b * a⁻¹ * b⁻¹ * a = p := by
  have key : ∀ a b r g : S5, a ∈ Lab → b ∈ Lab → b * a⁻¹ * b⁻¹ * a = r →
      ∃ a' ∈ Lab, ∃ b' ∈ Lab, b' * a'⁻¹ * b'⁻¹ * a' = g * r * g⁻¹ := by
    intro a b r g ha hb h
    exact ⟨_, Lab_conj ha g, _, Lab_conj hb g, by rw [← h]; group⟩
  obtain ⟨g, rfl | rfl | rfl⟩ := h
  · exact key (g1a * r2 * g1a⁻¹) (g1b * r1 * g1b⁻¹) r1 g ⟨_, Or.inr (Or.inl rfl)⟩ ⟨_, Or.inl rfl⟩ (by decide)
  · exact key (g2a * r1 * g2a⁻¹) (g2b * r1 * g2b⁻¹) r2 g ⟨_, Or.inl rfl⟩ ⟨_, Or.inl rfl⟩ (by decide)
  · exact key (g3a * r1 * g3a⁻¹) (g3b * r3 * g3b⁻¹) r3 g ⟨_, Or.inl rfl⟩ ⟨_, Or.inr (Or.inr rfl)⟩ (by decide)

def Lst (d : ℕ) : Set (S5 × (Fin d → ℤ)) := {σ | σ.1 ∈ Lab ∧ σ.2 = 0}

theorem staS5 (d : ℕ) (B : Set T4) : Sta (1 : Multiplicative ℤ →* S5) B (Lst d) where
  comm := fun σ _ j => by simp [io]
  beta := fun β _ σ hσ i => Or.inr (by rw [hσ.2]; rfl)
  split := by
    rintro ⟨p, f⟩ ⟨hp, hf⟩ i
    simp only at hf; subst hf
    obtain ⟨a, ha, b, hb, h⟩ := Lab_split hp
    refine ⟨a, b, 0, h, fun j => by simp [io], fun j _ => by simp [io], by simp [io], by simp [io], ?_, ?_, ?_⟩
    · exact ⟨ha, by simp⟩
    · exact ⟨ha, by simp⟩
    · exact ⟨hb, by simp⟩

theorem stdM_zero {G N : Type*} [Group G] [AddCommGroup N] {d : ℕ} (ι : Multiplicative N →* G) (p : G) (z z' : Mo d) :
    stdM ι p (0 : Fin d → N) z z' = mer p z.2 z'.2 := by
  simp [stdM, Wl, io]

/-! ### combinatorics of folding -/
def Hit (J : ℕ) : List ℤ → ℤ → Prop
  | [], m => (2^J : ℤ) ∣ m
  | b :: l, m => (2^J : ℤ) ∣ m ∨ ∀ m' : ℤ, ((2^J : ℤ) ∣ m' - b - m ∨ (2^J : ℤ) ∣ m' - b + m) → Hit J l m'

theorem Hit.append {J : ℕ} {l1 : List ℤ} (l2 : List ℤ) {m : ℤ} (h : Hit J l1 m) : Hit J (l1 ++ l2) m := by
  induction l1 generalizing m with
  | nil => cases l2 with
    | nil => exact h
    | cons b l => exact Or.inl h
  | cons b l ih =>
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun m' hm' => ih (h m' hm')

theorem Hit.even {J : ℕ} {l : List ℤ} {n : ℤ} (h : Hit J l n) : Hit (J+1) (l.map (2 * ·)) (2 * n) := by
  have hd : ∀ x : ℤ, (2^J : ℤ) ∣ x ↔ (2^(J+1) : ℤ) ∣ 2 * x := fun x => by
    rw [pow_succ', mul_dvd_mul_iff_left (by norm_num)]
  induction l generalizing n with
  | nil => exact (hd n).1 h
  | cons b l ih =>
    rcases h with h | h
    · exact Or.inl ((hd n).1 h)
    · refine Or.inr fun m' hm' => ?_
      have h2 : (2:ℤ) ∣ 2^(J+1) := dvd_pow_self 2 (by omega)
      have h3 : ∃ n', m' = 2 * n' := by
        rcases hm' with hm' | hm'
        · obtain ⟨c, hc⟩ := h2.trans hm'; exact ⟨c + b + n, by linarith⟩
        · obtain ⟨c, hc⟩ := h2.trans hm'; exact ⟨c + b - n, by linarith⟩
      obtain ⟨n', rfl⟩ := h3
      refine ih (h n' ?_)
      rcases hm' with hm' | hm'
      · left; rw [hd]; convert hm' using 1; ring
      · right; rw [hd]; convert hm' using 1; ring

theorem Hit.odd {J : ℕ} {l l2 : List ℤ} (h2 : ∀ m, ¬ (2:ℤ) ∣ m → Hit (J+1) l2 m) {m : ℤ} (hm : ¬ (2:ℤ) ∣ m) :
    Hit (J+1) (l.map (2 * ·) ++ l2) m := by
  induction l generalizing m with
  | nil => exact h2 m hm
  | cons b l ih =>
    refine Or.inr fun m' hm' => ih fun hc => hm ?_
    have h2 : (2:ℤ) ∣ 2^(J+1) := dvd_pow_self 2 (by omega)
    obtain ⟨n, rfl⟩ := hc
    rcases hm' with hm' | hm'
    · obtain ⟨c, hc⟩ := h2.trans hm'; beta_reduce at hc; exact ⟨n - b - c, by linarith⟩
    · obtain ⟨c, hc⟩ := h2.trans hm'; beta_reduce at hc; exact ⟨c - n + b, by linarith⟩

theorem Hit_ex (J : ℕ) : ∃ l : List ℤ, ∀ m, Hit J l m := by
  induction J with
  | zero => exact ⟨[], fun m => by simp [Hit]⟩
  | succ J ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l.map (2 * ·) ++ (1 :: l.map (2 * ·)), fun m => ?_⟩
    by_cases hm : (2:ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hm
      exact (hl n).even.append _
    · refine Hit.odd ?_ hm
      intro m hm
      refine Or.inr fun m' hm' => ?_
      have h2 : (2:ℤ) ∣ 2^(J+1) := dvd_pow_self 2 (by omega)
      have h3 : (2:ℤ) ∣ m' := by
        rcases hm' with hm' | hm'
        · have := h2.trans hm'; omega
        · have := h2.trans hm'; omega
      obtain ⟨n, rfl⟩ := h3
      exact (hl n).even

theorem coe_add4z (r : ℝ) (q : ℤ) : ((r + 4 * q : ℝ) : T4) = r := by
  rw [AddCircle.coe_add]
  have : ((4 * (q:ℝ) : ℝ) : T4) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨q, by simp [mul_comm]⟩
  rw [this, add_zero]

theorem half_pow (K : ℕ) : ((1/2:ℝ))^K * 2^K = 1 := by rw [← mul_pow]; norm_num

theorem arc_red (K : ℕ) (m : ℤ) : ∃ m0 q : ℤ, m = m0 + 2^(K+2) * q ∧ -2^(K+1) < m0 ∧ m0 ≤ 2^(K+1) ∧
    ∀ r : ℝ, (((1/2:ℝ)^K * m + r : ℝ) : T4) = (((1/2:ℝ)^K * m0 + r : ℝ) : T4) := by
  have hp : (0:ℤ) < 2^(K+1) := by positivity
  have hp2 : (2:ℤ)^(K+2) = 2 * 2^(K+1) := by ring
  have h1 := Int.emod_add_mul_ediv m (2^(K+2))
  have h2 := Int.emod_nonneg m (show (2:ℤ)^(K+2) ≠ 0 by positivity)
  have h3 := Int.emod_lt_of_pos m (show (0:ℤ) < 2^(K+2) by positivity)
  have key : ∀ m0 q : ℤ, m = m0 + 2^(K+2) * q → ∀ r : ℝ, (((1/2:ℝ)^K * m + r : ℝ) : T4) = (((1/2:ℝ)^K * m0 + r : ℝ) : T4) := by
    intro m0 q h r
    rw [← coe_add4z ((1/2:ℝ)^K * m0 + r) q, h]
    congr 1
    push_cast
    have := half_pow K
    linear_combination (4 * (q:ℝ)) * this
  by_cases h : m % 2^(K+2) ≤ 2^(K+1)
  · exact ⟨m % 2^(K+2), m / 2^(K+2), h1.symm, by linarith, h, key _ _ h1.symm⟩
  · have h4 : m = (m % 2^(K+2) - 2^(K+2)) + 2^(K+2) * (m / 2^(K+2) + 1) := by linarith
    exact ⟨_, _, h4, by linarith, by linarith, key _ _ h4⟩

theorem Cc_two_add (r : ℝ) (h : |r| ≤ 2) : Cc (((2 + r : ℝ)) : T4) = -1 + |r| := by
  have h1 := (Cc_neg_two ((-r : ℝ) : T4)).1
  rw [← AddCircle.coe_sub, show (2 - -r : ℝ) = 2 + r by ring] at h1
  rw [h1, Cc_coe (by have := abs_le.1 h; linarith) (by have := abs_le.1 h; linarith), abs_neg]; ring

theorem arc_C (K : ℕ) (m : ℤ) : ∃ m1 : ℤ, ((2^(K+1) : ℤ) ∣ m1 - 2^K - m ∨ (2^(K+1) : ℤ) ∣ m1 - 2^K + m) ∧
    ∀ r : ℝ, |r| ≤ (1/2)^K → ∃ r', |r'| ≤ (1/2)^K ∧ Cc (((1/2:ℝ)^K * m + r : ℝ) : T4) = (1/2)^K * m1 + r' := by
  obtain ⟨m0, q, hq, h1, h2, h3⟩ := arc_red K m
  have hL : (0:ℝ) < (1/2)^K := by positivity
  have hL1 : (1/2:ℝ)^K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK := half_pow K
  have e1 : (2:ℤ)^(K+1) = 2 * 2^K := by ring
  have e2 : (2:ℤ)^(K+2) = 2^(K+1) * 2 := by ring
  rcases lt_trichotomy m0 0 with h | h | h
  · refine ⟨2^K + m0, Or.inl ⟨-2*q, by rw [hq, e2]; ring⟩, fun r hr => ⟨r, hr, ?_⟩⟩
    have hr' := abs_le.1 hr
    have a1 : (m0:ℝ) ≤ -1 := by exact_mod_cast (show m0 ≤ -1 by omega)
    have a2 : -(2 * 2^K : ℝ) + 1 ≤ m0 := by
      have : -(2 * 2^K : ℤ) + 1 ≤ m0 := by rw [← e1]; omega
      exact_mod_cast this
    have a3 : (1/2:ℝ)^K * m0 ≤ -(1/2)^K := by nlinarith
    have a4 : -2 + (1/2:ℝ)^K ≤ (1/2)^K * m0 := by nlinarith
    rw [h3, Cc_coe (by linarith) (by linarith), abs_of_nonpos (by linarith)]
    push_cast; linear_combination -hK
  · refine ⟨2^K, Or.inl ⟨-2*q, by rw [hq, h, e2]; ring⟩, fun r hr => ⟨-|r|, by rwa [abs_neg, abs_abs], ?_⟩⟩
    have hr' := abs_le.1 hr
    rw [h3, h, Int.cast_zero, mul_zero, zero_add, Cc_coe (by linarith) (by linarith)]
    push_cast; linear_combination -hK
  · rcases eq_or_lt_of_le h2 with h4 | h4
    · refine ⟨-2^K, Or.inl ⟨-2-2*q, by rw [hq, h4, e2, e1]; ring⟩, fun r hr => ⟨|r|, by rwa [abs_abs], ?_⟩⟩
      have : (1/2:ℝ)^K * m0 = 2 := by rw [h4]; push_cast; rw [pow_succ]; linear_combination 2 * hK
      rw [h3, this, Cc_two_add r (by linarith)]
      push_cast; linear_combination hK
    · refine ⟨2^K - m0, Or.inr ⟨2*q, by rw [hq, e2]; ring⟩, fun r hr => ⟨-r, by rwa [abs_neg], ?_⟩⟩
      have hr' := abs_le.1 hr
      have a1 : (1:ℝ) ≤ m0 := by exact_mod_cast (show 1 ≤ m0 by omega)
      have a2 : (m0:ℝ) ≤ 2 * 2^K - 1 := by
        have : m0 ≤ 2 * 2^K - 1 := by rw [← e1]; omega
        exact_mod_cast this
      have a3 : (1/2:ℝ)^K ≤ (1/2:ℝ)^K * m0 := by nlinarith
      have a4 : (1/2)^K * m0 ≤ 2 - (1/2:ℝ)^K := by nlinarith
      rw [h3, Cc_coe (by linarith) (by linarith), abs_of_nonneg (by linarith)]
      push_cast; linear_combination -hK

theorem arc_C' (K : ℕ) {m : ℤ} (hm : (2^(K+1) : ℤ) ∣ m) : ∃ m1 : ℤ,
    ∀ r : ℝ, |r| ≤ (1/2)^K → ∃ r', |r'| ≤ (1/2)^(K+1) ∧ Cc (((1/2:ℝ)^K * m + r : ℝ) : T4) = (1/2)^(K+1) * m1 + r' := by
  obtain ⟨m0, q, hq, h1, h2, h3⟩ := arc_red K m
  have hL : (0:ℝ) < (1/2)^K := by positivity
  have hL1 : (1/2:ℝ)^K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK := half_pow K
  have e1 : (1/2:ℝ)^(K+1) = (1/2)^K / 2 := by rw [pow_succ]; ring
  have hd : (2^(K+1) : ℤ) ∣ m0 := by
    have : m0 = m - 2^(K+1) * (2 * q) := by rw [hq]; ring
    rw [this]; exact dvd_sub hm (dvd_mul_right _ _)
  obtain ⟨c, hc⟩ := hd
  have hp : (0:ℤ) < 2^(K+1) := by positivity
  have hc' : c = 0 ∨ c = 1 := by
    have b1 : -1 < c := by by_contra hcon; push Not at hcon; nlinarith
    have b2 : c < 2 := by by_contra hcon; push Not at hcon; nlinarith
    omega
  rcases hc' with rfl | rfl
  · refine ⟨2^(K+1) - 1, fun r hr => ⟨(1/2)^(K+1) - |r|, ?_, ?_⟩⟩
    · rw [e1, abs_le]; constructor <;> linarith [abs_nonneg r]
    · have hr' := abs_le.1 hr
      rw [h3, hc, mul_zero, Int.cast_zero, mul_zero, zero_add, Cc_coe (by linarith) (by linarith)]
      have := half_pow (K+1)
      push_cast; linear_combination -this
  · refine ⟨-2^(K+1) + 1, fun r hr => ⟨|r| - (1/2)^(K+1), ?_, ?_⟩⟩
    · rw [e1, abs_le]; constructor <;> linarith [abs_nonneg r]
    · have : (1/2:ℝ)^K * m0 = 2 := by rw [hc]; push_cast; rw [pow_succ]; linear_combination 2 * hK
      rw [h3, this, Cc_two_add r (by linarith)]
      have := half_pow (K+1)
      push_cast; linear_combination this

/-- grid arcs -/
def Arc (K : ℕ) (m : ℤ) : Set T4 := {y | ∃ r : ℝ, |r| ≤ (1/2)^K ∧ y = (((1/2:ℝ)^K * m + r : ℝ) : T4)}

/-- one dimensional model of a step -/
noncomputable def F1 (q : Fin 2 × T4) (y : T4) : T4 := q.2 + fam2.c q.1 + ((Cc y : ℝ) : T4)

theorem fam2_c (κ : Fin 2) : fam2.c κ = ((2 * (κ.val : ℤ) : ℝ) : T4) := by
  fin_cases κ
  · simp [fam2]
  · simp [fam2]

noncomputable def bv (K : ℕ) (b : ℤ) : T4 := (((1/2:ℝ)^K * b : ℝ) : T4)

theorem F1_real (K : ℕ) (κ : Fin 2) (b m1 : ℤ) (y : T4) (r' : ℝ) (h : Cc y = (1/2)^K * m1 + r') :
    F1 (κ, bv K b) y = (((1/2:ℝ)^K * ((b + 2^(K+1) * κ.val + m1 : ℤ)) + r' : ℝ) : T4) := by
  rw [F1, fam2_c, bv, h, ← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  have := half_pow K
  push_cast
  rw [pow_succ]
  linear_combination (-2 * (κ.val:ℝ)) * this

theorem arc_step (K : ℕ) (m b : ℤ) (κ : Fin 2) : ∃ m' : ℤ,
    ((2^(K+1) : ℤ) ∣ m' - b - m ∨ (2^(K+1) : ℤ) ∣ m' - b + m) ∧
    ∀ y ∈ Arc K m, F1 (κ, bv K (b - 2^K)) y ∈ Arc K m' := by
  obtain ⟨m1, h1, h2⟩ := arc_C K m
  refine ⟨b - 2^K + 2^(K+1) * κ.val + m1, ?_, ?_⟩
  · rcases h1 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c + κ.val, by linear_combination hc⟩
    · exact Or.inr ⟨c + κ.val, by linear_combination hc⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', h3⟩ := h2 r hr
    exact ⟨r', hr', F1_real K κ _ _ _ _ h3⟩

theorem bv_succ (K : ℕ) (b : ℤ) : bv K b = bv (K+1) (2*b) := by
  unfold bv; congr 1; push_cast; rw [pow_succ]; ring

theorem arc_half (K : ℕ) {m : ℤ} (hm : (2^(K+1) : ℤ) ∣ m) (b : ℤ) (κ : Fin 2) :
    ∃ m' : ℤ, ∀ y ∈ Arc K m, F1 (κ, bv K b) y ∈ Arc (K+1) m' := by
  obtain ⟨m1, h2⟩ := arc_C' K hm
  refine ⟨2 * b + 2^(K+1+1) * κ.val + m1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨r', hr', h3⟩ := h2 r hr
  rw [bv_succ]
  exact ⟨r', hr', F1_real (K+1) κ _ _ _ _ h3⟩

theorem arc_stay (K : ℕ) (l : List ℤ) (L : List (Fin 2 × T4)) (h : L.map Prod.snd = l.map (bv K)) (m : ℤ) :
    ∃ m', ∀ y ∈ Arc (K+1) m, L.foldl (fun y q => F1 q y) y ∈ Arc (K+1) m' := by
  induction l generalizing L m with
  | nil =>
    have : L = [] := by simpa using h
    subst this; exact ⟨m, fun y hy => hy⟩
  | cons b l ih =>
    cases L with
    | nil => simp at h
    | cons q L =>
      obtain ⟨κ, β⟩ := q
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨m', -, h3⟩ := arc_step (K+1) m (2 * b + 2^(K+1)) κ
      obtain ⟨m'', h4⟩ := ih L h2 m'
      refine ⟨m'', fun y hy => h4 _ ?_⟩
      have h5 := h3 y hy
      rw [add_sub_cancel_right, ← bv_succ, ← h1] at h5
      exact h5

theorem hit_run (K : ℕ) (l : List ℤ) (m : ℤ) (hl : Hit (K+1) l m) (L : List (Fin 2 × T4))
    (h : L.map Prod.snd = (l.map (fun b => b - 2^K) ++ [0]).map (bv K)) :
    ∃ m', ∀ y ∈ Arc K m, L.foldl (fun y q => F1 q y) y ∈ Arc (K+1) m' := by
  have hhalf : ∀ (l : List ℤ) (L : List (Fin 2 × T4)) (m : ℤ), l ≠ [] → L.map Prod.snd = l.map (bv K) → (2^(K+1) : ℤ) ∣ m →
      ∃ m', ∀ y ∈ Arc K m, L.foldl (fun y q => F1 q y) y ∈ Arc (K+1) m' := by
    intro l L m hne h hm
    cases l with
    | nil => exact absurd rfl hne
    | cons b l => cases L with
      | nil => simp at h
      | cons q L =>
        obtain ⟨κ, β⟩ := q
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨m', h3⟩ := arc_half K hm b κ
        obtain ⟨m'', h4⟩ := arc_stay K l L h2 m'
        refine ⟨m'', fun y hy => h4 _ ?_⟩
        have h5 := h3 y hy
        rw [← h1] at h5; exact h5
  induction l generalizing L m with
  | nil => exact hhalf [0] L m (by simp) h hl
  | cons b l ih =>
    rcases hl with hl | hl
    · exact hhalf _ L m (by simp) h hl
    · cases L with
      | nil => simp at h
      | cons q L =>
        obtain ⟨κ, β⟩ := q
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨m', h0, h3⟩ := arc_step K m b κ
        obtain ⟨m'', h4⟩ := ih m' (hl m' h0) L h2
        refine ⟨m'', fun y hy => h4 _ ?_⟩
        have h5 := h3 y hy
        rw [← h1] at h5; exact h5

theorem hit_run' (K : ℕ) : ∃ l : List T4, ∀ L : List (Fin 2 × T4), L.map Prod.snd = l → ∀ m,
    ∃ m', ∀ y ∈ Arc K m, L.foldr F1 y ∈ Arc (K+1) m' := by
  obtain ⟨l, hl⟩ := Hit_ex (K+1)
  refine ⟨((l.map (fun b => b - 2^K) ++ [0]).map (bv K)).reverse, fun L hL m => ?_⟩
  obtain ⟨m', h⟩ := hit_run K l m (hl m) L.reverse (by rw [List.map_reverse, hL, List.reverse_reverse])
  refine ⟨m', fun y hy => ?_⟩
  have := h y hy
  rwa [List.foldl_reverse] at this

/-- one dimensional blocks -/
theorem blk1 (K : ℕ) : ∃ l : List T4, ∀ L : List (Fin 2 × T4), L.map Prod.snd = l →
    ∃ m, ∀ y, L.foldr F1 y ∈ Arc K m := by
  induction K with
  | zero =>
    refine ⟨[bv 0 0], fun L hL => ?_⟩
    obtain ⟨⟨κ, β⟩, rfl, h2⟩ := List.map_eq_singleton_iff.1 hL
    simp only at h2; subst h2
    refine ⟨0 + 2^(0+1) * κ.val + 0, fun y => ⟨Cc y, by simpa using abs_Cc_le y, ?_⟩⟩
    exact F1_real 0 κ 0 0 y (Cc y) (by simp)
  | succ K ih =>
    obtain ⟨l1, h1⟩ := ih
    obtain ⟨l2, h2⟩ := hit_run' K
    refine ⟨l2 ++ l1, fun L hL => ?_⟩
    obtain ⟨L2, L1, rfl, hL2, hL1⟩ := List.map_eq_append_iff.1 hL
    obtain ⟨m, hm⟩ := h1 L1 hL1
    obtain ⟨m', hm'⟩ := h2 L2 hL2 m
    exact ⟨m', fun y => by rw [List.foldr_append]; exact hm' _ (hm y)⟩

end OMA.W

-- part 13
open Set Filter Topology

namespace OMA.W

theorem norm_coe_le (r : ℝ) : ‖(r : T4)‖ ≤ |r| := by
  by_cases h : |r| ≤ 2
  · exact (norm_coe h).le
  · have := AddCircle.norm_le_half_period (4:ℝ) (by norm_num) (x := (r:T4))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at this
    push Not at h; linarith

theorem dist_coe_le (a b : ℝ) : dist (a : T4) (b : T4) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]; exact norm_coe_le _

theorem F1_lip (q : Fin 2 × T4) (x y : T4) : dist (F1 q x) (F1 q y) ≤ dist x y := by
  unfold F1; rw [dist_add_left]; exact (dist_coe_le _ _).trans (Cc_lip x y)

section model
variable {d : ℕ}

noncomputable def Gd (q : Fin 2 × (Fin d × T4)) (θ : Fin d → T4) : Fin d → T4 :=
  Function.update θ q.2.1 (F1 (q.1, q.2.2) (θ q.2.1))

theorem Gd_lip (q : Fin 2 × (Fin d × T4)) (θ θ' : Fin d → T4) : dist (Gd q θ) (Gd q θ') ≤ dist θ θ' := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  by_cases h : j = q.2.1
  · subst h; simp only [Gd, Function.update_self]; exact (F1_lip _ _ _).trans (dist_le_pi_dist _ _ _)
  · simp only [Gd, Function.update_of_ne h]; exact dist_le_pi_dist _ _ _

theorem Gds_lip (L : List (Fin 2 × (Fin d × T4))) (θ θ' : Fin d → T4) : dist (L.foldr Gd θ) (L.foldr Gd θ') ≤ dist θ θ' := by
  induction L with
  | nil => exact le_rfl
  | cons q L ih => exact (Gd_lip _ _ _).trans ih

theorem Gd_one {i0 : Fin d} (L : List (Fin 2 × (Fin d × T4))) (h : ∀ q ∈ L, q.2.1 = i0) (θ : Fin d → T4) :
    (L.foldr Gd θ) i0 = (L.map fun q => (q.1, q.2.2)).foldr F1 (θ i0) ∧ ∀ j, j ≠ i0 → (L.foldr Gd θ) j = θ j := by
  induction L with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons q L ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hq := h q List.mem_cons_self
    constructor
    · rw [List.foldr_cons, Gd, hq, Function.update_self, h1]; rfl
    · intro j hj
      rw [List.foldr_cons, Gd, hq, Function.update_of_ne hj, h2 j hj]

theorem blkd (K : ℕ) (dirs : List (Fin d)) : ∃ l : List (Fin d × T4), ∀ L : List (Fin 2 × (Fin d × T4)),
    L.map Prod.snd = l → ∀ i ∈ dirs, ∃ m, ∀ θ, (L.foldr Gd θ) i ∈ Arc K m := by
  induction dirs with
  | nil => exact ⟨[], fun L _ i hi => absurd hi List.not_mem_nil⟩
  | cons i0 dirs ih =>
    obtain ⟨l2, h2⟩ := ih
    obtain ⟨l1, h1⟩ := blk1 K
    refine ⟨l1.map (fun β => (i0, β)) ++ l2, fun L hL i hi => ?_⟩
    obtain ⟨L1, L2, rfl, hL1, hL2⟩ := List.map_eq_append_iff.1 hL
    have hdir : ∀ q ∈ L1, q.2.1 = i0 := by
      intro q hq
      have : q.2 ∈ L1.map Prod.snd := List.mem_map_of_mem hq
      rw [hL1] at this
      obtain ⟨β, _, h⟩ := List.mem_map.1 this
      rw [← h]
    by_cases hi0 : i = i0
    · subst hi0
      obtain ⟨m, hm⟩ := h1 (L1.map fun q => (q.1, q.2.2)) (by
        have : (L1.map Prod.snd).map Prod.snd = l1 := by rw [hL1, List.map_map]; simp [Function.comp_def]
        rw [← this, List.map_map, List.map_map]; rfl)
      refine ⟨m, fun θ => ?_⟩
      rw [List.foldr_append, (Gd_one L1 hdir _).1]; exact hm _
    · obtain ⟨m, hm⟩ := h2 L2 hL2 i ((List.mem_cons.1 hi).resolve_left hi0)
      refine ⟨m, fun θ => ?_⟩
      rw [List.foldr_append, (Gd_one L1 hdir _).2 i hi0]; exact hm _

theorem Arc_diam {K : ℕ} {m : ℤ} {x y : T4} (hx : x ∈ Arc K m) (hy : y ∈ Arc K m) : dist x y ≤ 2 * (1/2)^K := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  refine (dist_coe_le _ _).trans ?_
  have := abs_le.1 hr; have := abs_le.1 hs
  rw [abs_le]; constructor <;> linarith

theorem seq_ex {α : Type*} [Inhabited α] (l : ℕ → List α) : ∃ f : ℕ → α, ∀ K j, ∃ s, j ≤ s ∧
    ∀ i (h : i < (l K).length), f (s + i) = (l K)[i] := by
  refine ⟨fun N => (l (Nat.unpair (Nat.log 2 N)).1).getD (N - 2^(Nat.log 2 N)) default, fun K j => ?_⟩
  set m := Nat.pair K (j + (l K).length) with hm
  have h1 : j + (l K).length ≤ m := Nat.right_le_pair _ _
  have h2 : m < 2^m := Nat.lt_two_pow_self
  refine ⟨2^m, by omega, fun i hi => ?_⟩
  have h3 : Nat.log 2 (2^m + i) = m := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  simp only [h3]
  rw [hm, Nat.unpair_pair]
  simp only
  rw [← hm, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi]

end model

section lip
variable {M d : ℕ} {F : Fam M} {B : Set T4}

theorem rg_1 (P : Prm F B d) (κ : Fin M) (x : Mo d) (j : Fin d) (h : j ≠ P.i) : (rg P κ x).1 j = x.1 j := by
  simp [rg, ringM, dm, Function.update_of_ne h]

theorem rg_1i (P : Prm F B d) (κ : Fin M) (x : Mo d) : (rg P κ x).1 P.i =
    F.c κ + P.β + ((P.r.s * ((P.r.ρ + P.r.δ * x.2.1) * Cc (x.1 P.i)) : ℝ) : T4) := by
  simp [rg, ringM, dm, ring3]

theorem prod_est {ρ δ a b c c' : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (ha : |a| ≤ 1) (hc : |c'| ≤ 1) :
    |(ρ + δ * a) * c - (ρ + δ * b) * c'| ≤ (ρ + δ) * |c - c'| + δ * |a - b| := by
  have h1 : (ρ + δ * a) * c - (ρ + δ * b) * c' = (ρ + δ * a) * (c - c') + δ * ((a - b) * c') := by ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hρ, abs_mul, abs_of_pos hδ]; nlinarith
  · rw [abs_mul, abs_mul, abs_of_pos hδ]
    have := abs_nonneg (a - b)
    have : |a - b| * |c'| ≤ |a - b| := mul_le_of_le_one_right this hc
    nlinarith

theorem rho_pos (r : RP) : 0 < r.ρ := by have := r.h1; have := r.hδ; linarith

theorem tc1 {x : Mo d} (hx : x ∈ tc d 1) : |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1 := norm_le_iff'.1 hx

theorem d21 (x y : Mo d) : |x.2.1 - y.2.1| ≤ dist x.2 y.2 ∧ |x.2.2 - y.2.2| ≤ dist x.2 y.2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem rg_e1 (P : Prm F B d) (κ : Fin M) {x y : Mo d} (hx : x ∈ tc d 1) (hy : y ∈ tc d 1) :
    dist ((rg P κ x).1 P.i) ((rg P κ y).1 P.i) ≤ P.r.s * ((P.r.ρ + P.r.δ) * dist (x.1 P.i) (y.1 P.i) + P.r.δ * dist x.2 y.2) := by
  rw [rg_1i, rg_1i, dist_add_left]
  refine (dist_coe_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos P.r.hs]
  refine mul_le_mul_of_nonneg_left ?_ P.r.hs.le
  refine (prod_est (rho_pos P.r) P.r.hδ (tc1 hx).1 (abs_Cc_le _)).trans ?_
  have h1 := Cc_lip (x.1 P.i) (y.1 P.i)
  have h2 := (d21 x y).1
  have := rho_pos P.r; have := P.r.hδ
  gcongr

theorem rg_e2 (P : Prm F B d) (κ : Fin M) {x y : Mo d} (hx : x ∈ tc d 1) (hy : y ∈ tc d 1) :
    dist (rg P κ x).2 (rg P κ y).2 ≤ (P.r.ρ + P.r.δ) * dist (x.1 P.i) (y.1 P.i) + P.r.δ * dist x.2 y.2 := by
  have hk := P.r.hk; have hk1 := P.r.hk1; have hρ := rho_pos P.r; have hδ := P.r.hδ
  have e0 : 0 ≤ (P.r.ρ + P.r.δ) * dist (x.1 P.i) (y.1 P.i) := by positivity
  have e1 : |P.r.k * ((P.r.ρ + P.r.δ * x.2.1) * Ss (x.1 P.i)) - P.r.k * ((P.r.ρ + P.r.δ * y.2.1) * Ss (y.1 P.i))| ≤
      (P.r.ρ + P.r.δ) * dist (x.1 P.i) (y.1 P.i) + P.r.δ * dist x.2 y.2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hk]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
    refine (prod_est hρ hδ (tc1 hx).1 (abs_Ss_le _)).trans ?_
    have h1 := Ss_lip (x.1 P.i) (y.1 P.i)
    have h2 := (d21 x y).1
    gcongr
  have e2 : |P.r.k * (P.r.δ * x.2.2) - P.r.k * (P.r.δ * y.2.2)| ≤
      (P.r.ρ + P.r.δ) * dist (x.1 P.i) (y.1 P.i) + P.r.δ * dist x.2 y.2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hk, ← mul_sub, abs_mul, abs_of_pos hδ]
    refine (mul_le_of_le_one_left (by positivity) (by linarith)).trans ?_
    have h2 := (d21 x y).2
    have : P.r.δ * |x.2.2 - y.2.2| ≤ P.r.δ * dist x.2 y.2 := by gcongr
    linarith
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold rg ringM dm ring3
  cases F.odd κ
  · simpa using ⟨e1, e2⟩
  · simpa using ⟨e2, e1⟩

theorem tub_tc (w : List (Fin M)) (P : ℕ → Prm F B d) {z : Mo d} (hz : z ∈ tc d 1) : tub w P z ∈ tc d 1 :=
  Lv_sub _ P (mem_Lv.2 ⟨w, rfl, z, hz, rfl⟩)

theorem sh1_shn (j : ℕ) (P : ℕ → Prm F B d) : sh1 (shn j P) = shn (j+1) P := by
  funext k; simp only [sh1, shn]; congr 1; ring

theorem shn_0 (j : ℕ) (P : ℕ → Prm F B d) : shn j P 0 = P j := by simp [shn]

theorem tub_cons (κ : Fin M) (w : List (Fin M)) (j : ℕ) (P : ℕ → Prm F B d) (z : Mo d) :
    tub (κ :: w) (shn j P) z = rg (P j) κ (tub w (shn (j+1) P) z) := by
  show rg (shn j P 0) κ (tub w (sh1 (shn j P)) z) = _
  rw [sh1_shn, shn_0]

end lip

/-! ### contraction for the reversible tree -/
section contrA
variable {d : ℕ}

noncomputable def eta (k : ℕ) : ℝ := 1/16 * (1/8)^k
theorem eta_pos (k : ℕ) : 0 < eta k := by unfold eta; positivity
theorem eta_le (k : ℕ) : eta k ≤ 1/16 := by
  have : (1/8:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold eta; linarith
theorem eta_succ (k : ℕ) : eta (k+1) = eta k / 8 := by unfold eta; rw [pow_succ]; ring

noncomputable def rpA (k : ℕ) : RP where
  s := 2
  ρ := 1/2 + eta k
  δ := eta k / 8
  k := 1/2
  hs := by norm_num
  hδ := by have := eta_pos k; linarith
  hk := by norm_num
  hk1 := le_rfl
  h1 := by have := eta_pos k; linarith
  h2 := by have := eta_pos k; have := eta_le k; linarith
  h3 := by have := eta_pos k; have := eta_le k; linarith

noncomputable def PA (f : ℕ → Fin d × T4) : ℕ → Prm fam2 univ d := fun k => ⟨rpA k, rfl, (f k).1, (f k).2, trivial⟩

def LL (f : ℕ → Fin d × T4) : List (Fin 2) → ℕ → List (Fin 2 × (Fin d × T4))
  | [], _ => []
  | κ :: w, j => (κ, f j) :: LL f w (j+1)

theorem LL_len (f : ℕ → Fin d × T4) (w : List (Fin 2)) (j : ℕ) : (LL f w j).length = w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons κ w ih => simp [LL, ih]

theorem LL_get (f : ℕ → Fin d × T4) (w : List (Fin 2)) (j i : ℕ) (h : i < (LL f w j).length) :
    (LL f w j)[i].2 = f (j + i) := by
  induction w generalizing j i with
  | nil => simp [LL] at h
  | cons κ w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have := ih (j+1) i (by simpa [LL] using h)
      simp only [LL, List.getElem_cons_succ, this]; congr 1; ring

theorem err1 (f : ℕ → Fin d × T4) (w : List (Fin 2)) (j : ℕ) {z : Mo d} (hz : z ∈ tc d 1) (i : Fin d) :
    dist ((tub w (shn j (PA f)) z).1 i) (((LL f w j).foldr Gd z.1) i) ≤ 4 * eta j := by
  induction w generalizing j i with
  | nil => simp [tub, LL]; have := eta_pos j; linarith
  | cons κ w ih =>
    have ih' := ih (j+1)
    have hη := eta_pos j
    have hs := eta_succ j
    simp only [tub_cons, LL, List.foldr_cons]
    have hz' := tub_tc w (shn (j+1) (PA f)) hz
    generalize tub w (shn (j+1) (PA f)) z = x at ih' hz'
    generalize (LL f w (j+1)).foldr Gd z.1 = θ at ih'
    by_cases hi : i = (f j).1
    · subst hi
      have e1 := rg_1i (PA f j) κ x
      have e2 : (PA f j).i = (f j).1 := rfl
      rw [e2] at e1
      rw [e1]
      simp only [Gd, Function.update_self, F1]
      have e3 : fam2.c κ + (PA f j).β = (f j).2 + fam2.c κ := add_comm _ _
      rw [e3, dist_add_left]
      refine (dist_coe_le _ _).trans ?_
      have h1 := (Cc_lip (x.1 (f j).1) (θ (f j).1)).trans (ih' (f j).1)
      have h2 := abs_le.1 (abs_Cc_le (x.1 (f j).1))
      have h3 := abs_le.1 (tc1 hz').1
      have e4 : (PA f j).r.s * (((PA f j).r.ρ + (PA f j).r.δ * x.2.1) * Cc (x.1 (f j).1)) - Cc (θ (f j).1) =
        (2 * eta j + eta j / 4 * x.2.1) * Cc (x.1 (f j).1) + (Cc (x.1 (f j).1) - Cc (θ (f j).1)) := by
        show 2 * ((1/2 + eta j + eta j / 8 * x.2.1) * Cc (x.1 (f j).1)) - Cc (θ (f j).1) = _
        ring
      rw [e4]
      refine (abs_add_le _ _).trans ?_
      have h4 : |(2 * eta j + eta j / 4 * x.2.1) * Cc (x.1 (f j).1)| ≤ 9/4 * eta j := by
        rw [abs_mul]
        have h5 : |2 * eta j + eta j / 4 * x.2.1| ≤ 9/4 * eta j := by rw [abs_le]; constructor <;> nlinarith
        calc _ ≤ (9/4 * eta j) * 1 := mul_le_mul h5 (abs_Cc_le _) (abs_nonneg _) (by linarith)
          _ = _ := mul_one _
      linarith
    · have e1 := rg_1 (PA f j) κ x i hi
      rw [e1]
      simp only [Gd, Function.update_of_ne hi]
      have := ih' i; linarith

theorem rgA_lip (f : ℕ → Fin d × T4) (j : ℕ) (κ : Fin 2) {x y : Mo d} (hx : x ∈ tc d 1) (hy : y ∈ tc d 1) :
    dist (rg (PA f j) κ x) (rg (PA f j) κ y) ≤ 2 * dist x y ∧
    dist (rg (PA f j) κ x) (rg (PA f j) κ y) ≤ 2 * dist x.1 y.1 + eta j := by
  have hη := eta_pos j
  have hη2 := eta_le j
  have e1 := rg_e1 (PA f j) κ hx hy
  have e2 := rg_e2 (PA f j) κ hx hy
  have a1 : (PA f j).r.s = 2 := rfl
  have a2 : (PA f j).r.ρ = 1/2 + eta j := rfl
  have a3 : (PA f j).r.δ = eta j / 8 := rfl
  rw [a1, a2, a3] at e1
  rw [a2, a3] at e2
  have b1 : dist (x.1 (PA f j).i) (y.1 (PA f j).i) ≤ dist x.1 y.1 := dist_le_pi_dist _ _ _
  have b2 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have b3 : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have b4 : dist x.2 y.2 ≤ 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 := tc1 hx; have h2 := tc1 hy
    simp only [abs_le] at h1 h2
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2.1, h2.2.2]
  have b5 : 0 ≤ dist x.1 y.1 := dist_nonneg
  have b6 : 0 ≤ dist x.2 y.2 := dist_nonneg
  have b7 : 0 ≤ dist (x.1 (PA f j).i) (y.1 (PA f j).i) := dist_nonneg
  have key : dist (rg (PA f j) κ x) (rg (PA f j) κ y) ≤ 2 * ((1/2 + eta j + eta j / 8) * dist x.1 y.1 + eta j / 8 * dist x.2 y.2) := by
    refine max_le ?_ ?_
    · refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      by_cases hi : i = (PA f j).i
      · subst hi; refine e1.trans ?_; gcongr
      · rw [rg_1 _ _ _ _ hi, rg_1 _ _ _ _ hi]
        have := dist_le_pi_dist x.1 y.1 i
        nlinarith
    · refine e2.trans ?_
      nlinarith
  constructor <;> nlinarith

theorem contrA_ex (hd : 0 < d) : ∃ f : ℕ → Fin d × T4, Contr (PA f) := by
  haveI : Inhabited (Fin d × T4) := ⟨(⟨0, hd⟩, 0)⟩
  choose l hl using fun K => blkd (d := d) K (List.finRange d)
  obtain ⟨f, hf⟩ := seq_ex l
  refine ⟨f, fun ε hε => ?_⟩
  -- angular estimate
  have h2 : ∀ K j, ∃ r, ∀ w : List (Fin 2), w.length = r → ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1,
      dist (tub w (shn j (PA f)) z).1 (tub w (shn j (PA f)) z').1 ≤ 8 * eta j + 2 * (1/2)^K := by
    intro K j
    obtain ⟨s, hs, hfs⟩ := hf K j
    refine ⟨(s - j) + (l K).length, fun w hw z hz z' hz' => ?_⟩
    have hη := eta_pos j
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have e1 := err1 f w j hz i
    have e2 := err1 f w j hz' i
    have hLL := LL_len f w j
    have e3 : dist (((LL f w j).foldr Gd z.1) i) (((LL f w j).foldr Gd z'.1) i) ≤ 2 * (1/2)^K := by
      rw [← List.take_append_drop (s - j) (LL f w j), List.foldr_append, List.foldr_append]
      refine (dist_le_pi_dist _ _ _).trans ((Gds_lip _ _ _).trans ?_)
      refine (dist_pi_le_iff (by positivity)).2 fun i' => ?_
      obtain ⟨m, hm⟩ := hl K ((LL f w j).drop (s - j)) (by
        refine List.ext_getElem (by simp [hLL, hw]) fun t h1 h2 => ?_
        rw [List.getElem_map, List.getElem_drop, LL_get, ← hfs t h2]; congr 1; omega) i' (List.mem_finRange i')
      exact Arc_diam (hm _) (hm _)
    calc _ ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ 4 * eta j + 2 * (1/2)^K + 4 * eta j := by rw [dist_comm] at e2; gcongr
      _ = _ := by ring
  -- full estimate
  have h3 : ∀ K j, ∃ r, ∀ w : List (Fin 2), w.length = r → ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1,
      dist (tub w (shn j (PA f)) z) (tub w (shn j (PA f)) z') ≤ 3 * eta j + 4 * (1/2)^K := by
    intro K j
    obtain ⟨r, hr⟩ := h2 K (j+1)
    refine ⟨r+1, fun w hw z hz z' hz' => ?_⟩
    cases w with
    | nil => simp at hw
    | cons κ w =>
      have h4 := hr w (by simpa using hw) z hz z' hz'
      simp only [tub_cons]
      refine (rgA_lip f j κ (tub_tc w _ hz) (tub_tc w _ hz')).2.trans ?_
      rw [eta_succ] at h4
      linarith
  have h4 : ∀ j K, ∃ r, ∀ w : List (Fin 2), w.length = r → ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1, ∀ i, i ≤ j →
      ∀ w' : List (Fin 2), w'.length = i →
      dist (tub (w' ++ w) (shn (j - i) (PA f)) z) (tub (w' ++ w) (shn (j - i) (PA f)) z') ≤ 2^i * (3 * eta j + 4 * (1/2)^K) := by
    intro j K
    obtain ⟨r, hr⟩ := h3 K j
    refine ⟨r, fun w hw z hz z' hz' i => ?_⟩
    induction i with
    | zero =>
      intro _ w' hw'
      rw [List.length_eq_zero_iff] at hw'; subst hw'
      have := hr w hw z hz z' hz'
      rw [List.nil_append, Nat.sub_zero, pow_zero, one_mul]; exact this
    | succ i ih =>
      intro hij w' hw'
      cases w' with
      | nil => simp at hw'
      | cons κ w' =>
        have h5 := ih (by omega) w' (by simpa using hw')
        rw [List.cons_append]
        simp only [tub_cons]
        rw [show j - (i+1) + 1 = j - i by omega]
        refine (rgA_lip f _ κ (tub_tc _ _ hz) (tub_tc _ _ hz')).1.trans ?_
        rw [pow_succ]; linarith
  -- choice of constants
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε by exact hε) (show (1/4:ℝ) < 1 by norm_num)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (8 * 2^j) by positivity) (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨r, hr⟩ := h4 j K
  refine ⟨j + r, fun w hw z hz z' hz' => ?_⟩
  have h5 := hr (w.drop j) (by simp [hw]) z hz z' hz' j le_rfl (w.take j) (by simp [hw])
  rw [List.take_append_drop, Nat.sub_self] at h5
  have h6 : shn 0 (PA f) = PA f := rfl
  rw [h6] at h5
  refine h5.trans ?_
  have e1 : (2:ℝ)^j * (3 * eta j) = 3/16 * (1/4)^j := by
    unfold eta
    have : (1/4:ℝ)^j = 2^j * (1/8)^j := by rw [← mul_pow]; norm_num
    rw [this]; ring
  have e2 : (2:ℝ)^j * (4 * (1/2)^K) ≤ ε / 2 := by
    have : (0:ℝ) < 2^j := by positivity
    calc (2:ℝ)^j * (4 * (1/2)^K) ≤ 2^j * (4 * (ε / (8 * 2^j))) := by gcongr
      _ = ε / 2 := by field_simp; ring
  rw [mul_add, e1]; linarith

end contrA

/-! ### contraction for the necklace tree -/
section contrB
variable {d : ℕ}

noncomputable def rpB : RP where
  s := 1
  ρ := 3/4
  δ := 1/32
  k := 1/2
  hs := by norm_num
  hδ := by norm_num
  hk := by norm_num
  hk1 := le_rfl
  h1 := by norm_num
  h2 := by norm_num
  h3 := by norm_num

noncomputable def PB (hd : 0 < d) : ℕ → Prm fam4 {0} d := fun k => ⟨rpB, rfl, ⟨k % d, Nat.mod_lt _ hd⟩, 0, rfl⟩

theorem contrB (hd : 0 < d) : Contr (PB hd) := by
  have h1 : ∀ (w : List (Fin 4)) (j : ℕ) (D : ℝ), 0 ≤ D → ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1, dist z z' ≤ D →
      dist (tub w (shn j (PB hd)) z) (tub w (shn j (PB hd)) z') ≤ D ∧
      (w ≠ [] → dist (tub w (shn j (PB hd)) z).2 (tub w (shn j (PB hd)) z').2 ≤ 13/16 * D) ∧
      ∀ t < w.length, dist ((tub w (shn j (PB hd)) z).1 (PB hd (j+t)).i) ((tub w (shn j (PB hd)) z').1 (PB hd (j+t)).i) ≤ 13/16 * D := by
    intro w
    induction w with
    | nil => intro j D hD z hz z' hz' h; exact ⟨h, fun h => absurd rfl h, fun t ht => by simp at ht⟩
    | cons κ w ih =>
      intro j D hD z hz z' hz' h
      obtain ⟨i1, i2, i3⟩ := ih (j+1) D hD z hz z' hz' h
      simp only [tub_cons]
      have hx := tub_tc w (shn (j+1) (PB hd)) hz
      have hy := tub_tc w (shn (j+1) (PB hd)) hz'
      generalize tub w (shn (j+1) (PB hd)) z = x at *
      generalize tub w (shn (j+1) (PB hd)) z' = y at *
      have e1 := rg_e1 (PB hd j) κ hx hy
      have e2 := rg_e2 (PB hd j) κ hx hy
      have a1 : (PB hd j).r.s = 1 := rfl
      have a2 : (PB hd j).r.ρ = 3/4 := rfl
      have a3 : (PB hd j).r.δ = 1/32 := rfl
      rw [a1, a2, a3] at e1
      rw [a2, a3] at e2
      have b1 : dist (x.1 (PB hd j).i) (y.1 (PB hd j).i) ≤ D := (dist_le_pi_dist _ _ _).trans ((le_max_left _ _).trans i1)
      have b3 : dist x.2 y.2 ≤ D := (le_max_right _ _).trans i1
      have c1 : dist ((rg (PB hd j) κ x).1 (PB hd j).i) ((rg (PB hd j) κ y).1 (PB hd j).i) ≤ 13/16 * D := by
        refine e1.trans ?_; linarith
      have c2 : dist (rg (PB hd j) κ x).2 (rg (PB hd j) κ y).2 ≤ 13/16 * D := by
        refine e2.trans ?_; linarith
      refine ⟨max_le ((dist_pi_le_iff hD).2 fun i => ?_) (by linarith), fun _ => c2, fun t ht => ?_⟩
      · by_cases hi : i = (PB hd j).i
        · subst hi; linarith
        · rw [rg_1 _ _ _ _ hi, rg_1 _ _ _ _ hi]
          exact (dist_le_pi_dist _ _ _).trans ((le_max_left _ _).trans i1)
      · by_cases hi : (PB hd (j+t)).i = (PB hd j).i
        · rw [hi]; exact c1
        · rw [rg_1 _ _ _ _ hi, rg_1 _ _ _ _ hi]
          cases t with
          | zero => exact absurd rfl hi
          | succ t =>
            have := i3 t (by simpa using ht)
            rwa [show j + 1 + t = j + (t+1) by ring] at this
  have h2 : ∀ (w : List (Fin 4)) (j : ℕ) (D : ℝ), 0 ≤ D → w.length = d → ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1, dist z z' ≤ D →
      dist (tub w (shn j (PB hd)) z) (tub w (shn j (PB hd)) z') ≤ 13/16 * D := by
    intro w j D hD hw z hz z' hz' h
    obtain ⟨-, i2, i3⟩ := h1 w j D hD z hz z' hz' h
    refine max_le ((dist_pi_le_iff (by positivity)).2 fun i => ?_) (i2 fun h => by subst h; simp at hw; omega)
    have hdj : ∃ t < d, (j + t) % d = i.val := by
      refine ⟨(i.val + (d - j % d)) % d, Nat.mod_lt _ hd, ?_⟩
      have h1 := Nat.mod_lt j hd
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h3 : j + (i.val + (d - j % d)) = i.val + d * (j / d + 1) := by
        have := Nat.div_add_mod j d
        rw [mul_add]; omega
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    obtain ⟨t, ht, hti⟩ := hdj
    have := i3 t (by rw [hw]; exact ht)
    have e : (PB hd (j+t)).i = i := Fin.ext hti
    rwa [e] at this
  have h3 : ∀ (n : ℕ) (w : List (Fin 4)) (j : ℕ), w.length = n * d → ∀ z ∈ tc d 1, ∀ z' ∈ tc d 1,
      dist (tub w (shn j (PB hd)) z) (tub w (shn j (PB hd)) z') ≤ (13/16)^n * 4 := by
    intro n
    have happ : ∀ (w w' : List (Fin 4)) (j : ℕ) (z : Mo d), tub (w ++ w') (shn j (PB hd)) z =
        tub w (shn j (PB hd)) (tub w' (shn (j + w.length) (PB hd)) z) := by
      intro w w'
      induction w with
      | nil => intro j z; rfl
      | cons κ w ih =>
        intro j z
        rw [List.cons_append, tub_cons, tub_cons, ih, List.length_cons, show j + 1 + w.length = j + (w.length + 1) by ring]
    induction n with
    | zero =>
      intro w j hw z hz z' hz'
      have : w = [] := List.length_eq_zero_iff.1 (by simpa using hw)
      subst this
      simp only [tub, id, pow_zero, one_mul]
      refine max_le ((dist_pi_le_iff (by norm_num)).2 fun i => ?_) ?_
      · rw [dist_eq_norm]
        have := AddCircle.norm_le_half_period (4:ℝ) (by norm_num) (x := z.1 i - z'.1 i)
        rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at this; linarith
      · have h1 := tc1 hz; have h2 := tc1 hz'
        simp only [abs_le] at h1 h2
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2.1, h2.2.2]
    | succ n ih =>
      intro w j hw z hz z' hz'
      have hw' : w.length = d + n * d := by rw [hw]; ring
      rw [← List.take_append_drop d w, happ, happ]
      have h4 := ih (w.drop d) (j + (w.take d).length) (by simp [hw']) z hz z' hz'
      have h5 := h2 (w.take d) j _ (by positivity) (by simp [hw']) _ (tub_tc _ _ hz) _ (tub_tc _ _ hz') h4
      rw [pow_succ]; linarith
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) (show (13/16:ℝ) < 1 by norm_num)
  refine ⟨n * d, fun w hw z hz z' hz' => (h3 n w 0 hw z hz z' hz').trans ?_⟩
  linarith

end contrB
end OMA.W

-- part 14
open Set Filter Topology OMA.S_mo_428999

namespace OMA.W

theorem qq_bd' {R : ℝ} (hR : 0 < R) (d : ℕ) {x : Fin (d+3) → ℝ} {B : ℝ} (hB : 0 ≤ B) (h1 : (qq R (d+1) x).1 ≤ B)
    (h2 : |(qq R (d+1) x).2| ≤ B) : ‖x‖ ≤ B + R * 2^(d+2) := by
  have hp : 0 < R * 2^(d+1) := by positivity
  by_cases h0 : -(R * 2^(d+1)) ≤ x 0
  · exact qq_bd hR (d+1) hB h1 h2 h0
  · push Not at h0
    have h3 := qq_bd hR (d+1) (x := rfx x) hB (by rw [qq_rfx]; exact h1) (by rw [qq_rfx]; exact h2)
      (by show _ ≤ - x 0; linarith)
    refine le_trans ?_ h3
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · have := norm_le_pi_norm (rfx x) 0
      simpa [rfx] using this
    · have := norm_le_pi_norm (rfx x) j.succ
      simpa [rfx, Fin.tail] using this

theorem mer_off {G : Type*} [Group G] (p : G) {w : ℝ × ℝ} (h : ¬ (w.2 = 0 ∧ w.1 ≤ 0)) :
    ∀ᶠ q in 𝓝 (w, w), mer p q.1 q.2 = 1 := by
  by_cases h2 : w.2 = 0
  · have h1 : 0 < w.1 := by by_contra hc; exact h ⟨h2, not_lt.1 hc⟩
    have ho : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [ev_mem ho h1] with q hq
    have : ¬ q.2.1 < 0 := not_lt.2 hq.2.le
    rw [mer, if_neg this, jmp_one]
  · have := sgn_ev (f := fun w : ℝ × ℝ => w.2) (x := w) (by fun_prop) h2
    filter_upwards [dup this] with q hq
    rw [mer, hq.1.trans hq.2.symm, jmp_self]

section base
variable {G : Type*} [Group G]

/-- the base system on the sphere -/
theorem bs_ex (p : G) {R : ℝ} (hR : 0 < R) (d : ℕ) {BB : ℝ} (hBB : R * 2^(d+2) < BB) :
    ∃ t : SphereModel (d+3) → SphereModel (d+3) → G,
      LS t ((fun y : Fin (d+3) → ℝ => (y : SphereModel (d+3))) '' {x | qq R (d+1) x = 0})ᶜ ∧
      (∀ x y : Fin (d+3) → ℝ, ‖x‖ < BB → ‖y‖ < BB → t x y = mer p (qq R (d+1) x) (qq R (d+1) y)) := by
  classical
  let sq : SphereModel (d+3) → ℝ × ℝ := fun a => OnePoint.elim a 0 (qq R (d+1))
  let sn : Set (SphereModel (d+3)) := (fun y : Fin (d+3) → ℝ => (y : SphereModel (d+3))) '' {x | ‖x‖ < BB}
  have hsn : ∀ x : Fin (d+3) → ℝ, (x : SphereModel (d+3)) ∈ sn ↔ ‖x‖ < BB := fun x =>
    ⟨fun ⟨y, hy, h⟩ => OnePoint.coe_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  refine ⟨fun a b => if a ∈ sn ∧ b ∈ sn then mer p (sq a) (sq b) else 1, ?_, ?_⟩
  · intro a ha
    by_cases h : a ∈ sn
    · obtain ⟨x, hx, rfl⟩ := h
      have hx0 : qq R (d+1) x ≠ 0 := fun h => ha ⟨x, h, rfl⟩
      have hB : IsOpen {x : Fin (d+3) → ℝ | ‖x‖ < BB} := isOpen_lt continuous_norm continuous_const
      obtain ⟨φ, hφ⟩ := ((mer_LS p).pb (f := qq R (d+1)) (W := {x | qq R (d+1) x ≠ 0})
        (fun y _ => (qq_cont _ _).continuousAt) (fun y hy => hy)) x hx0
      refine ⟨fun a => OnePoint.elim a 1 φ, ?_⟩
      rw [← coe_opEmb.map_diag (mem_univ x), eventually_map]
      filter_upwards [hφ, ev_mem hB hx] with q h1 h2
      rw [if_pos ⟨(hsn _).2 h2.1, (hsn _).2 h2.2⟩]
      exact h1
    · refine ⟨fun _ => 1, ?_⟩
      have key : ∀ᶠ q in 𝓝 (a, a), q.1 ∈ sn ∧ q.2 ∈ sn → mer p (sq q.1) (sq q.2) = 1 := by
        induction a using OnePoint.rec with
        | infty =>
          have h1 := inf_nhds (n := d+3) BB
          filter_upwards [ev_mem h1.2 (mem_of_mem_nhds h1.1)] with q hq h2
          obtain ⟨⟨x, hx, hx'⟩, -⟩ := h2
          exact absurd (hq.1 x hx'.symm) (not_lt.2 (le_of_lt hx))
        | coe x =>
          have hx : BB ≤ ‖x‖ := not_lt.1 fun h' => h ((hsn x).2 h')
          rw [← coe_opEmb.map_diag (mem_univ x), eventually_map]
          have h1 := mer_off p (w := qq R (d+1) x) (fun hc => by
            have := qq_bd' hR d (x := x) le_rfl hc.2 (by rw [hc.1]; simp)
            linarith)
          have h2 := (tendsto_diag ((qq_cont R (d+1)).continuousAt (x := x))).eventually h1
          filter_upwards [h2] with q hq _
          exact hq
      filter_upwards [key] with q hq
      split_ifs with h2
      · rw [hq h2]; simp
      · simp
  · intro x y hx hy
    show (if (x : SphereModel (d+3)) ∈ sn ∧ (y : SphereModel (d+3)) ∈ sn then _ else _) = _
    rw [if_pos ⟨(hsn _).2 hx, (hsn _).2 hy⟩]; rfl

end base

/-- a tree in the standard torus is wild -/
theorem wild_tree {M : ℕ} {F : Fam M} {B : Set T4} {d : ℕ} (hM : 2 ≤ M) {P : ℕ → Prm F B (d+1)} (hP : Contr P) :
    IsWildCantor ((fun y : Fin (d+3) → ℝ => (y : SphereModel (d+3))) '' (Ph 4 (d+1) '' Zt P)) := by
  classical
  have h4 : (0:ℝ) < 4 := by norm_num
  obtain ⟨b0, hb0⟩ := ((isCompact_tc (d+1) (7/2)).image (Ph_cont 4 (d+1))).isBounded.exists_norm_le
  set BB : ℝ := max b0 (4 * 2^(d+2)) + 1 with hBB
  have hb1 : ∀ z ∈ tc (d+1) (7/2), ‖Ph 4 (d+1) z‖ < BB := fun z hz => by
    have := hb0 _ ⟨z, hz, rfl⟩; have := le_max_left b0 (4 * 2^(d+2)); linarith
  obtain ⟨t, ht, ht2⟩ := bs_ex r2 h4 d (BB := BB) (by have := le_max_right b0 (4 * 2^(d+2)); linarith)
  obtain ⟨S, hS, hS2⟩ := tree_ex (staS5 (d+1) B) P (σ := (r2, 0)) ⟨r2_mem, rfl⟩
  set e : Unit → Mo (d+1) → SphereModel (d+3) := fun _ z => (Ph 4 (d+1) z : SphereModel (d+3)) with he
  have hemb4 : OpEmb (e ()) (tb (d+1) 4) :=
    (Ph_opEmb h4 (d+1)).comp (coe_opEmb (n := d+3)) (fun _ _ => mem_univ _)
  have hemb : ∀ k, OpEmb (e k) (tb (d+1) 2) := fun k => hemb4.mono (isOpen_tb _ _) (tb_mono (by norm_num))
  have H : FillOK e (tc (d+1) 1) (tb (d+1) (3/2)) (tc (d+1) (3/2)) (tb (d+1) 2) :=
    { emb := hemb
      disj := fun _ _ _ _ _ _ _ => rfl
      hO := isOpen_tb _ _
      hKO := tc_sub_tb (by norm_num)
      hOC := tb_sub_tc le_rfl
      hC := isCompact_tc _ _
      hC2 := tc_sub_tb (by norm_num) }
  have hZ : CS (Ph 4 (d+1) '' Zt P) := Zt_CS' hM hP ((Ph_opEmb h4 (d+1)).mono (isOpen_tb _ _) (tb_mono (by norm_num)))
  have hte : ∀ z z' : Mo (d+1), z ∈ tc (d+1) (7/2) → z' ∈ tc (d+1) (7/2) → t (e () z) (e () z') = mer r2 z.2 z'.2 := by
    intro z z' hz hz'
    have h1 := (qq_Ph h4 (d+1) (z := z) (lt_of_le_of_lt hz (by norm_num))).1
    have h2 := (qq_Ph h4 (d+1) (z := z') (lt_of_le_of_lt hz' (by norm_num))).1
    rw [he]
    simp only
    rw [ht2 _ _ (hb1 z hz) (hb1 z' hz'), h1, h2]
  have hT := fill_LS H (t := t) (U := univ) (g := fun _ _ => 1) (s := fun _ => S) (L := fun _ => Zt P) ?_ (fun _ => hS) ?_
  · have hZ' : (⋃ k, e k '' Zt P) = (fun y : Fin (d+3) → ℝ => (y : SphereModel (d+3))) '' (Ph 4 (d+1) '' Zt P) := by
      rw [image_image]; ext x; simp [he]
    rw [hZ'] at hT
    have hlp : ∀ x, ((0 : Fin (d+1) → T4), lp (7/2) x) ∈ tc (d+1) (7/2) ∧ ((0 : Fin (d+1) → T4), lp (7/2) x) ∉ tb (d+1) (3/2) := by
      intro x
      have h1 := absCS x
      constructor
      · refine norm_le_iff'.2 ⟨?_, ?_⟩
        · show |7/2 * Cc x| ≤ _
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 7/2)]; linarith [abs_Cc_le x]
        · show |7/2 * Ss x| ≤ _
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 7/2)]; linarith [abs_Ss_le x]
      · intro hc
        obtain ⟨h2, h3⟩ := norm_lt_iff'.1 hc
        have h2' : |7/2 * Cc x| < 3/2 := h2
        have h3' : |7/2 * Ss x| < 3/2 := h3
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 7/2)] at h2' h3'
        linarith
    refine wild_of (n := d+3) (by omega) hZ (hT.mono fun x hx => ⟨trivial, hx⟩) r2_ne (r := 7/2) (by norm_num)
      (γ := fun x => e () (0, lp (7/2) x)) ?_ ?_ ?_
    · have := Ph_cont 4 (d+1)
      have h5 : Continuous fun x => ((0 : Fin (d+1) → T4), lp (7/2) x) := continuous_const.prodMk (lp_cont _)
      exact OnePoint.continuous_coe.comp (this.comp h5)
    · rintro x ⟨_, ⟨z, hz, rfl⟩, hzx⟩
      have hz1 : z ∈ tc (d+1) 1 := Zt_sub _ hz
      have := hemb4.2.2.1 (tc_sub_tb (by norm_num) hz1) (tc_sub_tb (by norm_num) (hlp x).1) hzx
      rw [this] at hz1
      exact (hlp x).2 (tc_sub_tb (by norm_num) hz1)
    · intro x _
      refine Eventually.of_forall fun q => ?_
      have : ∀ k, e () (0, lp (7/2) q.1) ∉ e k '' tb (d+1) (3/2) := by
        rintro k ⟨z, hz, hzx⟩
        have := hemb4.2.2.1 (tb_mono (by norm_num) hz) (tc_sub_tb (by norm_num) (hlp q.1).1) hzx
        rw [this] at hz
        exact (hlp q.1).2 hz
      simp only [pb]
      rw [fill_out (fun k => Or.inl (this k)), hte _ _ (hlp _).1 (hlp _).1]
  · refine ht.mono ?_
    rintro x ⟨-, hx⟩ ⟨y, hy, rfl⟩
    have hy0 : qq 4 (d+1) y = 0 := hy
    have h1 := Ph_qq h4 (d+1) (x := y) (by rw [hy0]; simpa using h4)
    refine hx (mem_iUnion.2 ⟨(), (aa 4 (d+1) y, qq 4 (d+1) y), ?_, ?_⟩)
    · show ‖qq 4 (d+1) y‖ ≤ 1; rw [hy0]; simp
    · simp only [he]; rw [h1]
  · rintro k z ⟨hz2, hz1⟩
    have hz1' : 1 < ‖z.2‖ := not_le.1 hz1
    have ho : IsOpen {z : Mo (d+1) | 1 < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ev_mem ho hz1', ev_mem (isOpen_tb (d+1) 2) hz2] with q h1 h2
    have h3 : tb (d+1) 2 ⊆ tc (d+1) (7/2) := tb_sub_tc (by norm_num)
    show t (e () q.1) (e () q.2) = _
    rw [hte _ _ (h3 h2.1) (h3 h2.2), gau, hS2 _ _ (fun h => absurd h.1 (not_lt.2 h1.1.le)), stdM_zero]
    simp

end OMA.W

-- part 15
open Set Filter Topology OMA.S_mo_428999

namespace OMA.W

/-! ### reflections of tubes -/
section refl
variable {d : ℕ}

abbrev Ty (d : ℕ) := Option (Fin d × T4)

def Rt : Ty d → Mo d → Mo d
  | none, z => (z.1, (z.2.1, -z.2.2))
  | some p, z => (Function.update z.1 p.1 (p.2 - z.1 p.1), z.2)

theorem Rt_norm (ty : Ty d) (z : Mo d) : ‖(Rt ty z).2‖ = ‖z.2‖ := by
  cases ty with
  | none => simp [Rt, Prod.norm_def]
  | some p => rfl

theorem Rt_inv (ty : Ty d) (z : Mo d) : Rt ty (Rt ty z) = z := by
  cases ty with
  | none => simp [Rt]
  | some p => simp [Rt]

theorem Rt_cont (ty : Ty d) : Continuous (Rt ty) := by
  cases ty with
  | none => unfold Rt; fun_prop
  | some p =>
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.update continuous_fst p.1 (by fun_prop)

noncomputable def lift4 (a : T4) : ℝ := (exists_rep a).choose
theorem lift4_spec (a : T4) : ((lift4 a : ℝ) : T4) = a := (exists_rep a).choose_spec.2.2

/-- path of axes -/
noncomputable def axp (a0 a1 : T4) (s : ℝ) : T4 :=
  ((lift4 a0 + (lift4 a1 - lift4 a0) * max 0 (min 1 (2 * s - 1)) : ℝ) : T4)

theorem axp_cont (a0 a1 : T4) : Continuous (axp a0 a1) := by unfold axp; fun_prop
theorem axp_0 (a0 a1 : T4) {s : ℝ} (h : s ≤ 1/2) : axp a0 a1 s = a0 := by
  have : max 0 (min 1 (2 * s - 1)) = 0 := max_eq_left (by rw [min_le_iff]; right; linarith)
  rw [axp, this, mul_zero, add_zero, lift4_spec]
theorem axp_1 (a0 a1 : T4) {s : ℝ} (h : 1 ≤ s) : axp a0 a1 s = a1 := by
  have : max 0 (min 1 (2 * s - 1)) = (1:ℝ) := by
    rw [min_eq_left (by linarith)]; norm_num
  rw [axp, this, mul_one, add_sub_cancel, lift4_spec]

variable {B : Set T4}

/-- node reflection -/
noncomputable def Nd (P : Prm fam2 B d) : Ty d → Mo d → Mo d
  | none, z => Rt none z
  | some p, z => open Classical in if p.1 = P.i then
      (Function.update z.1 P.i (axp (P.β + P.β) p.2 ‖z.2‖ - z.1 P.i), z.2) else Rt (some p) z

noncomputable def cty (P : Prm fam2 B d) : Ty d → Fin 2 → Ty d
  | none, κ => if κ = 0 then none else some (P.i, 0)
  | some p, _ => open Classical in if p.1 = P.i then some (P.i, ((2:ℝ):T4)) else some p

theorem Nd_norm (P : Prm fam2 B d) (ty : Ty d) (z : Mo d) : ‖(Nd P ty z).2‖ = ‖z.2‖ := by
  cases ty with
  | none => exact Rt_norm none z
  | some p =>
    by_cases h : p.1 = P.i
    · simp only [Nd, if_pos h]
    · simp only [Nd, if_neg h]; exact Rt_norm (some p) z

theorem Nd_inv (P : Prm fam2 B d) (ty : Ty d) (z : Mo d) : Nd P ty (Nd P ty z) = z := by
  cases ty with
  | none => exact Rt_inv none z
  | some p =>
    by_cases h : p.1 = P.i
    · simp [Nd, h]
    · simp only [Nd, if_neg h]; exact Rt_inv (some p) z

theorem Nd_cont (P : Prm fam2 B d) (ty : Ty d) : Continuous (Nd P ty) := by
  cases ty with
  | none => exact Rt_cont none
  | some p =>
    by_cases h : p.1 = P.i
    · have : Nd P (some p) = fun z => (Function.update z.1 P.i (axp (P.β + P.β) p.2 ‖z.2‖ - z.1 P.i), z.2) := by
        funext z; simp only [Nd, if_pos h]
      rw [this]
      have h1 : Continuous fun z : Mo d => axp (P.β + P.β) p.2 ‖z.2‖ := (axp_cont _ _).comp (by fun_prop)
      refine Continuous.prodMk (Continuous.update continuous_fst _ ?_) continuous_snd
      exact h1.sub (by fun_prop)
    · have : Nd P (some p) = Rt (some p) := by funext z; simp only [Nd, if_neg h]
      rw [this]; exact Rt_cont _

theorem Nd_out (P : Prm fam2 B d) (ty : Ty d) {z : Mo d} (hz : 1 ≤ ‖z.2‖) : Nd P ty z = Rt ty z := by
  cases ty with
  | none => rfl
  | some p =>
    by_cases h : p.1 = P.i
    · simp only [Nd, if_pos h, axp_1 _ _ hz, Rt]; rw [h]
    · simp only [Nd, if_neg h]

theorem rg_2 (P : Prm fam2 B d) (κ : Fin 2) (x : Mo d) : (rg P κ x).2 =
    if fam2.odd κ then (P.r.k*(P.r.δ*x.2.2), P.r.k*((P.r.ρ+P.r.δ*x.2.1)*Ss (x.1 P.i)))
    else (P.r.k*((P.r.ρ+P.r.δ*x.2.1)*Ss (x.1 P.i)), P.r.k*(P.r.δ*x.2.2)) := by
  simp [rg, ringM, dm, ring3]

theorem two_two : ((2:ℝ):T4) + ((2:ℝ):T4) = 0 := by
  rw [← AddCircle.coe_add]
  have := coe_add4 0
  rw [zero_add] at this
  rw [show (2:ℝ)+2 = 4 by norm_num, this]; simp

theorem c2 (κ : Fin 2) : fam2.c κ + fam2.c κ = 0 := by
  fin_cases κ
  · show fam2.c 0 + fam2.c 0 = 0
    have : fam2.c 0 = 0 := by simp [fam2]
    rw [this, add_zero]
  · show fam2.c 1 + fam2.c 1 = 0
    have : fam2.c 1 = ((2:ℝ):T4) := by simp [fam2]
    rw [this, two_two]

theorem Mo_ext {x y : Mo d} (i : Fin d) (h1 : x.1 i = y.1 i) (h2 : ∀ j, j ≠ i → x.1 j = y.1 j) (h3 : x.2 = y.2) : x = y := by
  refine Prod.ext (funext fun j => ?_) h3
  by_cases h : j = i
  · rw [h, h1]
  · exact h2 j h

theorem rg_Rt_ne (P : Prm fam2 B d) (κ : Fin 2) {p : Fin d × T4} (h : p.1 ≠ P.i) (z : Mo d) :
    rg P κ (Rt (some p) z) = Rt (some p) (rg P κ z) := by
  refine Mo_ext P.i ?_ (fun j hj => ?_) ?_
  · have : (Rt (some p) z).1 P.i = z.1 P.i := Function.update_of_ne h.symm _ _
    rw [rg_1i, this]
    have h2 : (Rt (some p) (rg P κ z)).1 P.i = (rg P κ z).1 P.i := Function.update_of_ne h.symm _ _
    rw [h2, rg_1i]; rfl
  · rw [rg_1 _ _ _ _ hj]
    by_cases hj2 : j = p.1
    · subst hj2; simp only [Rt, Function.update_self]; rw [rg_1 _ _ _ _ hj]
    · simp only [Rt, Function.update_of_ne hj2]; rw [rg_1 _ _ _ _ hj]
  · have : (Rt (some p) z).1 P.i = z.1 P.i := Function.update_of_ne h.symm _ _
    show _ = (rg P κ z).2
    rw [rg_2, rg_2, this]; rfl

theorem Nd_rg (P : Prm fam2 B d) (ty : Ty d) (κ : Fin 2) {z : Mo d} (hz : z ∈ tb d 2) :
    Nd P ty (rg P κ z) = rg P κ (Rt (cty P ty κ) z) := by
  have hn : ‖(rg P κ z).2‖ ≤ 1/2 := le_of_lt (rg_in P κ hz)
  cases ty with
  | none =>
    fin_cases κ
    · show Rt none (rg P 0 z) = rg P 0 (Rt none z)
      refine Mo_ext P.i ?_ (fun j hj => ?_) ?_
      · show (rg P 0 z).1 P.i = _
        rw [rg_1i, rg_1i]; rfl
      · show (rg P 0 z).1 j = _
        rw [rg_1 _ _ _ _ hj, rg_1 _ _ _ _ hj]; rfl
      · have ho : fam2.odd 0 = false := rfl
        show ((rg P 0 z).2.1, -(rg P 0 z).2.2) = _
        rw [rg_2, rg_2, ho]; simp [Rt]
    · show Rt none (rg P 1 z) = rg P 1 (Rt (some (P.i, 0)) z)
      have e1 : (Rt (some (P.i, (0:T4))) z).1 P.i = - z.1 P.i := by simp [Rt]
      refine Mo_ext P.i ?_ (fun j hj => ?_) ?_
      · show (rg P 1 z).1 P.i = _
        rw [rg_1i, rg_1i, e1, (Cc_neg _).1]; rfl
      · show (rg P 1 z).1 j = _
        rw [rg_1 _ _ _ _ hj, rg_1 _ _ _ _ hj]; simp [Rt, Function.update_of_ne hj]
      · have ho : fam2.odd 1 = true := rfl
        show ((rg P 1 z).2.1, -(rg P 1 z).2.2) = _
        rw [rg_2, rg_2, ho, e1, (Cc_neg _).2]; simp [Rt]
  | some p =>
    by_cases h : p.1 = P.i
    · have e0 : cty P (some p) κ = some (P.i, ((2:ℝ):T4)) := by simp [cty, h]
      rw [e0]
      have e1 : (Rt (some (P.i, ((2:ℝ):T4))) z).1 P.i = ((2:ℝ):T4) - z.1 P.i := by simp [Rt]
      have e2 : Nd P (some p) (rg P κ z) = (Function.update (rg P κ z).1 P.i (P.β + P.β - (rg P κ z).1 P.i), (rg P κ z).2) := by
        simp only [Nd, if_pos h, axp_0 _ _ hn]
      rw [e2]
      refine Mo_ext P.i ?_ (fun j hj => ?_) ?_
      · simp only [Function.update_self]
        rw [rg_1i, rg_1i, e1, (Cc_neg_two _).1]
        have e3 : ∀ x : ℝ, ((P.r.s * (x * -Cc (z.1 P.i)) : ℝ) : T4) = - ((P.r.s * (x * Cc (z.1 P.i)) : ℝ) : T4) := by
          intro x; rw [← AddCircle.coe_neg]; congr 1; ring
        rw [e3]
        have e4 := c2 κ
        have e5 : fam2.c κ = - fam2.c κ := eq_neg_of_add_eq_zero_left e4
        have e6 : (Rt (some (P.i, ((2:ℝ):T4))) z).2 = z.2 := rfl
        rw [e6]
        conv_rhs => rw [e5]
        abel
      · simp only [Function.update_of_ne hj]
        rw [rg_1 _ _ _ _ hj, rg_1 _ _ _ _ hj]; simp [Rt, Function.update_of_ne hj]
      · show (rg P κ z).2 = _
        rw [rg_2, rg_2, e1, (Cc_neg_two _).2]; rfl
    · have e0 : cty P (some p) κ = some p := by simp [cty, h]
      rw [e0, rg_Rt_ne P κ h]
      simp only [Nd, if_neg h]

/-- finite stage -/
noncomputable def Hk : ℕ → (ℕ → Prm fam2 B d) → Ty d → Mo d → Mo d
  | 0, _, ty => Rt ty
  | k+1, P, ty => fun x => open Classical in
      if h : ∃ q : Fin 2 × Mo d, q.2 ∈ tc d 1 ∧ rg (P 0) q.1 q.2 = x then
        rg (P 0) h.choose.1 (Hk k (sh1 P) (cty (P 0) ty h.choose.1) h.choose.2) else Nd (P 0) ty x

theorem Hk_rg (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) (κ : Fin 2) {z : Mo d} (hz : z ∈ tc d 1) :
    Hk (k+1) P ty (rg (P 0) κ z) = rg (P 0) κ (Hk k (sh1 P) (cty (P 0) ty κ) z) := by
  have h : ∃ q : Fin 2 × Mo d, q.2 ∈ tc d 1 ∧ rg (P 0) q.1 q.2 = rg (P 0) κ z := ⟨(κ, z), hz, rfl⟩
  obtain ⟨h1, h2⟩ := rg_inj (P 0) (tc12 h.choose_spec.1) (tc12 hz) h.choose_spec.2
  rw [Hk]; simp only; rw [dif_pos h, h1, h2]

theorem Hk_no (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) {x : Mo d} (hx : x ∉ Lv 1 P) :
    Hk (k+1) P ty x = Nd (P 0) ty x := by
  rw [Hk]; simp only; rw [dif_neg]
  rintro ⟨⟨κ, z⟩, hz, rfl⟩
  exact hx (mem_iUnion.2 ⟨κ, z, hz, rfl⟩)

theorem Lv1_in (P : ℕ → Prm fam2 B d) {x : Mo d} (hx : x ∈ Lv 1 P) : ‖x.2‖ < 1 := by
  obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 hx
  have : ‖(rg (P 0) κ z).2‖ < 1/2 := rg_in (P 0) κ (tc12 hz)
  linarith

theorem Hk_out (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) {x : Mo d} (hx : 1 ≤ ‖x.2‖) : Hk k P ty x = Rt ty x := by
  cases k with
  | zero => rfl
  | succ k => rw [Hk_no k P ty fun h => absurd (Lv1_in P h) (not_lt.2 hx), Nd_out _ _ hx]

theorem Hk_rg' (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) (κ : Fin 2) {z : Mo d} (hz : z ∈ tb d 2) :
    Hk (k+1) P ty (rg (P 0) κ z) = rg (P 0) κ (Hk k (sh1 P) (cty (P 0) ty κ) z) := by
  by_cases h : z ∈ tc d 1
  · exact Hk_rg k P ty κ h
  · have h' : 1 < ‖z.2‖ := not_le.1 h
    rw [Hk_no, Hk_out k _ _ h'.le, Nd_rg _ _ _ hz]
    intro hc
    obtain ⟨κ', z', hz', he⟩ := mem_iUnion.1 hc
    obtain ⟨-, h2⟩ := rg_inj (P 0) (tc12 hz') hz he
    exact h (h2 ▸ hz')

theorem Hk_tc (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) {x : Mo d} (hx : x ∈ tc d 1) : Hk k P ty x ∈ tc d 1 := by
  induction k generalizing P ty x with
  | zero => show ‖(Rt ty x).2‖ ≤ 1; rw [Rt_norm]; exact hx
  | succ k ih =>
    by_cases h : x ∈ Lv 1 P
    · obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 h
      rw [Hk_rg _ _ _ _ hz]
      exact tb_sub_tc (by norm_num) (rg_in (P 0) κ (tc12 (ih _ _ hz)))
    · rw [Hk_no _ _ _ h]; show ‖_‖ ≤ 1; rw [Nd_norm]; exact hx

theorem Hk_inv (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) (x : Mo d) : Hk k P ty (Hk k P ty x) = x := by
  induction k generalizing P ty x with
  | zero => exact Rt_inv ty x
  | succ k ih =>
    by_cases h : x ∈ Lv 1 P
    · obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 h
      rw [Hk_rg _ _ _ _ hz, Hk_rg _ _ _ _ (Hk_tc _ _ _ hz), ih]
    · rw [Hk_no _ _ _ h, Hk_no, Nd_inv]
      intro hc
      obtain ⟨κ, z, hz, he⟩ := mem_iUnion.1 hc
      apply h
      have h1 : x = rg (P 0) κ (Rt (cty (P 0) ty κ) z) := by
        rw [← Nd_rg _ _ _ (tc12 hz)]
        have he' : rg (P 0) κ z = Nd (P 0) ty x := he
        rw [he', Nd_inv]
      rw [h1]
      refine mem_iUnion.2 ⟨κ, _, ?_, rfl⟩
      show ‖_‖ ≤ 1; rw [Rt_norm]; exact hz

theorem Hk_cont (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) : Continuous (Hk k P ty) := by
  induction k generalizing P ty with
  | zero => exact Rt_cont ty
  | succ k ih =>
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ Lv 1 P
    · obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 h
      have hO := rg_opEmb (P 0) κ
      have hz2 := tc12 hz
      rw [ContinuousAt, ← hO.map_nhds hz2, tendsto_map'_iff]
      have h1 : ContinuousAt (fun z => rg (P 0) κ (Hk k (sh1 P) (cty (P 0) ty κ) z)) z :=
        ContinuousAt.comp (g := rg (P 0) κ) (hO.2.1 _ (tc12 (Hk_tc _ _ _ hz))) (ih _ _).continuousAt
      have h2 : ContinuousAt (Hk (k+1) P ty ∘ rg (P 0) κ) z := by
        refine h1.congr ?_
        filter_upwards [(isOpen_tb d 2).mem_nhds hz2] with y hy
        exact (Hk_rg' k P ty κ hy).symm
      exact h2
    · have : ∀ᶠ y in 𝓝 x, Hk (k+1) P ty y = Nd (P 0) ty y := by
        filter_upwards [(Lv_compact 1 P).isClosed.isOpen_compl.mem_nhds h] with y hy
        exact Hk_no _ _ _ hy
      exact ((Nd_cont (P 0) ty).continuousAt).congr (by filter_upwards [this] with y hy; exact hy.symm)

theorem Hk_Lv (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) {x : Mo d} (hx : x ∈ Lv k P) : Hk k P ty x ∈ Lv k P := by
  induction k generalizing P ty x with
  | zero => exact Hk_tc 0 P ty hx
  | succ k ih =>
    obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 hx
    rw [Hk_rg _ _ _ _ (Lv_sub _ _ hz)]
    exact mem_iUnion.2 ⟨κ, _, ih _ _ hz, rfl⟩

theorem Hk_step (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) {x : Mo d} (hx : x ∉ Lv k P) :
    Hk (k+1) P ty x = Hk k P ty x := by
  induction k generalizing P ty x with
  | zero =>
    have : 1 < ‖x.2‖ := not_le.1 hx
    rw [Hk_out _ _ _ this.le, Hk_out _ _ _ this.le]
  | succ k ih =>
    by_cases h : x ∈ Lv 1 P
    · obtain ⟨κ, z, hz, rfl⟩ := mem_iUnion.1 h
      rw [Hk_rg _ _ _ _ hz, Hk_rg _ _ _ _ hz, ih]
      exact fun hc => hx (mem_iUnion.2 ⟨κ, z, hc, rfl⟩)
    · rw [Hk_no _ _ _ h, Hk_no _ _ _ h]

theorem Hk_add (k j : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) {x : Mo d} (hx : x ∉ Lv k P) :
    Hk (k+j) P ty x = Hk k P ty x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← ih]; exact Hk_step (k+j) P ty fun h => hx (Lv_anti P (Nat.le_add_right k j) h)

theorem Hk_word (w : List (Fin 2)) (k : ℕ) (P : ℕ → Prm fam2 B d) (ty : Ty d) (hk : w.length ≤ k) {x : Mo d}
    (hx : x ∈ tub w P '' tc d 1) : Hk k P ty x ∈ tub w P '' tc d 1 := by
  induction w generalizing k P ty x with
  | nil =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨_, Hk_tc k P ty hz, rfl⟩
  | cons κ w ih =>
    obtain ⟨z, hz, rfl⟩ := hx
    cases k with
    | zero => simp at hk
    | succ k =>
      show Hk (k+1) P ty (rg (P 0) κ (tub w (sh1 P) z)) ∈ _
      rw [Hk_rg _ _ _ _ (tub_tc w _ hz)]
      obtain ⟨z', hz', h⟩ := ih k (sh1 P) (cty (P 0) ty κ) (by simpa using hk) ⟨z, hz, rfl⟩
      exact ⟨z', hz', by show rg (P 0) κ (tub w (sh1 P) z') = _; rw [h]⟩

/-- the limit reflection of the tube -/
theorem refl_ex {P : ℕ → Prm fam2 B d} (hP : Contr P) (ty : Ty d) : ∃ H : Mo d → Mo d, Continuous H ∧
    (∀ x, H (H x) = x) ∧ (∀ x ∈ Zt P, H x = x) ∧ (∀ x, 1 ≤ ‖x.2‖ → H x = Rt ty x) ∧ ∀ x ∈ tc d 1, H x ∈ tc d 1 := by
  classical
  let H : Mo d → Mo d := fun x => if h : ∃ k, x ∉ Lv k P then Hk (Nat.find h) P ty x else x
  have hH : ∀ k x, x ∉ Lv k P → H x = Hk k P ty x := by
    intro k x hx
    have h : ∃ k, x ∉ Lv k P := ⟨k, hx⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.find_min' h hx)
    simp only [H]
    rw [dif_pos h, ← Hk_add (Nat.find h) j P ty (Nat.find_spec h), ← hj]
  have hZ : ∀ x ∈ Zt P, H x = x := by
    intro x hx
    simp only [H]
    rw [dif_neg]
    push Not
    exact mem_iInter.1 hx
  have hnZ : ∀ x, x ∉ Zt P → ∃ k, x ∉ Lv k P := by
    intro x hx; simpa [Zt] using hx
  have hword : ∀ (w : List (Fin 2)) x, x ∈ tub w P '' tc d 1 → H x ∈ tub w P '' tc d 1 := by
    intro w x hx
    by_cases h : x ∈ Zt P
    · rw [hZ x h]; exact hx
    · obtain ⟨k, hk⟩ := hnZ x h
      have hk' : x ∉ Lv (k + w.length) P := fun h => hk (Lv_anti P (Nat.le_add_right _ _) h)
      rw [hH _ x hk']
      exact Hk_word w _ P ty (Nat.le_add_left _ _) hx
  refine ⟨H, ?_, ?_, hZ, ?_, fun x hx => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ Zt P
    · rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨k, hk⟩ := hP (ε/2) (by linarith)
      obtain ⟨w, hw, z, hz, rfl⟩ := mem_Zt_word k h
      have hz1 : z ∈ tb d 1 := by
        rw [Zt_eq] at hz
        obtain ⟨κ, z', hz', rfl⟩ := mem_iUnion.1 hz
        exact tb_mono (by norm_num) (rg_in _ κ (tc12 (Zt_sub _ hz')))
      have ho := (tub_opEmb w P).1.isOpen_image (isOpen_tb d 1) (tb_mono (by norm_num))
      filter_upwards [ho.mem_nhds ⟨z, hz1, rfl⟩] with y hy
      rw [hZ _ h]
      obtain ⟨y', hy', he⟩ := hword w y (image_mono (tb_sub_tc le_rfl) hy)
      rw [← he]
      have := hk w hw y' hy' z (tb_sub_tc le_rfl hz1)
      linarith
    · obtain ⟨k, hk⟩ := hnZ x h
      refine (Hk_cont k P ty).continuousAt.congr ?_
      filter_upwards [(Lv_compact k P).isClosed.isOpen_compl.mem_nhds hk] with y hy
      exact (hH k y hy).symm
  · intro x
    by_cases h : x ∈ Zt P
    · rw [hZ x h, hZ x h]
    · obtain ⟨k, hk⟩ := hnZ x h
      rw [hH k x hk, hH k, Hk_inv]
      intro hc
      have := Hk_Lv k P ty hc
      rw [Hk_inv] at this; exact hk this
  · intro x hx
    by_cases h : x ∈ Lv 0 P
    · have h1 : x ∉ Lv 1 P := fun h => absurd (Lv1_in P h) (not_lt.2 hx)
      rw [hH 1 x h1, Hk_out _ _ _ hx]
    · rw [hH 0 x h]; rfl
  · have := hword [] x ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h⟩ := this
    rw [← h]; exact hy

end refl
end OMA.W

-- part 16
open Set Filter Topology OMA.S_mo_428999

namespace OMA.W

/-- homeomorphisms of space that agree off a compact set extend to homotopic homeomorphisms of the sphere -/
theorem homotopic_ext {n : ℕ} (f g : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {r : ℝ} (h : ∀ x, r < ‖x‖ → f x = g x) :
    ContinuousMap.Homotopic (f.onePointCongr : C(SphereModel n, SphereModel n)) (g.onePointCongr : C(SphereModel n, SphereModel n)) := by
  let K : ↥unitInterval × (Fin n → ℝ) → (Fin n → ℝ) := fun p => f p.2 + (p.1:ℝ) • (g p.2 - f p.2)
  have hK : Continuous K := by
    have := f.continuous; have := g.continuous
    exact (f.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul ((g.continuous.comp continuous_snd).sub (f.continuous.comp continuous_snd)))
  let L : ↥unitInterval × SphereModel n → SphereModel n := fun p =>
    OnePoint.elim p.2 (OnePoint.infty : SphereModel n) (fun x => (K (p.1, x) : SphereModel n))
  have hL : Continuous L := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, x⟩
    induction x using OnePoint.rec with
    | infty =>
      have h1 : ContinuousAt (fun p : ↥unitInterval × SphereModel n => g.onePointCongr p.2) (s, OnePoint.infty) := by
        have := g.onePointCongr.continuous
        fun_prop
      refine h1.congr ?_
      have h2 := inf_nhds (n := n) r
      have h3 : ∀ᶠ p : ↥unitInterval × SphereModel n in 𝓝 (s, OnePoint.infty), p.2 ∈
          {x : OnePoint (Fin n → ℝ) | ∀ y : Fin n → ℝ, x = (y : OnePoint (Fin n → ℝ)) → r < ‖y‖} :=
        continuousAt_snd.eventually h2.1
      filter_upwards [h3] with p hp
      obtain ⟨u, x⟩ := p
      induction x using OnePoint.rec with
      | infty => rfl
      | coe y =>
        have h4 := h y (hp y rfl)
        show ((g y : Fin n → ℝ) : SphereModel n) = ((f y + (u:ℝ) • (g y - f y) : Fin n → ℝ) : SphereModel n)
        rw [h4]; simp
    | coe y =>
      have ho : IsOpenEmbedding (Prod.map id (fun y : Fin n → ℝ => (y : SphereModel n)) :
          ↥unitInterval × (Fin n → ℝ) → ↥unitInterval × SphereModel n) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      show Tendsto L (𝓝 (Prod.map id (fun y : Fin n → ℝ => (y : SphereModel n)) (s, y))) _
      rw [← ho.map_nhds_eq, tendsto_map'_iff]
      exact (OnePoint.continuous_coe.comp hK).continuousAt
  refine ⟨⟨⟨L, hL⟩, ?_, ?_⟩⟩
  · intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y => show ((f y + ((0:ℝ)) • (g y - f y) : Fin n → ℝ) : SphereModel n) = ((f y : Fin n → ℝ) : SphereModel n); simp
  · intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y => show ((f y + ((1:ℝ)) • (g y - f y) : Fin n → ℝ) : SphereModel n) = ((g y : Fin n → ℝ) : SphereModel n); simp

def refH (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun i => if i.val = 0 then Homeomorph.neg ℝ else Homeomorph.refl ℝ

theorem refH_eq (n : ℕ) (x : Fin (n+1) → ℝ) : refH (n+1) x = rfx x := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [refH, rfx]
  · simp [refH, rfx, Fin.tail]

theorem partA {n : ℕ} (hn : 3 ≤ n) : ∃ Z : Set (SphereModel n), IsWildCantor Z ∧ AmbientlyReversible Z := by
  classical
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h4 : (0:ℝ) < 4 := by norm_num
  obtain ⟨f, hf⟩ := contrA_ex (d := e+1) (by omega)
  obtain ⟨H, hHc, hHi, hHZ, hHo, hHt⟩ := refl_ex hf (some (0, ((2:ℝ):T4)))
  refine ⟨(fun y : Fin (e+3) → ℝ => (y : SphereModel (e+3))) '' (Ph 4 (e+1) '' Zt (PA f)), wild_tree le_rfl hf, ?_⟩
  let h0 : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ) := fun x =>
    if ‖qq 4 (e+1) x‖ ≤ 1 then Ph 4 (e+1) (H (aa 4 (e+1) x, qq 4 (e+1) x)) else rfx x
  have hrc : Continuous (rfx : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ)) := by
    have : (rfx : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ)) = refH (e+3) := by funext x; exact (refH_eq _ x).symm
    rw [this]; exact (refH _).continuous
  have h1 : ∀ x, ‖qq 4 (e+1) x‖ < 4 → h0 x = Ph 4 (e+1) (H (aa 4 (e+1) x, qq 4 (e+1) x)) := by
    intro x hx
    by_cases h : ‖qq 4 (e+1) x‖ ≤ 1
    · simp only [h0, if_pos h]
    · simp only [h0, if_neg h]
      rw [hHo _ (not_le.1 h).le]
      conv_lhs => rw [← Ph_qq h4 (e+1) hx]
      exact rfx_Ph 4 e _
  have hnc : Continuous fun x : Fin (e+3) → ℝ => ‖qq 4 (e+1) x‖ := (qq_cont 4 (e+1)).norm
  have hc : Continuous h0 := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : ‖qq 4 (e+1) x‖ < 4
    · have h2 : ContinuousAt (fun x => Ph 4 (e+1) (H (aa 4 (e+1) x, qq 4 (e+1) x))) x := by
        refine ContinuousAt.comp (g := fun z => Ph 4 (e+1) (H z)) ((Ph_cont _ _).comp hHc).continuousAt ?_
        exact (aa_cont h4 (e+1) h).prodMk (qq_cont _ _).continuousAt
      refine h2.congr ?_
      filter_upwards [(isOpen_lt hnc continuous_const).mem_nhds h] with y hy
      exact (h1 y hy).symm
    · refine hrc.continuousAt.congr ?_
      have h' : 1 < ‖qq 4 (e+1) x‖ := by linarith [not_lt.1 h]
      filter_upwards [(isOpen_lt continuous_const hnc).mem_nhds h'] with y hy
      simp only [h0]; rw [if_neg (not_le.2 hy)]
  have hrr : ∀ x : Fin (e+3) → ℝ, rfx (rfx x) = x := by
    intro x; funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [rfx]
    · simp [rfx, Fin.tail]
  have hi : ∀ x, h0 (h0 x) = x := by
    intro x
    by_cases h : ‖qq 4 (e+1) x‖ ≤ 1
    · have h2 : h0 x = Ph 4 (e+1) (H (aa 4 (e+1) x, qq 4 (e+1) x)) := by simp only [h0, if_pos h]
      have h3 : ‖(H (aa 4 (e+1) x, qq 4 (e+1) x)).2‖ ≤ 1 := hHt _ h
      have h5 := qq_Ph h4 (e+1) (z := H (aa 4 (e+1) x, qq 4 (e+1) x)) (by linarith)
      rw [h2, h1 _ (by rw [h5.1]; linarith), h5.1, h5.2]
      have : ((H (aa 4 (e+1) x, qq 4 (e+1) x)).1, (H (aa 4 (e+1) x, qq 4 (e+1) x)).2) = H (aa 4 (e+1) x, qq 4 (e+1) x) := rfl
      rw [this, hHi]
      exact Ph_qq h4 (e+1) (by linarith)
    · have h2 : h0 x = rfx x := by simp only [h0, if_neg h]
      have h3 : ¬ ‖qq 4 (e+1) (rfx x)‖ ≤ 1 := by rw [qq_rfx]; exact h
      rw [h2]; simp only [h0, if_neg h3]; exact hrr x
  let h : (Fin (e+3) → ℝ) ≃ₜ (Fin (e+3) → ℝ) := ⟨⟨h0, h0, hi, hi⟩, hc, hc⟩
  refine ⟨h.onePointCongr, ?_, ?_⟩
  · refine homotopic_ext h (refH (e+3)) (r := 1 + 4 * 2^(e+2)) fun x hx => ?_
    show h0 x = _
    rw [refH_eq]
    have : ¬ ‖qq 4 (e+1) x‖ ≤ 1 := fun hc => by
      obtain ⟨a1, a2⟩ := norm_le_iff'.1 hc
      exact absurd (qq_bd' h4 e zero_le_one ((le_abs_self _).trans a1) a2) (not_le.2 hx)
    simp only [h0, if_neg this]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    show ((h0 (Ph 4 (e+1) z) : Fin (e+3) → ℝ) : SphereModel (e+3)) = _
    have hz1 : ‖z.2‖ ≤ 1 := Zt_sub _ hz
    have h5 := qq_Ph h4 (e+1) (z := z) (by linarith)
    rw [h1 _ (by rw [h5.1]; linarith), h5.1, h5.2, hHZ z hz]

end OMA.W

-- part 17
open Set Filter Topology

namespace OMA.W

section nc
variable {Q1 Q2 : Type*} [Group Q1] [Group Q2] [Fintype Q1] [Fintype Q2] [DecidableEq Q1] [DecidableEq Q2]

def nn (z : Q1 × Q2) : ZMod 2 := if z = 1 then 1 else 0

theorem z2 (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

def act1 : Q1 →* Equiv.Perm (Q1 × Q2 → ZMod 2) where
  toFun q := ⟨fun f z => f (q⁻¹ * z.1, z.2), fun f z => f (q * z.1, z.2), fun f => by funext z; simp, fun f => by funext z; simp⟩
  map_one' := by ext f z; simp
  map_mul' q q' := by ext f z; simp [mul_assoc]

def act2 : Q2 →* Equiv.Perm (Q1 × Q2 → ZMod 2) where
  toFun q := ⟨fun f z => f (z.1, q⁻¹ * z.2) + nn (z.1, q⁻¹ * z.2) + nn z,
    fun f z => f (z.1, q * z.2) + nn (z.1, q * z.2) + nn z, fun f => by
      funext z; simp only [inv_mul_cancel_left, Prod.mk.eta]
      calc _ = f z + (nn z + nn z) + (nn (z.1, q * z.2) + nn (z.1, q * z.2)) := by ring
        _ = f z := by rw [z2, z2]; ring, fun f => by
      funext z; simp only [mul_inv_cancel_left, Prod.mk.eta]
      calc _ = f z + (nn z + nn z) + (nn (z.1, q⁻¹ * z.2) + nn (z.1, q⁻¹ * z.2)) := by ring
        _ = f z := by rw [z2, z2]; ring⟩
  map_one' := by
    apply Equiv.ext; intro f; funext z
    show f (z.1, 1⁻¹ * z.2) + nn (z.1, 1⁻¹ * z.2) + nn z = f z
    rw [inv_one, one_mul, add_assoc, z2, add_zero]
  map_mul' q q' := by
    apply Equiv.ext; intro f; funext z
    show f (z.1, (q * q')⁻¹ * z.2) + nn (z.1, (q * q')⁻¹ * z.2) + nn z =
      f (z.1, q'⁻¹ * (q⁻¹ * z.2)) + nn (z.1, q'⁻¹ * (q⁻¹ * z.2)) + nn (z.1, q⁻¹ * z.2) + nn (z.1, q⁻¹ * z.2) + nn z
    rw [mul_inv_rev, mul_assoc]
    rw [add_assoc (f _ + nn _) (nn (z.1, q⁻¹ * z.2)), z2, add_zero]

def PH : Monoid.Coprod Q1 Q2 →* Equiv.Perm (Q1 × Q2 → ZMod 2) := Monoid.Coprod.lift act1 act2

theorem nc_key (w : Monoid.Coprod Q1 Q2) :
    (∀ f z, PH w f z = f ((Monoid.Coprod.fst w)⁻¹ * z.1, (Monoid.Coprod.snd w)⁻¹ * z.2) + PH w 0 z) ∧
    (∀ z1, ∑ z2, PH w 0 (z1, z2) = 0) ∧
    (∀ z2, ∑ z1, PH w 0 (z1, z2) = (if z2 = 1 then 1 else 0) + (if z2 = Monoid.Coprod.snd w then 1 else 0)) := by
  induction w using Monoid.Coprod.induction_on with
  | inl q =>
    have h : ∀ f z, PH (Q2 := Q2) (Monoid.Coprod.inl q) f z = f (q⁻¹ * z.1, z.2) := fun f z => by
      simp [PH, act1]
    refine ⟨fun f z => ?_, fun z1 => ?_, fun z' => ?_⟩
    · rw [h, h]; simp
    · simp [h]
    · simp only [h, Pi.zero_apply, Finset.sum_const_zero, Monoid.Coprod.snd_apply_inl]; exact (z2 _).symm
  | inr q =>
    have h : ∀ f z, PH (Q1 := Q1) (Monoid.Coprod.inr q) f z = f (z.1, q⁻¹ * z.2) + nn (z.1, q⁻¹ * z.2) + nn z := fun f z => by
      simp [PH, act2]
    refine ⟨fun f z => ?_, fun z1 => ?_, fun z' => ?_⟩
    · rw [h, h]; simp [add_assoc]
    · simp only [h, Pi.zero_apply, zero_add, Finset.sum_add_distrib]
      have : ∑ x, nn (z1, q⁻¹ * x) = ∑ x, nn (z1, x) := Equiv.sum_comp (Equiv.mulLeft q⁻¹) (fun x => nn (z1, x))
      rw [this, z2]
    · simp only [h, Pi.zero_apply, zero_add, Finset.sum_add_distrib, nn, Prod.mk_eq_one]
      have h1 : ∀ c : Prop, ∀ [Decidable c], ∑ x : Q1, (if x = 1 ∧ c then (1 : ZMod 2) else 0) = if c then 1 else 0 := by
        intro c _
        by_cases hc : c <;> simp [hc]
      rw [h1, h1]
      have : q⁻¹ * z' = 1 ↔ z' = q := by rw [inv_mul_eq_one]; exact eq_comm
      simp only [this, Monoid.Coprod.snd_apply_inr]
      rw [add_comm]; congr
  | mul a b ha hb =>
    obtain ⟨a1, a2, a3⟩ := ha
    obtain ⟨b1, b2, b3⟩ := hb
    have h0 : ∀ z, PH (a * b) 0 z = PH b 0 ((Monoid.Coprod.fst a)⁻¹ * z.1, (Monoid.Coprod.snd a)⁻¹ * z.2) + PH a 0 z := by
      intro z; rw [map_mul, Equiv.Perm.mul_apply, a1]
    refine ⟨fun f z => ?_, fun z1 => ?_, fun z' => ?_⟩
    · rw [h0, map_mul, Equiv.Perm.mul_apply, a1, b1]
      simp [mul_assoc, add_assoc]
    · simp only [h0, Finset.sum_add_distrib, a2, add_zero]
      have := Equiv.sum_comp (Equiv.mulLeft (Monoid.Coprod.snd a)⁻¹) (fun x => PH b 0 ((Monoid.Coprod.fst a)⁻¹ * z1, x))
      simp only [Equiv.coe_mulLeft] at this
      rw [this, b2]
    · simp only [h0, Finset.sum_add_distrib, a3]
      have := Equiv.sum_comp (Equiv.mulLeft (Monoid.Coprod.fst a)⁻¹) (fun x => PH b 0 (x, (Monoid.Coprod.snd a)⁻¹ * z'))
      simp only [Equiv.coe_mulLeft] at this
      rw [this, b3]
      have e1 : (Monoid.Coprod.snd a)⁻¹ * z' = 1 ↔ z' = Monoid.Coprod.snd a := by rw [inv_mul_eq_one]; exact eq_comm
      have e2 : (Monoid.Coprod.snd a)⁻¹ * z' = Monoid.Coprod.snd b ↔ z' = Monoid.Coprod.snd (a * b) := by
        rw [inv_mul_eq_iff_eq_mul, map_mul]
      simp only [e1, e2]
      calc _ = (if z' = 1 then (1 : ZMod 2) else 0) + (if z' = Monoid.Coprod.snd (a * b) then 1 else 0)
          + ((if z' = Monoid.Coprod.snd a then 1 else 0) + (if z' = Monoid.Coprod.snd a then 1 else 0)) := by ring
        _ = _ := by rw [z2, add_zero]

theorem half_ex {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] {x : Q} (h1 : x * x = 1) (h2 : x ≠ 1) :
    ∃ T : Finset Q, (∀ F : Q → ZMod 2, ∑ z ∈ T, (F (x * z) + F z) = ∑ z, F z) ∧
      ∑ z ∈ T, ((if z = 1 then (1 : ZMod 2) else 0) + (if z = x then 1 else 0)) = 1 := by
  let e := Fintype.equivFin Q
  have hx : ∀ z, x * (x * z) = z := fun z => by rw [← mul_assoc, h1, one_mul]
  have hne : ∀ z, e (x * z) ≠ e z := fun z h => h2 (mul_eq_right.1 (e.injective h))
  refine ⟨Finset.univ.filter fun z => e z < e (x * z), fun F => ?_, ?_⟩
  · rw [Finset.sum_add_distrib, add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => e z < e (x * z)) F]
    congr 1
    refine Finset.sum_nbij' (fun z => x * z) (fun z => x * z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, not_lt] at hz ⊢
      exact hz.le
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, not_lt] at hz ⊢
      exact lt_of_le_of_ne hz (hne z)
    · intro z _; exact hx z
    · intro z _; exact hx z
    · intro z _; rfl
  · rw [Finset.sum_filter, Finset.sum_eq_add (1 : Q) x h2.symm]
    · rw [h1, mul_one]
      rcases lt_or_gt_of_ne (hne 1) with h | h
      · rw [mul_one] at h
        rw [if_neg (not_lt.2 h.le), if_pos h]; simp [h2]
      · rw [mul_one] at h
        rw [if_pos h, if_neg (not_lt.2 h.le)]; simp [h2.symm]
    · rintro z _ ⟨h3, h4⟩
      simp [h3, h4]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- two involutions of different factors have no commuting preimages in the free product -/
theorem NC {D1 D2 : Monoid.Coprod Q1 Q2} (h : D1 * D2 = D2 * D1) {x : Q1} {y : Q2}
    (h1 : Monoid.Coprod.fst D1 = x) (h2 : Monoid.Coprod.snd D1 = 1) (h3 : Monoid.Coprod.fst D2 = 1)
    (h4 : Monoid.Coprod.snd D2 = y) (hx : x * x = 1) (hx1 : x ≠ 1) (hy : y * y = 1) (hy1 : y ≠ 1) : False := by
  obtain ⟨T1, t1, -⟩ := half_ex hx hx1
  obtain ⟨T2, t2, t2'⟩ := half_ex hy hy1
  obtain ⟨a1, a2, a3⟩ := nc_key D1
  obtain ⟨b1, b2, b3⟩ := nc_key D2
  rw [h1, h2] at a1
  rw [h3, h4] at b1
  rw [h4] at b3
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have key : ∀ z1 z2, PH D2 0 (x * z1, z2) + PH D2 0 (z1, z2) = PH D1 0 (z1, y * z2) + PH D1 0 (z1, z2) := by
    intro z1 z2'
    have e1 : PH (D1 * D2) 0 (z1, z2') = PH (D2 * D1) 0 (z1, z2') := by rw [h]
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, a1 (PH D2 0), b1 (PH D1 0), hxi, hyi] at e1
    simp only [inv_one, one_mul] at e1
    have e2 := z2 (PH D1 0 (z1, z2'))
    have e3 := z2 (PH D2 0 (z1, z2'))
    calc _ = (PH D2 0 (x * z1, z2') + PH D1 0 (z1, z2')) + PH D1 0 (z1, z2') + PH D2 0 (z1, z2') := by
          rw [add_assoc (PH D2 0 (x * z1, z2')), e2, add_zero]
      _ = PH D1 0 (z1, y * z2') + (PH D2 0 (z1, z2') + PH D2 0 (z1, z2')) + PH D1 0 (z1, z2') := by rw [e1]; ring
      _ = _ := by rw [e3, add_zero]
  have s1 : ∑ z2 ∈ T2, ∑ z1 ∈ T1, (PH D2 0 (x * z1, z2) + PH D2 0 (z1, z2)) = 1 := by
    rw [← t2']
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [t1 (fun z1 => PH D2 0 (z1, z')), b3]
  have s2 : ∑ z2 ∈ T2, ∑ z1 ∈ T1, (PH D1 0 (z1, y * z2) + PH D1 0 (z1, z2)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z1 _ => ?_
    rw [t2 (fun z' => PH D1 0 (z1, z')), a2]
  have : (1 : ZMod 2) = 0 := by
    rw [← s1, ← s2]
    exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z1 _ => key z1 z'
  exact absurd this (by decide)

end nc
end OMA.W

-- part 18
open Set Filter Topology

namespace OMA.W

/-! ### a single wall -/
section wall
variable {X G : Type*} [TopologicalSpace X] [Group G]

noncomputable def wal (h r : X → ℝ) (p : G) : X → X → G := fun z z' =>
  jmp (if r z' < 0 then p else 1) (decide (0 < h z)) (decide (0 < h z'))

theorem wal_LS {h r : X → ℝ} (hh : Continuous h) (hr : Continuous r) (p : G) :
    LS (wal h r p) {z | ¬ (h z = 0 ∧ r z = 0)} := by
  intro w hw
  by_cases h0 : h w = 0
  · have h1 : r w ≠ 0 := fun h1 => hw ⟨h0, h1⟩
    refine ⟨fun z => if decide (0 < h z) then (if r w < 0 then p else 1) else 1, ?_⟩
    filter_upwards [dup (lt_ev (r := 0) (f := r) hr.continuousAt h1)] with q hq
    have := hq.2
    simp only [decide_eq_decide] at this
    simp only [wal, jmp, this]
  · refine ⟨fun _ => 1, ?_⟩
    filter_upwards [dup (sgn_ev (f := h) hh.continuousAt h0)] with q hq
    simp [wal, hq.1, hq.2]

theorem wal_off {h r : X → ℝ} (hh : Continuous h) (hr : Continuous r) (p : G) {w : X}
    (hw : ¬ (h w = 0 ∧ r w ≤ 0)) : ∀ᶠ q in 𝓝 (w, w), wal h r p q.1 q.2 = 1 := by
  by_cases h0 : h w = 0
  · have h1 : 0 < r w := by by_contra hc; exact hw ⟨h0, not_lt.1 hc⟩
    filter_upwards [ev_mem (isOpen_lt continuous_const hr) h1] with q hq
    rw [wal, if_neg (not_lt.2 (le_of_lt hq.2)), jmp_one]
  · filter_upwards [dup (sgn_ev (f := h) hh.continuousAt h0)] with q hq
    simp [wal, hq.1, hq.2]

end wall

/-! ### the system of one ring -/
section ring1
variable {d : ℕ} {B : Set T4}

noncomputable def hgt (κ : Fin 4) (z : Mo d) : ℝ := if fam4.odd κ then z.2.1 else z.2.2
noncomputable def tgt (κ : Fin 4) (z : Mo d) : ℝ := if fam4.odd κ then z.2.2 else z.2.1
noncomputable def rad (i : Fin d) (κ : Fin 4) (z : Mo d) : ℝ := ‖z.1 i - fam4.c κ‖ + |tgt κ z| / (1/2) - 3/4

theorem hgt_cont (κ : Fin 4) : Continuous (hgt (d := d) κ) := by unfold hgt; split_ifs <;> fun_prop
theorem tgt_cont (κ : Fin 4) : Continuous (tgt (d := d) κ) := by unfold tgt; split_ifs <;> fun_prop
theorem rad_cont (i : Fin d) (κ : Fin 4) : Continuous (rad i κ) := by
  have := tgt_cont (d := d) κ
  unfold rad; fun_prop

theorem rgB_1 (P : Prm fam4 {0} d) (hr : P.r = rpB) (κ : Fin 4) (x : Mo d) :
    (rg P κ x).1 P.i = fam4.c κ + (((3/4 + 1/32 * x.2.1) * Cc (x.1 P.i) : ℝ) : T4) := by
  have hβ : P.β = 0 := P.hβ
  rw [rg_1i, hβ, hr, add_zero]
  show _ + ((1 * ((3/4 + 1/32 * x.2.1) * Cc (x.1 P.i)) : ℝ) : T4) = _
  rw [one_mul]

theorem rgB_h (P : Prm fam4 {0} d) (hr : P.r = rpB) (κ : Fin 4) (x : Mo d) :
    hgt κ (rg P κ x) = 1/2 * (1/32 * x.2.2) ∧ tgt κ (rg P κ x) = 1/2 * ((3/4 + 1/32 * x.2.1) * Ss (x.1 P.i)) := by
  have h1 : P.r.k = 1/2 := by rw [hr]; rfl
  have h2 : P.r.δ = 1/32 := by rw [hr]; rfl
  have h3 : P.r.ρ = 3/4 := by rw [hr]; rfl
  unfold hgt tgt
  cases ho : fam4.odd κ <;> simp [rg, ringM, dm, ring3, ho, h1, h2, h3]

theorem rgB_h' (P : Prm fam4 {0} d) (hr : P.r = rpB) {κ κ' : Fin 4} (ho : fam4.odd κ' ≠ fam4.odd κ) (x : Mo d) :
    hgt κ' (rg P κ x) = 1/2 * ((3/4 + 1/32 * x.2.1) * Ss (x.1 P.i)) ∧ tgt κ' (rg P κ x) = 1/2 * (1/32 * x.2.2) := by
  obtain ⟨h1, h2⟩ := rgB_h P hr κ x
  unfold hgt tgt at *
  cases ho1 : fam4.odd κ <;> cases ho2 : fam4.odd κ' <;> simp [ho1, ho2] at ho h1 h2 ⊢ <;> exact ⟨h2, h1⟩

theorem R_bd {t : ℝ} (h : |t| ≤ 2) : 0 < 3/4 + 1/32 * t ∧ 3/4 + 1/32 * t < 1 := by
  have := abs_le.1 h; constructor <;> linarith

theorem rgB_rad (P : Prm fam4 {0} d) (hr : P.r = rpB) (κ : Fin 4) {x : Mo d} (hx : x ∈ tb d 2) :
    rad P.i κ (rg P κ x) = 1/32 * x.2.1 := by
  obtain ⟨h1, h2⟩ := R_bd (norm_lt_iff'.1 hx).1.le
  rw [rad, (rgB_h P hr κ x).2, rgB_1 P hr, add_sub_cancel_left]
  have h3 := abs_Cc_le (x.1 P.i)
  rw [norm_coe (by rw [abs_mul, abs_of_pos h1]; nlinarith [abs_nonneg (Cc (x.1 P.i))]), abs_mul, abs_mul, abs_mul,
    abs_of_pos h1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have := absCS (x.1 P.i)
  linear_combination (3/4 + 1/32 * x.2.1) * this

noncomputable def sysD (i : Fin d) (κ : Fin 4) : Mo d → Mo d → S5 := wal (hgt κ) (rad i κ) r2

theorem sysD_own (P : Prm fam4 {0} d) (hr : P.r = rpB) (κ : Fin 4) {x y : Mo d} (hy : y ∈ tb d 2) :
    sysD P.i κ (rg P κ x) (rg P κ y) = mer r2 x.2 y.2 := by
  unfold sysD wal mer
  rw [rgB_rad P hr κ hy, (rgB_h P hr κ x).1, (rgB_h P hr κ y).1]
  have e1 : (1/32 * y.2.1 < 0) ↔ y.2.1 < 0 := by constructor <;> intro h <;> linarith
  have e2 : ∀ t : ℝ, (0 < 1/2 * (1/32 * t)) ↔ 0 < t := fun t => by constructor <;> intro h <;> linarith
  simp only [e1, e2]

theorem sysD_core (P : Prm fam4 {0} d) (hr : P.r = rpB) (κ : Fin 4) {z : Mo d} (h1 : hgt κ z = 0) (h2 : rad P.i κ z = 0) :
    z ∈ rg P κ '' tc d 1 := by
  obtain ⟨a, ha1, ha2, ha⟩ := exists_rep (z.1 P.i - fam4.c κ)
  have hna : ‖z.1 P.i - fam4.c κ‖ = |a| := by rw [← ha, norm_coe (abs_le.2 ⟨ha1.le, ha2⟩)]
  set b := tgt κ z / (1/2) with hb
  have hab : |a| + |b| = 3/4 := by
    rw [rad, hna] at h2
    rw [hb, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
  obtain ⟨x, hx1, hx2⟩ := polar_exists a b (by rw [hab]; norm_num)
  rw [hab] at hx1 hx2
  refine ⟨(Function.update z.1 P.i x, 0), by simp [tc], ?_⟩
  have e0 : (Function.update z.1 P.i x : Fin d → T4) P.i = x := Function.update_self _ _ _
  have e1 := rgB_h P hr κ (Function.update z.1 P.i x, 0)
  have e2 := rgB_1 P hr κ (Function.update z.1 P.i x, 0)
  simp only [e0, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, ← hx1, ← hx2, ha] at e1 e2
  refine Mo_ext P.i ?_ (fun j hj => ?_) ?_
  · rw [e2]; abel
  · rw [rg_1 _ _ _ _ hj]; exact Function.update_of_ne hj _ _
  · obtain ⟨e3, e4⟩ := e1
    have e5 : 1/2 * b = tgt κ z := by rw [hb]; ring
    rw [e5] at e4
    rw [← h1] at e3
    unfold hgt at e3
    unfold tgt at e4
    cases ho : fam4.odd κ <;> simp only [ho, Bool.false_eq_true, if_false, if_true] at e3 e4
    · exact Prod.ext e4 e3
    · exact Prod.ext e3 e4

/-- the system of one ring filled with a tree -/
theorem ringsys {P : ℕ → Prm fam4 {0} d} (hr : ∀ j, (P j).r = rpB) (κ : Fin 4) :
    ∃ τ : Mo d → Mo d → S5, LS τ (rg (P 0) κ '' Zt (sh1 P))ᶜ ∧
      (∀ z, 1 ≤ ‖z.2‖ → ∀ᶠ q in 𝓝 (z, z), τ q.1 q.2 = 1) ∧
      (∀ z z' : Mo d, ‖z.2‖ = 5/4 → ‖z'.2‖ = 5/4 → τ (rg (P 0) κ z) (rg (P 0) κ z') = mer r2 z.2 z'.2) ∧
      ∀ κ', κ' ≠ κ → ∀ z ∈ tb d 2, ∀ z' ∈ tb d 2,
        τ (rg (P 0) κ' z) (rg (P 0) κ' z') = sysD (P 0).i κ (rg (P 0) κ' z) (rg (P 0) κ' z') := by
  obtain ⟨S, hS, hS2⟩ := tree_ex (staS5 d {0}) (sh1 P) (σ := (r2, 0)) ⟨r2_mem, rfl⟩
  have H : FillOK (fun _ : Unit => rg (P 0) κ) (tc d 1) (tb d (3/2)) (tc d (3/2)) (tb d 2) :=
    { emb := fun _ => rg_opEmb (P 0) κ
      disj := fun _ _ _ _ _ _ _ => rfl
      hO := isOpen_tb _ _
      hKO := tc_sub_tb (by norm_num)
      hOC := tb_sub_tc le_rfl
      hC := isCompact_tc _ _
      hC2 := tc_sub_tb (by norm_num) }
  have h32 : tb d (3/2) ⊆ tb d 2 := tb_mono (by norm_num)
  refine ⟨fill (sysD (P 0).i κ) (fun _ : Unit => rg (P 0) κ) (tb d (3/2)) (fun _ _ => 1) (fun _ => S), ?_, ?_, ?_, ?_⟩
  · have h1 := fill_LS H (t := sysD (P 0).i κ) (U := univ) (g := fun _ _ => 1) (s := fun _ => S) (L := fun _ => Zt (sh1 P))
      ?_ (fun _ => hS) ?_
    · refine h1.mono fun x hx => ⟨trivial, fun hc => hx ?_⟩
      obtain ⟨_, hc⟩ := mem_iUnion.1 hc
      exact hc
    · refine (wal_LS (hgt_cont κ) (rad_cont _ κ) r2).mono ?_
      rintro x ⟨-, hx⟩ ⟨h1, h2⟩
      exact hx (mem_iUnion.2 ⟨(), sysD_core (P 0) (hr 0) κ h1 h2⟩)
    · rintro _ z ⟨hz2, hz1⟩
      have hz1' : 1 < ‖z.2‖ := not_le.1 hz1
      have ho : IsOpen {z : Mo d | 1 < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ev_mem ho hz1', ev_mem (isOpen_tb d 2) hz2] with q h1 h2
      show sysD (P 0).i κ (rg (P 0) κ q.1) (rg (P 0) κ q.2) = _
      rw [sysD_own _ (hr 0) _ h2.2, gau, hS2 _ _ (fun h => absurd h.1 (not_lt.2 h1.1.le)), stdM_zero]
      simp
  · intro z hz
    have ho : IsOpen {z : Mo d | 1/2 < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
    have h2 : ∀ᶠ q in 𝓝 (z, z), sysD (P 0).i κ q.1 q.2 = 1 := by
      refine wal_off (hgt_cont κ) (rad_cont _ κ) r2 ?_
      rintro ⟨h1, h2⟩
      have h3 : 1 ≤ |tgt κ z| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hz
        unfold hgt at h1; unfold tgt
        cases ho : fam4.odd κ <;> simp only [ho, Bool.false_eq_true, if_false, if_true] at h1 ⊢ <;>
          rw [h1, abs_zero] at hz <;> rcases hz with hz | hz <;> first | exact hz | (norm_num at hz)
      unfold rad at h2
      have := norm_nonneg (z.1 (P 0).i - fam4.c κ)
      have e : |tgt κ z| / (1/2) = 2 * |tgt κ z| := by ring
      rw [e] at h2; linarith
    filter_upwards [h2, ev_mem ho (show 1/2 < ‖z.2‖ by linarith)] with q h3 h4
    rw [fill_out, h3]
    intro _
    left
    rintro ⟨y, hy, he⟩
    have h5 : ‖(rg (P 0) κ y).2‖ < 1/2 := rg_in (P 0) κ (h32 hy)
    have he' : rg (P 0) κ y = q.1 := he
    rw [he'] at h5
    exact absurd h4.1 (not_lt.2 h5.le)
  · intro z z' hz hz'
    have e1 := fill_eq H (t := sysD (P 0).i κ) (g := fun _ _ => 1) (s := fun _ => S) (k := ())
      (show z ∈ tb d (3/2) by show ‖z.2‖ < _; rw [hz]; norm_num) (show z' ∈ tb d (3/2) by show ‖z'.2‖ < _; rw [hz']; norm_num)
    rw [e1, gau, hS2 _ _ (fun h => by rw [hz] at h; norm_num at h), stdM_zero]; simp
  · intro κ' hκ z hz z' hz'
    rw [fill_out]
    intro _
    left
    rintro ⟨y, hy, he⟩
    exact hκ (rg_disj (P 0) (h32 hy) hz he).symm

end ring1

/-! ### separating two sheets -/
section sheets
variable {G : Type*} [Group G] {n : ℕ}

theorem proj_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K)
    {S : Set (X × Y)} (hS : IsClosed S) : IsClosed {y | ∃ x ∈ K, (x, y) ∈ S} := by
  have h : {y | ∃ x ∈ K, (x, y) ∈ S} = Prod.snd '' (S ∩ K ×ˢ (univ : Set Y)) := by
    ext y; constructor
    · rintro ⟨x, h1, h2⟩; exact ⟨(x, y), ⟨h2, h1, trivial⟩, rfl⟩
    · rintro ⟨⟨x, y'⟩, ⟨h1, h2, _⟩, rfl⟩; exact ⟨x, h2, h1⟩
  haveI := isCompact_iff_compactSpace.1 hK
  have h2 : {y | ∃ x ∈ K, (x, y) ∈ S} = Prod.snd '' ((fun p : K × Y => ((p.1 : X), p.2)) ⁻¹' S) := by
    ext y; constructor
    · rintro ⟨x, h1, h2⟩; exact ⟨(⟨x, h1⟩, y), h2, rfl⟩
    · rintro ⟨⟨x, y'⟩, h1, rfl⟩; exact ⟨x, x.2, h1⟩
  rw [h2]
  exact isClosedMap_snd_of_compactSpace _ (hS.preimage (by fun_prop))

theorem one_sheet (hn : 3 ≤ n) {H : (Fin n → ℝ) → (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hH : OpEmb H D)
    (hΓ : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ D ∧ H p.1 = p.2})
    {τ : (Fin n → ℝ) → (Fin n → ℝ) → G} {Bk E0 : Set (Fin n → ℝ)} (hB : IsCompact Bk) (hBD : Bk ⊆ D)
    (hfix : ∀ x ∈ Bk, H x = x) (hτ : LS τ Bkᶜ) (hE : IsCompact E0) (hsupp : ∀ a b, a ∉ E0 → τ a b = 1) :
    ∃ g : (Fin n → ℝ) → G, ∃ C ⊆ D, IsClosed C ∧ Bk ⊆ C ∧ ∀ x ∉ C, ∀ᶠ q in 𝓝 (x, x), gau g τ q.1 q.2 = 1 := by
  classical
  have hinv := hH.2.2.1.leftInvOn_invFunOn
  set iv := Function.invFunOn H D
  let β : (Fin n → ℝ) → (Fin n → ℝ) → G := fun y y' => if y ∈ H '' D ∧ y' ∈ H '' D then τ (iv y) (iv y') else 1
  have hβe : ∀ x ∈ D, ∀ x' ∈ D, β (H x) (H x') = τ x x' := by
    intro x hx x' hx'
    simp only [β]
    rw [if_pos ⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩⟩, hinv hx, hinv hx']
  have hβ : LS β Bkᶜ := by
    intro y hy
    by_cases h : y ∈ H '' D
    · obtain ⟨x, hx, rfl⟩ := h
      have hxB : x ∉ Bk := fun h => hy (by rw [hfix x h]; exact h)
      obtain ⟨φ, hφ⟩ := hτ x hxB
      refine ⟨fun y => φ (iv y), ?_⟩
      rw [← hH.map_diag hx, eventually_map]
      filter_upwards [hφ, ev_mem hH.1 hx] with q h1 h2
      rw [hβe _ h2.1 _ h2.2, hinv h2.1, hinv h2.2, h1]
    · refine ⟨fun _ => 1, ?_⟩
      have hcl : IsClosed (Prod.snd '' ({p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ D ∧ H p.1 = p.2} ∩ E0 ×ˢ univ)) := by
        have : (Prod.snd '' ({p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ D ∧ H p.1 = p.2} ∩ E0 ×ˢ univ)) =
            {y | ∃ x ∈ E0, (x, y) ∈ {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ D ∧ H p.1 = p.2}} := by
          ext y; constructor
          · rintro ⟨⟨x, y'⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨x, h2.1, h1⟩
          · rintro ⟨x, h1, h2⟩; exact ⟨(x, y), ⟨h2, h1, trivial⟩, rfl⟩
        rw [this]
        exact proj_closed hE hΓ
      have hyn : y ∉ (Prod.snd '' ({p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ D ∧ H p.1 = p.2} ∩ E0 ×ˢ univ)) := by
        rintro ⟨⟨x, y'⟩, ⟨h1, h2⟩, h3⟩
        simp only at h3; subst h3
        exact h ⟨x, h1.1, h1.2⟩
      filter_upwards [ev_mem hcl.isOpen_compl hyn] with q hq
      simp only [β, inv_one, one_mul]
      split_ifs with hc
      · obtain ⟨⟨x, hx, hxq⟩, _⟩ := hc
        rw [← hxq, hinv hx]
        refine hsupp _ _ fun hxE => hq.1 ⟨(x, q.1), ⟨⟨hx, hxq⟩, hxE, trivial⟩, rfl⟩
      · rfl
  obtain ⟨r0, hr0⟩ := hB.isBounded.exists_norm_le
  set r := max r0 1 with hrdef
  have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBr : Bk ⊆ Metric.closedBall 0 r := fun x hx => by
    rw [mem_closedBall_zero_iff]; exact (hr0 x hx).trans (le_max_left _ _)
  obtain ⟨χ, hχ⟩ := triv_compl_box hn hr (hβ.mono (compl_subset_compl.2 hBr))
  set C : Set (Fin n → ℝ) := {x | x ∈ D ∧ H x ∈ Metric.closedBall 0 r} with hCdef
  have hCcl : IsClosed C := by
    have : C = {x | ∃ y ∈ Metric.closedBall 0 r, (y, x) ∈ Prod.swap ⁻¹' {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ D ∧ H p.1 = p.2}} := by
      ext x; constructor
      · rintro ⟨h1, h2⟩; exact ⟨H x, h2, h1, rfl⟩
      · rintro ⟨y, h1, h2, h3⟩
        have h3' : H x = y := h3
        exact ⟨h2, by rw [h3']; exact h1⟩
    rw [this]
    exact proj_closed (isCompact_closedBall 0 r) (hΓ.preimage continuous_swap)
  have hle : LE τ (pb H (cob χ)) (D \ C) := by
    rintro x ⟨hx, hxC⟩
    have h1 : H x ∉ Metric.closedBall 0 r := fun h => hxC ⟨hx, h⟩
    have h2 := (tendsto_diag (hH.2.1 x hx)).eventually (hχ (H x) h1)
    filter_upwards [h2, ev_mem hH.1 hx] with q h3 h4
    rw [← hβe _ h4.1 _ h4.2]; exact h3
  obtain ⟨r1, h1, h2⟩ := glue hH.1 hCcl (fun x hx => hx.1) hle
  have hr1 : LS r1 univ := by
    intro x _
    by_cases hx : x ∈ D
    · refine (LS_cob (fun x => χ (H x)) D).congr h1.symm x hx
    · have h3 : LS τ Dᶜ := hτ.mono (compl_subset_compl.2 hBD)
      have h4 : LE r1 τ Dᶜ := h2.mono fun x (hx : x ∉ D) (hc : x ∈ C) => hx hc.1
      exact (h3.congr h4.symm) x hx
  obtain ⟨ψ, hψ⟩ := triv_of_convex isOpen_univ univ_nonempty convex_univ hr1
  refine ⟨fun a => (ψ a)⁻¹, C, fun x hx => hx.1, hCcl, fun x hx => ⟨hBD hx, by rw [hfix x hx]; exact hBr hx⟩, fun x hx => ?_⟩
  filter_upwards [h2 x hx, hψ x trivial] with q h3 h4
  rw [gau, ← h3, h4, cob]; group

end sheets
end OMA.W

-- part 19
open Set Filter Topology

namespace OMA.W

section push
variable {G : Type*} [Group G] {d : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]

theorem push_sys {e : Mo d → Y} (he : OpEmb e (tb d 2)) {τ : Mo d → Mo d → G} {K : Set (Mo d)}
    (hτ : LS τ Kᶜ) (hout : ∀ z, 1 ≤ ‖z.2‖ → ∀ᶠ q in 𝓝 (z, z), τ q.1 q.2 = 1) :
    ∃ σ : Y → Y → G, LS σ (e '' K)ᶜ ∧ (∀ a b, a ∉ e '' tc d 1 → σ a b = 1) ∧
      ∀ z ∈ tb d 1, ∀ z' ∈ tb d 1, σ (e z) (e z') = τ z z' := by
  classical
  have h12 : tb d 1 ⊆ tb d 2 := tb_mono (by norm_num)
  have hinv := (he.2.2.1).leftInvOn_invFunOn
  set iv := Function.invFunOn e (tb d 2)
  have hE : IsClosed (e '' tc d 1) :=
    ((isCompact_tc d 1).image_of_continuousOn fun x hx => (he.2.1 x (tc12 hx)).continuousWithinAt).isClosed
  let σ : Y → Y → G := fun a b => if a ∈ e '' tb d 1 ∧ b ∈ e '' tb d 1 then τ (iv a) (iv b) else 1
  have h3 : ∀ z ∈ tb d 1, ∀ z' ∈ tb d 1, σ (e z) (e z') = τ z z' := by
    intro z hz z' hz'
    simp only [σ]
    rw [if_pos ⟨⟨z, hz, rfl⟩, ⟨z', hz', rfl⟩⟩, hinv (h12 hz), hinv (h12 hz')]
  refine ⟨σ, ?_, ?_, h3⟩
  · intro y hy
    by_cases hy1 : y ∈ e '' tc d 1
    · obtain ⟨z, hz, rfl⟩ := hy1
      have hz2 := tc12 hz
      by_cases hz1 : z ∈ tb d 1
      · obtain ⟨φ, hφ⟩ := hτ z (fun h => hy ⟨z, h, rfl⟩)
        refine ⟨fun y => φ (iv y), ?_⟩
        rw [← he.map_diag hz2, eventually_map]
        filter_upwards [hφ, ev_mem (isOpen_tb d 1) hz1] with q h1 h2
        rw [h3 _ h2.1 _ h2.2, hinv (h12 h2.1), hinv (h12 h2.2), h1]
      · refine ⟨fun _ => 1, ?_⟩
        rw [← he.map_diag hz2, eventually_map]
        filter_upwards [hout z (not_lt.1 hz1), ev_mem (isOpen_tb d 2) hz2] with q h1 h2
        simp only [σ, inv_one, one_mul]
        split_ifs with hc
        · rw [hinv h2.1, hinv h2.2, h1]
        · rfl
    · refine ⟨fun _ => 1, ?_⟩
      filter_upwards [ev_mem hE.isOpen_compl hy1] with q hq
      simp only [σ, inv_one, one_mul]
      rw [if_neg fun hc => hq.1 (image_mono (tb_sub_tc le_rfl) hc.1)]
  · intro a b ha
    simp only [σ]
    rw [if_neg fun hc => ha (image_mono (tb_sub_tc le_rfl) hc.1)]

end push

/-! ### the meridian loop of norm 5/4 -/
noncomputable def clp (y : ℝ) : ℝ := max (-(5/4)) (min (5/4) (5/2 * y))
theorem clp_pos (y : ℝ) : 0 < clp y ↔ 0 < y := by
  unfold clp; rw [lt_max_iff, lt_min_iff]
  constructor
  · rintro (h | h); · norm_num at h
    linarith [h.2]
  · intro h; right; constructor <;> linarith
theorem clp_neg (y : ℝ) : clp y < 0 ↔ y < 0 := by
  unfold clp; rw [max_lt_iff, min_lt_iff]
  constructor
  · rintro ⟨-, h | h⟩; · norm_num at h
    linarith
  · intro h; exact ⟨by norm_num, Or.inr (by linarith)⟩
theorem clp_abs (y : ℝ) : |clp y| ≤ 5/4 ∧ (1/2 ≤ |y| → |clp y| = 5/4) := by
  unfold clp
  constructor
  · rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro h
    rcases le_abs.1 h with h | h
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num), abs_of_pos (by norm_num)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos (by norm_num)]

noncomputable def lq (x : T4) : ℝ × ℝ := (clp (Cc x), clp (Ss x))
theorem lq_cont : Continuous lq := by unfold lq clp; fun_prop [Cc, Ss]
theorem lq_norm (x : T4) : ‖lq x‖ = 5/4 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h := absCS x
  rcases le_total (1/2) |Cc x| with h1 | h1
  · rw [show |(lq x).1| = 5/4 from (clp_abs _).2 h1]; exact max_eq_left (clp_abs _).1
  · rw [show |(lq x).2| = 5/4 from (clp_abs _).2 (by linarith)]; exact max_eq_right (clp_abs _).1
theorem mer_lq {G : Type*} [Group G] (p : G) (x y : T4) : mer p (lq x) (lq y) = mer p (lp 1 x) (lp 1 y) := by
  simp only [mer, lq, lp, clp_pos, clp_neg, one_mul]

/-! ### linking -/
section link
variable {n : ℕ} {K : Type*}

structure Sheet (H : (Fin n → ℝ) → (Fin n → ℝ)) (V : Set (Fin n → ℝ)) (k : (Fin n → ℝ) → K) : Prop where
  emb : OpEmb H V
  loc : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, k y = k x
  cl : ∀ c, IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ {x | x ∈ V ∧ k x = c} ∧ H p.1 = p.2}

theorem Sheet.op {H : (Fin n → ℝ) → (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {k : (Fin n → ℝ) → K} (h : Sheet H V k) (c : K) :
    OpEmb H {x | x ∈ V ∧ k x = c} := by
  refine h.emb.mono ?_ fun x hx => hx.1
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hc⟩
  filter_upwards [h.loc x hx, h.emb.1.mem_nhds hx] with y h1 h2
  exact ⟨h2, h1.trans hc⟩

theorem torus_no {G : Type*} [Group G] [Fintype G] [DecidableEq G] {x : G} (hx : x * x = 1) (hx1 : x ≠ 1)
    {t1 t2 : T4 × T4 → T4 × T4 → G} {g1 g2 : T4 × T4 → G}
    (hc : LS (fun a b => (Monoid.Coprod.inl (gau g1 t1 a b) : Monoid.Coprod G G) * Monoid.Coprod.inr (gau g2 t2 a b)) univ)
    (h1a : LE (pb (fun η : T4 => (((1:ℝ):T4), η)) t1) (pb (lp 1) (mer x)) univ)
    (h1b : LE (pb (fun ξ : T4 => (ξ, ((1:ℝ):T4))) t1) (fun _ _ => 1) univ)
    (h2a : LE (pb (fun η : T4 => (((1:ℝ):T4), η)) t2) (fun _ _ => 1) univ)
    (h2b : LE (pb (fun ξ : T4 => (ξ, ((1:ℝ):T4))) t2) (lam x) univ) : False := by
  set c : T4 × T4 → T4 × T4 → Monoid.Coprod G G :=
    fun a b => Monoid.Coprod.inl (gau g1 t1 a b) * Monoid.Coprod.inr (gau g2 t2 a b) with hcdef
  set π : ℝ × ℝ → T4 × T4 := fun s => ((s.1 : T4), (s.2 : T4)) with hπ
  have hπc : Continuous π := by fun_prop
  obtain ⟨Λ, hΛ⟩ := triv_of_convex isOpen_univ univ_nonempty convex_univ
    (hc.pb (f := π) (W := univ) (fun _ _ => hπc.continuousAt) (fun _ _ => trivial))
  have shift : ∀ a : ℝ × ℝ, (∀ s, π (s + a) = π s) → ∃ A, ∀ s, Λ (s + a) = A * Λ s := by
    intro a ha
    have h1 : LE (cob fun s => Λ (s + a)) (cob Λ) univ := by
      have h2 := hΛ.pb (f := fun s : ℝ × ℝ => s + a) (W := univ) (fun _ _ => by fun_prop) (fun _ _ => trivial)
      intro s _
      filter_upwards [h2 s trivial, hΛ s trivial] with q h3 h4
      rw [← h4]
      have h5 : c (π (q.1 + a)) (π (q.2 + a)) = cob Λ (q.1 + a) (q.2 + a) := h3
      rw [ha, ha] at h5; exact h5.symm
    refine ⟨Λ (0 + a) * (Λ 0)⁻¹, fun s => ?_⟩
    have := eq_of_preconn isPreconnected_univ (pot_unique isOpen_univ h1) (x := 0) (y := s) trivial trivial
    rw [← this]; group
  obtain ⟨A1, hA1⟩ := shift (4, 0) (fun s => by
    simp only [hπ, Prod.fst_add, Prod.snd_add, add_zero]; rw [coe_add4])
  obtain ⟨A2, hA2⟩ := shift (0, 4) (fun s => by
    simp only [hπ, Prod.fst_add, Prod.snd_add, add_zero]; rw [coe_add4])
  have hcomm : A2 * A1 = A1 * A2 := by
    have e1 := hA1 ((0, 4) : ℝ × ℝ)
    have e2 := hA2 ((4, 0) : ℝ × ℝ)
    have e3 := hA2 0
    have e4 := hA1 0
    rw [zero_add] at e3 e4
    rw [e3] at e1; rw [e4] at e2
    rw [show ((0:ℝ), (4:ℝ)) + (4, 0) = (4, 4) by ext <;> simp] at e1
    rw [show ((4:ℝ), (0:ℝ)) + (0, 4) = (4, 4) by ext <;> simp] at e2
    rw [e1, ← mul_assoc, ← mul_assoc] at e2
    exact (mul_right_cancel e2).symm
  -- general one dimensional extraction
  have ext1 : ∀ (f : Monoid.Coprod G G →* G) (g : T4 × T4 → G) (t : T4 × T4 → T4 × T4 → G)
      (hf : ∀ a b, f (c a b) = gau g t a b) (j : ℝ → ℝ × ℝ) (hj : Continuous j) (a : ℝ × ℝ)
      (hja : ∀ s, j (s + 4) = j s + a) (hπa : ∀ s, π (s + a) = π s) (A : Monoid.Coprod G G) (hA : ∀ s, Λ (s + a) = A * Λ s),
      ∃ μ : ℝ → G, (∀ s, μ (s+4) = f A * μ s) ∧ LE (cob μ) (pb (fun s => π (j s)) t) univ := by
    intro f g t hf j hj a hja hπa A hA
    refine ⟨fun s => f (Λ (j s)) * (g (π (j s)))⁻¹, fun s => ?_, ?_⟩
    · show f (Λ (j (s+4))) * (g (π (j (s+4))))⁻¹ = f A * (f (Λ (j s)) * (g (π (j s)))⁻¹)
      rw [hja, hA, hπa, map_mul, mul_assoc]
    · intro s _
      have h1 := (tendsto_diag (f := j) (y := s) hj.continuousAt).eventually (hΛ (j s) trivial)
      filter_upwards [h1] with q hq
      have h2 : f (c (π (j q.1)) (π (j q.2))) = f (cob Λ (j q.1) (j q.2)) := congrArg f hq
      rw [hf] at h2
      simp only [cob, map_mul, map_inv, gau] at h2 ⊢
      simp only [pb]
      have h3 : t (π (j q.1)) (π (j q.2)) = g (π (j q.1)) * ((f (Λ (j q.1)))⁻¹ * f (Λ (j q.2))) * (g (π (j q.2)))⁻¹ := by
        rw [← h2]; group
      rw [h3]; group
  have hfst : ∀ a b, Monoid.Coprod.fst (c a b) = gau g1 t1 a b := fun a b => by simp [hcdef]
  have hsnd : ∀ a b, Monoid.Coprod.snd (c a b) = gau g2 t2 a b := fun a b => by simp [hcdef]
  have triv1 : ∀ {A : G} {μ : ℝ → G}, (∀ s, μ (s+4) = A * μ s) → LE (cob μ) (fun _ _ => 1) univ → A = 1 := by
    intro A μ h1 h2
    have h3 : LE (cob μ) (cob fun _ => 1) univ := h2.trans fun s _ => Eventually.of_forall fun q => by simp [cob]
    have h4 := eq_of_preconn isPreconnected_univ (pot_unique isOpen_univ h3) (x := 0) (y := 0 + 4) trivial trivial
    simp only [inv_one, mul_one] at h4
    rw [h1] at h4
    exact mul_eq_right.1 h4
  have jv : ∀ s : ℝ, ((1:ℝ), s + 4) = ((1:ℝ), s) + (0, 4) := fun s => by ext <;> simp
  have jh : ∀ s : ℝ, (s + 4, (1:ℝ)) = (s, (1:ℝ)) + (4, 0) := fun s => by ext <;> simp
  have pv : ∀ s, π (s + (0, 4)) = π s := fun s => by
    simp only [hπ, Prod.fst_add, Prod.snd_add, add_zero]; rw [coe_add4]
  have ph : ∀ s, π (s + (4, 0)) = π s := fun s => by
    simp only [hπ, Prod.fst_add, Prod.snd_add, add_zero]; rw [coe_add4]
  have pull : ∀ {t s : T4 → T4 → G}, LE t s univ → LE (pb (fun s : ℝ => (s : T4)) t) (pb (fun s : ℝ => (s : T4)) s) univ :=
    fun h => h.pb (fun _ _ => by fun_prop) (fun _ _ => trivial)
  obtain ⟨μ1, a1, b1⟩ := ext1 Monoid.Coprod.fst g1 t1 hfst (fun s => (1, s)) (by fun_prop) (0, 4) jv pv A2 hA2
  obtain ⟨μ2, a2, b2⟩ := ext1 Monoid.Coprod.snd g2 t2 hsnd (fun s => (1, s)) (by fun_prop) (0, 4) jv pv A2 hA2
  obtain ⟨μ3, a3, b3⟩ := ext1 Monoid.Coprod.fst g1 t1 hfst (fun s => (s, 1)) (by fun_prop) (4, 0) jh ph A1 hA1
  obtain ⟨μ4, a4, b4⟩ := ext1 Monoid.Coprod.snd g2 t2 hsnd (fun s => (s, 1)) (by fun_prop) (4, 0) jh ph A1 hA1
  have c1 := hol_mer (r := 1) one_pos a1 (b1.trans (pull h1a))
  have c2 := triv1 a2 (b2.trans (pull h2a))
  have c3 := triv1 a3 (b3.trans (pull h1b))
  have c4 := hol_lam a4 (b4.trans (pull h2b))
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  rw [hxi] at c1
  refine NC hcomm c1 c2 c3 c4 ?_ ?_ ?_ ?_
  · calc _ = μ1 (2+2) * (x * x) * (μ1 (2+2))⁻¹ := by group
      _ = 1 := by rw [hx]; group
  · intro h; apply hx1
    calc x = (μ1 (2+2))⁻¹ * (μ1 (2+2) * x * (μ1 (2+2))⁻¹) * μ1 (2+2) := by group
      _ = 1 := by rw [h]; group
  · calc _ = μ4 (0+2) * (x * x) * (μ4 (0+2))⁻¹ := by group
      _ = 1 := by rw [hx]; group
  · intro h; apply hx1
    calc x = (μ4 (0+2))⁻¹ * (μ4 (0+2) * x * (μ4 (0+2))⁻¹) * μ4 (0+2) := by group
      _ = 1 := by rw [h]; group

variable {d : ℕ}

theorem link2 (hn : 3 ≤ n) {H : (Fin n → ℝ) → (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {k : (Fin n → ℝ) → K}
    (hS : Sheet H V k) {e : Mo d → (Fin n → ℝ)} (he : OpEmb e (tb d 2)) {P : ℕ → Prm fam4 {0} d}
    (hr : ∀ j, (P j).r = rpB) (hV : e '' Zt P ⊆ V) (hfix : ∀ x ∈ e '' Zt P, H x = x)
    {κ κ' : Fin 4} (hne : κ' ≠ κ) (ho : fam4.odd κ' ≠ fam4.odd κ) {f : T4 → T4} (hf : Continuous f)
    (hfS : ∀ s, Ss (f s) = Ss s)
    (hfC : ∀ s, ‖fam4.c κ + (((3/4 : ℝ) * Cc (f s) : ℝ) : T4) - fam4.c κ'‖ = 1 - 3/4 * Cc s)
    {c c' : K} (hk : ∀ z ∈ Zt (sh1 P), k (e (rg (P 0) κ z)) = c)
    (hk' : ∀ z ∈ Zt (sh1 P), k (e (rg (P 0) κ' z)) = c') : c = c' := by
  classical
  by_contra hcc
  have rin : ∀ κ, ∀ z ∈ tb d 2, rg (P 0) κ z ∈ tb d 1 := fun κ z hz => tb_mono (by norm_num) (rg_in (P 0) κ hz)
  have rin2 : ∀ κ, ∀ z ∈ tb d 2, rg (P 0) κ z ∈ tb d 2 := fun κ z hz => tb_mono (by norm_num) (rg_in (P 0) κ hz)
  have hZ2 : Zt (sh1 P) ⊆ tb d 2 := (Zt_sub _).trans tc12
  have main : ∀ (κ : Fin 4) (c : K), (∀ z ∈ Zt (sh1 P), k (e (rg (P 0) κ z)) = c) →
      ∃ (σ : (Fin n → ℝ) → (Fin n → ℝ) → S5) (g : (Fin n → ℝ) → S5) (C : Set (Fin n → ℝ)),
        LS σ (e '' (rg (P 0) κ '' Zt (sh1 P)))ᶜ ∧ C ⊆ {x | x ∈ V ∧ k x = c} ∧
        (∀ x ∉ C, ∀ᶠ q in 𝓝 (x, x), gau g σ q.1 q.2 = 1) ∧
        (∀ z z' : Mo d, ‖z.2‖ = 5/4 → ‖z'.2‖ = 5/4 → σ (e (rg (P 0) κ z)) (e (rg (P 0) κ z')) = mer r2 z.2 z'.2) ∧
        ∀ κ', κ' ≠ κ → ∀ z ∈ tb d 2, ∀ z' ∈ tb d 2,
          σ (e (rg (P 0) κ' z)) (e (rg (P 0) κ' z')) = sysD (P 0).i κ (rg (P 0) κ' z) (rg (P 0) κ' z') := by
    intro κ c hk
    obtain ⟨τ, h1, h2, h3, h4⟩ := ringsys hr κ
    obtain ⟨σ, s1, s2, s3⟩ := push_sys he h1 h2
    have hcomp : IsCompact (e '' (rg (P 0) κ '' Zt (sh1 P))) := by
      rw [image_image]
      refine (Zt_compact (sh1 P)).image_of_continuousOn fun z hz => ?_
      exact ((he.2.1 _ (rin2 κ z (hZ2 hz))).comp ((rg_opEmb (P 0) κ).2.1 z (hZ2 hz))).continuousWithinAt
    have hsubZ : e '' (rg (P 0) κ '' Zt (sh1 P)) ⊆ e '' Zt P := by
      refine image_mono ?_
      rw [Zt_eq P]; exact subset_iUnion (fun κ => rg (P 0) κ '' Zt (sh1 P)) κ
    have hE : IsCompact (e '' tc d 1) :=
      (isCompact_tc d 1).image_of_continuousOn fun x hx => (he.2.1 x (tc12 hx)).continuousWithinAt
    obtain ⟨g, C, g1, g2, g3, g4⟩ := one_sheet hn (hS.op c) (hS.cl c) hcomp
      (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨hV (hsubZ ⟨_, ⟨z, hz, rfl⟩, rfl⟩), hk z hz⟩)
      (fun x hx => hfix x (hsubZ hx)) s1 hE s2
    refine ⟨σ, g, C, s1, g1, g4, fun z z' hz hz' => ?_, fun κ' hκ z hz z' hz' => ?_⟩
    · have a1 : z ∈ tb d 2 := by show ‖z.2‖ < 2; rw [hz]; norm_num
      have a2 : z' ∈ tb d 2 := by show ‖z'.2‖ < 2; rw [hz']; norm_num
      rw [s3 _ (rin κ z a1) _ (rin κ z' a2), h3 z z' hz hz']
    · rw [s3 _ (rin κ' z hz) _ (rin κ' z' hz'), h4 κ' hκ z hz z' hz']
  obtain ⟨σ1, g1, C1, s1, a1, b1, m1, -⟩ := main κ c hk
  obtain ⟨σ2, g2, C2, s2, a2, b2, -, m2⟩ := main κ' c' hk'
  have hdisj : ∀ x, x ∉ C1 ∨ x ∉ C2 := by
    intro x; by_contra hh; push Not at hh
    exact hcc ((a1 hh.1).2.symm.trans (a2 hh.2).2)
  set i := (P 0).i with hi
  let z0 : Mo d := (fun _ => 0, 0)
  let T0 : T4 × T4 → Mo d := fun q => (Function.update z0.1 i (f q.1), lq q.2)
  have hT0 : ∀ q, T0 q ∈ tb d 2 := fun q => by show ‖lq q.2‖ < 2; rw [lq_norm]; norm_num
  have hT0c : Continuous T0 := by
    refine Continuous.prodMk (continuous_const.update i (hf.comp continuous_fst)) (lq_cont.comp continuous_snd)
  let T : T4 × T4 → (Fin n → ℝ) := fun q => e (rg (P 0) κ (T0 q))
  have hTc : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro q
    exact ContinuousAt.comp (f := fun q => rg (P 0) κ (T0 q)) (he.2.1 _ (rin2 κ _ (hT0 q)))
      (ContinuousAt.comp (f := T0) ((rg_opEmb (P 0) κ).2.1 _ (hT0 q)) hT0c.continuousAt)
  have hav1 : ∀ q, T q ∉ e '' (rg (P 0) κ '' Zt (sh1 P)) := by
    rintro q ⟨_, ⟨z, hz, rfl⟩, h⟩
    have h1 := he.2.2.1 (rin2 κ _ (hZ2 hz)) (rin2 κ _ (hT0 q)) h
    have h2 := (rg_inj (P 0) (hZ2 hz) (hT0 q) h1).2
    have h3 : ‖z.2‖ ≤ 1 := Zt_sub _ hz
    rw [h2] at h3
    have h4 : ‖(T0 q).2‖ = 5/4 := lq_norm q.2
    rw [h4] at h3; norm_num at h3
  have hav2 : ∀ q, T q ∉ e '' (rg (P 0) κ' '' Zt (sh1 P)) := by
    rintro q ⟨_, ⟨z, hz, rfl⟩, h⟩
    have h1 := he.2.2.1 (rin2 κ' _ (hZ2 hz)) (rin2 κ _ (hT0 q)) h
    exact hne (rg_inj (P 0) (hZ2 hz) (hT0 q) h1).1
  have hLS : LS (fun a b => (Monoid.Coprod.inl (gau g1 σ1 a b) : Monoid.Coprod S5 S5) * Monoid.Coprod.inr (gau g2 σ2 a b))
      ((e '' (rg (P 0) κ '' Zt (sh1 P)))ᶜ ∩ (e '' (rg (P 0) κ' '' Zt (sh1 P)))ᶜ) := by
    refine LS.mul' (((s1.gau g1).map (Monoid.Coprod.inl : S5 →* Monoid.Coprod S5 S5)).mono inter_subset_left)
      (((s2.gau g2).map (Monoid.Coprod.inr : S5 →* Monoid.Coprod S5 S5)).mono inter_subset_right) ?_
    intro x hx
    rcases hdisj x with h | h
    · obtain ⟨W, hW, h1⟩ := (diag_iff (P := fun a b => gau g1 σ1 a b = 1)).1 (b1 x h)
      refine (diag_iff (P := fun a b => Commute (Monoid.Coprod.inl (gau g1 σ1 x a) : Monoid.Coprod S5 S5) (Monoid.Coprod.inr (gau g2 σ2 x b)))).2 ⟨W, hW, fun a ha b hb => ?_⟩
      rw [h1 x (mem_of_mem_nhds hW) a ha, map_one]; exact Commute.one_left _
    · obtain ⟨W, hW, h1⟩ := (diag_iff (P := fun a b => gau g2 σ2 a b = 1)).1 (b2 x h)
      refine (diag_iff (P := fun a b => Commute (Monoid.Coprod.inl (gau g1 σ1 x a) : Monoid.Coprod S5 S5) (Monoid.Coprod.inr (gau g2 σ2 x b)))).2 ⟨W, hW, fun a ha b hb => ?_⟩
      rw [h1 x (mem_of_mem_nhds hW) b hb, map_one]; exact Commute.one_right _
  have hLT := hLS.pb (f := T) (W := univ) (fun _ _ => hTc.continuousAt) (fun q _ => ⟨hav1 q, hav2 q⟩)
  have hS1 : Ss ((1:ℝ):T4) = 1 := by rw [Ss_coe (by norm_num) (by norm_num)]; norm_num
  have e0 : ∀ q, (T0 q).1 i = f q.1 := fun q => Function.update_self _ _ _
  have hh : ∀ q, hgt κ' (rg (P 0) κ (T0 q)) = 1/2 * ((3/4 + 1/32 * (lq q.2).1) * Ss q.1) := by
    intro q
    rw [(rgB_h' (P 0) (hr 0) ho (T0 q)).1, e0, hfS]
  have hpos : ∀ q : T4 × T4, 0 < 3/4 + 1/32 * (lq q.2).1 := fun q => by
    have := (abs_le.1 (clp_abs (Cc q.2)).1).1
    have h2 : (lq q.2).1 = clp (Cc q.2) := rfl
    rw [h2]; linarith
  have hsg : ∀ q, (0 < hgt κ' (rg (P 0) κ (T0 q))) ↔ 0 < Ss q.1 := by
    intro q
    rw [hh]
    constructor
    · intro h; by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos (hpos q).le (not_lt.1 hc); linarith
    · intro h; have := mul_pos (hpos q) h; linarith
  refine torus_no (x := r2) r2_sq r2_ne (t1 := pb T σ1) (t2 := pb T σ2) (g1 := fun q => g1 (T q)) (g2 := fun q => g2 (T q))
    hLT ?_ ?_ ?_ ?_
  · intro η _
    refine Eventually.of_forall fun q => ?_
    show σ1 (T _) (T _) = mer r2 (lp 1 q.1) (lp 1 q.2)
    rw [m1 _ _ (lq_norm _) (lq_norm _)]; exact mer_lq _ _ _
  · intro ξ _
    refine Eventually.of_forall fun q => ?_
    show σ1 (T _) (T _) = 1
    rw [m1 _ _ (lq_norm _) (lq_norm _)]
    exact jmp_self _ _
  · intro η _
    refine Eventually.of_forall fun q => ?_
    show σ2 (T _) (T _) = 1
    rw [m2 κ hne.symm _ (hT0 _) _ (hT0 _), sysD, wal]
    have : ∀ y : T4, decide (0 < hgt κ' (rg (P 0) κ (T0 (((1:ℝ):T4), y)))) = true := fun y => by
      rw [decide_eq_true_iff, hsg]; show 0 < Ss ((1:ℝ):T4); rw [hS1]; norm_num
    rw [this, this, jmp_self]
  · have hsig : ∀ x y : T4, pb (fun ξ : T4 => (ξ, ((1:ℝ):T4))) (pb T σ2) x y =
        jmp (if rad i κ' (rg (P 0) κ (T0 (y, ((1:ℝ):T4)))) < 0 then r2 else 1) (decide (0 < Ss x)) (decide (0 < Ss y)) := by
      intro x y
      show σ2 (T _) (T _) = _
      rw [m2 κ hne.symm _ (hT0 _) _ (hT0 _), sysD, wal]
      simp only [hsg]
    have hC1 : Cc ((1:ℝ):T4) = 0 := by rw [Cc_coe (by norm_num) (by norm_num)]; norm_num
    have hrad : ∀ y : T4, rad i κ' (rg (P 0) κ (T0 (y, ((1:ℝ):T4)))) = 1 - 3/4 * Cc y + 5/128 - 3/4 := by
      intro y
      have e1 : (T0 (y, ((1:ℝ):T4))).2.1 = 0 := by
        show clp (Cc _) = 0; rw [hC1]; unfold clp; norm_num
      have e2 : (T0 (y, ((1:ℝ):T4))).2.2 = 5/4 := by
        show clp (Ss _) = 5/4; rw [hS1]; unfold clp; norm_num
      rw [rad, (rgB_h' (P 0) (hr 0) ho _).2, e2, rgB_1 (P 0) (hr 0), e1, e0, mul_zero, add_zero, hfC,
        abs_of_pos (by norm_num)]
      norm_num
    intro x _
    by_cases h0 : Ss x = 0
    · rcases Cc_of_Ss_zero h0 with h1 | h1
      · have h2 : ∀ᶠ y in 𝓝 x, 1/2 < Cc y := continuous_Cc.continuousAt.eventually (lt_mem_nhds (by rw [h1]; norm_num))
        filter_upwards [dup h2] with q hq
        have a1 := hq.1; have a2 := hq.2
        rw [hsig, hrad, if_pos (by linarith), lam, if_pos (by linarith)]
      · have h2 : ∀ᶠ y in 𝓝 x, Cc y < -(1/2) := continuous_Cc.continuousAt.eventually (gt_mem_nhds (by rw [h1]; norm_num))
        filter_upwards [dup h2] with q hq
        have a1 := hq.1; have a2 := hq.2
        rw [hsig, hrad, if_neg (by linarith), lam, if_neg (by linarith), jmp_one]
    · filter_upwards [dup (sgn_ev (f := Ss) continuous_Ss.continuousAt h0)] with q hq
      rw [hsig, lam, hq.1, hq.2, jmp_self, jmp_self, ite_self]

theorem link (hn : 3 ≤ n) {H : (Fin n → ℝ) → (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {k : (Fin n → ℝ) → K}
    (hS : Sheet H V k) {e : Mo d → (Fin n → ℝ)} (he : OpEmb e (tb d 2)) {P : ℕ → Prm fam4 {0} d}
    (hr : ∀ j, (P j).r = rpB) (hV : e '' Zt P ⊆ V) (hfix : ∀ x ∈ e '' Zt P, H x = x)
    {c : Fin 4 → K} (hk : ∀ κ, ∀ z ∈ Zt (sh1 P), k (e (rg (P 0) κ z)) = c κ) (κ : Fin 4) : c κ = c 0 := by
  have nm : ∀ x : T4, ‖((1 - 3/4 * Cc x : ℝ) : T4)‖ = 1 - 3/4 * Cc x := by
    intro x
    have := abs_le.1 (abs_Cc_le x)
    rw [norm_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith)]
  have cr : Continuous fun s : T4 => ((2:ℝ):T4) - s := by fun_prop
  have h01 : c 0 = c 1 := by
    refine link2 hn hS he hr hV hfix (κ := 0) (κ' := 1) (by decide) (by simp [fam4]) (f := id) continuous_id (fun _ => rfl)
      (fun s => ?_) (hk 0) (hk 1)
    show ‖(0:T4) + _ - ((1:ℝ):T4)‖ = _
    rw [zero_add, ← AddCircle.coe_sub, ← norm_neg, ← AddCircle.coe_neg, ← nm s]; congr 2; simp only [id]; ring
  have h03 : c 0 = c 3 := by
    refine link2 hn hS he hr hV hfix (κ := 0) (κ' := 3) (by decide) (by simp [fam4]) cr (fun s => (Cc_neg_two s).2)
      (fun s => ?_) (hk 0) (hk 3)
    show ‖(0:T4) + _ - ((-1:ℝ):T4)‖ = _
    rw [zero_add, ← AddCircle.coe_sub, (Cc_neg_two s).1, ← nm s]; congr 2; ring
  have h21 : c 2 = c 1 := by
    refine link2 hn hS he hr hV hfix (κ := 2) (κ' := 1) (by decide) (by simp [fam4]) cr (fun s => (Cc_neg_two s).2)
      (fun s => ?_) (hk 2) (hk 1)
    show ‖((2:ℝ):T4) + _ - ((1:ℝ):T4)‖ = _
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, (Cc_neg_two s).1, ← nm s]; congr 2; ring
  fin_cases κ
  · rfl
  · exact h01.symm
  · exact h21.trans h01.symm
  · exact h03.symm

/-- rigidity of a block -/
theorem rig (hn : 3 ≤ n) {H : (Fin n → ℝ) → (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {k : (Fin n → ℝ) → K}
    (hS : Sheet H V k) : ∀ (N : ℕ) {e : Mo d → (Fin n → ℝ)} (he : OpEmb e (tb d 2)) {P : ℕ → Prm fam4 {0} d}
    (hr : ∀ j, (P j).r = rpB) (hV : e '' Zt P ⊆ V) (hfix : ∀ x ∈ e '' Zt P, H x = x)
    (hb : ∀ w : List (Fin 4), w.length = N → ∀ z ∈ Zt (shn N P), ∀ z' ∈ Zt (shn N P), k (e (tub w P z)) = k (e (tub w P z'))),
    ∀ z ∈ Zt P, ∀ z' ∈ Zt P, k (e z) = k (e z') := by
  intro N
  induction N with
  | zero => intro e he P hr hV hfix hb z hz z' hz'; exact hb [] rfl z hz z' hz'
  | succ N ih =>
    intro e he P hr hV hfix hb
    have hsub : ∀ κ, rg (P 0) κ '' Zt (sh1 P) ⊆ Zt P := fun κ => by
      rw [Zt_eq P]; exact subset_iUnion (fun κ => rg (P 0) κ '' Zt (sh1 P)) κ
    have hZ2 : Zt (sh1 P) ⊆ tb d 2 := (Zt_sub _).trans tc12
    have step : ∀ κ, ∀ z ∈ Zt (sh1 P), ∀ z' ∈ Zt (sh1 P), k (e (rg (P 0) κ z)) = k (e (rg (P 0) κ z')) := by
      intro κ
      refine ih (e := fun z => e (rg (P 0) κ z)) (P := sh1 P)
        ((rg_opEmb (P 0) κ).comp he fun z hz => tb_mono (by norm_num) (rg_in (P 0) κ hz)) (fun j => hr (j+1)) ?_ ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩; exact hV ⟨_, hsub κ ⟨z, hz, rfl⟩, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩; exact hfix _ ⟨_, hsub κ ⟨z, hz, rfl⟩, rfl⟩
      · intro w hw z hz z' hz'
        have hs : shn N (sh1 P) = shn (N+1) P := by funext j; simp only [shn, sh1]; congr 1
        rw [hs] at hz hz'
        exact hb (κ :: w) (by simp [hw]) z hz z' hz'
    obtain ⟨z0, hz0⟩ := Zt_nonempty (sh1 P)
    have hl := link hn hS he hr hV hfix (c := fun κ => k (e (rg (P 0) κ z0))) (fun κ z hz => step κ z hz z0 hz0)
    intro z hz z' hz'
    rw [Zt_eq P] at hz hz'
    obtain ⟨κ, y, hy, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨κ', y', hy', rfl⟩ := mem_iUnion.1 hz'
    rw [step κ y hy z0 hz0, step κ' y' hy' z0 hz0]
    exact (hl κ).trans (hl κ').symm

theorem rigid (hn : 3 ≤ n) {H : (Fin n → ℝ) → (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {k : (Fin n → ℝ) → K}
    (hS : Sheet H V k) {e : Mo d → (Fin n → ℝ)} (he : OpEmb e (tb d 2)) {P : ℕ → Prm fam4 {0} d} (hP : Contr P)
    (hr : ∀ j, (P j).r = rpB) (hV : e '' Zt P ⊆ V) (hfix : ∀ x ∈ e '' Zt P, H x = x) :
    ∀ z ∈ Zt P, ∀ z' ∈ Zt P, k (e z) = k (e z') := by
  have hZ2 : Zt P ⊆ tb d 2 := (Zt_sub _).trans tc12
  have hloc : ∀ z ∈ Zt P, ∃ ε > 0, ∀ y, dist y z < ε → k (e y) = k (e z) := by
    intro z hz
    have := (he.2.1 z (hZ2 hz)).eventually (hS.loc (e z) (hV ⟨z, hz, rfl⟩))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun y hy => h hy⟩
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (Zt_compact P) (c := fun z : Zt P => interior {y | k (e y) = k (e z)})
    (fun z => isOpen_interior) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, by
      obtain ⟨ε, hε, h⟩ := hloc z hz
      exact mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => h y hy⟩)⟩)
  obtain ⟨N, hN⟩ := hP (δ/2) (by linarith)
  refine rig hn hS N he hr hV hfix ?_
  intro w hw z hz z' hz'
  have h1 : tub w P z ∈ Zt P := tub_Zt w (by rw [hw]; exact hz)
  obtain ⟨y, hy⟩ := hL _ h1
  have h2 := interior_subset (hy (Metric.mem_ball_self hδ))
  have h3 := interior_subset (hy (Metric.mem_ball.2 (show dist (tub w P z') (tub w P z) < δ by
    have := hN w hw z' (Zt_sub _ hz') z (Zt_sub _ hz); linarith)))
  exact h2.trans h3.symm

end link
end OMA.W

-- part 20
open Set Filter Topology

namespace OMA.W

/-! ### the wreath product -/
structure Wr (E X : Type*) where
  v : E → X
  s : Equiv.Perm E

namespace Wr
theorem xt {E X : Type*} {a b : Wr E X} (h1 : ∀ e, a.v e = b.v e) (h2 : ∀ e, a.s e = b.s e) : a = b := by
  cases a; cases b
  obtain rfl := funext h1
  obtain rfl := Equiv.ext h2
  rfl
variable {E X : Type*} [AddCommGroup X]

instance : Mul (Wr E X) := ⟨fun a b => ⟨fun e => a.v e + b.v (a.s.symm e), a.s * b.s⟩⟩
instance : One (Wr E X) := ⟨⟨0, 1⟩⟩
instance : Inv (Wr E X) := ⟨fun a => ⟨fun e => -a.v (a.s e), a.s⁻¹⟩⟩
theorem mul_v (a b : Wr E X) (e : E) : (a * b).v e = a.v e + b.v (a.s.symm e) := rfl
theorem mul_s (a b : Wr E X) : (a * b).s = a.s * b.s := rfl
theorem one_v (e : E) : (1 : Wr E X).v e = 0 := rfl
theorem one_s : (1 : Wr E X).s = 1 := rfl
theorem inv_v (a : Wr E X) (e : E) : (a⁻¹).v e = -a.v (a.s e) := rfl
theorem inv_s (a : Wr E X) : (a⁻¹).s = a.s⁻¹ := rfl

instance : Group (Wr E X) := Group.ofLeftAxioms
  (fun a b c => by
    refine xt (fun e => ?_) (fun e => ?_)
    · simp only [mul_v, mul_s, add_assoc]; rfl
    · simp only [mul_s, mul_assoc])
  (fun a => by
    refine xt (fun e => ?_) (fun e => ?_)
    · simp only [mul_v, one_v, one_s, zero_add]; rfl
    · simp only [mul_s, one_s, one_mul])
  (fun a => by
    refine xt (fun e => ?_) (fun e => ?_)
    · simp only [mul_v, inv_v, inv_s, one_v]
      show -a.v (a.s e) + a.v (a.s e) = 0
      exact neg_add_cancel _
    · simp only [mul_s, inv_s, one_s, inv_mul_cancel])

def io1 : Multiplicative (E → X) →* Wr E X where
  toFun n := ⟨n.toAdd, 1⟩
  map_one' := rfl
  map_mul' a b := by refine xt (fun e => ?_) (fun e => ?_) <;> rfl

def pr : Equiv.Perm E →* Wr E X where
  toFun π := ⟨0, π⟩
  map_one' := rfl
  map_mul' a b := by
    refine xt (fun e => ?_) (fun e => ?_)
    · show (0:X) = 0 + 0; simp
    · rfl

theorem io_v (n : E → X) : (io (io1 (E := E) (X := X)) n).v = n := rfl
theorem io_s (n : E → X) : (io (io1 (E := E) (X := X)) n).s = 1 := rfl
theorem pr_v (π : Equiv.Perm E) : (pr (X := X) π).v = 0 := rfl
theorem pr_s (π : Equiv.Perm E) : (pr (X := X) π).s = π := rfl

theorem pr_comm {π : Equiv.Perm E} {n : E → X} (h : ∀ e, n (π e) = n e) : Commute (pr π) (io io1 n) := by
  show _ * _ = _ * _
  refine xt (fun e => ?_) (fun e => ?_)
  · simp only [mul_v, io_v, io_s, pr_v, pr_s]
    have := h (π.symm e)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; simp
  · simp only [mul_s, io_s, pr_s, one_mul, mul_one]

theorem conj_io (π : Equiv.Perm E) (g : E → X) :
    pr π * (io io1 g)⁻¹ * (pr π)⁻¹ * io io1 g = io io1 (fun e => g e - g (π.symm e)) := by
  refine xt (fun e => ?_) (fun e => ?_)
  · simp only [mul_v, mul_s, io_v, io_s, pr_v, pr_s, inv_v, inv_s]
    simp [sub_eq_add_neg, add_comm]
    rfl
  · simp [mul_s, io_s, pr_s, inv_s]

theorem conj_io' (π : Equiv.Perm E) (g : E → X) :
    (pr π)⁻¹ * io io1 g * pr π * (io io1 g)⁻¹ = io io1 (fun e => g (π e) - g e) := by
  refine xt (fun e => ?_) (fun e => ?_)
  · simp only [mul_v, mul_s, io_v, io_s, pr_v, pr_s, inv_v, inv_s]
    simp [sub_eq_add_neg]
    rfl
  · simp [mul_s, io_s, pr_s, inv_s]
end Wr

open Wr

section states
variable {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℚ X]

abbrev Ed (d : ℕ) := Fin d → Fin 5

def act (i : Fin d) : S5 →* Equiv.Perm (Ed d) where
  toFun σ := ⟨fun e => Function.update e i (σ (e i)), fun e => Function.update e i (σ.symm (e i)),
    fun e => by simp, fun e => by simp⟩
  map_one' := by ext e; simp
  map_mul' a b := by ext e j; simp

theorem act_app (i : Fin d) (σ : S5) (e : Ed d) : act i σ e = Function.update e i (σ (e i)) := rfl
theorem act_i (i : Fin d) (σ : S5) (e : Ed d) : act i σ e i = σ (e i) := by simp [act_app]
theorem act_j {i j : Fin d} (h : j ≠ i) (σ : S5) (e : Ed d) : act i σ e j = e j := by simp [act_app, h]

noncomputable def bb (i : Fin d) : Equiv.Perm (Ed d) := act i r3

theorem bb5 (i : Fin d) (e : Ed d) : bb i (bb i (bb i (bb i (bb i e)))) = e := by
  have h : r3 * r3 * r3 * r3 * r3 = 1 := by decide
  have := congrArg (fun σ : S5 => act i σ e) h
  simpa [bb] using this

theorem bb_comm (i j : Fin d) (e : Ed d) : bb i (bb j e) = bb j (bb i e) := by
  by_cases h : i = j
  · rw [h]
  · ext k
    unfold bb
    by_cases h1 : k = i
    · subst h1; rw [act_i, act_j h, act_j h, act_i]
    · by_cases h2 : k = j
      · subst h2; rw [act_j h1, act_i, act_i, act_j h1]
      · rw [act_j h1, act_j h2, act_j h2, act_j h1]

/-- zero sum along the i-th coordinate -/
def ZS (i : Fin d) (g : Ed d → X) : Prop :=
  ∀ e, g e + g (bb i e) + g (bb i (bb i e)) + g (bb i (bb i (bb i e))) + g (bb i (bb i (bb i (bb i e)))) = 0
/-- depends only on the j-th coordinate -/
def DO (j : Fin d) (g : Ed d → X) : Prop := ∀ e e', e j = e' j → g e = g e'

noncomputable def prim (i : Fin d) (g : Ed d → X) : Ed d → X := fun e =>
  -((4/5 : ℚ) • g (bb i e) + (3/5 : ℚ) • g (bb i (bb i e)) + (2/5 : ℚ) • g (bb i (bb i (bb i e))) +
    (1/5 : ℚ) • g (bb i (bb i (bb i (bb i e)))))

theorem prim_eq {i : Fin d} {g : Ed d → X} (h : ZS i g) (e : Ed d) :
    prim i g e - prim i g ((bb i).symm e) = g e := by
  obtain ⟨u, rfl⟩ := (bb i).surjective e
  rw [Equiv.symm_apply_apply]
  have h1 := h u
  unfold prim
  rw [bb5]
  have h2 : g u = -(g (bb i u) + g (bb i (bb i u)) + g (bb i (bb i (bb i u))) + g (bb i (bb i (bb i (bb i u))))) := by
    rw [eq_neg_iff_add_eq_zero, ← h1]; abel
  rw [h2]
  module

theorem prim_ZS {i j : Fin d} {g : Ed d → X} (h : ZS j g) : ZS j (prim i g) := by
  intro e
  have h1 := h (bb i e)
  have h2 := h (bb i (bb i e))
  have h3 := h (bb i (bb i (bb i e)))
  have h4 := h (bb i (bb i (bb i (bb i e))))
  unfold prim
  simp only [bb_comm i j] at *
  linear_combination (norm := module) (-(4/5 : ℚ)) • h1 + (-(3/5 : ℚ)) • h2 + (-(2/5 : ℚ)) • h3 + (-(1/5 : ℚ)) • h4

theorem prim_DO {i j : Fin d} {g : Ed d → X} (h : DO j g) : DO j (prim i g) := by
  have key : ∀ e e' : Ed d, e j = e' j → (bb i e) j = (bb i e') j := by
    intro e e' he
    by_cases hij : j = i
    · subst hij; unfold bb; rw [act_i, act_i, he]
    · unfold bb; rw [act_j hij, act_j hij, he]
  intro e e' he
  have k1 := key _ _ he
  have k2 := key _ _ k1
  have k3 := key _ _ k2
  have k4 := key _ _ k3
  unfold prim
  rw [h _ _ k1, h _ _ k2, h _ _ k3, h _ _ k4]

abbrev Gr (d : ℕ) (X : Type*) := Wr (Ed d) X
abbrev jo (g : Ed d → X) : Gr d X := io io1 g

def KA (d : ℕ) (X : Type*) [AddCommGroup X] : Set (Gr d X × (Fin d → Ed d → X)) :=
  {σ | (∃ g : Ed d → X, σ.1 = io io1 g ∧ ∀ i, ZS i g) ∧ ∀ j, DO j (σ.2 j)}
def KB (d : ℕ) (X : Type*) [AddCommGroup X] : Set (Gr d X × (Fin d → Ed d → X)) :=
  {σ | ∃ i0, ((∃ q ∈ Lab, σ.1 = pr (act i0 q)) ∨ ∃ g : Ed d → X, σ.1 = io io1 g ∧ ZS i0 g ∧ DO i0 g) ∧
    σ.2 i0 = 0 ∧ ∀ j, DO j (σ.2 j)}

theorem DO_upd {f : Fin d → Ed d → X} (h : ∀ j, DO j (f j)) (i : Fin d) {g : Ed d → X} (hg : DO i g) :
    ∀ j, DO j (Function.update f i g j) := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact hg
  · rw [Function.update_of_ne hj]; exact h j
theorem DO_zero (i : Fin d) : DO i (0 : Ed d → X) := fun _ _ _ => rfl

theorem act_comm {i j : Fin d} (h : j ≠ i) (σ : S5) {f : Ed d → X} (hf : DO j f) :
    Commute (pr (act i σ)) (io io1 f) := pr_comm fun e => hf _ _ (act_j h σ e)

theorem r3_mem : r3 ∈ Lab := ⟨1, Or.inr (Or.inr (by group))⟩

theorem staG (d : ℕ) (X : Type*) [AddCommGroup X] [Module ℚ X] : Sta (io1 (E := Ed d) (X := X)) {0} (KA d X ∪ KB d X) where
  beta := fun β hβ _ _ _ => Or.inl hβ
  comm := by
    rintro σ (⟨⟨g, hg, -⟩, -⟩ | ⟨i0, (⟨q, -, hq⟩ | ⟨g, hg, -⟩), h0, hD⟩) j
    · rw [hg]; exact io_comm _ _ _
    · by_cases hj : j = i0
      · rw [hj, h0]
        have : io (io1 (E := Ed d) (X := X)) (0 : Ed d → X) = 1 := io_zero _
        rw [this]; exact Commute.one_right _
      · rw [hq]; exact act_comm hj q (hD j)
    · rw [hg]; exact io_comm _ _ _
  split := by
    have z1 : io (io1 (E := Ed d) (X := X)) (0 : Ed d → X) = 1 := io_zero _
    rintro ⟨p, l⟩ (⟨⟨g, hg, hZ⟩, hD⟩ | ⟨i0, hp, h0, hD⟩) i
    · simp only at hg hD ⊢
      subst hg
      refine ⟨io io1 (prim i g), pr (bb i), fun e => l i (bb i e) - l i e, ?_, fun j => io_comm _ _ _,
        fun j hj => act_comm hj _ (hD j), io_comm _ _ _, (conj_io' _ _).symm, ?_, ?_, ?_⟩
      · rw [conj_io]; congr 1; funext e; exact prim_eq (hZ i) e
      · refine Or.inl ⟨⟨_, rfl, fun j => prim_ZS (hZ j)⟩, DO_upd hD i ?_⟩
        intro e e' he
        have h1 : (bb i e) i = (bb i e') i := by unfold bb; rw [act_i, act_i, he]
        show l i (bb i e) - l i e = l i (bb i e') - l i e'
        rw [hD i _ _ h1, hD i _ _ he]
      · exact Or.inl ⟨⟨_, rfl, fun j => prim_ZS (hZ j)⟩, DO_upd hD i (DO_zero i)⟩
      · exact Or.inr ⟨i, Or.inl ⟨r3, r3_mem, rfl⟩, Function.update_self _ _ _, DO_upd hD i (DO_zero i)⟩
    · simp only at hp h0 hD ⊢
      have hact : ∀ q j, Commute (pr (act i0 q)) (io io1 (l j)) := by
        intro q j
        by_cases hj : j = i0
        · rw [hj, h0, z1]; exact Commute.one_right _
        · exact act_comm hj q (hD j)
      have hl0 : Function.update l i (0 : Ed d → X) i0 = 0 := by
        by_cases h : i0 = i
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h, h0]
      have hf2 : ∀ q, io io1 (0 : Ed d → X) = (pr (act i0 q))⁻¹ * io io1 (l i) * pr (act i0 q) * (io io1 (l i))⁻¹ := by
        intro q
        rw [z1, mul_assoc _ (io io1 (l i)), ← (hact q i).eq]; group
      have hD' := DO_upd hD i (DO_zero (X := X) i)
      rcases hp with ⟨q, hq, rfl⟩ | ⟨g, rfl, hZ, hDg⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Lab_split hq
        refine ⟨pr (act i0 a), pr (act i0 b), 0, ?_, hact a, fun j _ => hact b j, ?_, hf2 b, ?_, ?_, ?_⟩
        · rw [← hab]; simp only [map_mul, map_inv]
        · rw [z1]; exact Commute.one_right _
        · exact Or.inr ⟨i0, Or.inl ⟨a, ha, rfl⟩, hl0, hD'⟩
        · exact Or.inr ⟨i0, Or.inl ⟨a, ha, rfl⟩, hl0, hD'⟩
        · exact Or.inr ⟨i0, Or.inl ⟨b, hb, rfl⟩, hl0, hD'⟩
      · refine ⟨io io1 (prim i0 g), pr (act i0 r3), 0, ?_, fun j => io_comm _ _ _, fun j _ => hact r3 j, io_comm _ _ _, hf2 r3, ?_, ?_, ?_⟩
        · have := conj_io (bb i0) (prim i0 g)
          unfold bb at this
          rw [this]; congr 1; funext e; exact prim_eq hZ e
        · exact Or.inr ⟨i0, Or.inr ⟨_, rfl, prim_ZS hZ, prim_DO hDg⟩, hl0, hD'⟩
        · exact Or.inr ⟨i0, Or.inr ⟨_, rfl, prim_ZS hZ, prim_DO hDg⟩, hl0, hD'⟩
        · exact Or.inr ⟨i0, Or.inl ⟨r3, r3_mem, rfl⟩, hl0, hD'⟩

/-! root labels -/
def f5 : Fin 5 → ℚ := ![1, -1, 0, 0, 0]
theorem f5_sum (s : Fin 5) : f5 s + f5 (r3 s) + f5 (r3 (r3 s)) + f5 (r3 (r3 (r3 s))) + f5 (r3 (r3 (r3 (r3 s)))) = 0 := by
  fin_cases s <;> simp [f5, r3]

abbrev Xm (d : ℕ) := Fin (d+1) → ℚ
def X0 (d : ℕ) : Ed d → Xm d := fun e => Pi.single 0 (∏ j, f5 (e j))
def X1 (j : Fin d) : Ed d → Xm d := fun e => Pi.single j.succ (f5 (e j))

theorem X0_ZS (i : Fin d) : ZS i (X0 d) := by
  intro e
  have key : ∀ e : Ed d, X0 d e = (∏ j ∈ Finset.univ.erase i, f5 (e j)) • (Pi.single 0 (f5 (e i)) : Xm d) := by
    intro e
    rw [X0, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Pi.single_smul, smul_eq_mul, mul_comm]
  have h1 : ∀ e : Ed d, (∏ j ∈ Finset.univ.erase i, f5 (bb i e j)) = ∏ j ∈ Finset.univ.erase i, f5 (e j) := by
    intro e
    refine Finset.prod_congr rfl fun j hj => ?_
    unfold bb; rw [act_j (Finset.ne_of_mem_erase hj)]
  have h2 : ∀ e : Ed d, bb i e i = r3 (e i) := fun e => act_i i r3 e
  simp only [key, h1, h2, ← smul_add, ← Pi.single_add, f5_sum, Pi.single_zero, smul_zero]

theorem X1_DO (j : Fin d) : DO j (X1 j) := fun e e' h => by unfold X1; rw [h]
theorem X1_ZS (j : Fin d) : ZS j (X1 j) := by
  intro e
  have h2 : ∀ e : Ed d, bb j e j = r3 (e j) := fun e => act_i j r3 e
  simp only [X1, h2, ← Pi.single_add, f5_sum, Pi.single_zero]

theorem sta0 (d : ℕ) : (jo (X0 d), fun j => X1 j) ∈ KA d (Xm d) ∪ KB d (Xm d) :=
  Or.inl ⟨⟨_, rfl, X0_ZS⟩, X1_DO⟩
theorem sta1 (j : Fin d) (l : Fin d → Ed d → Xm d) (h0 : l j = 0) (hl : ∀ i, l i = 0 ∨ l i = X1 i) :
    (jo (X1 j), l) ∈ KA d (Xm d) ∪ KB d (Xm d) :=
  Or.inr ⟨j, Or.inr ⟨_, rfl, X1_ZS j, X1_DO j⟩, h0, fun i => by
    rcases hl i with h | h <;> simp only [h]
    · exact DO_zero i
    · exact X1_DO i⟩

end states
end OMA.W

-- part 21
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

/-! ### integer jumps -/
section jz
variable {X : Type*} [TopologicalSpace X] {G N : Type*} [Group G] [AddCommGroup N] (ι : Multiplicative N →* G)

noncomputable def jz (A : Set X) (h : X → ℝ) (z z' : X) : ℤ :=
  open Classical in if z' ∈ A then (if 0 < h z' then 1 else 0) - (if 0 < h z then 1 else 0) else 0

theorem jz_off {A : Set X} {h : X → ℝ} {z : X} (hz : (∀ᶠ y in 𝓝 z, y ∉ A) ∨ (ContinuousAt h z ∧ h z ≠ 0)) :
    ∀ᶠ q in 𝓝 (z, z), jz A h q.1 q.2 = 0 := by
  rcases hz with hz | ⟨hc, h0⟩
  · filter_upwards [dup hz] with q hq
    rw [jz, if_neg hq.2]
  · filter_upwards [dup (sgn_ev hc h0)] with q hq
    have := decide_eq_decide.1 (hq.1.trans hq.2.symm)
    unfold jz; simp only [this]; simp

theorem jz_on {A : Set X} {h : X → ℝ} {z : X} (hz : ∀ᶠ y in 𝓝 z, y ∈ A) :
    ∀ᶠ q in 𝓝 (z, z), jz A h q.1 q.2 = (if 0 < h q.2 then 1 else 0) - (if 0 < h q.1 then 1 else 0) := by
  filter_upwards [dup hz] with q hq
  rw [jz, if_pos hq.2]

def GoodAt (A : Set X) (h : X → ℝ) (z : X) : Prop :=
  ((∀ᶠ y in 𝓝 z, y ∉ A) ∨ (ContinuousAt h z ∧ h z ≠ 0)) ∨ ∀ᶠ y in 𝓝 z, y ∈ A

theorem good_pot {A : Set X} {h : X → ℝ} {z : X} (hz : GoodAt A h z) :
    ∃ φ : X → ℤ, ∀ᶠ q in 𝓝 (z, z), jz A h q.1 q.2 = φ q.2 - φ q.1 := by
  rcases hz with hz | hz
  · exact ⟨fun _ => 0, (jz_off hz).mono fun q hq => by rw [hq]; simp⟩
  · exact ⟨fun z => if 0 < h z then 1 else 0, jz_on hz⟩

theorem bse_LS {K : Type*} [Fintype K] (A : K → Set X) (h : K → X → ℝ) (L : K → N) {U : Set X}
    (hU : ∀ z ∈ U, ∀ k, GoodAt (A k) (h k) z) :
    LS (fun z z' => io ι (∑ k, jz (A k) (h k) z z' • L k)) U := by
  intro z hz
  choose φ hφ using fun k => good_pot (hU z hz k)
  refine ⟨fun z => io ι (∑ k, φ k z • L k), ?_⟩
  filter_upwards [eventually_all.2 hφ] with q hq
  rw [← io_neg, ← io_add]
  congr 1
  simp only [hq, sub_smul, Finset.sum_sub_distrib]; abel

end jz

def nr1 (w : ℝ × ℝ) : ℝ := |w.1| + |w.2|
theorem nr1_cont : Continuous nr1 := by unfold nr1; fun_prop

theorem cr_alt (x : T4) : ∀ᶠ q in 𝓝 (x, x), (if 0 < Cc q.2 then (if 0 < Ss q.2 then (1:ℤ) else 0) - (if 0 < Ss q.1 then 1 else 0) else 0) = cr q.1 q.2 := by
  by_cases h0 : Ss x = 0
  · rcases Cc_of_Ss_zero h0 with h1 | h1
    · have h2 : ∀ᶠ y in 𝓝 x, 0 < Cc y := continuous_Cc.continuousAt.eventually (lt_mem_nhds (by rw [h1]; norm_num))
      filter_upwards [dup h2] with q hq
      rw [cr, if_pos hq.1, if_pos hq.2]
    · have h2 : ∀ᶠ y in 𝓝 x, Cc y < 0 := continuous_Cc.continuousAt.eventually (gt_mem_nhds (by rw [h1]; norm_num))
      filter_upwards [dup h2] with q hq
      rw [cr, if_neg (not_lt.2 hq.1.le), if_neg (not_lt.2 hq.2.le)]
  · filter_upwards [dup (sgn_ev (f := Ss) continuous_Ss.continuousAt h0)] with q hq
    have := decide_eq_decide.1 (hq.1.trans hq.2.symm)
    unfold cr; simp only [this]; simp

section root
variable {d : ℕ}

/-- walls in the solid torus -/
noncomputable def hM : Fin (d+1) → Mo d → ℝ := Fin.cases (fun z => z.2.2) (fun j z => Ss (z.1 j))
def AM : Fin (d+1) → Set (Mo d) :=
  Fin.cases {z | (0 < z.2.1 ∧ z.2.1 < 2) ∧ |z.2.2| < 1} (fun j => {z | 0 < Cc (z.1 j) ∧ nr1 z.2 < 3 + (j.val : ℝ)})
def LM : Fin (d+1) → Ed d → Xm d := Fin.cases (X0 d) (fun j => X1 j)

theorem hM_cont (k : Fin (d+1)) : Continuous (hM (d := d) k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · show Continuous fun z : Mo d => z.2.2; fun_prop
  · show Continuous fun z : Mo d => Ss (z.1 j); fun_prop [Cc, Ss]

theorem AM_open (k : Fin (d+1)) : IsOpen (AM (d := d) k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · show IsOpen {z : Mo d | (0 < z.2.1 ∧ z.2.1 < 2) ∧ |z.2.2| < 1}
    have hc : Continuous fun z : Mo d => z.2.1 := by fun_prop
    have hc3 : Continuous fun z : Mo d => |z.2.2| := by fun_prop
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).inter (isOpen_lt hc3 continuous_const)
  · show IsOpen {z : Mo d | 0 < Cc (z.1 j) ∧ nr1 z.2 < 3 + (j.val : ℝ)}
    have hc : Continuous fun z : Mo d => Cc (z.1 j) := by fun_prop [Cc, Ss]
    have hc2 : Continuous fun z : Mo d => nr1 z.2 := nr1_cont.comp (by fun_prop)
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc2 continuous_const)

noncomputable def nM (z z' : Mo d) : Ed d → Xm d := ∑ k, jz (AM k) (hM k) z z' • LM k
noncomputable def bM (z z' : Mo d) : Gr d (Xm d) := io io1 (nM z z')

noncomputable def fj (r : ℝ) : C3 → C3 := fun z => (((z.2.2/8 : ℝ) : T4), ((r + z.2.1/8) * Cc z.1, (r + z.2.1/8) * Ss z.1))
noncomputable def gj (r : ℝ) : C3 → C3 := fun y => (ang y.2.1 y.2.2, (8 * (|y.2.1| + |y.2.2| - r), 8 * rep y.1))

theorem fj_inv {r : ℝ} (hr : 1 ≤ r) {z : C3} (hz : ‖z.2‖ < 2) : InvAt (fj r) (gj r) z := by
  obtain ⟨h1, h2⟩ := norm_lt_iff'.1 hz
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  have hp : 0 < r + z.2.1/8 := by linarith
  have hn : |(r + z.2.1/8) * Cc z.1| + |(r + z.2.1/8) * Ss z.1| = r + z.2.1/8 := polar_abs hp.le z.1
  refine ⟨by unfold fj; fun_prop [Cc, Ss], ?_, ?_, ?_⟩
  · have c1 : ContinuousAt (fun y : C3 => ang y.2.1 y.2.2) (fj r z) :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => ang p.1 p.2) (f := fun y : C3 => y.2)
        (ang_cont (a := (fj r z).2.1) (b := (fj r z).2.2) (by show 0 < |(r + z.2.1/8) * Cc z.1| + |(r + z.2.1/8) * Ss z.1|; rw [hn]; exact hp)) (by fun_prop)
    have c2 : ContinuousAt (fun y : C3 => rep y.1) (fj r z) :=
      ContinuousAt.comp (g := rep) (f := fun y : C3 => y.1)
        (rep_cont (ne_two (by linarith) (by linarith))) (by fun_prop)
    exact c1.prodMk ((by fun_prop : ContinuousAt (fun y : C3 => 8 * (|y.2.1| + |y.2.2| - r)) (fj r z)).prodMk (c2.const_mul 8))
  · unfold gj fj
    simp only
    rw [ang_polar hp, hn, rep_coe (by linarith) (by linarith)]
    ext
    · rfl
    · simp only; ring
    · simp only; ring
  · have ho : IsOpen {y : C3 | 0 < |y.2.1| + |y.2.2|} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds (show 0 < |(r + z.2.1/8) * Cc z.1| + |(r + z.2.1/8) * Ss z.1| by rw [hn]; exact hp)] with y hy
    obtain ⟨a1, a2⟩ := ang_spec hy
    unfold gj fj
    simp only
    have e1 : r + 8 * (|y.2.1| + |y.2.2| - r) / 8 = |y.2.1| + |y.2.2| := by ring
    have e2 : 8 * rep y.1 / 8 = rep y.1 := by ring
    rw [e1, e2, a1, a2, coe_rep]

/-- the tubes -/
noncomputable def mt : Option (Option (Fin d)) → Mo d → Mo d
  | none => fun z => (z.1, (-(z.2.1/8), z.2.2/8))
  | some none => fun z => (z.1, (2 + z.2.1/8, z.2.2/8))
  | some (some j) => dm j (fj (3 + (j.val:ℝ)))

def lvN : Option (Option (Fin d)) → ℕ
  | none => 0
  | some none => 2
  | some (some j) => 3 + j.val

theorem lvN_inj {κ κ' : Option (Option (Fin d))} (h : lvN κ = lvN κ') : κ = κ' := by
  rcases κ with _ | _ | j <;> rcases κ' with _ | _ | j' <;> simp only [lvN] at h <;> first | rfl | omega | skip
  have : j = j' := Fin.ext (by omega)
  rw [this]

theorem mt_n1 (κ : Option (Option (Fin d))) {z : Mo d} (hz : ‖z.2‖ < 2) :
    |nr1 (mt κ z).2 - lvN κ| < 1/2 := by
  obtain ⟨h1, h2⟩ := norm_lt_iff'.1 hz
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  rcases κ with _ | _ | j
  · show |(|(-(z.2.1/8))| + |z.2.2/8|) - ((0:ℕ):ℝ)| < 1/2
    rw [abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8), Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  · show |(|2 + z.2.1/8| + |z.2.2/8|) - ((2:ℕ):ℝ)| < 1/2
    rw [abs_of_pos (show 0 < 2 + z.2.1/8 by linarith), abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    have := abs_nonneg z.2.2
    push_cast
    rw [abs_lt]; constructor <;> linarith
  · show |(|(3 + (j.val:ℝ) + z.2.1/8) * Cc (z.1 j)| + |(3 + (j.val:ℝ) + z.2.1/8) * Ss (z.1 j)|) - ((3 + j.val : ℕ):ℝ)| < 1/2
    have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    rw [polar_abs (by linarith)]
    push_cast
    rw [abs_lt]; constructor <;> linarith

theorem mt_opEmb (κ : Option (Option (Fin d))) : OpEmb (mt κ) (tb d 2) := by
  rcases κ with _ | _ | j
  · refine OpEmb.of_inv (isOpen_tb _ _) (fun y => (y.1, (-(8 * y.2.1), 8 * y.2.2))) fun z _ => ⟨?_, ?_, ?_, ?_⟩
    · show ContinuousAt (fun z : Mo d => (z.1, (-(z.2.1/8), z.2.2/8))) z; fun_prop
    · fun_prop
    · ext <;> simp only [mt] <;> ring
    · refine Eventually.of_forall fun y => ?_
      ext <;> simp only [mt] <;> ring
  · refine OpEmb.of_inv (isOpen_tb _ _) (fun y => (y.1, (8 * (y.2.1 - 2), 8 * y.2.2))) fun z _ => ⟨?_, ?_, ?_, ?_⟩
    · show ContinuousAt (fun z : Mo d => (z.1, (2 + z.2.1/8, z.2.2/8))) z; fun_prop
    · fun_prop
    · ext <;> simp only [mt] <;> ring
    · refine Eventually.of_forall fun y => ?_
      ext <;> simp only [mt] <;> ring
  · have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    exact OpEmb.of_inv (isOpen_tb _ _) _ fun z hz => dm_inv j (fj_inv (by linarith) hz)

theorem mt_disj {κ κ' : Option (Option (Fin d))} {z z' : Mo d} (hz : z ∈ tb d 2) (hz' : z' ∈ tb d 2)
    (h : mt κ z = mt κ' z') : κ = κ' := by
  have h1 := abs_lt.1 (mt_n1 κ hz)
  have h2 := abs_lt.1 (mt_n1 κ' hz')
  rw [h] at h1
  refine lvN_inj ?_
  have h3 : (lvN κ : ℝ) < lvN κ' + 1 := by linarith
  have h4 : (lvN κ' : ℝ) < lvN κ + 1 := by linarith
  have h5 : lvN κ < lvN κ' + 1 := by exact_mod_cast h3
  have h6 : lvN κ' < lvN κ + 1 := by exact_mod_cast h4
  omega

theorem mt_fill : FillOK (mt (d := d)) (tc d 1) (tb d (3/2)) (tc d (3/2)) (tb d 2) :=
  { emb := mt_opEmb
    disj := fun _ _ _ _ hp hq h => mt_disj hp hq h
    hO := isOpen_tb _ _
    hKO := tc_sub_tb (by norm_num)
    hOC := tb_sub_tc le_rfl
    hC := isCompact_tc _ _
    hC2 := tc_sub_tb (by norm_num) }

theorem bM_LS : LS (bM (d := d)) (⋃ κ, mt κ '' tc d 1)ᶜ := by
  refine bse_LS io1 (fun k => AM k) (fun k => hM k) LM ?_
  intro z hz k
  by_cases h0 : hM k z = 0
  · refine Or.imp_left Or.inl ?_
    revert h0
    refine Fin.cases ?_ (fun j => ?_) k
    · intro h0
      have h0 : z.2.2 = 0 := h0
      have hc : Continuous fun z : Mo d => z.2.1 := by fun_prop
      have nr1 : z.2.1 ≠ 0 := fun h => hz (mem_iUnion.2 ⟨none, (z.1, 0), by simp [tc], by
        ext <;> simp [mt, h, h0]⟩)
      have n2 : z.2.1 ≠ 2 := fun h => hz (mem_iUnion.2 ⟨some none, (z.1, 0), by simp [tc], by
        ext <;> simp [mt, h, h0]⟩)
      rcases lt_or_gt_of_ne nr1 with h1 | h1
      · left
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with y hy h2
        exact absurd h2.1.1 (not_lt.2 (le_of_lt hy))
      · rcases lt_or_gt_of_ne n2 with h2 | h2
        · right; exact (AM_open 0).mem_nhds ⟨⟨h1, h2⟩, by rw [h0]; simp⟩
        · left
          filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h2)] with y hy h2
          exact absurd h2.1.2 (not_lt.2 (le_of_lt hy))
    · intro h0
      have h0 : Ss (z.1 j) = 0 := h0
      have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
      have hc : Continuous fun z : Mo d => Cc (z.1 j) := by fun_prop [Cc, Ss]
      have hc2 : Continuous fun z : Mo d => nr1 z.2 := nr1_cont.comp (by fun_prop)
      rcases Cc_of_Ss_zero h0 with h1 | h1
      · have n3 : nr1 z.2 ≠ 3 + (j.val : ℝ) := by
          intro h
          obtain ⟨x, hx1, hx2⟩ := polar_exists z.2.1 z.2.2 (by show 0 < nr1 z.2; rw [h]; linarith)
          have h' : |z.2.1| + |z.2.2| = 3 + (j.val : ℝ) := h
          rw [h'] at hx1 hx2
          refine hz (mem_iUnion.2 ⟨some (some j), (Function.update z.1 j x, 0), by simp [tc], ?_⟩)
          simp only [mt, dm, fj, Function.update_self, Prod.fst_zero, Prod.snd_zero, zero_div, add_zero, ← hx1, ← hx2,
            Function.update_idem]
          refine Prod.ext ?_ rfl
          have : z.1 j = ((0:ℝ):T4) := by rw [eq_zero_of_Cc h1]; simp
          simp only [← this, Function.update_eq_self]
        rcases lt_or_gt_of_ne n3 with h2 | h2
        · right; exact (AM_open j.succ).mem_nhds ⟨by rw [h1]; norm_num, h2⟩
        · left
          filter_upwards [hc2.continuousAt.eventually (lt_mem_nhds h2)] with y hy h2
          exact absurd h2.2 (not_lt.2 (le_of_lt hy))
      · left
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show Cc (z.1 j) < 0 by rw [h1]; norm_num))] with y hy h2
        exact absurd h2.1 (not_lt.2 (le_of_lt hy))
  · exact Or.inl (Or.inr ⟨(hM_cont k).continuousAt, h0⟩)

/-- labels of the tubes -/
noncomputable def pK : Option (Option (Fin d)) → Ed d → Xm d
  | none => X0 d
  | some none => X0 d
  | some (some j) => X1 j
noncomputable def fK : Option (Option (Fin d)) → Fin d → Ed d → Xm d
  | none => fun l => X1 l
  | some none => fun l => X1 l
  | some (some j) => fun l => if j < l then X1 l else 0

theorem stK (κ : Option (Option (Fin d))) : (jo (pK κ), fK κ) ∈ KA d (Xm d) ∪ KB d (Xm d) := by
  rcases κ with _ | _ | j
  · exact sta0 d
  · exact sta0 d
  · refine sta1 j _ (by simp [fK]) fun i => ?_
    simp only [fK]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

noncomputable def mz (w w' : ℝ × ℝ) : ℤ := if w'.1 < 0 then (if 0 < w'.2 then 1 else 0) - (if 0 < w.2 then 1 else 0) else 0

theorem mer_io {G N : Type*} [Group G] [AddCommGroup N] (ι : Multiplicative N →* G) (n : N) (w w' : ℝ × ℝ) :
    mer (io ι n) w w' = io ι (mz w w' • n) := by
  rw [io_zsmul]
  unfold mer mz jmp
  by_cases h1 : w'.1 < 0 <;> by_cases h2 : 0 < w.2 <;> by_cases h3 : 0 < w'.2 <;> simp [h1, h2, h3]

theorem nM_eq (z z' : Mo d) : nM z z' = jz (AM 0) (hM 0) z z' • X0 d + ∑ j : Fin d, jz (AM j.succ) (hM j.succ) z z' • X1 j := by
  rw [nM, Fin.sum_univ_succ]; rfl

theorem jz_succ (j : Fin d) (z z' : Mo d) : jz (AM j.succ) (hM j.succ) z z' =
    if nr1 z'.2 < 3 + (j.val:ℝ) then
      (if 0 < Cc (z'.1 j) then (if 0 < Ss (z'.1 j) then (1:ℤ) else 0) - (if 0 < Ss (z.1 j) then 1 else 0) else 0) else 0 := by
  have : (z' ∈ AM (d := d) j.succ) ↔ (0 < Cc (z'.1 j) ∧ nr1 z'.2 < 3 + (j.val:ℝ)) := Iff.rfl
  unfold jz
  simp only [this]
  show (if _ then (if 0 < Ss (z'.1 j) then (1:ℤ) else 0) - (if 0 < Ss (z.1 j) then 1 else 0) else 0) = _
  by_cases h1 : 0 < Cc (z'.1 j) <;> by_cases h2 : nr1 z'.2 < 3 + (j.val:ℝ) <;> simp [h1, h2]

theorem jz_zero (z z' : Mo d) : jz (AM 0) (hM 0) z z' =
    if (0 < z'.2.1 ∧ z'.2.1 < 2) ∧ |z'.2.2| < 1 then (if 0 < z'.2.2 then (1:ℤ) else 0) - (if 0 < z.2.2 then 1 else 0) else 0 := by
  have : (z' ∈ AM (d := d) 0) ↔ ((0 < z'.2.1 ∧ z'.2.1 < 2) ∧ |z'.2.2| < 1) := Iff.rfl
  unfold jz
  simp only [this]; rfl

theorem bM_tube (κ : Option (Option (Fin d))) : LE (pb (mt κ) bM) (stdM io1 (jo (pK κ)) (fK κ)) (tb d 2) := by
  intro z hz
  have hcr : ∀ᶠ q in 𝓝 (z, z), ∀ j : Fin d, (if 0 < Cc (q.2.1 j) then (if 0 < Ss (q.2.1 j) then (1:ℤ) else 0) - (if 0 < Ss (q.1.1 j) then 1 else 0) else 0) = cr (q.1.1 j) (q.2.1 j) :=
    eventually_all.2 fun j => (tendsto_diag (f := fun z : Mo d => z.1 j) (y := z) (by fun_prop)).eventually (cr_alt (z.1 j))
  suffices h : ∀ᶠ q in 𝓝 (z, z), nM (mt κ q.1) (mt κ q.2) = mz q.1.2 q.2.2 • pK κ + Wl (fK κ) q.1.1 q.2.1 by
    filter_upwards [h] with q hq
    show io io1 (nM _ _) = mer (io io1 (pK κ)) _ _ * io io1 _
    rw [hq, io_add, mer_io]
  have s8 : ∀ t : ℝ, 0 < t/8 ↔ 0 < t := fun t => by constructor <;> intro h <;> linarith
  rcases κ with _ | _ | j
  · filter_upwards [hcr, ev_mem (isOpen_tb d 2) hz] with q hq hq2
    obtain ⟨h1, h2⟩ := norm_lt_iff'.1 hq2.2
    have h1' := abs_lt.1 h1
    have h3 := (abs_lt.1 (mt_n1 none hq2.2)).2
    rw [nM_eq, jz_zero, Wl]
    congr 1
    · congr 1
      have h8 : |q.2.2.2/8| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]; linarith
      show (if (0 < -(q.2.2.1/8) ∧ -(q.2.2.1/8) < 2) ∧ |q.2.2.2/8| < 1 then (if 0 < q.2.2.2/8 then (1:ℤ) else 0) - (if 0 < q.1.2.2/8 then 1 else 0) else 0) = mz _ _
      have : ((0 < -(q.2.2.1/8) ∧ -(q.2.2.1/8) < 2) ∧ |q.2.2.2/8| < 1) ↔ q.2.2.1 < 0 :=
        ⟨fun h => by linarith [h.1.1], fun h => ⟨⟨by linarith, by linarith⟩, h8⟩⟩
      simp only [this, s8, mz]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [jz_succ, if_pos, ← hq j]; · rfl
      have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
      simp only [lvN, Nat.cast_zero, sub_zero] at h3; linarith
  · filter_upwards [hcr, ev_mem (isOpen_tb d 2) hz] with q hq hq2
    obtain ⟨h1, h2⟩ := norm_lt_iff'.1 hq2.2
    have h1' := abs_lt.1 h1
    have h3 := (abs_lt.1 (mt_n1 (some none) hq2.2)).2
    rw [nM_eq, jz_zero, Wl]
    congr 1
    · congr 1
      have h8 : |q.2.2.2/8| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]; linarith
      show (if (0 < 2 + q.2.2.1/8 ∧ 2 + q.2.2.1/8 < 2) ∧ |q.2.2.2/8| < 1 then (if 0 < q.2.2.2/8 then (1:ℤ) else 0) - (if 0 < q.1.2.2/8 then 1 else 0) else 0) = mz _ _
      have : ((0 < 2 + q.2.2.1/8 ∧ 2 + q.2.2.1/8 < 2) ∧ |q.2.2.2/8| < 1) ↔ q.2.2.1 < 0 :=
        ⟨fun h => by linarith [h.1.2], fun h => ⟨⟨by linarith, by linarith⟩, h8⟩⟩
      simp only [this, s8, mz]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [jz_succ, if_pos, ← hq j]; · rfl
      have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
      simp only [lvN] at h3; push_cast at h3; linarith
  · have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    have hz0 : ∀ᶠ q in 𝓝 (z, z), jz (AM 0) (hM 0) (mt (some (some j)) q.1) (mt (some (some j)) q.2) = 0 := by
      refine (tendsto_diag ((mt_opEmb (some (some j))).2.1 z hz)).eventually (jz_off ?_)
      obtain ⟨h1, h2⟩ := norm_lt_iff'.1 hz
      have h1' := abs_lt.1 h1
      have hp : 0 < 3 + (j.val:ℝ) + z.2.1/8 := by linarith
      by_cases h0 : Ss (z.1 j) = 0
      · left
        have hw : |(mt (some (some j)) z).2.1| = 3 + (j.val:ℝ) + z.2.1/8 := by
          show |(3 + (j.val:ℝ) + z.2.1/8) * Cc (z.1 j)| = _
          rw [abs_mul, abs_of_pos hp]
          rcases Cc_of_Ss_zero h0 with h | h <;> rw [h] <;> simp
        have hc : Continuous fun z : Mo d => |z.2.1| := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 2 < |(mt (some (some j)) z).2.1| by rw [hw]; linarith))] with y hy h3
        have h4 : |y.2.1| < 2 := abs_lt.2 ⟨by linarith [h3.1.1], h3.1.2⟩
        linarith
      · right
        exact ⟨(hM_cont 0).continuousAt, mul_ne_zero hp.ne' h0⟩
    filter_upwards [hcr, hz0, ev_mem (isOpen_tb d 2) hz] with q hq hq0 hq2
    obtain ⟨h1, h2⟩ := norm_lt_iff'.1 hq2.2
    have h1' := abs_lt.1 h1
    have h2' := abs_lt.1 h2
    have h2'' := abs_lt.1 (norm_lt_iff'.1 hq2.1).2
    have hn : nr1 (mt (some (some j)) q.2).2 = 3 + (j.val:ℝ) + q.2.2.1/8 := by
      show |(3 + (j.val:ℝ) + q.2.2.1/8) * Cc _| + |(3 + (j.val:ℝ) + q.2.2.1/8) * Ss _| = _
      exact polar_abs (by linarith) _
    have key : ∀ l : Fin d, jz (AM l.succ) (hM l.succ) (mt (some (some j)) q.1) (mt (some (some j)) q.2) • X1 l =
        (if l = j then mz q.1.2 q.2.2 • X1 j else 0) + cr (q.1.1 l) (q.2.1 l) • fK (some (some j)) l := by
      intro l
      rw [jz_succ, hn]
      by_cases hl : l = j
      · subst hl
        have e1 : ∀ q : Mo d, (mt (some (some l)) q).1 l = ((q.2.2/8 : ℝ) : T4) := fun q => Function.update_self _ _ _
        rw [if_pos rfl, e1, e1, Cc_coe (by linarith) (by linarith), Ss_coe (by linarith) (by linarith), Ss_coe (by linarith) (by linarith)]
        have a1 : 0 < 1 - |q.2.2.2/8| := by
          have : |q.2.2.2/8| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
          linarith
        have a2 : ∀ t : ℝ, -2 < t → t < 2 → 1 - |t/8 - 1| = t/8 := fun t _ _ => by rw [abs_of_nonpos (by linarith)]; ring
        rw [if_pos a1, a2 _ h2'.1 h2'.2, a2 _ h2''.1 h2''.2]
        have a3 : (3 + (l.val:ℝ) + q.2.2.1/8 < 3 + (l.val:ℝ)) ↔ q.2.2.1 < 0 := by constructor <;> intro h <;> linarith
        have a4 : fK (some (some l)) l = 0 := by simp [fK]
        rw [a4, smul_zero, add_zero]
        simp only [a3, s8, mz]
      · have e1 : ∀ q : Mo d, (mt (some (some j)) q).1 l = q.1 l := fun q => Function.update_of_ne hl _ _
        rw [if_neg hl, zero_add, e1, e1, hq l]
        by_cases hjl : j < l
        · have : (j.val:ℝ) + 1 ≤ l.val := by exact_mod_cast hjl
          rw [if_pos (by linarith)]; simp only [fK, if_pos hjl]
        · have h5 : l < j := lt_of_le_of_ne (not_lt.1 hjl) hl
          have : (l.val:ℝ) + 1 ≤ j.val := by exact_mod_cast h5
          rw [if_neg (by linarith)]; simp only [fK, if_neg hjl]; simp
    rw [nM_eq, hq0, zero_smul, zero_add, Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    rfl

/-- the filled system in the solid torus -/
theorem TM_ex (P : ℕ → Prm fam4 {0} d) : ∃ T : Mo d → Mo d → Gr d (Xm d),
    LS T (⋃ κ, mt κ '' Zt P)ᶜ ∧ ∀ a b, (∀ κ, a ∉ mt κ '' tb d (3/2)) → T a b = bM a b := by
  choose S hS hS2 using fun κ => tree_ex (staG d (Xm d)) P (stK (d := d) κ)
  refine ⟨fill bM mt (tb d (3/2)) (fun _ _ => 1) S, ?_, fun a b h => fill_out fun k => Or.inl (h k)⟩
  have h1 := fill_LS mt_fill (t := bM) (U := univ) (g := fun _ _ => 1) (s := S) (L := fun _ => Zt P)
    (bM_LS.mono fun x hx => hx.2) hS ?_
  · exact h1.mono fun x hx => ⟨trivial, hx⟩
  · rintro κ z ⟨hz2, hz1⟩
    have hz1' : 1 < ‖z.2‖ := not_le.1 hz1
    have ho : IsOpen {z : Mo d | 1 < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ev_mem ho hz1', bM_tube κ z hz2] with q h1 h2
    rw [h2, gau, hS2 κ _ _ (fun h => absurd h.1 (not_lt.2 h1.1.le))]
    simp

end root
end OMA.W

-- part 22
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section sph
variable {G : Type*} [Group G] {n : ℕ}

abbrev cS (n : ℕ) : (Fin n → ℝ) → SphereModel n := fun y => (y : SphereModel n)

/-- extension of a system by the trivial one near infinity -/
theorem sph_ext {t : (Fin n → ℝ) → (Fin n → ℝ) → G} {Z0 : Set (Fin n → ℝ)} (h : LS t Z0ᶜ) (BB : ℝ)
    (hB : ∀ x y, BB < ‖x‖ → BB < ‖y‖ → t x y = 1) :
    ∃ T : SphereModel n → SphereModel n → G, LS T (cS n '' Z0)ᶜ ∧ ∀ x y : Fin n → ℝ, T (cS n x) (cS n y) = t x y := by
  refine ⟨fun a b => OnePoint.elim a 1 (fun x => OnePoint.elim b 1 (t x)), ?_, fun x y => rfl⟩
  intro a ha
  induction a using OnePoint.rec with
  | infty =>
    refine ⟨fun _ => 1, ?_⟩
    have h1 := inf_nhds (n := n) BB
    filter_upwards [ev_mem h1.2 (mem_of_mem_nhds h1.1)] with q hq
    obtain ⟨a, b⟩ := q
    simp only at hq ⊢
    induction a using OnePoint.rec with
    | infty => simp
    | coe x =>
      induction b using OnePoint.rec with
      | infty => simp
      | coe y =>
        show t x y = _
        rw [hB x y (hq.1 x rfl) (hq.2 y rfl)]; simp
  | coe x =>
    have hx : x ∉ Z0 := fun h => ha ⟨x, h, rfl⟩
    obtain ⟨φ, hφ⟩ := h x hx
    refine ⟨fun a => OnePoint.elim a 1 φ, ?_⟩
    rw [← coe_opEmb.map_diag (mem_univ x), eventually_map]
    exact hφ

end sph

section root2
variable (e : ℕ)

noncomputable def RR : ℝ := (e:ℝ) + 6
theorem RR_pos : 0 < RR e := by unfold RR; positivity
noncomputable def psi (x : Fin (e+3) → ℝ) : Mo (e+1) := (aa (RR e) (e+1) x, qq (RR e) (e+1) x)

theorem psi_cont {x : Fin (e+3) → ℝ} (hx : ‖qq (RR e) (e+1) x‖ < RR e) : ContinuousAt (psi e) x :=
  (aa_cont (RR_pos e) (e+1) hx).prodMk (qq_cont _ _).continuousAt

theorem psi_Ph {z : Mo (e+1)} (hz : ‖z.2‖ < RR e) : psi e (Ph (RR e) (e+1) z) = z := by
  obtain ⟨h1, h2⟩ := qq_Ph (RR_pos e) (e+1) hz
  exact Prod.ext h2 h1

theorem Ph_psi {x : Fin (e+3) → ℝ} (hx : ‖qq (RR e) (e+1) x‖ < RR e) : Ph (RR e) (e+1) (psi e x) = x :=
  Ph_qq (RR_pos e) (e+1) hx

theorem norm_le_nr1 (w : ℝ × ℝ) : ‖w‖ ≤ nr1 w := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have := abs_nonneg w.1; have := abs_nonneg w.2
  exact max_le (by unfold nr1; linarith) (by unfold nr1; linarith)

theorem lvN_le {d : ℕ} (κ : Option (Option (Fin d))) : (lvN κ : ℝ) ≤ d + 2 := by
  have : lvN κ ≤ d + 2 := by
    rcases κ with _ | _ | j <;> simp only [lvN]
    · omega
    · omega
    · have := j.2; omega
  exact_mod_cast this

theorem mt_far {d : ℕ} (κ : Option (Option (Fin d))) {z : Mo d} (hz : (d:ℝ) + 3 ≤ nr1 z.2) : z ∉ mt κ '' tb d 2 := by
  rintro ⟨y, hy, rfl⟩
  have := (abs_lt.1 (mt_n1 κ hy)).2
  have := lvN_le κ
  linarith

theorem mt_collar {d : ℕ} (κ : Option (Option (Fin d))) {z : Mo d} (h1 : 1/2 ≤ nr1 z.2) (h2 : nr1 z.2 ≤ 3/2) :
    z ∉ mt κ '' tb d 2 := by
  rintro ⟨y, hy, rfl⟩
  have h3 := abs_lt.1 (mt_n1 κ hy)
  rcases κ with _ | _ | j
  · have : ((lvN (d := d) none : ℕ) : ℝ) = 0 := by simp [lvN]
    rw [this] at h3; linarith
  · have : ((lvN (d := d) (some none) : ℕ) : ℝ) = 2 := by simp [lvN]
    rw [this] at h3; linarith
  · have : ((lvN (d := d) (some (some j)) : ℕ) : ℝ) = 3 + j.val := by simp [lvN]
    have hj : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    rw [this] at h3; linarith

theorem bM_far {d : ℕ} (z : Mo d) {z' : Mo d} (hz : (d:ℝ) + 3 ≤ nr1 z'.2) : bM z z' = 1 := by
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have : nM z z' = 0 := by
    rw [nM_eq, jz_zero, if_neg, zero_smul, zero_add]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hj : (j.val:ℝ) + 1 ≤ d := by exact_mod_cast j.2
      rw [jz_succ, if_neg (by linarith), zero_smul]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have : nr1 z'.2 = |z'.2.1| + |z'.2.2| := rfl
      rw [abs_of_pos h1] at this; linarith
  rw [bM, this]; exact io_zero _

theorem far_nr1 {x : Fin (e+3) → ℝ} (hx : (e:ℝ) + 5 + RR e * 2^(e+2) < ‖x‖) : (e:ℝ) + 5 < nr1 (qq (RR e) (e+1) x) := by
  by_contra hc
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
  have h1 : |(qq (RR e) (e+1) x).1| + |(qq (RR e) (e+1) x).2| ≤ (e:ℝ) + 5 := not_lt.1 hc
  have h2 := qq_bd' (RR_pos e) e (x := x) (B := (e:ℝ) + 5) (by linarith)
    ((le_abs_self _).trans (by linarith [abs_nonneg (qq (RR e) (e+1) x).2])) (by linarith [abs_nonneg (qq (RR e) (e+1) x).1])
  linarith

/-- the root system on the sphere -/
theorem root_ex (P : ℕ → Prm fam4 {0} (e+1)) : ∃ T : SphereModel (e+3) → SphereModel (e+3) → Gr (e+1) (Xm (e+1)),
    LS T (cS (e+3) '' (⋃ κ, Ph (RR e) (e+1) '' (mt κ '' Zt P)))ᶜ ∧
    ∀ x y, (∀ κ, psi e x ∉ mt κ '' tb (e+1) 2) → T (cS _ x) (cS _ y) = bM (psi e x) (psi e y) := by
  obtain ⟨T, h1, h2⟩ := TM_ex P
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
  have h32 : tb (e+1) (3/2) ⊆ tb (e+1) 2 := tb_mono (by norm_num)
  have hfar : ∀ x y, (e:ℝ) + 4 ≤ nr1 (qq (RR e) (e+1) x) → (e:ℝ) + 4 ≤ nr1 (qq (RR e) (e+1) y) → T (psi e x) (psi e y) = 1 := by
    intro x y hx hy
    rw [h2 _ _ fun κ h => mt_far κ (z := psi e x) (by push_cast; show _ ≤ nr1 (qq (RR e) (e+1) x); linarith) (image_mono h32 h)]
    exact bM_far _ (by push_cast; show _ ≤ nr1 (qq (RR e) (e+1) y); linarith)
  have hLS : LS (pb (psi e) T) (⋃ κ, Ph (RR e) (e+1) '' (mt κ '' Zt P))ᶜ := by
    intro x hx
    by_cases hR : ‖qq (RR e) (e+1) x‖ < RR e
    · refine h1.pb (f := psi e) (W := {x}) (by rintro _ rfl; exact psi_cont e hR) ?_ x rfl
      rintro _ rfl hc
      obtain ⟨κ, hκ⟩ := mem_iUnion.1 hc
      exact hx (mem_iUnion.2 ⟨κ, _, hκ, Ph_psi e hR⟩)
    · refine ⟨fun _ => 1, ?_⟩
      have h3 : (e:ℝ) + 4 < nr1 (qq (RR e) (e+1) x) := by
        have := norm_le_nr1 (qq (RR e) (e+1) x)
        have h4 : RR e = (e:ℝ) + 6 := rfl
        linarith [not_lt.1 hR]
      have hc : Continuous fun x => nr1 (qq (RR e) (e+1) x) := nr1_cont.comp (qq_cont _ _)
      filter_upwards [ev_mem (isOpen_lt continuous_const hc) h3] with q hq
      show T _ _ = _
      rw [hfar _ _ (le_of_lt hq.1) (le_of_lt hq.2)]; simp
  obtain ⟨T', h3, h4⟩ := sph_ext hLS ((e:ℝ) + 5 + RR e * 2^(e+2)) (fun x y hx hy =>
    hfar x y (by linarith [far_nr1 e hx]) (by linarith [far_nr1 e hy]))
  exact ⟨T', h3, fun x y hx => (h4 x y).trans (h2 _ _ fun κ h => hx κ (image_mono h32 h))⟩

end root2
end OMA.W

-- part 23
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section sheetof
variable {G : Type*} [Group G] {n : ℕ} {S : Type*} [TopologicalSpace S] [T2Space S]

theorem sheet_of {J : (Fin n → ℝ) → S} (hJ : OpEmb J univ) (h : S ≃ₜ S) {T : S → S → G} {φ φ' : (Fin n → ℝ) → G}
    (hφ : LE (pb J T) (cob φ) univ) (hφ' : LE (pb (fun x => h (J x)) T) (cob φ') univ) :
    ∃ (H : (Fin n → ℝ) → (Fin n → ℝ)) (V : Set (Fin n → ℝ)), Sheet H V (fun x => φ' x * (φ (H x))⁻¹) ∧
      ∀ x, h (J x) = J x → x ∈ V ∧ H x = x := by
  classical
  have hinj : Function.Injective J := fun x y hxy => hJ.2.2.1 trivial trivial hxy
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun x => hJ.2.1 x trivial
  have hli := Function.leftInverse_invFun hinj
  set iJ := Function.invFun J
  have hnh : ∀ y, map iJ (𝓝 (J y)) = 𝓝 y := by
    intro y
    rw [← hJ.map_nhds (mem_univ y), map_map]
    have : iJ ∘ J = id := funext hli
    rw [this, map_id]
  set H : (Fin n → ℝ) → (Fin n → ℝ) := fun x => iJ (h (J x)) with hH
  set V : Set (Fin n → ℝ) := {x | h (J x) ∈ range J} with hV
  have hJH : ∀ x ∈ V, J (H x) = h (J x) := by
    rintro x ⟨y, hy⟩
    show J (iJ (h (J x))) = _
    rw [← hy, hli]
  have hVo : IsOpen V := by
    have h1 : IsOpen (range J) := by rw [← image_univ]; exact hJ.isOpen_image isOpen_univ (subset_univ _)
    exact h1.preimage (h.continuous.comp hJc)
  have hmap : ∀ x ∈ V, map H (𝓝 x) = 𝓝 (H x) := by
    intro x hx
    have e1 : H = iJ ∘ h ∘ J := rfl
    rw [e1, ← map_map, ← map_map, hJ.map_nhds (mem_univ x), h.map_nhds_eq, ← hJH x hx, hnh]
    rfl
  have hemb : OpEmb H V := by
    refine ⟨hVo, fun x hx => (hmap x hx).le, fun x hx y hy hxy => ?_, fun x hx => (hmap x hx).ge⟩
    have := congrArg J hxy
    rw [hJH x hx, hJH y hy] at this
    exact hinj (h.injective this)
  have hloc : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, φ' y * (φ (H y))⁻¹ = φ' x * (φ (H x))⁻¹ := by
    refine pot_unique (φ := φ') (ψ := fun x => φ (H x)) hVo ?_
    intro x hx
    filter_upwards [hφ' x trivial, (tendsto_diag (hemb.2.1 x hx)).eventually (hφ (H x) trivial), ev_mem hVo hx] with q h1 h2 h3
    rw [← h1]
    have h4 : T (J (H q.1)) (J (H q.2)) = cob φ (H q.1) (H q.2) := h2
    rw [hJH _ h3.1, hJH _ h3.2] at h4
    exact h4
  refine ⟨H, V, ⟨hemb, hloc, fun c => ?_⟩, fun x hx => ⟨⟨x, hx.symm⟩, ?_⟩⟩
  · have hset : {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ {x | x ∈ V ∧ φ' x * (φ (H x))⁻¹ = c} ∧ H p.1 = p.2} =
        {p | h (J p.1) = J p.2 ∧ φ' p.1 * (φ (H p.1))⁻¹ = c} := by
      ext p; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨by rw [← h3, hJH _ h1], h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨⟨p.2, h1.symm⟩, h2⟩, ?_⟩
        show iJ (h (J p.1)) = p.2
        rw [h1, hli]
    rw [hset, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    have hcl : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | h (J p.1) = J p.2} :=
      isClosed_eq (h.continuous.comp (hJc.comp continuous_fst)) (hJc.comp continuous_snd)
    by_cases h1 : h (J p.1) = J p.2
    · have h2 : φ' p.1 * (φ (H p.1))⁻¹ ≠ c := fun h2 => hp ⟨h1, h2⟩
      have h3 : ∀ᶠ q in 𝓝 p, φ' q.1 * (φ (H q.1))⁻¹ = φ' p.1 * (φ (H p.1))⁻¹ :=
        (continuous_fst.continuousAt (x := p)).eventually (hloc p.1 ⟨p.2, h1.symm⟩)
      filter_upwards [h3] with q hq hc
      exact h2 (hq.symm.trans hc.2)
    · filter_upwards [hcl.isOpen_compl.mem_nhds h1] with q hq hc
      exact hq hc.1
  · show iJ (h (J x)) = x
    rw [hx, hli]

theorem block_const (hn : 3 ≤ n) {J : (Fin n → ℝ) → S} (hJ : OpEmb J univ) (h : S ≃ₜ S) {T : S → S → G} {φ φ' : (Fin n → ℝ) → G}
    (hφ : LE (pb J T) (cob φ) univ) (hφ' : LE (pb (fun x => h (J x)) T) (cob φ') univ)
    {d : ℕ} {e : Mo d → (Fin n → ℝ)} (he : OpEmb e (tb d 2)) {P : ℕ → Prm fam4 {0} d} (hP : Contr P)
    (hr : ∀ j, (P j).r = rpB) (hfix : ∀ z ∈ Zt P, h (J (e z)) = J (e z)) :
    ∀ z ∈ Zt P, ∀ z' ∈ Zt P, φ' (e z) * (φ (e z))⁻¹ = φ' (e z') * (φ (e z'))⁻¹ := by
  obtain ⟨H, V, hS, hH⟩ := sheet_of hJ h hφ hφ'
  intro z hz z' hz'
  have := rigid hn hS he hP hr (by rintro _ ⟨z, hz, rfl⟩; exact (hH _ (hfix z hz)).1)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hH _ (hfix z hz)).2) z hz z' hz'
  rwa [(hH _ (hfix z hz)).2, (hH _ (hfix z' hz')).2] at this

end sheetof

/-! ### squashing -/
noncomputable def sqh {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun k => x k / (1 + |x k|)

theorem sqh_bd {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : |sqh x k| < 1 := by
  unfold sqh
  have := abs_nonneg (x k)
  rw [abs_div, abs_of_pos (show 0 < 1 + |x k| by linarith), div_lt_one (by linarith)]; linarith

theorem sqh_opEmb {n : ℕ} : OpEmb (sqh (n := n)) univ := by
  refine OpEmb.of_inv isOpen_univ (fun y k => y k / (1 - |y k|)) fun x _ => ⟨?_, ?_, ?_, ?_⟩
  · refine continuousAt_pi.2 fun k => ?_
    have hc : Continuous fun y : Fin n → ℝ => y k := by fun_prop
    have h0 := abs_nonneg (x k)
    exact hc.continuousAt.div (hc.abs.const_add 1).continuousAt (by linarith)
  · refine continuousAt_pi.2 fun k => ?_
    have hc : Continuous fun y : Fin n → ℝ => y k := by fun_prop
    have h0 := sqh_bd x k
    exact hc.continuousAt.div (continuous_const.sub hc.abs).continuousAt (by linarith)
  · funext k
    have h1 := abs_nonneg (x k)
    have h2 : 0 < 1 + |x k| := by linarith
    simp only [sqh]
    rw [abs_div, abs_of_pos h2]
    have h3 : 1 - |x k| / (1 + |x k|) = 1 / (1 + |x k|) := by field_simp; ring
    rw [h3]; field_simp
  · have ho : ∀ᶠ y : Fin n → ℝ in 𝓝 (sqh x), ∀ k, |y k| < 1 := by
      refine eventually_all.2 fun k => ?_
      have hc : Continuous fun y : Fin n → ℝ => |y k| := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (sqh_bd x k))
    filter_upwards [ho] with y hy
    funext k
    have h1 := hy k
    have h2 : 0 < 1 - |y k| := by linarith
    simp only [sqh]
    rw [abs_div, abs_of_pos h2]
    have h3 : 1 + |y k| / (1 - |y k|) = 1 / (1 - |y k|) := by field_simp; ring
    rw [h3]; field_simp

section coll
variable (e : ℕ)

/-- the covering of the collar -/
noncomputable def pZ (y : Fin (e+3) → ℝ) : Mo (e+1) := (fun j => ((y j.succ.succ : ℝ) : T4), lp (y 0) ((y 1 : ℝ) : T4))
noncomputable def pE (y : Fin (e+3) → ℝ) : Fin (e+3) → ℝ := Ph (RR e) (e+1) (pZ e y)

theorem pZ_cont : Continuous (pZ e) := by unfold pZ lp; fun_prop [Cc, Ss]
theorem pE_cont : Continuous (pE e) := (Ph_cont _ _).comp (pZ_cont e)

theorem lp_nr1 {r : ℝ} (hr : 0 ≤ r) (x : T4) : nr1 (lp r x) = r := polar_abs hr x

theorem psi_pE {y : Fin (e+3) → ℝ} (h1 : 0 ≤ y 0) (h2 : y 0 < RR e) : psi e (pE e y) = pZ e y :=
  psi_Ph e (lt_of_le_of_lt ((norm_le_nr1 _).trans (lp_nr1 h1 _).le) h2)

theorem nr1_pE {y : Fin (e+3) → ℝ} (h1 : 0 ≤ y 0) (h2 : y 0 < RR e) : nr1 (qq (RR e) (e+1) (pE e y)) = y 0 := by
  have := congrArg (fun z : Mo (e+1) => nr1 z.2) (psi_pE e h1 h2)
  exact this.trans (lp_nr1 h1 _)

noncomputable def ipE (c : Fin (e+3) → ℝ) (x : Fin (e+3) → ℝ) : Fin (e+3) → ℝ :=
  Fin.cons (nr1 (psi e x).2) (Fin.cons (c 1 + rep (ang (psi e x).2.1 (psi e x).2.2 - ((c 1 : ℝ) : T4)))
    (fun j => c j.succ.succ + rep ((psi e x).1 j - ((c j.succ.succ : ℝ) : T4))))

theorem pZ_ipE (c x : Fin (e+3) → ℝ) (h : 0 < nr1 (qq (RR e) (e+1) x)) : pZ e (ipE e c x) = psi e x := by
  have a1 : ((ipE e c x 1 : ℝ) : T4) = ang (psi e x).2.1 (psi e x).2.2 := by
    show ((c 1 + rep _ : ℝ) : T4) = _
    rw [AddCircle.coe_add, coe_rep]; abel
  have a2 : ∀ j : Fin (e+1), ((ipE e c x j.succ.succ : ℝ) : T4) = (psi e x).1 j := by
    intro j
    show ((c j.succ.succ + rep _ : ℝ) : T4) = _
    rw [AddCircle.coe_add, coe_rep]; abel
  have a3 : ipE e c x 0 = nr1 (psi e x).2 := rfl
  refine Prod.ext (funext a2) ?_
  show lp (ipE e c x 0) ((ipE e c x 1 : ℝ) : T4) = _
  rw [a1, a3]
  obtain ⟨b1, b2⟩ := ang_spec (a := (psi e x).2.1) (b := (psi e x).2.2) h
  exact Prod.ext b1 b2

theorem pE_ipE (c : Fin (e+3) → ℝ) {x : Fin (e+3) → ℝ} (h : 0 < nr1 (qq (RR e) (e+1) x)) (h' : ‖qq (RR e) (e+1) x‖ < RR e) :
    pE e (ipE e c x) = x := by rw [pE, pZ_ipE e c x h, Ph_psi e h']

theorem rep_sub {a c : ℝ} (h : |a - c| < 2) : c + rep ((a : T4) - (c : T4)) = a := by
  have := abs_lt.1 h
  rw [← AddCircle.coe_sub, rep_coe (by linarith) (by linarith)]; ring

theorem pE_opEmb (c : Fin (e+3) → ℝ) : OpEmb (pE e) {y | 0 < y 0 ∧ y 0 < RR e ∧ ∀ k, |y k - c k| < 2} := by
  have ho : IsOpen {y : Fin (e+3) → ℝ | 0 < y 0 ∧ y 0 < RR e ∧ ∀ k, |y k - c k| < 2} := by
    have : {y : Fin (e+3) → ℝ | 0 < y 0 ∧ y 0 < RR e ∧ ∀ k, |y k - c k| < 2} =
        {y | 0 < y 0} ∩ ({y | y 0 < RR e} ∩ ⋂ k, {y | |y k - c k| < 2}) := by ext y; simp
    rw [this]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) (by fun_prop)))
  refine OpEmb.of_inv ho (ipE e c) fun y hy => ?_
  obtain ⟨h1, h2, h3⟩ := hy
  have hpsi := psi_pE e h1.le h2
  have hq : ‖qq (RR e) (e+1) (pE e y)‖ < RR e := by
    refine lt_of_le_of_lt (norm_le_nr1 _) ?_
    rw [nr1_pE e h1.le h2]; exact h2
  have hn : nr1 (qq (RR e) (e+1) (pE e y)) = y 0 := nr1_pE e h1.le h2
  have hang : ang (psi e (pE e y)).2.1 (psi e (pE e y)).2.2 = ((y 1 : ℝ) : T4) := by
    rw [hpsi]; exact ang_polar h1 _
  refine ⟨(pE_cont e).continuousAt, ?_, ?_, ?_⟩
  · have c0 := psi_cont e hq
    have hne : ∀ k, ((y k : ℝ) : T4) - ((c k : ℝ) : T4) ≠ ((2:ℝ):T4) := fun k => by
      have := abs_lt.1 (h3 k)
      rw [← AddCircle.coe_sub]; exact ne_two this.1 this.2
    have cr : ∀ (f : (Fin (e+3) → ℝ) → T4) (k : Fin (e+3)), ContinuousAt f (pE e y) → f (pE e y) = ((y k : ℝ) : T4) →
        ContinuousAt (fun x => c k + rep (f x - ((c k : ℝ) : T4))) (pE e y) := by
      intro f k hf hfy
      refine continuousAt_const.add ?_
      refine ContinuousAt.comp (g := rep) (f := fun x => f x - ((c k : ℝ) : T4)) (rep_cont ?_) (hf.sub continuousAt_const)
      rw [hfy]; exact hne k
    refine continuousAt_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) k
    · show ContinuousAt (fun x => nr1 (psi e x).2) (pE e y)
      exact ContinuousAt.comp (g := nr1) nr1_cont.continuousAt (continuous_snd.continuousAt.comp c0)
    · refine cr (fun x => ang (psi e x).2.1 (psi e x).2.2) 1 ?_ hang
      exact ContinuousAt.comp (g := fun p : ℝ × ℝ => ang p.1 p.2) (f := fun x => (psi e x).2)
        (ang_cont (a := (psi e (pE e y)).2.1) (b := (psi e (pE e y)).2.2) (by show 0 < nr1 (qq _ _ _); rw [hn]; exact h1))
        (continuous_snd.continuousAt.comp c0)
    · refine cr (fun x => (psi e x).1 j) j.succ.succ ?_ (by rw [hpsi]; rfl)
      exact ((continuous_apply j).continuousAt).comp (continuous_fst.continuousAt.comp c0)
  · funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) k
    · exact hn
    · show c 1 + rep (ang _ _ - _) = y 1
      rw [hang]; exact rep_sub (h3 1)
    · show c j.succ.succ + rep ((psi e (pE e y)).1 j - _) = y j.succ.succ
      rw [hpsi]; exact rep_sub (h3 _)
  · have hc : Continuous fun x => nr1 (qq (RR e) (e+1) x) := nr1_cont.comp (qq_cont _ _)
    have hc2 : Continuous fun x => ‖qq (RR e) (e+1) x‖ := (qq_cont _ _).norm
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < nr1 (qq (RR e) (e+1) (pE e y)) by rw [hn]; exact h1)),
      hc2.continuousAt.eventually (gt_mem_nhds hq)] with x h4 h5
    exact pE_ipE e c h4 h5

/-- periodic functions descend -/
theorem per_desc {α : Type*} {g : (Fin (e+3) → ℝ) → α} {U : Set (Fin (e+3) → ℝ)}
    (hU : ∀ y ∈ U, ∀ y', y' 0 = y 0 → y' ∈ U)
    (hg : ∀ y ∈ U, ∀ k : Fin (e+2), g (y + Pi.single k.succ 4) = g y)
    {y y' : Fin (e+3) → ℝ} (hy : y ∈ U) (h0 : y' 0 = y 0) (h : ∀ k : Fin (e+2), ((y' k.succ : ℝ) : T4) = ((y k.succ : ℝ) : T4)) :
    g y' = g y := by
  classical
  have h1 : ∀ (k : Fin (e+2)) (m : ℕ), ∀ y ∈ U, g (y + Pi.single k.succ (4 * (m:ℝ))) = g y := by
    intro k m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have hy2 : y + Pi.single k.succ (4 * (m:ℝ)) ∈ U := hU y hy _ (by simp [Pi.single_apply, (Fin.succ_ne_zero k).symm])
      have e1 : y + Pi.single k.succ (4 * ((m+1 : ℕ):ℝ)) = y + Pi.single k.succ (4 * (m:ℝ)) + Pi.single k.succ 4 := by
        funext i
        simp only [Pi.add_apply, Pi.single_apply]
        split_ifs <;> push_cast <;> ring
      rw [e1, hg _ hy2 k, ih y hy]
  have h2 : ∀ (k : Fin (e+2)) (m : ℤ), ∀ y ∈ U, g (y + Pi.single k.succ (4 * (m:ℝ))) = g y := by
    intro k m y hy
    obtain ⟨a, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact_mod_cast h1 k a y hy
    · have hy2 : y + Pi.single k.succ (4 * (((-(a:ℤ) : ℤ)):ℝ)) ∈ U := hU y hy _ (by simp [Pi.single_apply, (Fin.succ_ne_zero k).symm])
      rw [← h1 k a _ hy2, add_assoc, ← Pi.single_add]
      push_cast; ring_nf; simp
  have h3 : ∀ s : Finset (Fin (e+2)), g (y + ∑ k ∈ s, Pi.single k.succ (y' k.succ - y k.succ)) = g y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm (Pi.single _ _), ← add_assoc]
      have hy2 : y + ∑ k ∈ s, Pi.single k.succ (y' k.succ - y k.succ) ∈ U := by
        refine hU y hy _ ?_
        rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
        intro k _; rw [Pi.single_apply, if_neg (Fin.succ_ne_zero k).symm]
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (4:ℝ) (x := y' a.succ - y a.succ)).1 (by
        rw [AddCircle.coe_sub, h a, sub_self])
      have e2 : y' a.succ - y a.succ = 4 * (m:ℝ) := by rw [← hm, zsmul_eq_mul, mul_comm]
      rw [e2, h2 a m _ hy2]; exact ih
  have h4 : y + ∑ k : Fin (e+2), Pi.single k.succ (y' k.succ - y k.succ) = y' := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Finset.sum_eq_zero, add_zero, h0]
      intro k _; rw [Pi.single_apply, if_neg (Fin.succ_ne_zero k).symm]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; rw [Pi.single_apply, if_neg]; exact fun h => hb (Fin.succ_injective _ h).symm
      · simp
  rw [← h4]; exact h3 _

end coll
end OMA.W

-- part 24
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section chain
variable (e : ℕ)

def Ub : Set (Fin (e+3) → ℝ) := {y | 1/2 < y 0 ∧ y 0 < 3/2}
theorem Ub_open : IsOpen (Ub e) := (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)
theorem Ub_conv : Convex ℝ (Ub e) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor
  · show 1/2 < a * x 0 + b * y 0
    rcases eq_or_lt_of_le ha with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  · show a * x 0 + b * y 0 < 3/2
    rcases eq_or_lt_of_le ha with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
theorem RR_gt : (3:ℝ)/2 < RR e := by
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
  unfold RR; linarith

/-- the collar -/
def Coll : Set (Fin (e+3) → ℝ) := {x | 1/2 < nr1 (qq (RR e) (e+1) x) ∧ nr1 (qq (RR e) (e+1) x) < 3/2}

theorem pE_mem {y : Fin (e+3) → ℝ} (hy : y ∈ Ub e) : pE e y ∈ Coll e := by
  obtain ⟨h1, h2⟩ := hy
  have := nr1_pE e (y := y) (by linarith) (by linarith [RR_gt e])
  exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩

noncomputable def uu (k : Fin (e+2)) : Fin (e+3) → ℝ := Pi.single k.succ 1
noncomputable def z00 : Fin (e+3) → ℝ := Pi.single 0 1

theorem uu_0 (k : Fin (e+2)) : uu e k 0 = 0 := by unfold uu; rw [Pi.single_apply, if_neg (Fin.succ_ne_zero k).symm]
theorem z00_0 : z00 e 0 = 1 := by simp [z00]

/-- a chart -/
noncomputable def chA (lam : ℝ) (L : (Fin (e+3) → ℝ) ≃L[ℝ] (Fin (e+3) → ℝ)) (c s : Fin (e+3) → ℝ) (x : Fin (e+3) → ℝ) :
    Fin (e+3) → ℝ := c + lam • L (sqh x - s)

theorem chA_opEmb {lam : ℝ} (hl : 0 < lam) (L : (Fin (e+3) → ℝ) ≃L[ℝ] (Fin (e+3) → ℝ)) (c s : Fin (e+3) → ℝ) :
    OpEmb (chA e lam L c s) univ := by
  have h2 : OpEmb (fun v : Fin (e+3) → ℝ => c + lam • L (v - s)) univ := by
    refine OpEmb.of_inv isOpen_univ (fun v => L.symm (lam⁻¹ • (v - c)) + s) fun x _ => ⟨by fun_prop, by fun_prop, ?_, Eventually.of_forall fun y => ?_⟩
    · simp [hl.ne', smul_smul]
    · simp [hl.ne', smul_smul]
  exact sqh_opEmb.comp h2 fun _ _ => trivial

theorem sqh_norm (x : Fin (e+3) → ℝ) : ‖sqh x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
  rw [Real.norm_eq_abs]; exact (sqh_bd x k).le

theorem chA_near {lam M : ℝ} (hl : 0 < lam) {L : (Fin (e+3) → ℝ) ≃L[ℝ] (Fin (e+3) → ℝ)} (hL : ∀ v, ‖L v‖ ≤ M * ‖v‖) (hM : 0 ≤ M)
    (hlM : lam * (2 * M) < 1/4) (c q x : Fin (e+3) → ℝ) (k) : |chA e lam L c (sqh q) x k - c k| < 1/4 := by
  have h1 : ‖L (sqh x - sqh q)‖ ≤ M * 2 := (hL _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (by linarith [sqh_norm e x, sqh_norm e q])) hM)
  have h2 := norm_le_pi_norm (L (sqh x - sqh q)) k
  rw [Real.norm_eq_abs] at h2
  have h3 : chA e lam L c (sqh q) x k - c k = lam * L (sqh x - sqh q) k := by simp [chA]
  rw [h3, abs_mul, abs_of_pos hl]
  nlinarith

theorem collar_ex : ∃ A : Set (Fin (e+3) → ℝ), CS A ∧
    (∀ x ∈ A, 3/4 < nr1 (qq (RR e) (e+1) x) ∧ nr1 (qq (RR e) (e+1) x) < 5/4) ∧
    ∀ (h : SphereModel (e+3) ≃ₜ SphereModel (e+3)) {G : Type} [Group G] (T : SphereModel (e+3) → SphereModel (e+3) → G),
      LS (pb (cS (e+3)) T) (Coll e) → LS (pb (fun x => h (cS (e+3) x)) T) (Coll e) → (∀ x ∈ A, h (cS _ x) = cS _ x) →
      ∃ g : (Fin (e+3) → ℝ) → G, LE (pb (fun x => h (cS (e+3) x)) T) (gau g (pb (cS (e+3)) T)) (Coll e) := by
  have hR := RR_gt e
  set P := PB (d := e+1) (Nat.succ_pos e) with hPdef
  have hP : Contr P := contrB _
  have hr : ∀ j, (P j).r = rpB := fun _ => rfl
  set E0 : Mo (e+1) → (Fin (e+3) → ℝ) := Ph 4 (e+1) with hE0
  have hE : OpEmb E0 (tb (e+1) 2) := (Ph_opEmb (by norm_num) (e+1)).mono (isOpen_tb _ _) (tb_mono (by norm_num))
  have hZ2 : ∀ z ∈ Zt P, z ∈ tb (e+1) 2 := fun z hz => tc12 (Zt_sub _ hz)
  obtain ⟨z0, hz0⟩ := Zt_nonempty P
  obtain ⟨z1, hz1, hne⟩ := Zt_two (by norm_num) P z0
  have hs : sqh (E0 z1) - sqh (E0 z0) ≠ 0 := by
    intro h0
    exact hne (hE.2.2.1 (hZ2 _ hz1) (hZ2 _ hz0) (sqh_opEmb.2.2.1 trivial trivial (sub_eq_zero.1 h0)))
  have hu : ∀ k, uu e k ≠ 0 := fun k h0 => by
    have := congrFun h0 k.succ
    simp [uu] at this
  choose L hL using fun k => SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hs (hu k)
  set M : ℝ := ∑ k, ‖(L k : (Fin (e+3) → ℝ) →L[ℝ] (Fin (e+3) → ℝ))‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hLM : ∀ k v, ‖L k v‖ ≤ M * ‖v‖ := fun k v => ((L k : (Fin (e+3) → ℝ) →L[ℝ] (Fin (e+3) → ℝ)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun k => ‖(L k : (Fin (e+3) → ℝ) →L[ℝ] (Fin (e+3) → ℝ))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) (norm_nonneg _))
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * M + 1)
  have hN0 : (0:ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  set lam : ℝ := 4 / N with hlam
  have hl : 0 < lam := by positivity
  have hlM : lam * (2 * M) < 1/4 := by
    rw [hlam, div_mul_eq_mul_div, div_lt_iff₀ hN0]; linarith
  let ctr : Fin (e+2) → ℕ → (Fin (e+3) → ℝ) := fun k i => z00 e + (lam * i) • uu e k
  have hctr0 : ∀ k i, ctr k i 0 = 1 := fun k i => by simp [ctr, z00_0, uu_0]
  let a : Fin (e+2) → ℕ → (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ) := fun k i => chA e lam (L k) (ctr k i) (sqh (E0 z0))
  have ha0 : ∀ k i, a k i (E0 z0) = ctr k i := fun k i => by simp [a, chA]
  have ha1 : ∀ k i, a k i (E0 z1) = ctr k (i+1) := fun k i => by
    simp only [a, chA, hL, ctr]; push_cast; rw [add_assoc, ← add_smul]; ring_nf
  have hnear : ∀ k i x j, |a k i x j - ctr k i j| < 1/4 := fun k i x j => chA_near e hl (hLM k) hM0 hlM _ _ _ _
  have hn0 : ∀ k i x, 3/4 < a k i x 0 ∧ a k i x 0 < 5/4 := fun k i x => by
    have := abs_lt.1 (hnear k i x 0)
    rw [hctr0] at this; constructor <;> linarith
  have haU : ∀ k i x, a k i x ∈ Ub e := fun k i x => ⟨by linarith [(hn0 k i x).1], by linarith [(hn0 k i x).2]⟩
  have hpa : ∀ k i, OpEmb (pE e ∘ a k i) univ := fun k i =>
    (chA_opEmb e hl _ _ _).comp (pE_opEmb e (ctr k i)) fun x _ =>
      ⟨by linarith [(hn0 k i x).1], by linarith [(hn0 k i x).2], fun j => (hnear k i x j).trans (by norm_num)⟩
  haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  refine ⟨⋃ q : Fin (e+2) × Fin N, (pE e ∘ a q.1 q.2) '' (E0 '' Zt P), CS.iUnion fun q => ?_, ?_, ?_⟩
  · refine CS.image (Zt_CS' (by norm_num) hP hE) (fun x _ => (hpa _ _).2.1 x trivial) ((hpa _ _).2.2.1.mono (subset_univ _))
  · intro x hx
    obtain ⟨q, y, -, rfl⟩ := mem_iUnion.1 hx
    have h1 := hn0 q.1 q.2 y
    have h2 : nr1 (qq (RR e) (e+1) ((pE e ∘ a q.1 q.2) y)) = a q.1 q.2 y 0 := nr1_pE e (by linarith) (by linarith)
    rw [h2]; exact h1
  intro h G _ T hT hT' hfix
  have hpc : ∀ y ∈ Ub e, ContinuousAt (pE e) y := fun y _ => (pE_cont e).continuousAt
  have hz00 : z00 e ∈ Ub e := by constructor <;> rw [z00_0] <;> norm_num
  obtain ⟨Φ, hΦ⟩ := triv_of_convex (Ub_open e) ⟨_, hz00⟩ (Ub_conv e) (hT.pb hpc fun y hy => pE_mem e hy)
  obtain ⟨Φ', hΦ'⟩ := triv_of_convex (Ub_open e) ⟨_, hz00⟩ (Ub_conv e) (hT'.pb hpc fun y hy => pE_mem e hy)
  -- constancy along the chains
  have hstep : ∀ (k : Fin (e+2)) (i : ℕ), i < N → Φ' (ctr k (i+1)) * (Φ (ctr k (i+1)))⁻¹ = Φ' (ctr k i) * (Φ (ctr k i))⁻¹ := by
    intro k i hi
    have hJ : OpEmb (cS (e+3) ∘ (pE e ∘ a k i)) univ := (hpa k i).comp coe_opEmb fun _ _ => trivial
    have hac : ∀ x ∈ (univ : Set (Fin (e+3) → ℝ)), ContinuousAt (a k i) x := fun x _ => (chA_opEmb e hl _ _ _).2.1 x trivial
    have h1 : LE (pb (cS (e+3) ∘ (pE e ∘ a k i)) T) (cob fun x => Φ (a k i x)) univ := hΦ.pb hac fun x _ => haU k i x
    have h2 : LE (pb (fun x => h ((cS (e+3) ∘ (pE e ∘ a k i)) x)) T) (cob fun x => Φ' (a k i x)) univ := hΦ'.pb hac fun x _ => haU k i x
    have h3 := block_const (by omega) hJ h h1 h2 hE hP hr
      (fun z hz => hfix _ (mem_iUnion.2 ⟨(k, ⟨i, hi⟩), E0 z, ⟨z, hz, rfl⟩, rfl⟩)) z1 hz1 z0 hz0
    simp only [ha0, ha1] at h3
    exact h3
  set κ := Φ' (z00 e) * (Φ (z00 e))⁻¹ with hκ
  have hctrz : ∀ k, ctr k 0 = z00 e := fun k => by simp [ctr]
  have hctrN : ∀ k, ctr k N = z00 e + Pi.single k.succ 4 := fun k => by
    have : lam * N = 4 := by rw [hlam]; field_simp
    simp only [ctr]; rw [this, uu, ← Pi.single_smul]; simp
  have hend : ∀ k : Fin (e+2), Φ' (z00 e + Pi.single k.succ 4) * (Φ (z00 e + Pi.single k.succ 4))⁻¹ = κ := by
    intro k
    have : ∀ i ≤ N, Φ' (ctr k i) * (Φ (ctr k i))⁻¹ = κ := by
      intro i
      induction i with
      | zero => intro _; rw [hctrz]
      | succ i ih => intro hi; rw [hstep k i (by omega)]; exact ih (by omega)
    rw [← hctrN]; exact this N le_rfl
  -- monodromy
  have hadd0 : ∀ (k : Fin (e+2)) (y : Fin (e+3) → ℝ), (y + Pi.single k.succ 4 : Fin (e+3) → ℝ) 0 = y 0 := by
    intro k y
    rw [Pi.add_apply, Pi.single_apply, if_neg (Fin.succ_ne_zero k).symm, add_zero]
  have hper : ∀ (k : Fin (e+2)) (y : Fin (e+3) → ℝ), pE e (y + Pi.single k.succ 4) = pE e y := by
    intro k y
    have h1 : ∀ i, (((y + Pi.single k.succ 4 : Fin (e+3) → ℝ) i : ℝ) : T4) = ((y i : ℝ) : T4) := by
      intro i
      rw [Pi.add_apply, Pi.single_apply]
      split_ifs
      · exact coe_add4 _
      · rw [add_zero]
    have h2 : pZ e (y + Pi.single k.succ 4) = pZ e y := by
      unfold pZ; rw [hadd0]; simp only [h1]
    rw [pE, h2, pE]
  have hmon : ∀ {S : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ) → G} {Ψ : (Fin (e+3) → ℝ) → G}, LE (pb (pE e) S) (cob Ψ) (Ub e) →
      ∀ k : Fin (e+2), ∀ y ∈ Ub e, Ψ (y + Pi.single k.succ 4) * (Ψ y)⁻¹ = Ψ (z00 e + Pi.single k.succ 4) * (Ψ (z00 e))⁻¹ := by
    intro S Ψ hΨ k y hy
    have h1 : LE (cob fun y => Ψ (y + Pi.single k.succ 4)) (cob Ψ) (Ub e) := by
      have h2 := hΨ.pb (f := fun y => y + Pi.single k.succ 4) (W := Ub e) (fun y _ => by fun_prop)
        (fun y hy => by unfold Ub; simp only [mem_setOf_eq, hadd0]; exact hy)
      refine LE.trans h2.symm (LE.trans ?_ hΨ)
      intro x _
      refine Eventually.of_forall fun q => ?_
      simp only [pb, hper]
    exact eq_of_preconn (f := fun y => Ψ (y + Pi.single k.succ 4) * (Ψ y)⁻¹) (Ub_conv e).isPreconnected (pot_unique (Ub_open e) h1) hz00 hy
  let g1 : (Fin (e+3) → ℝ) → G := fun y => (Φ y)⁻¹ * κ⁻¹ * Φ' y
  have hg1 : ∀ y ∈ Ub e, ∀ k : Fin (e+2), g1 (y + Pi.single k.succ 4) = g1 y := by
    intro y hy k
    have e1 := hmon hΦ k y hy
    have e2 := hmon hΦ' k y hy
    have e3 := hend k
    set A := Φ (z00 e + Pi.single k.succ 4) * (Φ (z00 e))⁻¹
    set A' := Φ' (z00 e + Pi.single k.succ 4) * (Φ' (z00 e))⁻¹
    have e4 : A' * κ * A⁻¹ = κ := by
      refine Eq.trans ?_ e3
      simp only [A, A', hκ]; group
    have e5 : Φ (y + Pi.single k.succ 4) = A * Φ y := by rw [← e1]; group
    have e6 : Φ' (y + Pi.single k.succ 4) = A' * Φ' y := by rw [← e2]; group
    have e7 : A' = κ * A * κ⁻¹ := by
      calc A' = (A' * κ * A⁻¹) * A * κ⁻¹ := by group
        _ = _ := by rw [e4]
    simp only [g1]
    rw [e5, e6, e7]; group
  have hU0 : ∀ y ∈ Ub e, ∀ y' : Fin (e+3) → ℝ, y' 0 = y 0 → y' ∈ Ub e := fun y hy y' h0 => by
    unfold Ub; simp only [mem_setOf_eq, h0]; exact hy
  refine ⟨fun x => g1 (ipE e 0 x), ?_⟩
  intro x hx
  have hx1 : 0 < nr1 (qq (RR e) (e+1) x) := by linarith [hx.1]
  have hx2 : ‖qq (RR e) (e+1) x‖ < RR e := lt_of_le_of_lt (norm_le_nr1 _) (by linarith [hx.2])
  set y := ipE e 0 x with hy
  have hyx : pE e y = x := pE_ipE e 0 hx1 hx2
  have hyU : y ∈ Ub e := hx
  have hop := pE_opEmb e y
  have hym : y ∈ {y' : Fin (e+3) → ℝ | 0 < y' 0 ∧ y' 0 < RR e ∧ ∀ k, |y' k - y k| < 2} :=
    ⟨by linarith [hyU.1], by linarith [hyU.2], fun k => by simp⟩
  have hdes : ∀ y' ∈ Ub e, g1 (ipE e 0 (pE e y')) = g1 y' := by
    intro y' hy'
    have h0 : 0 < y' 0 := by linarith [hy'.1]
    have h1 : nr1 (qq (RR e) (e+1) (pE e y')) = y' 0 := nr1_pE e h0.le (by linarith [hy'.2])
    have h2 : pZ e (ipE e 0 (pE e y')) = pZ e y' := by
      rw [pZ_ipE e 0 _ (by rw [h1]; exact h0), psi_pE e h0.le (by linarith [hy'.2])]
    have h3 : ipE e 0 (pE e y') 0 = y' 0 := h1
    refine per_desc e hU0 hg1 hy' h3 fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · have h4 := congrArg Prod.snd h2
      simp only [pZ, lp, h3] at h4
      exact CS_inj (mul_left_cancel₀ h0.ne' (congrArg Prod.fst h4)) (mul_left_cancel₀ h0.ne' (congrArg Prod.snd h4))
    · exact congrFun (congrArg Prod.fst h2) j
  rw [← hyx, ← hop.map_diag hym, eventually_map]
  filter_upwards [hΦ y hyU, hΦ' y hyU, ev_mem (Ub_open e) hyU] with q h1 h2 h3
  show pb (pE e) (pb (fun x => h (cS (e+3) x)) T) q.1 q.2 = _
  rw [h2]
  simp only [gau]
  rw [hdes _ h3.1, hdes _ h3.2]
  have h1' : pb (cS (e+3)) T (pE e q.1) (pE e q.2) = cob Φ q.1 q.2 := h1
  rw [h1']
  simp only [g1, cob]; group

end chain
end OMA.W

-- part 25
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section stokes
variable {m : ℕ}

/-- initial segments of an ordering -/
def Sf (σ : Equiv.Perm (Fin (m+1))) (k : ℕ) : Finset (Fin (m+1)) := Finset.univ.filter fun x => (σ.symm x).val < k

theorem mem_Sf {σ : Equiv.Perm (Fin (m+1))} {k : ℕ} {x} : x ∈ Sf σ k ↔ (σ.symm x).val < k := by simp [Sf]

theorem Sf_swap (σ : Equiv.Perm (Fin (m+1))) {j : ℕ} (hj : j + 1 < m + 1) {k : ℕ} (hk : k ≠ j + 1) :
    Sf (σ * Equiv.swap ⟨j, by omega⟩ ⟨j+1, hj⟩) k = Sf σ k := by
  ext x
  rw [mem_Sf, mem_Sf]
  have : (σ * Equiv.swap (⟨j, by omega⟩ : Fin (m+1)) ⟨j+1, hj⟩).symm x = Equiv.swap ⟨j, by omega⟩ ⟨j+1, hj⟩ (σ.symm x) := by
    rw [Equiv.symm_apply_eq]; simp
  rw [this]
  by_cases h1 : σ.symm x = ⟨j, by omega⟩
  · rw [h1, Equiv.swap_apply_left]; simp only; omega
  by_cases h2 : σ.symm x = ⟨j+1, hj⟩
  · rw [h2, Equiv.swap_apply_right]; simp only; omega
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Sf_rot (σ : Equiv.Perm (Fin (m+1))) {k : ℕ} (hk : k ≤ m) : Sf (σ * finRotate (m+1)) k = Sf σ (k+1) \ {σ 0} := by
  ext x
  rw [Finset.mem_sdiff, mem_Sf, mem_Sf, Finset.mem_singleton]
  have : (σ * finRotate (m+1)).symm x = (finRotate (m+1)).symm (σ.symm x) := by
    rw [Equiv.symm_apply_eq]; simp
  rw [this]
  have h0 : x = σ 0 ↔ σ.symm x = 0 := by rw [Equiv.symm_apply_eq]
  rw [h0]
  generalize σ.symm x = y
  obtain ⟨z, rfl⟩ := (finRotate (m+1)).surjective y
  rw [Equiv.symm_apply_apply]
  rcases eq_or_ne z (Fin.last m) with rfl | hz
  · rw [finRotate_last]; simp; omega
  · have h1 := coe_finRotate_of_ne_last hz
    have h2 : finRotate (m+1) z ≠ 0 := fun h => by rw [h] at h1; simp at h1
    rw [h1]; simp only [h2, not_false_eq_true, and_true]; omega

noncomputable def sg (σ : Equiv.Perm (Fin (m+1))) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)

theorem sg_mul (σ τ : Equiv.Perm (Fin (m+1))) : sg (σ * τ) = sg σ * sg τ := by simp [sg]

variable (b : Fin m → Finset (Fin (m+1)) → ℚ)

noncomputable def Tj (j : ℕ) (σ : Equiv.Perm (Fin (m+1))) : ℚ :=
  ∏ i : Fin m, if i.val < j then b i (Sf σ (i+1)) - b i (Sf σ i) else b i (Sf σ (i+2)) - b i (Sf σ (i+1))

theorem Tj_step {j : ℕ} (hj : j < m) : ∑ σ, sg σ * Tj b (j+1) σ = - ∑ σ, sg σ * Tj b j σ := by
  have h1 : ∀ σ, Tj b (j+1) σ + Tj b j σ = (b ⟨j, hj⟩ (Sf σ (j+2)) - b ⟨j, hj⟩ (Sf σ j)) *
      ∏ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin m), if i.val < j then b i (Sf σ (i+1)) - b i (Sf σ i) else b i (Sf σ (i+2)) - b i (Sf σ (i+1)) := by
    intro σ
    unfold Tj
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin m)), ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin m))]
    have h2 : (∏ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin m), if i.val < j+1 then b i (Sf σ (i+1)) - b i (Sf σ i) else b i (Sf σ (i+2)) - b i (Sf σ (i+1))) =
        ∏ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin m), if i.val < j then b i (Sf σ (i+1)) - b i (Sf σ i) else b i (Sf σ (i+2)) - b i (Sf σ (i+1)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i.val ≠ j := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      congr 1
      simp only [eq_iff_iff]; omega
    rw [h2, ← add_mul]
    congr 1
    simp
  set f : Equiv.Perm (Fin (m+1)) → ℚ := fun σ => Tj b (j+1) σ + Tj b j σ with hf
  set sw : Equiv.Perm (Fin (m+1)) := Equiv.swap ⟨j, by omega⟩ ⟨j+1, by omega⟩ with hsw
  have h3 : ∀ σ, f (σ * sw) = f σ := by
    intro σ
    have e : ∀ k, k ≠ j + 1 → Sf (σ * sw) k = Sf σ k := fun k hk => Sf_swap σ (by omega) hk
    simp only [hf]
    rw [h1, h1, e _ (by omega), e _ (by omega)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i.val ≠ j := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
    split_ifs with h
    · rw [e _ (by omega), e _ (by omega)]
    · rw [e _ (by omega), e _ (by omega)]
  have h4 : ∑ σ, sg σ * f σ = 0 := by
    have h5 : ∑ σ, sg σ * f σ = ∑ σ, sg (σ * sw) * f (σ * sw) := (Equiv.sum_comp (Equiv.mulRight sw) fun σ => sg σ * f σ).symm
    have h6 : sg sw = -1 := by
      rw [sg, hsw, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]; simp
    simp only [h3, sg_mul, h6] at h5
    have h7 : ∑ σ, sg σ * -1 * f σ = - ∑ σ, sg σ * f σ := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h7] at h5; linarith
  simp only [hf, mul_add, Finset.sum_add_distrib] at h4
  linarith

theorem stokesQ : ∑ σ, sg σ * ((∏ i : Fin m, (b i (Sf σ (i+2)) - b i (Sf σ (i+1)))) -
    ∏ i : Fin m, (b i (Sf σ (i+2) \ {σ 0}) - b i (Sf σ (i+1) \ {σ 0}))) = 0 := by
  have h1 : ∀ j ≤ m, ∑ σ, sg σ * Tj b j σ = (-1)^j * ∑ σ, sg σ * Tj b 0 σ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro hj; rw [Tj_step b (by omega), ih (by omega)]; ring
  have h2 := h1 m le_rfl
  rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (m+1)))] at h2
  have h3 : sg (finRotate (m+1)) = (-1)^m := by rw [sg, sign_finRotate]; simp
  have h4 : ∀ σ : Equiv.Perm (Fin (m+1)), Tj b m (σ * finRotate (m+1)) = ∏ i : Fin m, (b i (Sf σ (i+2) \ {σ 0}) - b i (Sf σ (i+1) \ {σ 0})) := by
    intro σ
    refine Finset.prod_congr rfl fun i _ => ?_
    have := i.2
    rw [if_pos this, Sf_rot _ (by omega), Sf_rot _ (by omega)]
  simp only [Equiv.coe_mulRight, sg_mul, h3, h4] at h2
  have h5 : ∑ σ, sg σ * (-1)^m * ∏ i : Fin m, (b i (Sf σ (i+2) \ {σ 0}) - b i (Sf σ (i+1) \ {σ 0})) =
      (-1)^m * ∑ σ, sg σ * ∏ i : Fin m, (b i (Sf σ (i+2) \ {σ 0}) - b i (Sf σ (i+1) \ {σ 0})) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h5] at h2
  have h6 := mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1:ℚ) ≠ 0)) h2
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h6, sub_eq_zero]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1

end stokes

section grid
variable {d P : ℕ} [NeZero P]

abbrev GG (d : ℕ) := Gr d (Xm d)
abbrev Vt (d P : ℕ) := Fin (d+2) → ZMod P

noncomputable def ac (i : Fin (d+1)) (v : GG d) (e : Ed d) : ℚ := v.v e (i+1)

noncomputable def Fj (ψ : Finset (Fin (d+2)) → GG d) (j : Fin (d+2)) : ℚ :=
  ∑ σ : Equiv.Perm (Fin (d+2)), if σ 0 = j then sg σ * ∑ e : Ed d, ∏ i : Fin (d+1),
    (ac i (ψ (Sf σ (i+2) \ {j})) e - ac i (ψ (Sf σ (i+1) \ {j})) e) else 0

theorem Fj_left (g : GG d) (ψ : Finset (Fin (d+2)) → GG d) (j) : Fj (fun S => g * ψ S) j = Fj ψ j := by
  unfold Fj
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · congr 1
    rw [← Equiv.sum_comp g.s]
    refine Finset.sum_congr rfl fun e _ => Finset.prod_congr rfl fun i _ => ?_
    simp only [ac, Wr.mul_v, Equiv.symm_apply_apply, Pi.add_apply]; ring
  · rfl

theorem Fj_congr {ψ ψ' : Finset (Fin (d+2)) → GG d} {j} (h : ∀ S, j ∉ S → ψ S = ψ' S) : Fj ψ j = Fj ψ' j := by
  unfold Fj
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.prod_congr rfl fun i _ => ?_
    rw [h _ (by simp), h _ (by simp)]
  · rfl

theorem Fj_stokes (ψ : Finset (Fin (d+2)) → GG d) : ∑ j, (Fj (fun S => ψ (insert j S)) j - Fj ψ j) = 0 := by
  have h1 : ∀ (f : Fin (d+2) → Equiv.Perm (Fin (d+2)) → ℚ), ∑ j, ∑ σ : Equiv.Perm (Fin (d+2)), (if σ 0 = j then f j σ else 0) = ∑ σ, f (σ 0) σ := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  unfold Fj
  rw [Finset.sum_sub_distrib, h1, h1, ← Finset.sum_sub_distrib]
  have h2 : ∀ (σ : Equiv.Perm (Fin (d+2))) (k : ℕ), insert (σ 0) (Sf σ (k+1) \ {σ 0}) = Sf σ (k+1) := by
    intro σ k
    ext x
    rw [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | h)
      · rw [mem_Sf]; simp
      · exact h.1
    · intro h
      by_cases hx : x = σ 0
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  have h3 : ∀ σ : Equiv.Perm (Fin (d+2)), (sg σ * ∑ e : Ed d, ∏ i : Fin (d+1),
      (ac i (ψ (insert (σ 0) (Sf σ (i+2) \ {σ 0}))) e - ac i (ψ (insert (σ 0) (Sf σ (i+1) \ {σ 0}))) e)) -
      (sg σ * ∑ e : Ed d, ∏ i : Fin (d+1), (ac i (ψ (Sf σ (i+2) \ {σ 0})) e - ac i (ψ (Sf σ (i+1) \ {σ 0})) e)) =
      ∑ e : Ed d, sg σ * ((∏ i : Fin (d+1), (ac i (ψ (Sf σ (i+2))) e - ac i (ψ (Sf σ (i+1))) e)) -
        ∏ i : Fin (d+1), (ac i (ψ (Sf σ (i+2) \ {σ 0})) e - ac i (ψ (Sf σ (i+1) \ {σ 0})) e)) := by
    intro σ
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [h2]
  rw [Finset.sum_congr rfl fun σ _ => h3 σ, Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ => stokesQ fun i S => ac i (ψ S) e

/-! grid -/
def ind (S : Finset (Fin (d+2))) : Vt d P := fun k => if k ∈ S then 1 else 0

noncomputable def Fg (u : Vt d P → Vt d P → GG d) (j : Fin (d+2)) (x : Vt d P) : ℚ := Fj (fun S => u x (x + ind S)) j
noncomputable def dv (u : Vt d P → Vt d P → GG d) (x : Vt d P) : ℚ := ∑ j, (Fg u j (x + ind {j}) - Fg u j x)

theorem ind_insert {j : Fin (d+2)} {S : Finset (Fin (d+2))} (h : j ∉ S) : (ind {j} + ind S : Vt d P) = ind (insert j S) := by
  funext k
  simp only [ind, Pi.add_apply, Finset.mem_singleton, Finset.mem_insert]
  by_cases hk : k = j
  · subst hk; simp [h]
  · simp [hk]

theorem ind_empty : (ind ∅ : Vt d P) = 0 := by funext k; simp [ind]

theorem dv_zero {u : Vt d P → Vt d P → GG d} {x : Vt d P} {φ : Vt d P → GG d}
    (h : ∀ S S', u (x + ind S) (x + ind S') = (φ (x + ind S))⁻¹ * φ (x + ind S')) : dv u x = 0 := by
  have h0 : ∀ S', u x (x + ind S') = (φ x)⁻¹ * φ (x + ind S') := fun S' => by
    have := h ∅ S'; rwa [ind_empty, add_zero] at this
  rw [← Fj_stokes fun S => φ (x + ind S)]
  unfold dv Fg
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · rw [← Fj_left (φ (x + ind {j}))⁻¹ (fun S => φ (x + ind (insert j S)))]
    refine Fj_congr fun S hS => ?_
    rw [add_assoc, ind_insert hS]; exact h _ _
  · rw [← Fj_left (φ x)⁻¹ (fun S => φ (x + ind S))]
    exact Fj_congr fun S hS => h0 S

theorem Fg_congr {u u' : Vt d P → Vt d P → GG d} {j} {x : Vt d P} (h : ∀ S, u x (x + ind S) = u' x (x + ind S)) :
    Fg u j x = Fg u' j x := Fj_congr fun S _ => h S

theorem dv_congr {u u' : Vt d P → Vt d P → GG d} {x : Vt d P}
    (h : ∀ S S', u (x + ind S) (x + ind S') = u' (x + ind S) (x + ind S')) : dv u x = dv u' x := by
  unfold dv
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · refine Fj_congr fun S hS => ?_
    simp only [add_assoc, ind_insert hS]; exact h _ _
  · refine Fj_congr fun S hS => ?_
    have := h ∅ S; rwa [ind_empty, add_zero] at this

theorem sum_dv (u : Vt d P → Vt d P → GG d) (c : Vt d P → ℚ) :
    ∑ x, c x * dv u x = ∑ j, ∑ x, Fg u j x * (c (x - ind {j}) - c x) := by
  unfold dv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight (ind {j} : Vt d P)) fun x => Fg u j x * c (x - ind {j})]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_comm]
  · exact Finset.sum_congr rfl fun x _ => mul_comm _ _

end grid
end OMA.W

-- part 26
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

/-! ### the map from the torus to the sphere -/
section beta
variable {n : ℕ}

theorem abs_rep (x : T4) : |rep x| = ‖x‖ := by
  obtain ⟨r, h1, h2, rfl⟩ := exists_rep x
  rw [rep_coe h1 h2, norm_coe (abs_le.2 ⟨h1.le, h2⟩)]

noncomputable def bt (θ : Fin n → T4) : Fin n → ℝ := fun k => rep (θ k) / (1 - ‖θ‖)

open Classical in
noncomputable def bta (θ : Fin n → T4) : SphereModel n := if ‖θ‖ < 1 then cS n (bt θ) else OnePoint.infty

theorem bt_cont {θ : Fin n → T4} (h : ‖θ‖ < 1) : ContinuousAt (bt (n := n)) θ := by
  refine continuousAt_pi.2 fun k => ?_
  have h1 : θ k ≠ ((2:ℝ):T4) := by
    intro h2
    have h3 := norm_le_pi_norm θ k
    rw [h2, norm_coe (by norm_num)] at h3
    norm_num at h3; linarith
  have h4 : ContinuousAt (fun θ : Fin n → T4 => rep (θ k)) θ :=
    ContinuousAt.comp (g := rep) (rep_cont h1) (continuous_apply k).continuousAt
  exact h4.div (by fun_prop) (by linarith)

theorem bta_cont : Continuous (bta (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases h : ‖θ‖ < 1
  · have h1 : ContinuousAt (fun θ => cS n (bt θ)) θ := OnePoint.continuous_coe.continuousAt.comp (bt_cont h)
    refine h1.congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with θ' h'
    rw [bta, if_pos h']
  · rw [ContinuousAt, bta, if_neg h, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨hK1, hK2⟩
    obtain ⟨r0, hr0⟩ := hK2.isBounded.exists_norm_le
    set r := max r0 0
    have hr : 0 ≤ r := le_max_right _ _
    have h1 : IsOpen {θ : Fin n → T4 | r * (1 - ‖θ‖) < ‖θ‖} := isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [h1.mem_nhds (show r * (1 - ‖θ‖) < ‖θ‖ by nlinarith [not_lt.1 h])] with θ' h2
    by_cases h' : ‖θ'‖ < 1
    · rw [bta, if_pos h']
      left
      refine ⟨_, fun hc => ?_, rfl⟩
      have h3 := (hr0 _ hc).trans (le_max_left r0 0)
      refine absurd h2 (not_lt.2 ?_)
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr (by linarith))).2 fun k => ?_
      have h4 := (norm_le_pi_norm (bt θ') k).trans h3
      rw [Real.norm_eq_abs, bt, abs_div, abs_rep, abs_of_pos (show 0 < 1 - ‖θ'‖ by linarith), div_le_iff₀ (by linarith)] at h4
      exact h4
    · rw [bta, if_neg h']; exact Or.inr rfl

end beta

section gridmap
variable {d P : ℕ} [NeZero P]

noncomputable def tt (P : ℕ) (a : ℕ) : ℝ := -2 + (4 * a + 2) / P
noncomputable def gp (v : Vt d P) : Fin (d+2) → T4 := fun k => ((tt P (v k).val : ℝ) : T4)

theorem tt_succ (a : ZMod P) : ((tt P (a+1).val : ℝ) : T4) = ((tt P a.val : ℝ) : T4) + ((4 / P : ℝ) : T4) := by
  have hP : (P:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  rw [← AddCircle.coe_add]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (((a+1).val : ℕ) : ℤ) = a.val + 1 + P * m := by
    have : (((a+1).val : ℤ) : ZMod P) = ((a.val + 1 : ℤ) : ZMod P) := by simp
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
    exact ⟨m, by linarith⟩
  have hm' : ((a+1).val : ℝ) = a.val + 1 + P * m := by exact_mod_cast hm
  have : tt P (a+1).val = tt P a.val + 4 / P + m • (4:ℝ) := by
    unfold tt; rw [hm', zsmul_eq_mul]; field_simp; ring
  rw [this, AddCircle.coe_add _ _ (m • (4:ℝ))]
  have h0 : ((m • (4:ℝ) : ℝ) : T4) = 0 := (AddCircle.coe_eq_zero_iff (4:ℝ)).2 ⟨m, rfl⟩
  rw [h0, add_zero]

theorem gp_ind (x : Vt d P) (S : Finset (Fin (d+2))) (k) :
    gp (x + ind S) k = gp x k + if k ∈ S then ((4 / P : ℝ) : T4) else 0 := by
  simp only [gp, Pi.add_apply, ind]
  split_ifs
  · exact tt_succ _
  · simp

def adj (v w : Vt d P) : Prop := ∃ x S S', v = x + ind S ∧ w = x + ind S'

theorem adj_self (v : Vt d P) : adj v v := ⟨v, ∅, ∅, by rw [ind_empty, add_zero], by rw [ind_empty, add_zero]⟩
theorem adj_ind (x : Vt d P) (S) : adj x (x + ind S) := ⟨x, ∅, S, by rw [ind_empty, add_zero], rfl⟩

theorem gp_dist {v w : Vt d P} (h : adj v w) : dist (gp v) (gp w) ≤ 8 / P := by
  obtain ⟨x, S, S', rfl, rfl⟩ := h
  have hP : (0:ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne P))
  have h1 : ∀ S, dist (gp (x + ind S)) (gp x) ≤ 4 / P := by
    intro S
    refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
    rw [gp_ind, dist_eq_norm, add_sub_cancel_left]
    split_ifs
    · exact (norm_coe_le _).trans (by rw [abs_of_pos (by positivity)])
    · rw [norm_zero]; positivity
  calc _ ≤ dist (gp (x + ind S)) (gp x) + dist (gp x) (gp (x + ind S')) := dist_triangle _ _ _
    _ ≤ 4 / P + 4 / P := add_le_add (h1 S) (by rw [dist_comm]; exact h1 S')
    _ = 8 / P := by ring

end gridmap

section inv
variable {d P : ℕ} [NeZero P] {S : Type*}

def Good (T : S → S → GG d) (Oi Oo C : Set S) : Prop :=
  C ⊆ Oi ∨ C ⊆ Oo ∨ ∃ φ : S → GG d, ∀ a ∈ C, ∀ b ∈ C, T a b = (φ a)⁻¹ * φ b

open Classical in
noncomputable def II (T : S → S → GG d) (Oo : Set S) (y : Vt d P → S) : ℚ :=
  ∑ x, (if ∀ K, y (x + ind K) ∈ Oo then (1:ℚ) else 0) * dv (fun a b => T (y a) (y b)) x

theorem dv_univ (u : Vt d P → Vt d P → GG d) : ∑ x, dv u x = 0 := by
  have := sum_dv u fun _ => 1
  simpa using this

theorem II_step {T : S → S → GG d} {Oi Oo : Set S} (hdis : ∀ s, s ∈ Oi → s ∉ Oo) {y y' : Vt d P → S} {v : Vt d P}
    (hyy : ∀ w, w ≠ v → y w = y' w) {C : Set S} (hC : ∀ w, adj v w → y w ∈ C ∧ y' w ∈ C) (hG : Good T Oi Oo C) :
    II T Oo y = II T Oo y' := by
  classical
  have hoff : ∀ x : Vt d P, (∀ K, x + ind K ≠ v) → (∀ K, y (x + ind K) = y' (x + ind K)) := fun x hx K => hyy _ (hx K)
  have hoff1 : ∀ x : Vt d P, (∀ K, x + ind K ≠ v) → dv (fun a b => T (y a) (y b)) x = dv (fun a b => T (y' a) (y' b)) x :=
    fun x hx => dv_congr fun K K' => by rw [hoff x hx K, hoff x hx K']
  have hon : ∀ x : Vt d P, (¬ ∀ K, x + ind K ≠ v) → ∀ K, y (x + ind K) ∈ C ∧ y' (x + ind K) ∈ C := by
    intro x hx K
    push Not at hx
    obtain ⟨K0, h0⟩ := hx
    exact hC _ ⟨x, K0, K, h0.symm, rfl⟩
  rcases hG with hG | hG | ⟨φ, hφ⟩
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ K, x + ind K ≠ v
    · rw [hoff1 x hx]; simp only [hoff x hx]
    · have h1 := hon x hx ∅
      rw [if_neg fun h => hdis _ (hG h1.1) (h ∅), if_neg fun h => hdis _ (hG h1.2) (h ∅)]; simp
  · have h1 : II T Oo y - II T Oo y' = ∑ x : Vt d P, (dv (fun a b => T (y a) (y b)) x - dv (fun a b => T (y' a) (y' b)) x) := by
      unfold II
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ K, x + ind K ≠ v
      · rw [hoff1 x hx]; simp only [hoff x hx]; ring
      · rw [if_pos fun K => hG (hon x hx K).1, if_pos fun K => hG (hon x hx K).2]; ring
    rw [Finset.sum_sub_distrib, dv_univ, dv_univ] at h1
    linarith
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ K, x + ind K ≠ v
    · rw [hoff1 x hx]; simp only [hoff x hx]
    · rw [dv_zero (φ := fun a => φ (y a)) fun K K' => hφ _ (hon x hx K).1 _ (hon x hx K').1,
        dv_zero (φ := fun a => φ (y' a)) fun K K' => hφ _ (hon x hx K).2 _ (hon x hx K').2]; simp

theorem II_inv {T : S → S → GG d} {Oi Oo : Set S} (hdis : ∀ s, s ∈ Oi → s ∉ Oo) {y y' : Vt d P → S}
    (h : ∀ v, ∃ C : Set S, (∀ w, adj v w → y w ∈ C ∧ y' w ∈ C) ∧ Good T Oi Oo C) : II T Oo y = II T Oo y' := by
  classical
  have h1 : ∀ s : Finset (Vt d P), II T Oo y = II T Oo (fun v => if v ∈ s then y' v else y v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      rw [ih]
      obtain ⟨C, hC, hG⟩ := h v
      refine II_step hdis (v := v) (fun w hw => ?_) (C := C) (fun w hw => ?_) hG
      · simp [hw]
      · constructor
        · split_ifs
          · exact (hC w hw).2
          · exact (hC w hw).1
        · split_ifs
          · exact (hC w hw).2
          · exact (hC w hw).1
  have := h1 Finset.univ
  simpa using this

/-- small mesh -/
theorem fine_ex {ι : Type*} {U : ι → Set (Fin (d+2) → T4)} (hU : ∀ i, IsOpen (U i)) (hc : ∀ θ, ∃ i, θ ∈ U i) :
    ∃ P0 : ℕ, ∀ P ≥ P0, ∀ [NeZero P], ∀ v : Vt d P, ∃ i, ∀ w, adj v w → gp w ∈ U i := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Fin (d+2) → T4)) hU
    (fun θ _ => mem_iUnion.2 (hc θ))
  obtain ⟨P0, hP0⟩ := exists_nat_gt (8 / δ)
  refine ⟨P0, fun P hP _ v => ?_⟩
  obtain ⟨i, hi⟩ := h (gp v) trivial
  refine ⟨i, fun w hw => hi ?_⟩
  have hPp : (0:ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne P))
  have h1 : 8 / δ < P := hP0.trans_le (by exact_mod_cast hP)
  rw [Metric.mem_ball, dist_comm]
  refine (gp_dist hw).trans_lt ?_
  rw [div_lt_iff₀ hδ] at h1
  rw [div_lt_iff₀ hPp]; linarith

theorem II_hom [TopologicalSpace S] {T : S → S → GG d} {Oi Oo : Set S} (hdis : ∀ s, s ∈ Oi → s ∉ Oo)
    (hgood : ∀ s, ∃ C, IsOpen C ∧ s ∈ C ∧ Good T Oi Oo C) {f g : C(S, S)} (H : f.Homotopic g)
    {β : (Fin (d+2) → T4) → S} (hβ : Continuous β) :
    ∃ P0 : ℕ, ∀ P ≥ P0, ∀ [NeZero P], II T Oo (fun v : Vt d P => f (β (gp v))) = II T Oo (fun v : Vt d P => g (β (gp v))) := by
  obtain ⟨H⟩ := H
  choose C hC1 hC2 hC3 using hgood
  let F : unitInterval × (Fin (d+2) → T4) → S := fun p => H (p.1, β p.2)
  have hF : Continuous F := H.continuous.comp (continuous_fst.prodMk (hβ.comp continuous_snd))
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := unitInterval × (Fin (d+2) → T4)))
    (c := fun s => F ⁻¹' C s) (fun s => (hC1 s).preimage hF) (fun p _ => mem_iUnion.2 ⟨F p, hC2 _⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / δ)
  refine ⟨N, fun P hP _ => ?_⟩
  have hPp : (0:ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne P))
  have h1 : 8 / δ < P := hN.trans_le (by exact_mod_cast hP)
  have h2 : 8 / (P:ℝ) < δ := by
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hPp]; linarith
  let τ : ℕ → unitInterval := fun i => Set.projIcc 0 1 zero_le_one ((i:ℝ) / P)
  have hτ : ∀ i, dist (τ (i+1)) (τ i) ≤ 1 / P := by
    intro i
    have h3 : |((i+1 : ℕ) : ℝ) / P - (i:ℝ) / P| = 1 / P := by
      rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    rw [← h3]
    exact abs_projIcc_sub_projIcc zero_le_one
  have h4 : ∀ i : ℕ, II T Oo (fun v : Vt d P => F (τ 0, gp v)) = II T Oo (fun v : Vt d P => F (τ i, gp v)) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [ih]
      refine II_inv hdis fun v => ?_
      obtain ⟨s, hs⟩ := h (τ i, gp v) trivial
      refine ⟨C s, fun w hw => ?_, hC3 s⟩
      have h5 : dist (gp w) (gp v) < δ := by rw [dist_comm]; exact (gp_dist hw).trans_lt h2
      constructor
      · refine hs ?_
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simpa using hδ) h5
      · refine hs ?_
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ((hτ i).trans_lt (lt_of_le_of_lt ?_ h2)) h5
        gcongr; norm_num
  have h6 := h4 P
  have e0 : τ 0 = 0 := by
    apply Subtype.ext; simp [τ, projIcc]
  have e1 : τ P = 1 := by
    apply Subtype.ext; simp [τ, projIcc, div_self hPp.ne']
  rw [e0, e1] at h6
  simpa [F] using h6

end inv
end OMA.W

-- part 27
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section rigdeg
variable {d : ℕ} {S : Type*} [TopologicalSpace S]

theorem open_of_diag {Q : S → S → Prop} {s : S} (h : ∀ᶠ p in 𝓝 (s, s), Q p.1 p.2) :
    ∃ D, IsOpen D ∧ s ∈ D ∧ ∀ a ∈ D, ∀ b ∈ D, Q a b := by
  obtain ⟨V, hV, h1⟩ := (diag_iff (P := Q)).1 h
  obtain ⟨D, hD, hDo, hs⟩ := mem_nhds_iff.1 hV
  exact ⟨D, hDo, hs, fun a ha b hb => h1 a (hD ha) b (hD hb)⟩

theorem II_rigid {T : S → S → GG d} {Oi Oo Z Cl Co : Set S} (hOi : IsOpen Oi) (hOo : IsOpen Oo)
    (hdis : ∀ s, s ∈ Oi → s ∉ Oo) (hT : LS T Zᶜ) (hZ : ∀ s ∈ Z, s ∈ Oi ∨ s ∈ Oo) (h : S ≃ₜ S) (hfix : ∀ s ∈ Z, h s = s)
    (hCl : IsClosed Cl) (hF : (Oi ∪ Oo)ᶜ ⊆ interior Cl) (hCC : Cl ⊆ Co) (hCZ : Co ⊆ Zᶜ) {g : S → GG d}
    (hg : LE (pb h T) (gau g T) Co) {β : (Fin (d+2) → T4) → S} (hβ : Continuous β) :
    ∃ P0 : ℕ, ∀ P ≥ P0, ∀ [NeZero P], II T Oo (fun v : Vt d P => h (β (gp v))) = II T Oo (fun v : Vt d P => β (gp v)) := by
  classical
  have hq : ∀ s, ∃ D, IsOpen D ∧ s ∈ D ∧ ((∀ a ∈ D, a ∈ Oo ∧ h a ∈ Oo) ∨ (∀ a ∈ D, a ∈ Oi ∧ h a ∈ Oi) ∨
      ∃ φ : S → GG d, ∀ a ∈ D, ∀ b ∈ D, T (h a) (h b) = (φ a)⁻¹ * φ b) := by
    intro s
    by_cases hs : s ∈ Z
    · rcases hZ s hs with h1 | h1
      · exact ⟨Oi ∩ h ⁻¹' Oi, hOi.inter (hOi.preimage h.continuous), ⟨h1, by rw [mem_preimage, hfix s hs]; exact h1⟩,
          Or.inr (Or.inl fun a ha => ha)⟩
      · exact ⟨Oo ∩ h ⁻¹' Oo, hOo.inter (hOo.preimage h.continuous), ⟨h1, by rw [mem_preimage, hfix s hs]; exact h1⟩,
          Or.inl fun a ha => ha⟩
    · have h1 : h s ∉ Z := fun hc => hs (by
        have := h.injective (hfix _ hc); rwa [this] at hc)
      obtain ⟨φ, hφ⟩ := (hT.pb (f := h) (W := {s}) (fun y _ => h.continuous.continuousAt) (by rintro _ rfl; exact h1)) s rfl
      obtain ⟨D, h2, h3, h4⟩ := open_of_diag (Q := fun a b => T (h a) (h b) = (φ a)⁻¹ * φ b) hφ
      exact ⟨D, h2, h3, Or.inr (Or.inr ⟨φ, h4⟩)⟩
  have hr1 : ∀ s, ∃ D, IsOpen D ∧ s ∈ D ∧ (D ⊆ Oo ∨ D ⊆ Oi ∨ (D ⊆ Cl ∧ ∀ a ∈ D, ∀ b ∈ D, T (h a) (h b) = (g a)⁻¹ * T a b * g b)) := by
    intro s
    by_cases hs : s ∈ Oi ∪ Oo
    · rcases hs with hs | hs
      · exact ⟨Oi, hOi, hs, Or.inr (Or.inl subset_rfl)⟩
      · exact ⟨Oo, hOo, hs, Or.inl subset_rfl⟩
    · have h1 := hF hs
      obtain ⟨D, h2, h3, h4⟩ := open_of_diag (Q := fun a b => T (h a) (h b) = (g a)⁻¹ * T a b * g b) (hg s (hCC (interior_subset h1)))
      exact ⟨D ∩ interior Cl, h2.inter isOpen_interior, ⟨h3, h1⟩, Or.inr (Or.inr ⟨fun a ha => interior_subset ha.2,
        fun a ha b hb => h4 a ha.1 b hb.1⟩)⟩
  have hr2 : ∀ s, ∃ D, IsOpen D ∧ s ∈ D ∧ ((∀ a ∈ D, a ∉ Cl) ∨ ∃ φ : S → GG d, ∀ a ∈ D, ∀ b ∈ D, T a b = (φ a)⁻¹ * φ b) := by
    intro s
    by_cases hs : s ∈ Cl
    · obtain ⟨φ, hφ⟩ := hT s (hCZ (hCC hs))
      obtain ⟨D, h2, h3, h4⟩ := open_of_diag (Q := fun a b => T a b = (φ a)⁻¹ * φ b) hφ
      exact ⟨D, h2, h3, Or.inr ⟨φ, h4⟩⟩
    · exact ⟨Clᶜ, hCl.isOpen_compl, hs, Or.inl fun a ha => ha⟩
  choose D1 a1 b1 c1 using hq
  choose D2 a2 b2 c2 using hr1
  choose D3 a3 b3 c3 using hr2
  obtain ⟨P0, hP0⟩ := fine_ex (d := d) (U := fun s => β ⁻¹' (D1 s ∩ D2 s ∩ D3 s))
    (fun s => (((a1 s).inter (a2 s)).inter (a3 s)).preimage hβ) (fun θ => ⟨β θ, ⟨b1 _, b2 _⟩, b3 _⟩)
  refine ⟨P0, fun P hP _ => ?_⟩
  have hfin := hP0 P hP
  set q : Vt d P → S := fun v => β (gp v) with hqdef
  set c : Vt d P → ℚ := fun x => if ∀ K, q (x + ind K) ∈ Oo then 1 else 0 with hc
  set uh : Vt d P → Vt d P → GG d := fun a b => T (h (q a)) (h (q b)) with huh
  set G : Vt d P → GG d := fun v => if q v ∈ Cl then g (q v) else 1 with hG
  set u' : Vt d P → Vt d P → GG d := fun a b => (G a)⁻¹ * T (q a) (q b) * G b with hu'
  have e1 : II T Oo (fun v : Vt d P => h (q v)) = ∑ x, c x * dv uh x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨s, hs⟩ := hfin x
    have hs1 : ∀ K, q (x + ind K) ∈ D1 s := fun K => (hs _ (adj_ind x K)).1.1
    rcases c1 s with h1 | h1 | ⟨φ, h1⟩
    · rw [hc]; simp only
      rw [if_pos fun K => (h1 _ (hs1 K)).2, if_pos fun K => (h1 _ (hs1 K)).1]
    · rw [hc]; simp only
      rw [if_neg fun h2 => hdis _ (h1 _ (hs1 ∅)).2 (h2 ∅), if_neg fun h2 => hdis _ (h1 _ (hs1 ∅)).1 (h2 ∅)]
    · have : dv uh x = 0 := dv_zero (φ := fun a => φ (q a)) fun K K' => h1 _ (hs1 K) _ (hs1 K')
      rw [this, mul_zero, mul_zero]
  have e2 : ∑ x, c x * dv uh x = ∑ x, c x * dv u' x := by
    rw [sum_dv, sum_dv]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨s, hs⟩ := hfin x
    have hs1 : ∀ K, q (x + ind K) ∈ D2 s := fun K => (hs _ (adj_ind x K)).1.2
    have hs2 : ∀ K, q (x - ind {j} + ind K) ∈ D2 s := fun K => (hs _ ⟨x - ind {j}, {j}, K, by rw [sub_add_cancel], rfl⟩).1.2
    rcases c2 s with h1 | h1 | ⟨h0, h1⟩
    · have k1 : c x = 1 := if_pos fun K => h1 (hs1 K)
      have k2 : c (x - ind {j}) = 1 := if_pos fun K => h1 (hs2 K)
      rw [k1, k2]; simp
    · have k1 : c x = 0 := if_neg fun h2 => hdis _ (h1 (hs1 ∅)) (h2 ∅)
      have k2 : c (x - ind {j}) = 0 := if_neg fun h2 => hdis _ (h1 (hs2 ∅)) (h2 ∅)
      rw [k1, k2]; simp
    · congr 1
      refine Fg_congr fun K => ?_
      have hx0 : q x ∈ D2 s := by have := hs1 ∅; rwa [ind_empty, add_zero] at this
      show T (h (q x)) (h (q (x + ind K))) = (G x)⁻¹ * T (q x) (q (x + ind K)) * G (x + ind K)
      rw [h1 _ hx0 _ (hs1 K), hG]; simp only
      rw [if_pos (h0 hx0), if_pos (h0 (hs1 K))]
  rw [e1, e2]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  obtain ⟨s, hs⟩ := hfin x
  have hs1 : ∀ K, q (x + ind K) ∈ D3 s := fun K => (hs _ (adj_ind x K)).2
  rcases c3 s with h1 | ⟨φ, h1⟩
  · refine dv_congr fun K K' => ?_
    simp only [hu', hG]
    rw [if_neg (h1 _ (hs1 K)), if_neg (h1 _ (hs1 K'))]; simp
  · rw [dv_zero (φ := fun a => φ (q a) * G a) fun K K' => ?_, dv_zero (φ := fun a => φ (q a)) fun K K' => h1 _ (hs1 K) _ (hs1 K')]
    simp only [hu']; rw [h1 _ (hs1 K) _ (hs1 K')]; group

end rigdeg
end OMA.W

-- part 28
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section cnt
variable {d : ℕ}

theorem Fj_count {ψ : Finset (Fin (d+2)) → GG d} {j : Fin (d+2)} {C : Fin (d+1) → ℚ} {K : Fin (d+1) → Ed d → ℚ}
    (h : ∀ S, j ∉ S → ∀ i e, ac i (ψ S) e = if i.succ ∈ S then C i * K i e else 0) :
    Fj ψ j = if j = 0 then (∏ i, C i) * ∑ e, ∏ i, K i e else 0 := by
  have h1 : ∀ (σ : Equiv.Perm (Fin (d+2))) (hσ : σ 0 = j) (i : Fin (d+1)) (e : Ed d),
      ac i (ψ (Sf σ (i+2) \ {j})) e - ac i (ψ (Sf σ (i+1) \ {j})) e = if σ i.succ = i.succ then C i * K i e else 0 := by
    intro σ hσ i e
    rw [h _ (by simp), h _ (by simp)]
    simp only [Finset.mem_sdiff, mem_Sf, Finset.mem_singleton]
    have e1 : (σ i.succ = i.succ) ↔ (σ.symm i.succ).val = i.val + 1 := by
      rw [← Fin.val_succ, ← Fin.ext_iff, Equiv.symm_apply_eq]; exact eq_comm
    have e2 : i.succ = j ↔ (σ.symm i.succ).val = 0 := by
      rw [← hσ, show (0:ℕ) = (0 : Fin (d+2)).val from rfl, ← Fin.ext_iff, Equiv.symm_apply_eq]
    simp only [e1, e2]
    generalize (σ.symm i.succ).val = v
    by_cases a1 : v = i.val + 1
    · rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos a1, sub_zero]
    · rw [if_neg a1]
      by_cases a2 : v < i.val + 1 ∧ v ≠ 0
      · rw [if_pos ⟨by omega, a2.2⟩, if_pos a2, sub_self]
      · rw [if_neg (by omega), if_neg a2, sub_self]
  unfold Fj
  have h2 : ∀ σ : Equiv.Perm (Fin (d+2)), σ ≠ 1 ∨ j ≠ 0 → (if σ 0 = j then sg σ * ∑ e : Ed d, ∏ i : Fin (d+1),
    (ac i (ψ (Sf σ (i+2) \ {j})) e - ac i (ψ (Sf σ (i+1) \ {j})) e) else 0) = 0 := by
    intro σ hσ
    split_ifs with h0
    · have h3 : ∃ i : Fin (d+1), σ i.succ ≠ i.succ := by
        by_contra hc
        push Not at hc
        have hj : j = 0 := by
          rw [← h0]
          refine Fin.cases (motive := fun k => σ 0 = k → σ 0 = 0) (fun h => h) (fun i h => ?_) (σ 0) rfl
          rw [← hc i] at h
          exact absurd (σ.injective h) (Fin.succ_ne_zero i).symm
        rcases hσ with hσ | hσ
        · exact hσ (Equiv.ext fun k => Fin.cases (h0.trans hj) (fun i => hc i) k)
        · exact hσ hj
      obtain ⟨i, hi⟩ := h3
      rw [Finset.sum_eq_zero, mul_zero]
      intro e _
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [h1 σ h0, if_neg hi]
    · rfl
  split_ifs with hj
  · subst hj
    rw [Finset.sum_eq_single 1 (fun σ _ hσ => h2 σ (Or.inl hσ)) (by simp), if_pos (show (1 : Equiv.Perm (Fin (d+2))) 0 = 0 from rfl)]
    have : sg (1 : Equiv.Perm (Fin (d+2))) = 1 := by simp [sg]
    rw [this, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h1 1 rfl, if_pos (show (1 : Equiv.Perm (Fin (d+2))) i.succ = i.succ from rfl)]
  · exact Finset.sum_eq_zero fun σ _ => h2 σ (Or.inr hj)

noncomputable def KK (k : Fin (d+1)) (e : Ed d) : ℚ := Fin.cases (∏ j, f5 (e j)) (fun j => f5 (e j)) k

theorem LM_app (k k' : Fin (d+1)) (e : Ed d) : LM k e k' = if k' = k then KK k e else 0 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · show (Pi.single 0 _ : Xm d) k' = _
    rw [Pi.single_apply]; rfl
  · show (Pi.single j.succ _ : Xm d) k' = _
    rw [Pi.single_apply]; rfl

theorem ac_bM (i : Fin (d+1)) (z z' : Mo d) (e : Ed d) :
    ac i (bM z z') e = (jz (AM (i+1)) (hM (i+1)) z z' : ℚ) * KK (i+1) e := by
  unfold ac bM
  rw [io_v, nM]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (i+1)]
  · rw [LM_app, if_pos rfl, zsmul_eq_mul]
  · intro b _ hb; rw [LM_app, if_neg hb.symm, smul_zero]
  · simp

noncomputable def kap (d : ℕ) : ℚ := ∑ e : Ed d, ∏ i : Fin (d+1), KK (i+1) e

theorem kap_pos : 0 < kap d := by
  have h1 : ∀ e : Ed d, ∏ i : Fin (d+1), KK (i+1) e = (∏ j, f5 (e j)) * ∏ j, f5 (e j) := by
    intro e
    have h2 : ∏ i : Fin (d+1), KK (i+1) e = ∏ k, KK k e := Equiv.prod_comp (Equiv.addRight (1 : Fin (d+1))) (fun k => KK k e)
    rw [h2, Fin.prod_univ_succ]
    rfl
  unfold kap
  simp only [h1]
  refine Finset.sum_pos' (fun e _ => mul_self_nonneg _) ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
  simp [f5]

/-! one-dimensional sums -/
theorem line_sum {P : ℕ} [NeZero P] (F : ZMod P → ℚ) : ∑ a, F a = ∑ i ∈ Finset.range P, F i := by
  refine (Finset.sum_bij (s := Finset.range P) (t := (Finset.univ : Finset (ZMod P))) (f := fun i : ℕ => F (i : ZMod P)) (g := F)
    (fun (i : ℕ) _ => (i : ZMod P)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)).symm
  · intro a ha b hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 ha), ZMod.val_cast_of_lt (Finset.mem_range.1 hb)] at this
  · intro b _
    exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), by simp⟩

theorem tel_up {P : ℕ} [NeZero P] (f : ZMod P → ℚ) (p : ℕ → Prop) [DecidablePred p] (hm : ∀ i, p i → p (i+1)) (h0 : ¬ p 0)
    (hP : p (P-1)) (hf : f (-1) = 1) (hd : ∀ i, i + 1 < P → ¬ p i → p (i+1) → f i = 0) :
    ∑ a, (f (a - 1) - f a) * (if p a.val then 1 else 0) = -1 := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  rw [line_sum]
  have h1 : ∀ k, k + 1 ≤ P → ∑ i ∈ Finset.range (k+1), (f ((i : ZMod P) - 1) - f i) * (if p (i : ZMod P).val then 1 else 0) =
      if p k then - f k else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega), ZMod.val_cast_of_lt (by omega)]
      have e1 : ((k+1 : ℕ) : ZMod P) - 1 = k := by push_cast; ring
      rw [e1]
      by_cases a1 : p k
      · rw [if_pos a1, if_pos (hm k a1), if_pos (hm k a1)]; ring
      · by_cases a2 : p (k+1)
        · rw [if_neg a1, if_pos a2, if_pos a2, hd k (by omega) a1 a2]; ring
        · rw [if_neg a1, if_neg a2, if_neg a2]; ring
  have h2 := h1 (P-1) (by omega)
  rw [Nat.sub_add_cancel hP0, if_pos hP, Nat.cast_sub (by omega)] at h2
  rw [h2]; simp [hf]

theorem tel_dn {P : ℕ} [NeZero P] (f : ZMod P → ℚ) (p : ℕ → Prop) [DecidablePred p] (hm : ∀ i, p (i+1) → p i) (h0 : p 0)
    (hP : ¬ p (P-1)) (hf : f (-1) = 1) (hd : ∀ i, i + 1 < P → p i → ¬ p (i+1) → f i = 0) :
    ∑ a, (f (a - 1) - f a) * (if p a.val then 1 else 0) = 1 := by
  have h1 := tel_up f (fun i => ¬ p i) (fun i h h' => h (hm i h')) (by simpa using h0) hP hf
    (fun i hi a1 a2 => hd i hi (not_not.1 a1) a2)
  have h2 : ∑ a : ZMod P, (f (a - 1) - f a) = 0 := by
    have h3 : ∑ a : ZMod P, f (a - 1) = ∑ a, f a := Equiv.sum_comp (Equiv.subRight (1 : ZMod P)) f
    rw [Finset.sum_sub_distrib, h3, sub_self]
  have h3 : ∑ a : ZMod P, (f (a - 1) - f a) * (if p a.val then 1 else 0) + ∑ a : ZMod P, (f (a - 1) - f a) * (if ¬ p a.val then 1 else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h2
    by_cases h : p a.val <;> simp [h]
  linarith

end cnt

/-! ### the axis -/
section axis

noncomputable def CD (R : ℝ) (d : ℕ) : ℝ := R * (2^d - 1)
theorem CD_succ (R : ℝ) (d : ℕ) : CD R (d+1) = CD R d + R * 2^d := by unfold CD; ring
theorem CD_nn {R : ℝ} (hR : 0 < R) (d : ℕ) : 0 ≤ CD R d := by
  have : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  exact mul_nonneg hR.le (by linarith)

theorem ang_Cc {a b : ℝ} (h : 0 < Cc (ang a b)) : 0 < a := by
  by_cases h0 : 0 < |a| + |b|
  · rw [← (ang_spec h0).1]; exact mul_pos h0 h
  · have h1 := abs_nonneg a
    have h2 := abs_nonneg b
    have ha : a = 0 := abs_eq_zero.1 (by linarith)
    have hb : b = 0 := abs_eq_zero.1 (by linarith)
    subst ha; subst hb
    rw [ang, if_pos le_rfl, Cc_coe (by norm_num) (by norm_num)] at h
    norm_num at h

theorem ang_Cc' {a b : ℝ} (h : 0 < a) : 0 < Cc (ang a b) := by
  have h0 : 0 < |a| + |b| := by have := abs_pos.2 h.ne'; have := abs_nonneg b; linarith
  have h1 := (ang_spec h0).1
  by_contra hc
  nlinarith [not_lt.1 hc]

theorem ang_Ss {a b : ℝ} (h : b ≠ 0) : 0 < Ss (ang a b) ↔ 0 < b := by
  have h0 : 0 < |a| + |b| := by have := abs_pos.2 h; have := abs_nonneg a; linarith
  have h1 := (ang_spec h0).2
  constructor
  · intro h2; rw [← h1]; exact mul_pos h0 h2
  · intro h2; by_contra hc; nlinarith [not_lt.1 hc]

theorem aa_sgn (R : ℝ) (d : ℕ) (x : Fin (d+2) → ℝ) (j : Fin d) (h : x j.castSucc.succ ≠ 0) :
    0 < Ss (aa R d x j) ↔ 0 < x j.castSucc.succ := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    revert h
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j
    · exact ang_Ss h
    · exact ih (ipst (R * 2^d) x) j h

theorem sgnw (e : ℕ) {x : Fin (e+3) → ℝ} (h : ∀ k : Fin (e+2), x k.succ ≠ 0) (i : Fin (e+2)) :
    0 < hM (d := e+1) (i+1) (psi e x) ↔ 0 < x i.succ := by
  revert h
  refine Fin.lastCases (fun h => ?_) (fun j h => ?_) i
  · rw [Fin.last_add_one]
    show 0 < (qq (RR e) (e+1) x).2 ↔ _
    rw [qq_last]; rfl
  · rw [Fin.coeSucc_eq_succ]
    exact aa_sgn (RR e) (e+1) x j (h _)

variable {R η : ℝ}

theorem ax1 (hR : 0 < R) (d : ℕ) (x : Fin (d+2) → ℝ) (h : ∀ k : Fin (d+1), |x k.succ| ≤ η) (h0 : CD R d < x 0) :
    (∀ j, 0 < Cc (aa R d x j)) ∧ 0 < (qq R d x).1 := by
  induction d with
  | zero => exact ⟨fun j => j.elim0, lt_of_le_of_lt (CD_nn hR 0) h0⟩
  | succ d ih =>
    rw [CD_succ] at h0
    have h1 := CD_nn hR d
    have h2 : 0 < x 0 := by have : 0 < R * 2^d := by positivity
                            linarith
    have h3 : CD R d < ipst (R * 2^d) x 0 := by
      show _ < |x 0| + |x 1| - R * 2^d
      rw [abs_of_pos h2]; have := abs_nonneg (x 1); linarith
    obtain ⟨a1, a2⟩ := ih (ipst (R * 2^d) x) (fun k => h k.succ) h3
    exact ⟨fun j => Fin.cases (ang_Cc' h2) (fun j => a1 j) j, a2⟩

theorem ax2 (hR : 0 < R) (d : ℕ) (x : Fin (d+2) → ℝ) (h : ∀ k : Fin (d+1), |x k.succ| ≤ η)
    (h1 : ∀ j, 0 < Cc (aa R d x j)) : (qq R d x).1 ≤ x 0 - CD R d + d * η := by
  induction d with
  | zero => show x 0 ≤ _; simp [CD]
  | succ d ih =>
    have h2 := ih (ipst (R * 2^d) x) (fun k => h k.succ) (fun j => h1 j.succ)
    have h3 : 0 < x 0 := ang_Cc (h1 0)
    have h4 : ipst (R * 2^d) x 0 = |x 0| + |x 1| - R * 2^d := rfl
    rw [h4, abs_of_pos h3] at h2
    have h5 : |x 1| ≤ η := h 0
    rw [CD_succ]; push_cast
    show (qq R d (ipst (R * 2^d) x)).1 ≤ _
    linarith

theorem ax3 (hR : 0 < R) (d : ℕ) (x : Fin (d+2) → ℝ) {μ : ℝ} (h : ∀ k : Fin (d+1), |x k.succ| ≤ η) (h0 : |x 0 - CD R d| ≤ μ) :
    |(qq R d x).1| ≤ μ + d * η := by
  induction d generalizing μ with
  | zero => show |x 0| ≤ _; simpa [CD] using h0
  | succ d ih =>
    have h5 : |x 1| ≤ η := h 0
    have h1 : |ipst (R * 2^d) x 0 - CD R d| ≤ μ + η := by
      have e1 : ipst (R * 2^d) x 0 - CD R d = (|x 0| - CD R (d+1)) + |x 1| := by
        show |x 0| + |x 1| - R * 2^d - _ = _; rw [CD_succ]; ring
      rw [e1]
      have e2 : |(|x 0|) - CD R (d+1)| ≤ |x 0 - CD R (d+1)| := by
        have := abs_abs_sub_abs_le_abs_sub (x 0) (CD R (d+1))
        rwa [abs_of_nonneg (CD_nn hR (d+1))] at this
      refine (abs_add_le _ _).trans ?_
      rw [abs_abs]; linarith
    have h2 := ih (ipst (R * 2^d) x) (fun k => h k.succ) h1
    push_cast
    show |(qq R d (ipst (R * 2^d) x)).1| ≤ _
    linarith

end axis
end OMA.W

-- part 29
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section count
variable {e : ℕ}

noncomputable def Fq (e : ℕ) (x : Fin (e+3) → ℝ) : ℝ := nr1 (qq (RR e) (e+1) x)
theorem Fq_cont : Continuous (Fq e) := nr1_cont.comp (qq_cont _ _)
def Oin (e : ℕ) : Set (SphereModel (e+3)) := cS (e+3) '' {x | Fq e x < 1}
def Oou (e : ℕ) : Set (SphereModel (e+3)) := (cS (e+3) '' {x | Fq e x ≤ 1})ᶜ
theorem cS_inj {n : ℕ} : Function.Injective (cS n) := OnePoint.coe_injective
theorem mem_Oin {x : Fin (e+3) → ℝ} : cS (e+3) x ∈ Oin e ↔ Fq e x < 1 := cS_inj.mem_set_image
theorem mem_Oou {x : Fin (e+3) → ℝ} : cS (e+3) x ∈ Oou e ↔ 1 < Fq e x := by
  rw [Oou, mem_compl_iff, cS_inj.mem_set_image]
  show ¬ (Fq e x ≤ 1) ↔ _
  exact not_le
theorem inf_Oou : (OnePoint.infty : SphereModel (e+3)) ∈ Oou e := by
  rintro ⟨x, _, hx⟩; exact OnePoint.coe_ne_infty x hx
theorem Fq_cpt {r : ℝ} (hr : r < e + 5) : IsCompact {x | Fq e x ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le Fq_cont continuous_const) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨(e:ℝ) + 5 + RR e * 2^(e+2), fun x hx => ?_⟩
  by_contra hc
  have h1 := far_nr1 e (not_le.1 hc)
  have h2 : Fq e x ≤ r := hx
  unfold Fq at h2; linarith
theorem Oin_open : IsOpen (Oin e) := coe_opEmb.isOpen_image (isOpen_lt Fq_cont (continuous_const (y := (1:ℝ)))) (subset_univ _)
theorem Oou_open : IsOpen (Oou e) :=
  ((Fq_cpt (by have : (0:ℝ) ≤ e := Nat.cast_nonneg _
               linarith)).image OnePoint.continuous_coe).isClosed.isOpen_compl
theorem Oio (x : SphereModel (e+3)) (h : x ∈ Oin e) : x ∉ Oou e := by
  obtain ⟨y, hy, rfl⟩ := h
  have hy' : Fq e y < 1 := hy
  intro h; exact absurd (mem_Oou.1 h) (not_lt.2 hy'.le)

noncomputable def c0 (e : ℕ) : ℝ := CD (RR e) (e+1)
noncomputable def c1 (e : ℕ) : ℝ := c0 e / (1 + c0 e)
theorem c0_ge : 1 ≤ c0 e := by
  have h1 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have h2 : (0:ℝ) ≤ e := Nat.cast_nonneg _
  unfold c0 CD RR; rw [pow_succ]; nlinarith
theorem c1_bd : 1/2 ≤ c1 e ∧ c1 e < 1 := by
  have := c0_ge (e := e)
  unfold c1
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith
theorem c1_iff {t : ℝ} (ht : |t| < 1) : c0 e < t / (1 - |t|) ↔ c1 e < t := by
  have h0 := c0_ge (e := e)
  have h2 : 0 < 1 - |t| := by linarith
  unfold c1
  rw [lt_div_iff₀ h2, div_lt_iff₀ (by linarith)]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; constructor <;> intro h <;> linarith
  · rw [abs_of_nonpos h] at h2 ⊢; constructor <;> intro h <;> nlinarith
theorem c1_eq {t : ℝ} (ht : |t| = c1 e) : |t / (1 - |t|)| = c0 e := by
  have h0 := c0_ge (e := e)
  have h1 := c1_bd (e := e)
  rw [abs_div, abs_of_pos (show 0 < 1 - |t| by linarith), ht, div_eq_iff (by linarith)]
  unfold c1; field_simp; ring

theorem axis0 {x : Fin (e+3) → ℝ} (h : ∀ k : Fin (e+2), x k.succ = 0) (h0 : |x 0| = c0 e) : Fq e x = 0 := by
  have key : ∀ x : Fin (e+3) → ℝ, (∀ k : Fin (e+2), x k.succ = 0) → x 0 = c0 e → Fq e x = 0 := by
    intro x h h0
    have h1 := ax3 (η := 0) (μ := 0) (RR_pos e) (e+1) x (fun k => by rw [h k]; simp) (by rw [h0]; simp [c0])
    have h2 : (qq (RR e) (e+1) x).2 = 0 := by rw [qq_last]; exact h (Fin.last (e+1))
    have h3 : (qq (RR e) (e+1) x).1 = 0 := abs_eq_zero.1 (le_antisymm (by simpa using h1) (abs_nonneg _))
    simp [Fq, nr1, h2, h3]
  have hc := c0_ge (e := e)
  rcases abs_eq (by linarith : 0 ≤ c0 e) |>.1 h0 with h1 | h1
  · exact key x h h1
  · have := key (rfx x) (fun k => h k) (by show -x 0 = _; rw [h1]; ring)
    unfold Fq at this ⊢
    rwa [qq_rfx] at this

theorem ax2' {R : ℝ} (hR : 0 < R) (d : ℕ) (x : Fin (d+2) → ℝ) (h : ∀ k : Fin (d+1), x k.succ = 0)
    (h1 : ∀ j, 0 ≤ Cc (aa R d x j)) : (qq R d x).1 ≤ x 0 - CD R d := by
  induction d with
  | zero => show x 0 ≤ _; simp [CD]
  | succ d ih =>
    have h2 := ih (ipst (R * 2^d) x) (fun k => h k.succ) (fun j => h1 j.succ)
    have h5 : x 1 = 0 := h 0
    have h3 : 0 ≤ x 0 := by
      by_contra hc
      have hc' := not_le.1 hc
      have h6 : 0 < |x 0| + |x 1| := by have := abs_pos.2 hc'.ne; have := abs_nonneg (x 1); linarith
      have h7 := (ang_spec h6).1
      have h8 : 0 ≤ Cc (ang (x 0) (x 1)) := h1 0
      nlinarith [mul_nonneg h6.le h8]
    have h4 : ipst (R * 2^d) x 0 = |x 0| + |x 1| - R * 2^d := rfl
    rw [h4, abs_of_nonneg h3, h5, abs_zero] at h2
    rw [CD_succ]
    show (qq R d (ipst (R * 2^d) x)).1 ≤ _
    linarith

theorem AM0 {d : ℕ} {z : Mo d} : z ∈ AM (d := d) 0 ↔ (0 < z.2.1 ∧ z.2.1 < 2) ∧ |z.2.2| < 1 := Iff.rfl
theorem AMs {d : ℕ} {z : Mo d} (j : Fin d) : z ∈ AM j.succ ↔ 0 < Cc (z.1 j) ∧ nr1 z.2 < 3 + (j.val:ℝ) := Iff.rfl

/-! ### the covering of the torus -/
def Sg (k : Fin (e+2)) (S : Set (Fin (e+3) → T4)) : Prop := (∀ θ ∈ S, 0 < rep (θ k.succ)) ∨ (∀ θ ∈ S, rep (θ k.succ) < 0)

variable (g : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ))
open Classical in
noncomputable def Bg (θ : Fin (e+3) → T4) : SphereModel (e+3) := if ‖θ‖ < 1 then cS (e+3) (g (bt θ)) else OnePoint.infty

def Qst (S : Set (Fin (e+3) → T4)) : Prop :=
  (∀ θ ∈ S, Bg g θ ∈ Oin e) ∨
  ((∀ θ ∈ S, Bg g θ ∈ Oou e) ∧ ((∀ θ ∈ S, c1 e < ‖θ‖) ∨ (∀ θ ∈ S, ‖θ‖ < c1 e) ∨ ∃ k, Sg k S)) ∨
  ((∀ θ ∈ S, ‖θ‖ < 1 ∧ 1/2 < Fq e (g (bt θ)) ∧ Fq e (g (bt θ)) < 3/2) ∧
    (((∀ θ ∈ S, ∀ k, psi e (g (bt θ)) ∈ AM k) ∧ ∀ θ ∈ S, c0 e < g (bt θ) 0) ∨
     ((∃ k, ∀ θ ∈ S, psi e (g (bt θ)) ∉ AM k) ∧ ∀ θ ∈ S, g (bt θ) 0 < c0 e) ∨ ∃ k, Sg k S))

variable {g}

theorem mkS {θ : Fin (e+3) → T4} {p q : (Fin (e+3) → T4) → Prop} (hp : ∀ᶠ θ' in 𝓝 θ, p θ') (hq : ∀ᶠ θ' in 𝓝 θ, q θ')
    (h : ∀ S : Set (Fin (e+3) → T4), (∀ θ ∈ S, p θ) → (∀ θ ∈ S, q θ) → Qst g S) : ∃ S, Qst g S ∧ S ∈ 𝓝 θ :=
  ⟨{θ | p θ ∧ q θ}, h _ (fun _ h => h.1) (fun _ h => h.2), hp.and hq⟩

theorem Q_cover {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : Continuous g) (hg0 : ∀ x, g x 0 = s * x 0)
    (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ) (hB : Continuous (Bg g)) (θ : Fin (e+3) → T4) :
    ∃ S, Qst g S ∧ S ∈ 𝓝 θ := by
  by_cases h1 : ‖θ‖ < 1
  swap
  · have h2 : Bg g θ = OnePoint.infty := if_neg h1
    refine ⟨{θ' | Bg g θ' ∈ Oou e ∧ c1 e < ‖θ'‖}, Or.inr (Or.inl ⟨fun _ h => h.1, Or.inl fun _ h => h.2⟩), ?_⟩
    exact (hB.continuousAt.eventually (Oou_open.mem_nhds (by rw [h2]; exact inf_Oou))).and
      (continuous_norm.continuousAt.eventually (lt_mem_nhds (c1_bd.2.trans_le (not_lt.1 h1))))
  have hq : ContinuousAt (fun θ => g (bt θ)) θ := hg.continuousAt.comp (bt_cont h1)
  have hBe : Bg g θ = cS _ (g (bt θ)) := if_pos h1
  have hle : ∀ k, |rep (θ k)| < 1 := fun k => by rw [abs_rep]; exact (norm_le_pi_norm θ k).trans_lt h1
  have hrc : ∀ k, ContinuousAt (fun θ' : Fin (e+3) → T4 => rep (θ' k)) θ := by
    intro k
    refine ContinuousAt.comp (g := rep) (f := fun θ' : Fin (e+3) → T4 => θ' k) (rep_cont ?_) (continuous_apply k).continuousAt
    intro hc
    have := congrArg norm hc
    have h3 : ‖((2:ℝ):T4)‖ = 2 := by rw [norm_coe (by norm_num)]; norm_num
    rw [h3] at this
    have := (norm_le_pi_norm θ k).trans_lt h1
    linarith
  have sgo : (∃ k : Fin (e+2), rep (θ k.succ) ≠ 0) → ∃ k : Fin (e+2), ∃ S0 ∈ 𝓝 θ, Sg k S0 := by
    rintro ⟨k, hk⟩
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨k, _, (hrc k.succ).eventually (gt_mem_nhds h), Or.inr fun _ h => h⟩
    · exact ⟨k, _, (hrc k.succ).eventually (lt_mem_nhds h), Or.inl fun _ h => h⟩
  have sgm : ∀ {k : Fin (e+2)} {S S0 : Set (Fin (e+3) → T4)}, Sg k S0 → S ⊆ S0 → Sg k S := by
    intro k S S0 h hs
    exact h.imp (fun h θ hθ => h θ (hs hθ)) (fun h θ hθ => h θ (hs hθ))
  -- the axis
  have hax : (¬ ∃ k : Fin (e+2), rep (θ k.succ) ≠ 0) → (∀ k : Fin (e+2), g (bt θ) k.succ = 0) ∧ ‖θ‖ = |rep (θ 0)| ∧
      g (bt θ) 0 = s * (rep (θ 0) / (1 - |rep (θ 0)|)) := by
    intro h
    push Not at h
    have h3 : ‖θ‖ = |rep (θ 0)| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_) (by rw [abs_rep]; exact norm_le_pi_norm θ 0)
      rw [← abs_rep]
      refine Fin.cases le_rfl (fun k => ?_) k
      rw [h k, abs_zero]; exact abs_nonneg _
    refine ⟨fun k => ?_, h3, ?_⟩
    · rw [hg1, bt, h k, zero_div]
    · rw [hg0, bt, h3]
  have hs1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  rcases lt_trichotomy (Fq e (g (bt θ))) 1 with h | h | h
  · refine ⟨{θ' | Bg g θ' ∈ Oin e}, Or.inl fun _ h => h, ?_⟩
    exact hB.continuousAt.eventually (Oin_open.mem_nhds (by rw [hBe]; exact mem_Oin.2 h))
  · have hK : ∀ᶠ θ' : Fin (e+3) → T4 in 𝓝 θ, ‖θ'‖ < 1 ∧ 1/2 < Fq e (g (bt θ')) ∧ Fq e (g (bt θ')) < 3/2 := by
      have hF : ContinuousAt (fun θ => Fq e (g (bt θ))) θ := Fq_cont.continuousAt.comp hq
      exact (continuous_norm.continuousAt.eventually (gt_mem_nhds h1)).and
        ((hF.eventually (lt_mem_nhds (show 1/2 < Fq e (g (bt θ)) by rw [h]; norm_num))).and (hF.eventually (gt_mem_nhds (show Fq e (g (bt θ)) < 3/2 by rw [h]; norm_num))))
    by_cases hc : ∃ k : Fin (e+2), rep (θ k.succ) ≠ 0
    · obtain ⟨k, S0, h2, h3⟩ := sgo hc
      exact mkS hK (q := fun θ => θ ∈ S0) h2 fun S b1 b2 => Or.inr (Or.inr ⟨b1, Or.inr (Or.inr ⟨k, sgm h3 b2⟩)⟩)
    obtain ⟨a1, a2, a3⟩ := hax hc
    have hqq : (qq (RR e) (e+1) (g (bt θ))).2 = 0 := by rw [qq_last]; exact a1 (Fin.last (e+1))
    have hF1 : |(qq (RR e) (e+1) (g (bt θ))).1| = 1 := by
      have : |(qq (RR e) (e+1) (g (bt θ))).1| + |(qq (RR e) (e+1) (g (bt θ))).2| = 1 := h
      rwa [hqq, abs_zero, add_zero] at this
    have hpc : ContinuousAt (fun θ => psi e (g (bt θ))) θ := by
      refine ContinuousAt.comp (g := psi e) (f := fun θ => g (bt θ)) (psi_cont e ?_) hq
      refine (norm_le_nr1 _).trans_lt ?_
      have : nr1 (qq (RR e) (e+1) (g (bt θ))) = 1 := h
      rw [this]; have := RR_gt e; linarith
    have hq0 : ContinuousAt (fun θ => g (bt θ) 0) θ := (continuous_apply 0).continuousAt.comp hq
    rcases lt_trichotomy (g (bt θ) 0) (c0 e) with h2 | h2 | h2
    · by_cases h3 : ∀ j, 0 ≤ Cc ((psi e (g (bt θ))).1 j)
      · have h4 := ax2' (RR_pos e) (e+1) _ a1 h3
        have h5 : (psi e (g (bt θ))).2.1 < 0 := by
          show (qq (RR e) (e+1) (g (bt θ))).1 < 0
          have : g (bt θ) 0 - CD (RR e) (e+1) < 0 := by unfold c0 at h2; linarith
          linarith
        have h6 : ContinuousAt (fun θ => (psi e (g (bt θ))).2.1) θ := 
          ContinuousAt.comp (g := fun z : Mo (e+1) => z.2.1) (f := fun θ => psi e (g (bt θ)))
            (continuous_fst.comp continuous_snd).continuousAt hpc
        refine mkS hK ((h6.eventually (gt_mem_nhds h5)).and (hq0.eventually (gt_mem_nhds h2))) fun S b1 b2 =>
          Or.inr (Or.inr ⟨b1, Or.inr (Or.inl ⟨⟨0, fun θ h h' => ?_⟩, fun θ h => (b2 θ h).2⟩)⟩)
        exact absurd (AM0.1 h').1.1 (not_lt.2 (le_of_lt (b2 θ h).1))
      · push Not at h3
        obtain ⟨j, hj⟩ := h3
        have h6 : ContinuousAt (fun θ => Cc ((psi e (g (bt θ))).1 j)) θ :=
          ContinuousAt.comp (g := fun z : Mo (e+1) => Cc (z.1 j)) (f := fun θ => psi e (g (bt θ)))
            (continuous_Cc.comp ((continuous_apply j).comp continuous_fst)).continuousAt hpc
        refine mkS hK ((h6.eventually (gt_mem_nhds hj)).and (hq0.eventually (gt_mem_nhds h2))) fun S b1 b2 =>
          Or.inr (Or.inr ⟨b1, Or.inr (Or.inl ⟨⟨j.succ, fun θ h h' => ?_⟩, fun θ h => (b2 θ h).2⟩)⟩)
        exact absurd ((AMs j).1 h').1 (not_lt.2 (le_of_lt (b2 θ h).1))
    · have hc := c0_ge (e := e)
      rw [axis0 a1 (by rw [h2, abs_of_nonneg (by linarith)])] at h
      norm_num at h
    · have h3 := ax1 (η := 0) (RR_pos e) (e+1) (g (bt θ)) (fun k => by rw [a1 k]; simp) h2
      have h4 : (qq (RR e) (e+1) (g (bt θ))).1 = 1 := by rw [← hF1, abs_of_pos h3.2]
      have h5 : ∀ k, psi e (g (bt θ)) ∈ AM k := by
        intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · refine AM0.2 ⟨⟨h3.2, ?_⟩, ?_⟩
          · show (qq (RR e) (e+1) (g (bt θ))).1 < 2; rw [h4]; norm_num
          · show |(qq (RR e) (e+1) (g (bt θ))).2| < 1; rw [hqq]; norm_num
        · refine (AMs j).2 ⟨h3.1 j, ?_⟩
          show Fq e (g (bt θ)) < 3 + (j.val:ℝ)
          have : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
          rw [h]; linarith
      have h6 : ∀ᶠ θ in 𝓝 θ, ∀ k, psi e (g (bt θ)) ∈ AM k := eventually_all.2 fun k => hpc.eventually ((AM_open k).mem_nhds (h5 k))
      exact mkS hK (h6.and (hq0.eventually (lt_mem_nhds h2))) fun S b1 b2 =>
        Or.inr (Or.inr ⟨b1, Or.inl ⟨fun θ h => (b2 θ h).1, fun θ h => (b2 θ h).2⟩⟩)
  · have hK : ∀ᶠ θ' in 𝓝 θ, Bg g θ' ∈ Oou e :=
      hB.continuousAt.eventually (Oou_open.mem_nhds (by rw [hBe]; exact mem_Oou.2 h))
    by_cases hc : ∃ k : Fin (e+2), rep (θ k.succ) ≠ 0
    · obtain ⟨k, S0, h2, h3⟩ := sgo hc
      exact mkS hK (q := fun θ => θ ∈ S0) h2 fun S b1 b2 => Or.inr (Or.inl ⟨b1, Or.inr (Or.inr ⟨k, sgm h3 b2⟩)⟩)
    obtain ⟨a1, a2, a3⟩ := hax hc
    rcases lt_trichotomy ‖θ‖ (c1 e) with h2 | h2 | h2
    · exact mkS hK (continuous_norm.continuousAt.eventually (gt_mem_nhds h2)) fun S b1 b2 => Or.inr (Or.inl ⟨b1, Or.inr (Or.inl b2)⟩)
    · rw [axis0 a1 (by rw [a3, abs_mul, hs1, one_mul]; exact c1_eq (a2 ▸ h2))] at h
      norm_num at h
    · exact mkS hK (continuous_norm.continuousAt.eventually (lt_mem_nhds h2)) fun S b1 b2 => Or.inr (Or.inl ⟨b1, Or.inl b2⟩)

end count
end OMA.W

-- part 30
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section term
variable {e M : ℕ}

theorem tt_even (hM : 0 < M) (a : ℕ) : tt (2*M) a = (2*a+1-2*M)/M := by
  have : (M:ℝ) ≠ 0 := by positivity
  unfold tt; push_cast; field_simp; ring
theorem tt_pos (hM : 0 < M) (a : ℕ) : 0 < tt (2*M) a ↔ M ≤ a := by
  have h0 : (0:ℝ) < M := by exact_mod_cast hM
  rw [tt_even hM, div_pos_iff_of_pos_right h0]
  constructor
  · intro h; by_contra hc
    have : ((a+1 : ℕ):ℝ) ≤ M := by exact_mod_cast (not_le.1 hc)
    push_cast at this; linarith
  · intro h
    have : (M:ℝ) ≤ a := by exact_mod_cast h
    linarith
theorem tt_min (hM : 0 < M) (a : ℕ) : 1/(M:ℝ) ≤ |tt (2*M) a| := by
  have h0 : (0:ℝ) < M := by exact_mod_cast hM
  rw [tt_even hM, abs_div, abs_of_pos h0]
  refine (div_le_div_iff_of_pos_right h0).2 ?_
  rcases le_or_gt M a with h | h
  · have : (M:ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : ((a+1 : ℕ):ℝ) ≤ M := by exact_mod_cast h
    push_cast at this
    rw [abs_of_nonpos (by linarith)]; linarith
theorem tt_neg (hM : 0 < M) (a : ℕ) : tt (2*M) a < 0 ↔ a < M := by
  have h1 := tt_pos hM a
  have h2 := tt_min hM a
  have h0 : (0:ℝ) < 1/(M:ℝ) := one_div_pos.2 (by exact_mod_cast hM)
  have h3 : tt (2*M) a ≠ 0 := by intro h; rw [h, abs_zero] at h2; linarith
  constructor
  · intro h; by_contra hc; exact absurd (h1.2 (not_lt.1 hc)) (not_lt.2 h.le)
  · intro h; exact lt_of_le_of_ne (not_lt.1 fun hc => absurd (h1.1 hc) (not_le.2 h)) h3
theorem tt_bd (hM : 0 < M) {a : ℕ} (ha : a < 2*M) : -2 < tt (2*M) a ∧ tt (2*M) a < 2 := by
  have h0 : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : ((a+1 : ℕ):ℝ) ≤ ((2*M : ℕ):ℝ) := by exact_mod_cast ha
  push_cast at h1
  have h2 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  rw [tt_even hM, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith
theorem tt_lt (hM : 0 < M) {a : ℕ} (h : |tt (2*M) a| < 1) : a + 1 < 2*M := by
  have h0 : (1:ℝ) ≤ M := by exact_mod_cast hM
  by_contra hc
  have h1 : ((2*M : ℕ):ℝ) ≤ ((a+1 : ℕ):ℝ) := by exact_mod_cast (not_lt.1 hc)
  push_cast at h1
  have h2 := (abs_lt.1 h).2
  rw [tt_even hM, div_lt_iff₀ (by linarith)] at h2
  linarith

variable [NeZero (2*M)]

theorem rep_gp (hM : 0 < M) (v : Vt (e+1) (2*M)) (k) : rep (gp v k) = tt (2*M) (v k).val :=
  rep_coe (tt_bd hM (ZMod.val_lt _)).1 (tt_bd hM (ZMod.val_lt _)).2.le
theorem gp_le (hM : 0 < M) (v : Vt (e+1) (2*M)) (k) : |tt (2*M) (v k).val| ≤ ‖gp v‖ := by
  rw [← rep_gp hM, abs_rep]; exact norm_le_pi_norm (gp v) k

theorem val_succ' {P : ℕ} [NeZero P] (a : ZMod P) : (a+1).val = (a.val+1) % P := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
theorem ind_app (x : Vt (e+1) (2*M)) (S) (k) : (x + ind S : Vt (e+1) (2*M)) k = if k ∈ S then x k + 1 else x k := by
  show x k + ind S k = _
  unfold ind; split_ifs <;> simp

def cen (x : Vt (e+1) (2*M)) : Prop := ∀ i : Fin (e+2), (x i.succ).val + 1 = M

theorem norm_cen (hM : 0 < M) {x : Vt (e+1) (2*M)} (h : ∀ i : Fin (e+2), (x i.succ).val + 1 = M ∨ (x i.succ).val = M) :
    ‖gp x‖ = |tt (2*M) (x 0).val| := by
  have h0 : (0:ℝ) < M := by exact_mod_cast hM
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_) (gp_le hM x 0)
  rw [← abs_rep, rep_gp hM]
  refine Fin.cases le_rfl (fun i => ?_) k
  refine le_trans (le_of_eq ?_) (tt_min hM _)
  rw [tt_even hM, abs_div, abs_of_pos h0]
  congr 1
  rcases h i with h | h
  · have h1 : (((x i.succ).val:ℕ):ℝ) + 1 = M := by exact_mod_cast h
    rw [show 2*(((x i.succ).val:ℕ):ℝ)+1-2*M = -1 by linarith]; simp
  · rw [h]; simp

theorem Dsg (hM : 0 < M) {x : Vt (e+1) (2*M)} (hx : ‖gp x‖ < 1) (S) (i : Fin (e+2)) :
    (if M ≤ ((x + ind S : Vt (e+1) (2*M)) i.succ).val then (1:ℤ) else 0) - (if M ≤ (x i.succ).val then 1 else 0) =
      if i.succ ∈ S then (if (x i.succ).val + 1 = M then 1 else 0) else 0 := by
  have h1 := tt_lt hM ((gp_le hM x i.succ).trans_lt hx)
  rw [ind_app]
  by_cases h : i.succ ∈ S
  · simp only [if_pos h]
    rw [val_succ', Nat.mod_eq_of_lt h1]
    generalize (x i.succ).val = a at *
    split_ifs <;> first | omega | rfl
  · simp only [if_neg h, sub_self]

theorem Fj_zero {d : ℕ} {ψ : Finset (Fin (d+2)) → GG d} {j : Fin (d+2)} (i : Fin (d+1)) (h : ∀ S, j ∉ S → ∀ e, ac i (ψ S) e = 0) :
    Fj ψ j = 0 := by
  unfold Fj
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · rw [Finset.sum_eq_zero, mul_zero]
    intro e _
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [h _ (by simp), h _ (by simp), sub_self]
  · rfl

variable {s : ℝ} {g : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ)}
  {T : SphereModel (e+3) → SphereModel (e+3) → Gr (e+1) (Xm (e+1))}

theorem hM_gp (hM0 : 0 < M) (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ) {v : Vt (e+1) (2*M)} (hv : ‖gp v‖ < 1) (i : Fin (e+2)) :
    0 < hM (d := e+1) (i+1) (psi e (g (bt (gp v)))) ↔ M ≤ (v i.succ).val := by
  have h1 : 0 < 1 - ‖gp v‖ := by linarith
  have h2 : ∀ k : Fin (e+2), g (bt (gp v)) k.succ = tt (2*M) (v k.succ).val / (1 - ‖gp v‖) := fun k => by
    rw [hg1, bt, rep_gp hM0]
  have h3 : (0:ℝ) < M := by exact_mod_cast hM0
  rw [sgnw e (fun k => ?_) i, h2, div_pos_iff_of_pos_right h1, tt_pos hM0]
  rw [h2]
  refine div_ne_zero (fun h => ?_) h1.ne'
  have := tt_min hM0 (v k.succ).val
  rw [h, abs_zero] at this
  have : (0:ℝ) < 1/M := by positivity
  linarith

theorem ac_face (hM0 : 0 < M) (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ)
    (hT : ∀ x y, (∀ κ, psi e x ∉ mt κ '' tb (e+1) 2) → T (cS _ x) (cS _ y) = bM (psi e x) (psi e y))
    {x : Vt (e+1) (2*M)} (S)
    (h1 : ‖gp x‖ < 1 ∧ 1/2 < Fq e (g (bt (gp x))) ∧ Fq e (g (bt (gp x))) < 3/2) (h2 : ‖gp (x + ind S)‖ < 1) (i : Fin (e+2)) (E : Ed (e+1)) :
    ac i (T (Bg g (gp x)) (Bg g (gp (x + ind S)))) E =
      (jz (AM (i+1)) (hM (i+1)) (psi e (g (bt (gp x)))) (psi e (g (bt (gp (x + ind S))))) : ℚ) * KK (i+1) E := by
  have e1 : Bg g (gp x) = cS _ (g (bt (gp x))) := if_pos h1.1
  have e2 : Bg g (gp (x + ind S)) = cS _ (g (bt (gp (x + ind S)))) := if_pos h2
  rw [e1, e2, hT _ _ (fun κ => mt_collar κ h1.2.1.le h1.2.2.le), ac_bM]

theorem jz_face (hM0 : 0 < M) (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ)
    {x : Vt (e+1) (2*M)} (S) (h1 : ‖gp x‖ < 1) (h2 : ‖gp (x + ind S)‖ < 1) (i : Fin (e+2))
    (h3 : psi e (g (bt (gp (x + ind S)))) ∈ AM (i+1)) :
    jz (AM (i+1)) (hM (i+1)) (psi e (g (bt (gp x)))) (psi e (g (bt (gp (x + ind S))))) =
      if i.succ ∈ S then (if (x i.succ).val + 1 = M then 1 else 0) else 0 := by
  rw [jz, if_pos h3, ← Dsg hM0 h1 S i]
  simp only [hM_gp hM0 hg1 h1, hM_gp hM0 hg1 h2]

theorem jz_nin {X : Type*} {A : Set X} {h : X → ℝ} {z z' : X} (h' : z' ∉ A) : jz A h z z' = 0 := by rw [jz, if_neg h']

theorem g0_iff (hs : s = 1 ∨ s = -1) (hM0 : 0 < M) (hg0 : ∀ x, g x 0 = s * x 0) {x : Vt (e+1) (2*M)} (hx : ‖gp x‖ < 1)
    (h : ∀ i : Fin (e+2), (x i.succ).val + 1 = M ∨ (x i.succ).val = M) :
    c0 e < g (bt (gp x)) 0 ↔ c1 e < s * tt (2*M) (x 0).val := by
  have h1 := norm_cen hM0 h
  have h2 : |s * tt (2*M) (x 0).val| = |tt (2*M) (x 0).val| := by
    rw [abs_mul]; rcases hs with h | h <;> rw [h] <;> simp
  rw [← c1_iff (by rw [h2, ← h1]; exact hx), h2, ← h1, hg0, bt, rep_gp hM0, mul_div_assoc]

open Classical in
noncomputable def cc (g : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ)) (x : Vt (e+1) (2*M)) : ℚ :=
  if ∀ K, Bg g (gp (x + ind K)) ∈ Oou e then 1 else 0

theorem Sg_cen (hM0 : 0 < M) {x : Vt (e+1) (2*M)} {S0 : Set (Fin (e+3) → T4)} {k : Fin (e+2)} (h : Sg k S0)
    (h1 : gp x ∈ S0) (h2 : gp (x + ind {k.succ}) ∈ S0) : (x k.succ).val + 1 ≠ M := by
  intro hc
  have e1 : ((x + ind {k.succ} : Vt (e+1) (2*M)) k.succ).val = M := by
    rw [ind_app, if_pos (by simp), val_succ', hc, Nat.mod_eq_of_lt (by omega)]
  have h3 : tt (2*M) (x k.succ).val < 0 := (tt_neg hM0 _).2 (by omega)
  have h4 : 0 < tt (2*M) ((x + ind {k.succ} : Vt (e+1) (2*M)) k.succ).val := (tt_pos hM0 _).2 e1.ge
  rcases h with h | h
  · have := h _ h1; rw [rep_gp hM0] at this; linarith
  · have := h _ h2; rw [rep_gp hM0] at this; linarith

open Classical in
theorem face_term (hs : s = 1 ∨ s = -1) (hM0 : 0 < M) (hg0 : ∀ x, g x 0 = s * x 0) (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ)
    (hT : ∀ x y, (∀ κ, psi e x ∉ mt κ '' tb (e+1) 2) → T (cS _ x) (cS _ y) = bM (psi e x) (psi e y))
    {S0 : Set (Fin (e+3) → T4)} (hQ : Qst g S0) {x : Vt (e+1) (2*M)} (hst : ∀ w, adj x w → gp w ∈ S0) (j : Fin (e+3)) :
    Fg (fun a b => T (Bg g (gp a)) (Bg g (gp b))) j x * (cc g (x - ind {j}) - cc g x) =
      if j = 0 ∧ cen x then (cc g (x - ind {0}) - cc g x) * (if c1 e < s * tt (2*M) (x 0).val then 1 else 0) * kap (e+1) else 0 := by
  have st1 : ∀ K, gp (x + ind K) ∈ S0 := fun K => hst _ (adj_ind x K)
  have st0 : gp x ∈ S0 := hst _ (adj_self x)
  have st2 : ∀ j K, gp (x - ind {j} + ind K) ∈ S0 := fun j K =>
    hst _ ⟨x - ind {j}, {j}, K, by rw [sub_add_cancel], rfl⟩
  rcases hQ with hQ | ⟨hQ, -⟩ | ⟨hK, hQ⟩
  · have e1 : cc g x = 0 := if_neg fun h => Oio _ (hQ _ (st1 ∅)) (h ∅)
    have e2 : ∀ j, cc g (x - ind {j}) = 0 := fun j => if_neg fun h => Oio _ (hQ _ (st2 j ∅)) (h ∅)
    rw [e1, e2, e2]; simp
  · have e1 : cc g x = 1 := if_pos fun K => hQ _ (st1 K)
    have e2 : ∀ j, cc g (x - ind {j}) = 1 := fun j => if_pos fun K => hQ _ (st2 j K)
    rw [e1, e2, e2]; simp
  have hac := fun S => ac_face hM0 hg1 hT S (hK _ st0) (hK _ (st1 S)).1
  have hx1 := (hK _ st0).1
  rcases hQ with ⟨q1, q2⟩ | ⟨⟨k, q1⟩, q2⟩ | ⟨k, q⟩
  · have hF : Fg (fun a b => T (Bg g (gp a)) (Bg g (gp b))) j x =
        if j = 0 then (∏ i : Fin (e+2), (if (x i.succ).val + 1 = M then (1:ℚ) else 0)) * kap (e+1) else 0 := by
      refine Fj_count (d := e+1) (K := fun i E => KK (i+1) E) fun S _ i E => ?_
      rw [hac, jz_face hM0 hg1 S hx1 (hK _ (st1 S)).1 i (q1 _ (st1 S) _)]
      split_ifs <;> simp
    rw [hF]
    by_cases hj : j = 0
    · subst hj
      by_cases hc : cen x
      · rw [if_pos rfl, if_pos ⟨rfl, hc⟩, if_pos ((g0_iff hs hM0 hg0 hx1 fun i => Or.inl (hc i)).1 (q2 _ st0)),
          Finset.prod_congr rfl (fun i _ => if_pos (hc i)), Finset.prod_const_one]
        ring
      · rw [if_pos rfl, if_neg (fun h => hc h.2)]
        unfold cen at hc
        push Not at hc
        obtain ⟨i, hi⟩ := hc
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]; ring
    · rw [if_neg hj, if_neg (fun h => hj h.1), zero_mul]
  · have hF : Fg (fun a b => T (Bg g (gp a)) (Bg g (gp b))) j x = 0 := by
      refine Fj_zero (d := e+1) (k-1) fun S _ E => ?_
      rw [hac, sub_add_cancel, jz_nin (q1 _ (st1 S))]; simp
    rw [hF, zero_mul]
    split_ifs with h1 h2
    · exact absurd ((g0_iff hs hM0 hg0 hx1 fun i => Or.inl (h1.2 i)).2 h2) (not_lt.2 (q2 _ st0).le)
    · ring
    · rfl
  · have hk := Sg_cen hM0 q st0 (st1 _)
    have hF : Fg (fun a b => T (Bg g (gp a)) (Bg g (gp b))) j x = 0 := by
      refine Fj_zero (d := e+1) k fun S _ E => ?_
      rw [hac]
      by_cases h : psi e (g (bt (gp (x + ind S)))) ∈ AM (k+1)
      · rw [jz_face hM0 hg1 S hx1 (hK _ (st1 S)).1 k h, if_neg hk]; simp
      · rw [jz_nin h]; simp
    rw [hF, zero_mul, if_neg fun h => hk (h.2 k)]

end term
end OMA.W

-- part 31
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section tot
variable {e : ℕ} {s : ℝ} {g : (Fin (e+3) → ℝ) → (Fin (e+3) → ℝ)}
  {T : SphereModel (e+3) → SphereModel (e+3) → Gr (e+1) (Xm (e+1))}

noncomputable def cv (e M : ℕ) : Fin (e+2) → ZMod (2*M) := fun _ => ((M-1 : ℕ) : ZMod (2*M))
noncomputable def xc (e M : ℕ) (a : ZMod (2*M)) : Vt (e+1) (2*M) := Fin.cons a (cv e M)

theorem xc_s {M : ℕ} [NeZero (2*M)] (hM0 : 0 < M) (a : ZMod (2*M)) (i : Fin (e+2)) : (xc e M a i.succ).val + 1 = M := by
  show ((M-1 : ℕ) : ZMod (2*M)).val + 1 = M
  rw [ZMod.val_cast_of_lt (by omega)]; omega

theorem xc_sub {M : ℕ} [NeZero (2*M)] (a : ZMod (2*M)) : xc e M a - ind {0} = xc e M (a - 1) := by
  rw [sub_eq_iff_eq_add]
  funext k
  rw [ind_app]
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [if_pos (by simp)]; show a = a - 1 + 1; ring
  · rw [if_neg (by simp)]; rfl

theorem edge (hs : s = 1 ∨ s = -1) (hg0 : ∀ x, g x 0 = s * x 0) {M : ℕ} [NeZero (2*M)] (hM : 5 ≤ M)
    (hf : ∀ x : Vt (e+1) (2*M), ∃ S0, Qst g S0 ∧ ∀ w, adj x w → gp w ∈ S0) {i : ℕ} (hi : i + 1 < 2*M)
    (h : ¬ (c1 e < s * tt (2*M) i ↔ c1 e < s * tt (2*M) (i+1))) : cc g (xc e M i) = 0 := by
  have hM0 : 0 < M := by omega
  by_contra hne
  have h1 : ∀ K, Bg g (gp (xc e M i + ind K)) ∈ Oou e := by
    by_contra hc
    exact hne (if_neg hc)
  obtain ⟨S0, hQ, hst⟩ := hf (xc e M i)
  have st0 : gp (xc e M i) ∈ S0 := hst _ (adj_self _)
  have st1 : ∀ K, gp (xc e M i + ind K) ∈ S0 := fun K => hst _ (adj_ind _ K)
  have v0 : (xc e M i 0).val = i := ZMod.val_cast_of_lt (by omega)
  have v1 : ((xc e M i + ind {0} : Vt (e+1) (2*M)) 0).val = i + 1 := by
    rw [ind_app, if_pos (by simp), val_succ', v0, Nat.mod_eq_of_lt hi]
  have w0 : ∀ k : Fin (e+2), (xc e M i k.succ).val + 1 = M ∨ (xc e M i k.succ).val = M := fun k => Or.inl (xc_s hM0 _ k)
  have w1 : ∀ k : Fin (e+2), ((xc e M i + ind {0} : Vt (e+1) (2*M)) k.succ).val + 1 = M ∨ ((xc e M i + ind {0} : Vt (e+1) (2*M)) k.succ).val = M := by
    intro k; left; rw [ind_app, if_neg (by simp)]; exact xc_s hM0 _ k
  have n0 := norm_cen hM0 w0
  have n1 := norm_cen hM0 w1
  rw [v0] at n0
  rw [v1] at n1
  have habs : ∀ t : ℝ, |s * t| = |t| := fun t => by rw [abs_mul]; rcases hs with h | h <;> rw [h] <;> simp
  rw [← habs] at n0 n1
  have hd : |s * tt (2*M) (i+1) - s * tt (2*M) i| ≤ 1/2 := by
    have hM' : (5:ℝ) ≤ M := by exact_mod_cast hM
    have e1 : s * tt (2*M) (i+1) - s * tt (2*M) i = s * (2 / M) := by
      rw [tt_even hM0, tt_even hM0]; push_cast; field_simp; ring
    rw [e1, habs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith
  have hd' := abs_le.1 hd
  have hc1 := c1_bd (e := e)
  have hSg : ∀ k, ¬ Sg k S0 := fun k hk => Sg_cen hM0 hk st0 (st1 _) (xc_s hM0 _ k)
  rcases hQ with hQ | ⟨-, hQ⟩ | ⟨hK, hQ⟩
  · exact Oio _ (hQ _ (st1 ∅)) (h1 ∅)
  · rcases hQ with hQ | hQ | ⟨k, hQ⟩
    · have a1 := hQ _ st0
      have a2 := hQ _ (st1 {0})
      rw [n0] at a1; rw [n1] at a2
      apply h
      rcases lt_abs.1 a1 with a1 | a1 <;> rcases lt_abs.1 a2 with a2 | a2
      · exact iff_of_true a1 a2
      · linarith [hd'.1, hd'.2, hc1.1]
      · linarith [hd'.1, hd'.2, hc1.1]
      · exact iff_of_false (by linarith [hc1.1]) (by linarith [hc1.1])
    · have a1 := hQ _ st0
      have a2 := hQ _ (st1 {0})
      rw [n0] at a1; rw [n1] at a2
      exact h (iff_of_false (not_lt.2 ((le_abs_self _).trans a1.le)) (not_lt.2 ((le_abs_self _).trans a2.le)))
    · exact hSg k hQ
  · have g1 := g0_iff hs hM0 hg0 (hK _ st0).1 w0
    have g2 := g0_iff hs hM0 hg0 (hK _ (st1 {0})).1 w1
    rw [v0] at g1; rw [v1] at g2
    rcases hQ with ⟨-, q⟩ | ⟨-, q⟩ | ⟨k, hQ⟩
    · exact h (iff_of_true (g1.1 (q _ st0)) (g2.1 (q _ (st1 _))))
    · exact h (iff_of_false (fun h => absurd (g1.2 h) (not_lt.2 (q _ st0).le)) (fun h => absurd (g2.2 h) (not_lt.2 (q _ (st1 _)).le)))
    · exact hSg k hQ

theorem cc_end {M : ℕ} [NeZero (2*M)] (hM0 : 0 < M) : cc g (xc e M (-1)) = 1 := by
  refine if_pos fun K => ?_
  have hv : (-1 : ZMod (2*M)).val = 2*M-1 := by
    have h1 : (-1 : ZMod (2*M)) = ((2*M-1 : ℕ) : ZMod (2*M)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    rw [h1, ZMod.val_cast_of_lt (by omega)]
  have h2 : ¬ ‖gp (xc e M (-1) + ind K)‖ < 1 := by
    intro hc
    have h3 := (gp_le hM0 (xc e M (-1) + ind K) 0).trans_lt hc
    rw [ind_app] at h3
    have e0 : xc e M (-1) 0 = -1 := rfl
    rw [e0] at h3
    split_ifs at h3
    · rw [neg_add_cancel, ZMod.val_zero] at h3
      have h0 : (1:ℝ) ≤ M := by exact_mod_cast hM0
      have h4 := (abs_lt.1 h3).1
      rw [tt_even hM0, lt_div_iff₀ (by linarith)] at h4
      push_cast at h4; linarith
    · rw [hv] at h3
      have := tt_lt hM0 h3
      omega
  have h3 : Bg g (gp (xc e M (-1) + ind K)) = OnePoint.infty := if_neg h2
  rw [h3]; exact inf_Oou

open Classical in
theorem II_sum (hs : s = 1 ∨ s = -1) (hg0 : ∀ x, g x 0 = s * x 0) (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ)
    (hT : ∀ x y, (∀ κ, psi e x ∉ mt κ '' tb (e+1) 2) → T (cS _ x) (cS _ y) = bM (psi e x) (psi e y))
    {M : ℕ} [NeZero (2*M)] (hM0 : 0 < M)
    (hf : ∀ x : Vt (e+1) (2*M), ∃ S0, Qst g S0 ∧ ∀ w, adj x w → gp w ∈ S0) :
    II T (Oou e) (fun v : Vt (e+1) (2*M) => Bg g (gp v)) =
      (∑ a : ZMod (2*M), (cc g (xc e M (a-1)) - cc g (xc e M a)) * (if c1 e < s * tt (2*M) a.val then 1 else 0)) * kap (e+1) := by
  have h1 : II T (Oou e) (fun v : Vt (e+1) (2*M) => Bg g (gp v)) =
      ∑ x, cc g x * dv (fun a b => T (Bg g (gp a)) (Bg g (gp b))) x := rfl
  rw [h1, sum_dv]
  have h2 : ∀ j : Fin (e+3), ∀ x : Vt (e+1) (2*M), _ := fun j x =>
    face_term hs hM0 hg0 hg1 hT (hf x).choose_spec.1 (hf x).choose_spec.2 j
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => h2 j x]
  rw [Finset.sum_eq_single 0 (fun j _ hj => Finset.sum_eq_zero fun x _ => if_neg fun h => hj h.1) (by simp)]
  simp only [true_and]
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_bij' (fun x _ => x 0) (fun a _ => xc e M a) (fun _ _ => Finset.mem_univ _)
    (fun a _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => xc_s hM0 a i⟩) ?_ (fun a _ => rfl) ?_
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    funext k
    refine Fin.cases rfl (fun i => ?_) k
    refine ZMod.val_injective _ ?_
    have a1 := xc_s (e := e) hM0 (x 0) i
    have a2 := hx' i
    omega
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    have e1 : x = xc e M (x 0) := by
      funext k
      refine Fin.cases rfl (fun i => ?_) k
      refine ZMod.val_injective _ ?_
      have a1 := xc_s (e := e) hM0 (x 0) i
      have a2 := hx' i
      omega
    rw [← xc_sub, ← e1]

theorem II_count (hs : s = 1 ∨ s = -1) (hg : Continuous g) (hg0 : ∀ x, g x 0 = s * x 0) (hg1 : ∀ x (k : Fin (e+2)), g x k.succ = x k.succ)
    (hB : Continuous (Bg g))
    (hT : ∀ x y, (∀ κ, psi e x ∉ mt κ '' tb (e+1) 2) → T (cS _ x) (cS _ y) = bM (psi e x) (psi e y)) :
    ∃ P0 : ℕ, ∀ M ≥ P0, ∀ [NeZero (2*M)],
      (s = 1 → II T (Oou e) (fun v : Vt (e+1) (2*M) => Bg g (gp v)) = -kap (e+1)) ∧
      (s = -1 → II T (Oou e) (fun v : Vt (e+1) (2*M) => Bg g (gp v)) = kap (e+1)) := by
  classical
  obtain ⟨P1, hP1⟩ := fine_ex (d := e+1) (U := fun S : {S : Set (Fin (e+3) → T4) // Qst g S} => interior S.1) (fun _ => isOpen_interior)
    (fun θ => by
      obtain ⟨S, h1, h2⟩ := Q_cover hs hg hg0 hg1 hB θ
      exact ⟨⟨S, h1⟩, mem_interior_iff_mem_nhds.2 h2⟩)
  refine ⟨P1 + 5, fun M hM _ => ?_⟩
  have hM5 : 5 ≤ M := by omega
  have hM0 : 0 < M := by omega
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM0
  have hf : ∀ x : Vt (e+1) (2*M), ∃ S0, Qst g S0 ∧ ∀ w, adj x w → gp w ∈ S0 := by
    intro x
    obtain ⟨i, hi⟩ := hP1 (2*M) (by omega) x
    exact ⟨i.1, i.2, fun w hw => interior_subset (hi w hw)⟩
  have hsum := II_sum hs hg0 hg1 hT hM0 hf
  have hc1 := c1_bd (e := e)
  have t0 : tt (2*M) 0 ≤ -1 := by rw [tt_even hM0, div_le_iff₀ (by linarith)]; push_cast; linarith
  have tP : 1 ≤ tt (2*M) (2*M-1) := by
    rw [tt_even hM0, le_div_iff₀ (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
  have tm : ∀ i, tt (2*M) i < tt (2*M) (i+1) := by
    intro i; rw [tt_even hM0, tt_even hM0]
    refine (div_lt_div_iff_of_pos_right (by linarith)).2 ?_
    push_cast; linarith
  constructor
  · intro h1
    subst h1
    have := tel_up (fun a : ZMod (2*M) => cc g (xc e M a)) (fun i => c1 e < 1 * tt (2*M) i)
      (fun i h => by have := tm i; linarith) (by linarith) (by linarith) (cc_end hM0)
      (fun i hi a1 a2 => edge hs hg0 hM5 hf hi (fun h => a1 (h.2 a2)))
    rw [hsum]
    have h3 : (∑ a : ZMod (2*M), (cc g (xc e M (a-1)) - cc g (xc e M a)) * (if c1 e < 1 * tt (2*M) a.val then 1 else 0)) = -1 := by
      convert this
    rw [h3]; ring
  · intro h1
    subst h1
    have := tel_dn (fun a : ZMod (2*M) => cc g (xc e M a)) (fun i => c1 e < -1 * tt (2*M) i)
      (fun i h => by have := tm i; linarith) (by linarith) (by linarith) (cc_end hM0)
      (fun i hi a1 a2 => edge hs hg0 hM5 hf hi (fun h => a2 (h.1 a1)))
    rw [hsum]
    have h3 : (∑ a : ZMod (2*M), (cc g (xc e M (a-1)) - cc g (xc e M a)) * (if c1 e < -1 * tt (2*M) a.val then 1 else 0)) = 1 := by
      convert this
    rw [h3]; ring

end tot
end OMA.W

-- part 32
open Set Filter Topology

namespace OMA.W
open OMA.S_mo_428999 Wr

section final
variable (e : ℕ)

def Zpr (P : ℕ → Prm fam4 {0} (e+1)) : Set (Fin (e+3) → ℝ) := ⋃ κ, Ph (RR e) (e+1) '' (mt κ '' Zt P)

theorem Zpr_F {P : ℕ → Prm fam4 {0} (e+1)} {x : Fin (e+3) → ℝ} (hx : x ∈ Zpr e P) : Fq e x < 1/2 ∨ 3/2 < Fq e x := by
  obtain ⟨κ, w, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.1 hx
  have hz2 : z ∈ tb (e+1) 2 := tc12 (Zt_sub _ hz)
  have h1 := abs_lt.1 (mt_n1 κ hz2)
  have h2 := lvN_le κ
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
  have h3 : ‖(mt κ z).2‖ < RR e := by
    refine (norm_le_nr1 _).trans_lt ?_
    push_cast at h2; unfold RR; linarith
  have h4 : psi e (Ph (RR e) (e+1) (mt κ z)) = mt κ z := psi_Ph e h3
  by_contra hc
  push Not at hc
  refine mt_collar κ (z := psi e (Ph (RR e) (e+1) (mt κ z))) hc.1 hc.2 ?_
  rw [h4]; exact ⟨z, hz2, rfl⟩

theorem Zpr_CS : CS (Zpr e (PB (Nat.succ_pos e))) := by
  refine CS.iUnion fun κ => ?_
  rw [← image_comp]
  refine Zt_CS' (by norm_num) (contrB _) ((mt_opEmb κ).comp (Ph_opEmb (RR_pos e) (e+1)) fun z hz => ?_)
  have h1 := abs_lt.1 (mt_n1 κ hz)
  have h2 := lvN_le κ
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
  refine (norm_le_nr1 _).trans_lt ?_
  push_cast at h2; unfold RR; linarith

/-- the meridian loop -/
noncomputable def lo (x : T4) : Mo (e+1) := (fun _ => 0, (-(3/5 * Cc x), 3/5 * Ss x))
theorem lo_cont : Continuous (lo e) := by unfold lo; fun_prop [Cc, Ss]
theorem lo_nr (x : T4) : nr1 (lo e x).2 = 3/5 := by
  have := lp_nr1 (r := 3/5) (by norm_num) x
  unfold nr1 lp at this
  unfold nr1 lo
  simp only [abs_neg]; exact this
theorem lo_psi (x : T4) : psi e (Ph (RR e) (e+1) (lo e x)) = lo e x := by
  refine psi_Ph e ((norm_le_nr1 _).trans_lt ?_)
  rw [lo_nr]; have := RR_gt e; linarith
theorem lo_F (x : T4) : Fq e (Ph (RR e) (e+1) (lo e x)) = 3/5 := by
  have := congrArg (fun z : Mo (e+1) => nr1 z.2) (lo_psi e x)
  exact this.trans (lo_nr e x)

theorem lo_bM (x x' : T4) : bM (lo e x) (lo e x') = mer (io io1 (X0 (e+1))) (lp (3/5) x) (lp (3/5) x') := by
  rw [mer_io, bM, nM_eq, Finset.sum_eq_zero, add_zero, jz_zero]
  · congr 2
    unfold mz lo lp
    simp only
    have h1 := abs_Cc_le x'
    have h2 := abs_Ss_le x'
    have h1' := abs_le.1 h1
    have h3 : |3/5 * Ss x'| < 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/5)]; linarith
    by_cases hc : 3/5 * Cc x' < 0
    · rw [if_pos hc, if_pos ⟨⟨by linarith, by linarith⟩, h3⟩]
    · rw [if_neg hc, if_neg fun h => hc (by linarith [h.1.1])]
  · intro j _
    rw [jz_succ]
    have : (lo e x).1 j = (lo e x').1 j := rfl
    rw [this, sub_self]; simp

theorem X0_ne : io io1 (X0 (e+1)) ≠ (1 : Gr (e+1) (Xm (e+1))) := by
  intro h
  have h1 := congrArg (fun w => w.v (fun _ => 0) 0) h
  simp only [io_v, one_v] at h1
  simp [X0, f5] at h1

theorem partB : ∃ Z : Set (SphereModel (e+3)), IsWildCantor Z ∧ ¬ AmbientlyReversible Z := by
  classical
  set P := PB (d := e+1) (Nat.succ_pos e) with hP
  obtain ⟨A, hA, hAF, hrig⟩ := collar_ex e
  obtain ⟨T, hTL, hT⟩ := root_ex e P
  have hTL' : LS T (cS (e+3) '' Zpr e P)ᶜ := hTL
  have hcC : Continuous (cS (e+3)) := OnePoint.continuous_coe
  refine ⟨cS (e+3) '' (Zpr e P ∪ A), ?_, ?_⟩
  · refine wild_of (by omega) ((Zpr_CS e).union hA) (hTL'.mono (compl_subset_compl.2 (image_mono subset_union_left))) (X0_ne e)
      (r := 3/5) (by norm_num) (γ := fun x => cS (e+3) (Ph (RR e) (e+1) (lo e x))) (hcC.comp ((Ph_cont _ _).comp (lo_cont e))) ?_ ?_
    · intro x hx
      have hx' : Ph (RR e) (e+1) (lo e x) ∈ Zpr e P ∪ A := cS_inj.mem_set_image.1 hx
      have h1 := lo_F e x
      rcases hx' with h | h
      · rcases Zpr_F e h with h | h <;> rw [h1] at h <;> norm_num at h
      · have h2 : 3/4 < Fq e (Ph (RR e) (e+1) (lo e x)) := (hAF _ h).1
        rw [h1] at h2; norm_num at h2
    · intro x _
      refine Eventually.of_forall fun q => ?_
      show T (cS _ _) (cS _ _) = mer _ (lp _ _) (lp _ _)
      rw [hT, lo_psi, lo_psi, lo_bM]
      intro κ
      refine mt_collar κ ?_ ?_ <;> rw [lo_psi, lo_nr] <;> norm_num
  · rintro ⟨h, hhom, hfix⟩
    have hfixZ : ∀ s ∈ cS (e+3) '' Zpr e P, h s = s := fun s hs => hfix s (image_mono subset_union_left hs)
    have hCZ : cS (e+3) '' Coll e ⊆ (cS (e+3) '' Zpr e P)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hc
      have hx1 : 1/2 < Fq e x := hx.1
      have hx2 : Fq e x < 3/2 := hx.2
      rcases Zpr_F e (cS_inj.mem_set_image.1 hc) with h | h <;> linarith
    have hOio : ∀ s ∈ cS (e+3) '' Zpr e P, s ∈ Oin e ∨ s ∈ Oou e := by
      rintro _ ⟨x, hx, rfl⟩
      rcases Zpr_F e hx with h | h
      · exact Or.inl (mem_Oin.2 (by linarith))
      · exact Or.inr (mem_Oou.2 (by linarith))
    have hgood : ∀ s, ∃ C, IsOpen C ∧ s ∈ C ∧ Good T (Oin e) (Oou e) C := by
      intro s
      by_cases hs : s ∈ cS (e+3) '' Zpr e P
      · rcases hOio s hs with h | h
        · exact ⟨_, Oin_open, h, Or.inl Subset.rfl⟩
        · exact ⟨_, Oou_open, h, Or.inr (Or.inl Subset.rfl)⟩
      · obtain ⟨φ, hφ⟩ := hTL' s hs
        obtain ⟨D, h1, h2, h3⟩ := open_of_diag (Q := fun a b => T a b = (φ a)⁻¹ * φ b) hφ
        exact ⟨D, h1, h2, Or.inr (Or.inr ⟨φ, h3⟩)⟩
    -- the gauge
    have hCollo : IsOpen (Coll e) := (isOpen_lt continuous_const (Fq_cont (e := e))).inter (isOpen_lt (Fq_cont (e := e)) continuous_const)
    obtain ⟨g0, hg0⟩ := hrig h T
      (hTL'.pb (f := cS (e+3)) (fun y _ => hcC.continuousAt) fun y hy => hCZ ⟨y, hy, rfl⟩)
      (hTL'.pb (f := fun x => h (cS (e+3) x)) (fun y _ => (h.continuous.comp hcC).continuousAt) fun y hy hc => by
        have h1 := hfixZ _ hc
        have h2 := h.injective h1
        rw [h2] at hc
        exact hCZ ⟨y, hy, rfl⟩ hc)
      (fun x hx => hfix _ ⟨x, Or.inr hx, rfl⟩)
    have hg : LE (pb h T) (gau (fun s : SphereModel (e+3) => OnePoint.elim s 1 g0) T) (cS (e+3) '' Coll e) := by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (coe_opEmb (n := e+3)).map_diag (mem_univ x)
      show ∀ᶠ p in 𝓝 (cS (e+3) x, cS (e+3) x), _
      rw [← h1, eventually_map]
      exact hg0 x hx
    have hKc : IsCompact {x : Fin (e+3) → ℝ | 3/4 ≤ Fq e x ∧ Fq e x ≤ 5/4} := by
      have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
      refine (Fq_cpt (e := e) (r := 5/4) (by linarith)).of_isClosed_subset
        ((isClosed_le continuous_const Fq_cont).inter (isClosed_le Fq_cont continuous_const)) fun x hx => hx.2
    have hF : (Oin e ∪ Oou e)ᶜ ⊆ interior (cS (e+3) '' {x | 3/4 ≤ Fq e x ∧ Fq e x ≤ 5/4}) := by
      intro s hs
      have h1 : s ∉ Oin e := fun h => hs (Or.inl h)
      have h2 : s ∈ cS (e+3) '' {x | Fq e x ≤ 1} := by by_contra h; exact hs (Or.inr h)
      obtain ⟨x, hx, rfl⟩ := h2
      have hx' : Fq e x ≤ 1 := hx
      have h3 : 1 ≤ Fq e x := by by_contra h; exact h1 (mem_Oin.2 (not_le.1 h))
      refine mem_interior.2 ⟨cS (e+3) '' {x | 3/4 < Fq e x ∧ Fq e x < 5/4}, image_mono fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩, ?_,
        ⟨x, ⟨by linarith, by linarith⟩, rfl⟩⟩
      exact coe_opEmb.isOpen_image ((isOpen_lt continuous_const (Fq_cont (e := e))).inter (isOpen_lt (Fq_cont (e := e)) continuous_const)) (subset_univ _)
    have hβ : Continuous (bta (n := e+3)) := bta_cont
    have hCC : cS (e+3) '' {x | 3/4 ≤ Fq e x ∧ Fq e x ≤ 5/4} ⊆ cS (e+3) '' Coll e := by
      refine image_mono fun x hx => ?_
      have h1 : 3/4 ≤ Fq e x := hx.1
      have h2 : Fq e x ≤ 5/4 := hx.2
      exact ⟨show 1/2 < Fq e x by linarith, show Fq e x < 3/2 by linarith⟩
    obtain ⟨P1, hP1⟩ := II_rigid (d := e+1) Oin_open Oou_open Oio hTL' hOio h hfixZ (hKc.image hcC).isClosed hF
      hCC hCZ hg hβ
    obtain ⟨P2, hP2⟩ := II_hom (d := e+1) Oio hgood hhom hβ
    have hB1 : Bg (fun x : Fin (e+3) → ℝ => x) = bta := rfl
    have hrf : ∀ x : Fin (e+3) → ℝ, reflection (e+3) (cS (e+3) x) = cS (e+3) (rfx x) := by
      intro x
      rw [← refH_eq]; rfl
    have hB2 : Bg (rfx (n := e+2)) = fun θ => reflection (e+3) (bta θ) := by
      funext θ
      unfold Bg bta
      split_ifs
      · exact (hrf _).symm
      · rfl
    have hrc : Continuous (rfx (n := e+2)) := by
      have : (rfx (n := e+2)) = refH (e+3) := by funext x; exact (refH_eq _ x).symm
      rw [this]; exact (refH (e+3)).continuous
    obtain ⟨P3, hP3⟩ := II_count (e := e) (s := 1) (g := fun x => x) (T := T) (Or.inl rfl) continuous_id (fun x => (one_mul _).symm) (fun _ _ => rfl)
      (by rw [hB1]; exact hβ) hT
    obtain ⟨P4, hP4⟩ := II_count (e := e) (s := -1) (g := rfx) (T := T) (Or.inr rfl) hrc (fun x => (neg_one_mul _).symm) (fun _ _ => rfl)
      (by rw [hB2]; exact (reflection (e+3)).continuous.comp hβ) hT
    set M := P1 + P2 + P3 + P4 + 1 with hM
    haveI : NeZero (2*M) := ⟨by omega⟩
    have a1 := hP1 (2*M) (by omega)
    have a2 := hP2 (2*M) (by omega)
    have a3 := (hP3 M (by omega)).1 rfl
    have a4 := (hP4 M (by omega)).2 rfl
    rw [hB1] at a3
    rw [hB2] at a4
    have a5 := a1.symm.trans a2
    have a6 : -kap (e+1) = kap (e+1) := a3.symm.trans (a5.trans a4)
    have := kap_pos (d := e+1)
    linarith

end final

theorem all : ∀ n : ℕ, 3 ≤ n →
    (∃ Z : Set (SphereModel n), IsWildCantor Z ∧ AmbientlyReversible Z) ∧
    (∃ Z : Set (SphereModel n), IsWildCantor Z ∧ ¬ AmbientlyReversible Z) := by
  intro n hn
  refine ⟨partA hn, ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact partB e
end OMA.W

theorem OMA.solution : type_of% @OMA.S_mo_428999.main := OMA.W.all
