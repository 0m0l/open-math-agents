-- Credit: @dynamicwebpaige
import OMAReductions.R_wp_reduct_R1

/-!
# Proof of `H1` for `wp-reduct.R1`

Proves finiteness of the set of closed supergroups of `Aut(M)` in `Sym(ℕ)` for every structure `M`
satisfying the `H1` structural predicate:

1. **Finite-partition symmetric products and unary/nullary structures**:
   Proves the Closed Supergroup Finiteness Theorem for any finite coloring `c : ℕ → Fin r`: every
   closed subgroup `H ≤ Sym(ℕ)` containing `∏_t Sym(c⁻¹(t))` is uniquely determined by the pair
   `(E_H, {Φ(H, h) | h ∈ H})` where `E_H` is the swap-equivalence relation on `Fin r` and
   `Φ(H, h)` is the induced swap-class transition relation on `Fin r`, via the Block-Rigidity
   conjugation lemma and the Swap-Density lemma. All unary/nullary structures (`∀ i, ar i ≤ 1`)
   reduce immediately to a `2^m`-coloring.

2. **Infinite-class homogeneous equivalence relations `E_{∞, k}` and `E_{∞, ∞}`**:
   Proves uniformly over any `β` (`Fin k` or `ℕ`) that the wreath-product automorphism group
   `Aut(ℕ × β, fst-eq)` is a maximal closed subgroup of `Sym(ℕ × β)`, leaving at most two closed
   supergroups (`Aut` and `⊤`).

3. **Cameron's 1976 5-Reduct Classification Theorem for `(ℚ, <)`**:
   Proves that every closed subgroup `H ≤ Sym(ℚ)` containing `Aut(ℚ, <)` is one of exactly five
   groups: `AutOrd`, `AutBetw`, `AutCyc`, `AutSep`, or `⊤`. The proof constructs piecewise-linear
   order-automorphisms, studies the induced finite permutation groups `P H k ≤ Sym(Fin k)`,
   classifies `P H 3` and `P H 4`, and proves `P H k = ⊤ → P H (k + 1) = ⊤` for all `k ≥ 4` via
   transitivity, parity deletion, simplicity of `A_n`, centralizer cardinalities for `n ≠ 6`, and
   cycle-type lift exclusion for `n = 6`.
-/

namespace OMAProof.ThomasReduct

open OMA.S_wp_reduct
open Equiv Equiv.Perm Subgroup

/-! ### Section 0: Closed permutation groups, transport, and swap density -/

private def IsClosedPerm {α : Type*} (H : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ σ : Equiv.Perm α, (∀ A : Finset α, ∃ h ∈ H, ∀ a ∈ A, h a = σ a) → σ ∈ H

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' σ τ := by
    ext b
    simp [Equiv.permCongr_apply]

private lemma isClosedPerm_map_permCongr {α β : Type*} (e : α ≃ β)
    {H : Subgroup (Equiv.Perm α)} (hH : IsClosedPerm H) :
    IsClosedPerm (H.map (permCongrMulEquiv e).toMonoidHom) := by
  intro τ hτ
  let σ : Equiv.Perm α := e.symm.permCongr τ
  have hσ : σ ∈ H := by
    apply hH σ
    intro A
    obtain ⟨g, ⟨h, hh, rfl⟩, hg⟩ := hτ (A.map e.toEmbedding)
    refine ⟨h, hh, fun a ha => ?_⟩
    have h1 := hg (e a) (Finset.mem_map_of_mem e.toEmbedding ha)
    have h2 : e (h a) = τ (e a) := by
      simpa [permCongrMulEquiv, Equiv.permCongr_apply] using h1
    calc
      h a = e.symm (e (h a)) := (e.symm_apply_apply (h a)).symm
      _ = e.symm (τ (e a)) := congrArg e.symm h2
      _ = σ a := by simp [σ, Equiv.permCongr_apply]
  refine ⟨σ, hσ, ?_⟩
  ext b
  simp [permCongrMulEquiv, σ, Equiv.permCongr_apply]

private lemma finite_closed_supergroups_transport {α β : Type*} (e : α ≃ β)
    (P : Equiv.Perm β → Prop)
    (hfin : {K : Subgroup (Equiv.Perm β) | IsClosedPerm K ∧ ∀ τ, P τ → τ ∈ K}.Finite) :
    {H : Subgroup (Equiv.Perm α) | IsClosedPerm H ∧ ∀ σ, P (e.permCongr σ) → σ ∈ H}.Finite := by
  let f : Subgroup (Equiv.Perm α) → Subgroup (Equiv.Perm β) :=
    fun H => H.map (permCongrMulEquiv e).toMonoidHom
  have hinj : Function.Injective f := by
    intro H₁ H₂ hEq
    ext σ
    have hmem : permCongrMulEquiv e σ ∈ f H₁ ↔ permCongrMulEquiv e σ ∈ f H₂ := by rw [hEq]
    simpa [f, Subgroup.mem_map, (permCongrMulEquiv e).injective.eq_iff] using hmem
  refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
  rintro _ ⟨H, ⟨hclosed, hP⟩, rfl⟩
  refine ⟨isClosedPerm_map_permCongr e hclosed, fun τ hτ => ?_⟩
  have hback : e.permCongr (e.symm.permCongr τ) = τ := by
    ext b; simp [Equiv.permCongr_apply]
  refine ⟨e.symm.permCongr τ, hP _ (hback.symm ▸ hτ), ?_⟩
  exact hback

private lemma conj_swap {α : Type*} [DecidableEq α] (h : Equiv.Perm α) (x y : α) :
    h * Equiv.swap x y * h⁻¹ = Equiv.swap (h x) (h y) := by
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  by_cases h1 : z = h x
  · subst h1
    simp
  · by_cases h2 : z = h y
    · subst h2
      have hne : x ≠ y → h y ≠ h x := fun hxy => fun hEq => hxy (h.injective hEq).symm
      by_cases hxy : x = y
      · subst hxy; exact (h1 rfl).elim
      · simp [hne hxy]
    · have h1' : h.symm z ≠ x := fun hEq => h1 (by rw [← hEq, Equiv.apply_symm_apply])
      have h2' : h.symm z ≠ y := fun hEq => h2 (by rw [← hEq, Equiv.apply_symm_apply])
      simp only [Equiv.Perm.inv_def, if_neg h1', if_neg h2', if_neg h1, if_neg h2,
        Equiv.apply_symm_apply]

private lemma swap_mul_swap_mul_swap {α : Type*} [DecidableEq α] (x y z : α)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Equiv.swap x y * Equiv.swap y z * Equiv.swap x y = Equiv.swap x z := by
  ext w
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_trans {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)} {x y z : α}
    (h1 : Equiv.swap x y ∈ H) (h2 : Equiv.swap y z ∈ H) : Equiv.swap x z ∈ H := by
  by_cases hxy : x = y
  · subst hxy; exact h2
  · by_cases hyz : y = z
    · subst hyz; exact h1
    · by_cases hxz : x = z
      · subst hxz; rw [Equiv.swap_self]; exact H.one_mem
      · rw [← swap_mul_swap_mul_swap x y z hxy hyz hxz]
        exact H.mul_mem (H.mul_mem h1 h2) h1

private lemma mem_of_forall_swap_mem {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    (hclosed : IsClosedPerm H) (k : Equiv.Perm α) (hk : ∀ x, Equiv.swap (k x) x ∈ H) :
    k ∈ H := by
  apply hclosed k
  intro A
  suffices ∃ f ∈ H, (∀ x, Equiv.swap (f x) x ∈ H) ∧ (∀ x ∈ A, f x = k x) by
    rcases this with ⟨f, hf, _, hA⟩
    exact ⟨f, hf, hA⟩
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1, H.one_mem, fun x => ?_, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
    change Equiv.swap x x ∈ H
    rw [Equiv.swap_self]
    exact H.one_mem
  | @insert a s ha ih =>
    rcases ih with ⟨f, hfH, hfR, hfs⟩
    have hfk : Equiv.swap (f a) (k a) ∈ H := by
      have h1 : Equiv.swap (f a) a ∈ H := hfR a
      have h2 : Equiv.swap a (k a) ∈ H := by rw [Equiv.swap_comm]; exact hk a
      exact swap_trans h1 h2
    let τ : Equiv.Perm α := Equiv.swap (f a) (k a)
    refine ⟨τ * f, H.mul_mem hfk hfH, ?_, ?_⟩
    · intro x
      have hτu : ∀ u : α, Equiv.swap (τ u) u ∈ H := by
        intro u
        by_cases h1 : u = f a
        · subst h1; simpa [τ, Equiv.swap_comm] using hfk
        · by_cases h2 : u = k a
          · subst h2; simpa [τ] using hfk
          · have hτ : τ u = u := Equiv.swap_apply_of_ne_of_ne h1 h2
            rw [hτ, Equiv.swap_self]
            exact H.one_mem
      exact swap_trans (hτu (f x)) (hfR x)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp [τ]
      · have hxa : x ≠ a := fun hEq => ha (hEq ▸ hxs)
        have hfx1 : f x ≠ f a := fun hEq => hxa (f.injective hEq)
        have hfx2 : f x ≠ k a := by
          rw [hfs x hxs]
          exact fun hEq => hxa (k.injective hEq)
        change Equiv.swap (f a) (k a) (f x) = k x
        rw [Equiv.swap_apply_of_ne_of_ne hfx1 hfx2, hfs x hxs]

private lemma eq_top_of_forall_swap_mem {α : Type*} [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    (hclosed : IsClosedPerm H) (hsw : ∀ x y : α, Equiv.swap x y ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  exact mem_of_forall_swap_mem hclosed σ (fun x => hsw (σ x) x)

/-! ### Section 1: Finite-partition symmetric products and unary/nullary structures -/

private lemma finite_closed_supergroups_of_partition {r : ℕ} (c : ℕ → Fin r) :
    {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) →
      σ ∈ H}.Finite := by
  classical
  let S : Set (Subgroup (Equiv.Perm ℕ)) :=
    {H | IsClosed' H ∧ ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → σ ∈ H}
  let E : Subgroup (Equiv.Perm ℕ) → (Fin r → Fin r → Prop) :=
    fun H s t => ∃ x y : ℕ, c x = s ∧ c y = t ∧ Equiv.swap x y ∈ H
  let Φ : Subgroup (Equiv.Perm ℕ) → Equiv.Perm ℕ → (Fin r → Fin r → Prop) :=
    fun H h s t => ∃ x y : ℕ, c x = s ∧ c y = t ∧ Equiv.swap (h x) y ∈ H
  let inv : Subgroup (Equiv.Perm ℕ) → (Fin r → Fin r → Prop) × Set (Fin r → Fin r → Prop) :=
    fun H => (E H, { R | ∃ h ∈ H, Φ H h = R })
  have hswap_same : ∀ {H : Subgroup (Equiv.Perm ℕ)}, H ∈ S → ∀ x y : ℕ,
      c x = c y → Equiv.swap x y ∈ H := by
    intro H hH x y hxy
    apply hH.2
    intro z
    by_cases h1 : z = x
    · subst h1; simpa using hxy.symm
    · by_cases h2 : z = y
      · subst h2; simpa using hxy
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hswap_iff_E : ∀ {H : Subgroup (Equiv.Perm ℕ)}, H ∈ S → ∀ x y : ℕ,
      Equiv.swap x y ∈ H ↔ E H (c x) (c y) := by
    intro H hH x y
    constructor
    · intro hsw
      exact ⟨x, y, rfl, rfl, hsw⟩
    · rintro ⟨x', y', hx', hy', hsw⟩
      have h1 : Equiv.swap x x' ∈ H := hswap_same hH x x' hx'.symm
      have h2 : Equiv.swap y' y ∈ H := hswap_same hH y' y hy'
      exact swap_trans (swap_trans h1 hsw) h2
  have hle_of_inv_eq : ∀ {H₁ H₂ : Subgroup (Equiv.Perm ℕ)},
      H₁ ∈ S → H₂ ∈ S → inv H₁ = inv H₂ → H₁ ≤ H₂ := by
    intro H₁ H₂ hH₁ hH₂ hinv h hh₁
    have hE : E H₁ = E H₂ := congrArg Prod.fst hinv
    have hΦset : { R | ∃ g ∈ H₁, Φ H₁ g = R } = { R | ∃ g ∈ H₂, Φ H₂ g = R } :=
      congrArg Prod.snd hinv
    have hmem : Φ H₁ h ∈ { R | ∃ g ∈ H₂, Φ H₂ g = R } := by
      rw [← hΦset]
      exact ⟨h, hh₁, rfl⟩
    rcases hmem with ⟨g, hg₂, hgΦ⟩
    let k : Equiv.Perm ℕ := g⁻¹ * h
    have hk₂ : k ∈ H₂ := by
      apply mem_of_forall_swap_mem hH₂.1 k
      intro x
      have hΦ1 : Φ H₁ h (c x) (c (h x)) :=
        ⟨x, h x, rfl, rfl, by rw [Equiv.swap_self]; exact H₁.one_mem⟩
      have hΦ2 : Φ H₂ g (c x) (c (h x)) := by
        have hEq : Φ H₂ g (c x) (c (h x)) = Φ H₁ h (c x) (c (h x)) := by rw [hgΦ]
        exact hEq.mpr hΦ1
      rcases hΦ2 with ⟨x', y', hx', hy', hsw⟩
      have h1 : Equiv.swap x x' ∈ H₂ := hswap_same hH₂ x x' hx'.symm
      have h1g : Equiv.swap (g x) (g x') ∈ H₂ := by
        rw [← conj_swap g x x']
        exact H₂.mul_mem (H₂.mul_mem hg₂ h1) (H₂.inv_mem hg₂)
      have h3 : Equiv.swap y' (h x) ∈ H₂ := hswap_same hH₂ y' (h x) hy'
      have hgh : Equiv.swap (g x) (h x) ∈ H₂ := swap_trans (swap_trans h1g hsw) h3
      have hxk : Equiv.swap x (k x) ∈ H₂ := by
        have hconj := H₂.mul_mem (H₂.mul_mem (H₂.inv_mem hg₂) hgh) (H₂.inv_mem (H₂.inv_mem hg₂))
        rw [conj_swap g⁻¹ (g x) (h x)] at hconj
        simpa [k] using hconj
      rw [Equiv.swap_comm]
      exact hxk
    have hEq : h = g * k := by simp [k]
    rw [hEq]
    exact H₂.mul_mem hg₂ hk₂
  have hinj : Set.InjOn inv S := by
    intro H₁ hH₁ H₂ hH₂ hinv
    exact le_antisymm (hle_of_inv_eq hH₁ hH₂ hinv) (hle_of_inv_eq hH₂ hH₁ hinv.symm)
  exact Set.Finite.of_finite_image (Set.toFinite (inv '' S)) hinj

private lemma unary_implies_partition {m : ℕ} {ar : Fin m → ℕ} {M : Str m ar ℕ}
    (har : ∀ i : Fin m, ar i ≤ 1) :
    ∃ (r : ℕ) (c : ℕ → Fin r), ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → IsAut M σ := by
  classical
  let e : (Fin m → Bool) ≃ Fin (Fintype.card (Fin m → Bool)) := Fintype.equivFin (Fin m → Bool)
  refine ⟨Fintype.card (Fin m → Bool),
    fun x => e (fun i => decide ((fun _ : Fin (ar i) => x) ∈ M i)), ?_⟩
  intro σ hσ
  refine ⟨σ.injective, ?_⟩
  intro i t
  have hi : ar i = 0 ∨ ar i = 1 := by have := har i; omega
  rcases hi with h0 | h1
  · have ht : σ ∘ t = t := by
      funext j
      exact absurd j.isLt (by omega)
    rw [ht]
  · let j₀ : Fin (ar i) := ⟨0, by omega⟩
    have ht : t = fun _ => t j₀ := by
      funext j
      congr 1
      ext
      have hj : j.val < ar i := j.isLt
      omega
    have hσt : σ ∘ t = fun _ => σ (t j₀) := by
      funext j
      simp only [Function.comp_apply]
      rw [ht]
    have hc := e.injective (hσ (t j₀))
    have hci := congrFun hc i
    simp only [decide_eq_decide] at hci
    rw [hσt, ht]
    exact hci.symm

/-! ### Section 2: Infinite-class homogeneous equivalence relations `E_{∞, k}` and `E_{∞, ∞}` -/

private def permTwo {α : Type*} [DecidableEq α] (x y a b : α) : Equiv.Perm α :=
  Equiv.swap (Equiv.swap x a y) b * Equiv.swap x a

private lemma permTwo_left {α : Type*} [DecidableEq α] {x y a b : α}
    (hxy : x ≠ y) (hab : a ≠ b) : permTwo x y a b x = a := by
  simp only [permTwo, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
  have h1 : a ≠ Equiv.swap x a y := by
    intro hEq
    have h2 : Equiv.swap x a x = Equiv.swap x a y := by simpa using hEq
    exact hxy ((Equiv.swap x a).injective h2)
  exact Equiv.swap_apply_of_ne_of_ne h1 hab

private lemma permTwo_right {α : Type*} [DecidableEq α] (x y a b : α) :
    permTwo x y a b y = b := by
  simp [permTwo]

private lemma finite_closed_supergroups_of_equivRel {β : Type} [DecidableEq β]
    (e : ℕ ≃ ℕ × β) :
    {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧
      ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
        σ ∈ H}.Finite := by
  let P : Equiv.Perm (ℕ × β) → Prop := fun τ => ∀ x y, x.1 = y.1 ↔ (τ x).1 = (τ y).1
  suffices hfin : {K : Subgroup (Equiv.Perm (ℕ × β)) | IsClosedPerm K ∧ ∀ τ, P τ → τ ∈ K}.Finite by
    have htrans := finite_closed_supergroups_transport e P hfin
    refine htrans.subset ?_
    rintro H ⟨hclosed, hAut⟩
    refine ⟨hclosed, fun σ hP => hAut σ fun x y => ?_⟩
    simpa [P, Equiv.permCongr_apply] using hP (e x) (e y)
  let G : Subgroup (Equiv.Perm (ℕ × β)) :=
    { carrier := {τ | P τ}
      one_mem' := fun _ _ => Iff.rfl
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ x y => (h₂ x y).trans (h₁ (τ₂ x) (τ₂ y))
      inv_mem' := fun {τ} h x y => by
        have h' := h (τ⁻¹ x) (τ⁻¹ y)
        simpa using h'.symm }
  have hswap_same : ∀ x y : ℕ × β, x.1 = y.1 → Equiv.swap x y ∈ G := by
    intro x y hxy u v
    have hfst : ∀ z : ℕ × β, (Equiv.swap x y z).1 = z.1 := by
      intro z
      by_cases h1 : z = x
      · subst h1; simpa using hxy.symm
      · by_cases h2 : z = y
        · subst h2; simpa using hxy
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hfst u, hfst v]
  have hsub : {K : Subgroup (Equiv.Perm (ℕ × β)) | IsClosedPerm K ∧ ∀ τ, P τ → τ ∈ K} ⊆
      ({G, ⊤} : Set (Subgroup (Equiv.Perm (ℕ × β)))) := by
    rintro K ⟨hclosed, hG⟩
    have hGK : G ≤ K := fun τ hτ => hG τ hτ
    by_cases hKG : K ≤ G
    · exact Or.inl (le_antisymm hKG hGK)
    · right
      have hex : ∃ f ∈ K, ∃ x y : ℕ × β, x.1 = y.1 ∧ (f x).1 ≠ (f y).1 := by
        obtain ⟨h, hhK, hhG⟩ := SetLike.not_le_iff_exists.mp hKG
        have hnot : ¬ ∀ x y : ℕ × β, x.1 = y.1 ↔ (h x).1 = (h y).1 := hhG
        push Not at hnot
        rcases hnot with ⟨x, y, ⟨hxy, hne⟩ | ⟨hne, hxy⟩⟩
        · exact ⟨h, hhK, x, y, hxy, hne⟩
        · refine ⟨h⁻¹, K.inv_mem hhK, h x, h y, hxy, ?_⟩
          simpa using hne
      rcases hex with ⟨f, hfK, x, y, hxy, hfxy⟩
      let u := f x
      let v := f y
      have huv_sw : Equiv.swap u v ∈ K := by
        rw [← conj_swap f x y]
        exact K.mul_mem (K.mul_mem hfK (hGK (hswap_same x y hxy))) (K.inv_mem hfK)
      apply eq_top_of_forall_swap_mem hclosed
      intro a b
      by_cases hab : a.1 = b.1
      · exact hGK (hswap_same a b hab)
      · let π : Equiv.Perm ℕ := permTwo u.1 v.1 a.1 b.1
        let g₁ : Equiv.Perm (ℕ × β) := Equiv.prodCongr π (Equiv.refl β)
        let g₂ : Equiv.Perm (ℕ × β) := Equiv.swap (a.1, u.2) a
        let g₃ : Equiv.Perm (ℕ × β) := Equiv.swap (b.1, v.2) b
        have hg₁ : g₁ ∈ G := by
          intro p q
          simp [g₁, π.injective.eq_iff]
        have hg₂ : g₂ ∈ G := hswap_same (a.1, u.2) a rfl
        have hg₃ : g₃ ∈ G := hswap_same (b.1, v.2) b rfl
        let g : Equiv.Perm (ℕ × β) := g₃ * g₂ * g₁
        have hgK : g ∈ K := hGK (G.mul_mem (G.mul_mem hg₃ hg₂) hg₁)
        have hgu : g u = a := by
          have h1 : g₁ u = (a.1, u.2) := by
            ext
            · simpa [g₁, π] using permTwo_left hfxy hab
            · simp [g₁]
          have h2 : g₂ (a.1, u.2) = a := Equiv.swap_apply_left _ _
          have h3 : g₃ a = a := by
            apply Equiv.swap_apply_of_ne_of_ne
            · intro hEq; have h := congrArg Prod.fst hEq; exact hab h
            · intro hEq; have h := congrArg Prod.fst hEq; exact hab h
          simp [g, h1, h2, h3]
        have hgv : g v = b := by
          have h1 : g₁ v = (b.1, v.2) := by
            ext
            · simpa [g₁, π] using permTwo_right u.1 v.1 a.1 b.1
            · simp [g₁]
          have h2 : g₂ (b.1, v.2) = (b.1, v.2) := by
            apply Equiv.swap_apply_of_ne_of_ne
            · intro hEq; have h := congrArg Prod.fst hEq; exact hab h.symm
            · intro hEq; have h := congrArg Prod.fst hEq; exact hab h.symm
          have h3 : g₃ (b.1, v.2) = b := Equiv.swap_apply_left _ _
          simp [g, h1, h2, h3]
        have hconj := K.mul_mem (K.mul_mem hgK huv_sw) (K.inv_mem hgK)
        rw [conj_swap g u v, hgu, hgv] at hconj
        exact hconj
  exact (Set.toFinite ({G, ⊤} : Set (Subgroup (Equiv.Perm (ℕ × β))))).subset hsub

/-! ### Section 3: Cameron's 1976 5-Reduct Classification Theorem for `(ℚ, <)` -/

private def Cyc (x y z : ℚ) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

private lemma cyc_of_lt {x y z : ℚ} (h1 : x < y) (h2 : y < z) : Cyc x y z :=
  Or.inl ⟨h1, h2⟩

private lemma cyc_rotate {x y z : ℚ} (h : Cyc x y z) : Cyc y z x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma cyc_not_rev {x y z : ℚ} (h : Cyc x y z) : ¬ Cyc z y x := by
  intro h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> linarith

private lemma cyc_ne {x y z : ℚ} (h : Cyc x y z) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma cyc_or_rev {x y z : ℚ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Cyc x y z ∨ Cyc z y x := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · linarith
  · exact Or.inr (Or.inr (Or.inr ⟨h3, h2⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨h3, h1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨h2, h3⟩))
  · linarith
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

private lemma cyc_strictMono {σ : ℚ → ℚ} (hσ : StrictMono σ) {x y z : ℚ} (h : Cyc x y z) :
    Cyc (σ x) (σ y) (σ z) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hσ h1, hσ h2⟩
  · exact Or.inr (Or.inl ⟨hσ h1, hσ h2⟩)
  · exact Or.inr (Or.inr ⟨hσ h1, hσ h2⟩)

private lemma cyc_strictAnti {σ : ℚ → ℚ} (hσ : StrictAnti σ) {x y z : ℚ} (h : Cyc x y z) :
    Cyc (σ z) (σ y) (σ x) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hσ h2, hσ h1⟩
  · exact Or.inr (Or.inr ⟨hσ h2, hσ h1⟩)
  · exact Or.inr (Or.inl ⟨hσ h2, hσ h1⟩)

private lemma strictMono_inv {σ : Equiv.Perm ℚ} (hσ : StrictMono σ) : StrictMono ⇑(σ⁻¹) := by
  intro x y hxy
  by_contra hle
  push Not at hle
  have h1 : σ (σ⁻¹ y) ≤ σ (σ⁻¹ x) := hσ.monotone hle
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
  linarith

private lemma strictAnti_inv {σ : Equiv.Perm ℚ} (hσ : StrictAnti σ) : StrictAnti ⇑(σ⁻¹) := by
  intro x y hxy
  by_contra hle
  push Not at hle
  have h1 : σ (σ⁻¹ y) ≤ σ (σ⁻¹ x) := hσ.antitone hle
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
  linarith

private def AutOrd : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | StrictMono σ}
  one_mem' := strictMono_id
  mul_mem' := fun h1 h2 => h1.comp h2
  inv_mem' := fun h => strictMono_inv h

private lemma mem_AutOrd_iff {σ : Equiv.Perm ℚ} :
    σ ∈ AutOrd ↔ ∀ x y : ℚ, x < y ↔ σ x < σ y := by
  constructor
  · intro h x y
    exact ⟨fun hxy => h hxy, fun hxy => by
      by_contra hle
      push Not at hle
      have := h.monotone hle
      linarith⟩
  · intro h x y hxy
    exact (h x y).mp hxy

private def AutBetw : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | StrictMono σ ∨ StrictAnti σ}
  one_mem' := Or.inl strictMono_id
  mul_mem' := by
    rintro σ₁ σ₂ (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.comp h2)
    · exact Or.inr (h1.comp_strictAnti h2)
    · exact Or.inr (h1.comp_strictMono h2)
    · exact Or.inl (h1.comp h2)
  inv_mem' := by
    rintro σ (h | h)
    · exact Or.inl (strictMono_inv h)
    · exact Or.inr (strictAnti_inv h)

private lemma cyc_pres_inv {σ : Equiv.Perm ℚ}
    (hσ : ∀ x y z : ℚ, Cyc x y z → Cyc (σ x) (σ y) (σ z)) :
    ∀ x y z : ℚ, Cyc x y z → Cyc (σ⁻¹ x) (σ⁻¹ y) (σ⁻¹ z) := by
  intro x y z hxyz
  obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hxyz
  have h1 : σ⁻¹ x ≠ σ⁻¹ y := fun h => hxy (σ⁻¹.injective h)
  have h2 : σ⁻¹ y ≠ σ⁻¹ z := fun h => hyz (σ⁻¹.injective h)
  have h3 : σ⁻¹ x ≠ σ⁻¹ z := fun h => hxz (σ⁻¹.injective h)
  rcases cyc_or_rev h1 h2 h3 with hc | hc
  · exact hc
  · have hbad := hσ _ _ _ hc
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hbad
    exact (cyc_not_rev hxyz hbad).elim

private lemma cyc_rev_inv {σ : Equiv.Perm ℚ}
    (hσ : ∀ x y z : ℚ, Cyc x y z → Cyc (σ z) (σ y) (σ x)) :
    ∀ x y z : ℚ, Cyc x y z → Cyc (σ⁻¹ z) (σ⁻¹ y) (σ⁻¹ x) := by
  intro x y z hxyz
  obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hxyz
  have h1 : σ⁻¹ x ≠ σ⁻¹ y := fun h => hxy (σ⁻¹.injective h)
  have h2 : σ⁻¹ y ≠ σ⁻¹ z := fun h => hyz (σ⁻¹.injective h)
  have h3 : σ⁻¹ x ≠ σ⁻¹ z := fun h => hxz (σ⁻¹.injective h)
  rcases cyc_or_rev h1 h2 h3 with hc | hc
  · have hbad := hσ _ _ _ hc
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hbad
    exact (cyc_not_rev hxyz hbad).elim
  · exact hc

private def AutCyc : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | ∀ x y z : ℚ, Cyc x y z → Cyc (σ x) (σ y) (σ z)}
  one_mem' := fun _ _ _ h => h
  mul_mem' := fun h1 h2 x y z h => h1 _ _ _ (h2 x y z h)
  inv_mem' := fun h => cyc_pres_inv h

private def AutSep : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | (∀ x y z : ℚ, Cyc x y z → Cyc (σ x) (σ y) (σ z)) ∨
    (∀ x y z : ℚ, Cyc x y z → Cyc (σ z) (σ y) (σ x))}
  one_mem' := Or.inl (fun _ _ _ h => h)
  mul_mem' := by
    rintro σ₁ σ₂ (h1 | h1) (h2 | h2)
    · exact Or.inl (fun x y z h => h1 _ _ _ (h2 x y z h))
    · exact Or.inr (fun x y z h => h1 _ _ _ (h2 x y z h))
    · exact Or.inr (fun x y z h => h1 _ _ _ (h2 x y z h))
    · exact Or.inl (fun x y z h => h1 _ _ _ (h2 x y z h))
  inv_mem' := by
    rintro σ (h | h)
    · exact Or.inl (cyc_pres_inv h)
    · exact Or.inr (cyc_rev_inv h)

/-! #### Piecewise-linear extension in `AutOrd` -/

private def stretchAbove (p u v : ℚ) (hu : p < u) (hv : p < v) : Equiv.Perm ℚ where
  toFun x := if x ≤ p then x else p + (v - p) / (u - p) * (x - p)
  invFun y := if y ≤ p then y else p + (u - p) / (v - p) * (y - p)
  left_inv x := by
    have hu0 : u - p ≠ 0 := by linarith
    have hv0 : v - p ≠ 0 := by linarith
    by_cases hx : x ≤ p
    · simp [hx]
    · push Not at hx
      have hpos : 0 < (v - p) / (u - p) * (x - p) := by positivity
      have hgt : ¬ p + (v - p) / (u - p) * (x - p) ≤ p := by linarith
      simp only [if_neg (not_le.mpr hx), if_neg hgt]
      field_simp [hu0, hv0]
      ring
  right_inv y := by
    have hu0 : u - p ≠ 0 := by linarith
    have hv0 : v - p ≠ 0 := by linarith
    by_cases hy : y ≤ p
    · simp [hy]
    · push Not at hy
      have hpos : 0 < (u - p) / (v - p) * (y - p) := by positivity
      have hgt : ¬ p + (u - p) / (v - p) * (y - p) ≤ p := by linarith
      simp only [if_neg (not_le.mpr hy), if_neg hgt]
      field_simp [hu0, hv0]
      ring

private lemma stretchAbove_mem_AutOrd (p u v : ℚ) (hu : p < u) (hv : p < v) :
    stretchAbove p u v hu hv ∈ AutOrd := by
  intro x y hxy
  have hc : 0 < (v - p) / (u - p) := div_pos (sub_pos.mpr hv) (sub_pos.mpr hu)
  simp only [stretchAbove, Equiv.coe_fn_mk]
  by_cases hx : x ≤ p <;> by_cases hy : y ≤ p
  · simp [hx, hy, hxy]
  · push Not at hy
    simp only [if_pos hx, if_neg (not_le.mpr hy)]
    have : 0 < (v - p) / (u - p) * (y - p) := mul_pos hc (sub_pos.mpr hy)
    linarith
  · linarith
  · push Not at hx hy
    simp only [if_neg (not_le.mpr hx), if_neg (not_le.mpr hy)]
    have : (v - p) / (u - p) * (x - p) < (v - p) / (u - p) * (y - p) :=
      mul_lt_mul_of_pos_left (by linarith) hc
    linarith

private lemma stretchAbove_of_le (p u v : ℚ) (hu : p < u) (hv : p < v) {x : ℚ} (hx : x ≤ p) :
    stretchAbove p u v hu hv x = x := by
  simp [stretchAbove, hx]

private lemma stretchAbove_apply_self (p u v : ℚ) (hu : p < u) (hv : p < v) :
    stretchAbove p u v hu hv u = v := by
  have hu0 : u - p ≠ 0 := by linarith
  simp only [stretchAbove, Equiv.coe_fn_mk, if_neg (not_le.mpr hu)]
  field_simp [hu0]
  ring

private lemma exists_autOrd_agree :
    ∀ {n : ℕ} (a b : Fin n → ℚ), StrictMono a → StrictMono b →
      ∃ α ∈ AutOrd, ∀ i : Fin n, α (a i) = b i
  | 0, _, _, _, _ => ⟨1, AutOrd.one_mem, fun i => Fin.elim0 i⟩
  | 1, a, b, _, _ =>
    ⟨Equiv.addRight (b 0 - a 0),
      fun _ _ hxy => by simpa using add_lt_add_right hxy (b 0 - a 0),
      fun i => by
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simp⟩
  | n + 2, a, b, ha, hb => by
    obtain ⟨α₁, hα₁, hagree⟩ := exists_autOrd_agree
      (fun i : Fin (n + 1) => a i.castSucc)
      (fun i : Fin (n + 1) => b i.castSucc)
      (fun i j hij => ha (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun i j hij => hb (Fin.castSucc_lt_castSucc_iff.mpr hij))
    let last0 : Fin (n + 1) := Fin.last n
    let p : ℚ := b last0.castSucc
    let u : ℚ := α₁ (a (Fin.last (n + 1)))
    let v : ℚ := b (Fin.last (n + 1))
    have hlt_idx : last0.castSucc < Fin.last (n + 1) := by
      simp [Fin.lt_def, last0]
    have hu : p < u := by
      have : α₁ (a last0.castSucc) < α₁ (a (Fin.last (n + 1))) := hα₁ (ha hlt_idx)
      rwa [hagree last0] at this
    have hv : p < v := hb hlt_idx
    let τ := stretchAbove p u v hu hv
    refine ⟨τ * α₁, AutOrd.mul_mem (stretchAbove_mem_AutOrd p u v hu hv) hα₁, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [τ, u, v] using stretchAbove_apply_self p u v hu hv
    · intro j
      have hle : b j.castSucc ≤ p := hb.monotone (by simp [Fin.le_def, last0]; omega)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hagree j]
      exact stretchAbove_of_le p u v hu hv hle

private lemma exists_autOrd_agree_finset (A : Finset ℚ) (f : ℚ → ℚ)
    (hf : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y) :
    ∃ α ∈ AutOrd, ∀ x ∈ A, α x = f x := by
  let e : Fin A.card ↪o ℚ := A.orderEmbOfFin rfl
  have ha : StrictMono e := e.strictMono
  have hb : StrictMono (fun i => f (e i)) := by
    intro i j hij
    exact hf (e i) (Finset.orderEmbOfFin_mem A rfl i) (e j) (Finset.orderEmbOfFin_mem A rfl j)
      (ha hij)
  obtain ⟨α, hα, hagree⟩ := exists_autOrd_agree e (fun i => f (e i)) ha hb
  refine ⟨α, hα, fun x hx => ?_⟩
  have hmem : x ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin A rfl]
    exact hx
  rcases hmem with ⟨i, rfl⟩
  exact hagree i

/-! #### Lattice of closed subgroups between `AutOrd` and `AutSep` -/

private lemma autCyc_le_of_mem_diff {H : Subgroup (Equiv.Perm ℚ)}
    (hclosed : IsClosedPerm H) (hOrd : AutOrd ≤ H)
    {h : Equiv.Perm ℚ} (hhH : h ∈ H) (hhCyc : h ∈ AutCyc) (hhNotOrd : h ∉ AutOrd) :
    AutCyc ≤ H := by
  have hab : ∃ a b : ℚ, a < b ∧ h b < h a := by
    by_contra hno
    push Not at hno
    apply hhNotOrd
    intro x y hxy
    have hle := hno x y hxy
    exact lt_of_le_of_ne hle (fun hEq => (ne_of_lt hxy) (h.injective hEq))
  rcases hab with ⟨a, b, hab_lt, hba_lt⟩
  have h_gt : ∀ x y : ℚ, x ≤ a → b ≤ y → h y < h x := by
    intro x y hx hy
    rcases hx.eq_or_lt with hxa | hxlt <;> rcases hy.eq_or_lt with hby | hylt
    · rw [hxa, ← hby]; exact hba_lt
    · rw [hxa]
      have hc := hhCyc a b y (cyc_of_lt hab_lt hylt)
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    · rw [← hby]
      have hc := hhCyc x a b (cyc_of_lt hxlt hab_lt)
      rcases hc with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    · have hx1 : h b < h x := by
        have hc := hhCyc x a b (cyc_of_lt hxlt hab_lt)
        rcases hc with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hy1 : h b < h y := by
        have hc := hhCyc a b y (cyc_of_lt hab_lt hylt)
        rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      have hc := hhCyc x b y (cyc_of_lt (lt_trans hxlt hab_lt) hylt)
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have h_incL : ∀ x₁ x₂ : ℚ, x₁ < x₂ → x₂ ≤ a → h x₁ < h x₂ := by
    intro x₁ x₂ h12 h2a
    have hbx1 : h b < h x₁ := h_gt x₁ b (le_trans h12.le h2a) le_rfl
    have hbx2 : h b < h x₂ := h_gt x₂ b h2a le_rfl
    have hc := hhCyc x₁ x₂ b (cyc_of_lt h12 (lt_of_le_of_lt h2a hab_lt))
    rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have h_incR : ∀ y₁ y₂ : ℚ, b ≤ y₁ → y₁ < y₂ → h y₁ < h y₂ := by
    intro y₁ y₂ hby1 h12
    have hy1a : h y₁ < h a := h_gt a y₁ le_rfl hby1
    have hy2a : h y₂ < h a := h_gt a y₂ le_rfl (le_trans hby1 h12.le)
    have hc := hhCyc a y₁ y₂ (cyc_of_lt (lt_of_lt_of_le hab_lt hby1) h12)
    rcases hc with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  intro σ hσCyc
  apply hclosed σ
  intro A
  by_cases hAne : A.Nonempty
  · let B := A.image σ
    have hBne : B.Nonempty := hAne.image σ
    let y₀ := B.min' hBne
    obtain ⟨x₀, hx₀A, hx₀eq⟩ := Finset.mem_image.mp (Finset.min'_mem B hBne)
    have hmin : ∀ x ∈ A, x ≠ x₀ → σ x₀ < σ x := by
      intro x hx hne
      have hle : σ x₀ ≤ σ x := by
        rw [hx₀eq]
        exact Finset.min'_le B (σ x) (Finset.mem_image_of_mem σ hx)
      exact lt_of_le_of_ne hle (fun hEq => hne (σ.injective hEq).symm)
    have hσ_ord : ∀ x ∈ A, ∀ y ∈ A, x < y →
        ((x < x₀ ∧ y < x₀) ∨ (x₀ ≤ x ∧ x₀ ≤ y) → σ x < σ y) ∧
        (x < x₀ ∧ x₀ ≤ y → σ y < σ x) := by
      intro x hx y hy hxy
      constructor
      · rintro (⟨hx0, hy0⟩ | ⟨hx0, hy0⟩)
        · have hc := hσCyc x y x₀ (cyc_of_lt hxy hy0)
          have h1 := hmin x hx (ne_of_lt hx0)
          have h2 := hmin y hy (ne_of_lt hy0)
          rcases hc with ⟨g1, _⟩ | ⟨g1, _⟩ | ⟨_, g2⟩ <;> linarith
        · rcases hx0.eq_or_lt with rfl | hx0lt
          · exact hmin y hy (ne_of_gt hxy)
          · have hc := hσCyc x₀ x y (cyc_of_lt hx0lt hxy)
            have h1 := hmin x hx (ne_of_gt hx0lt)
            have h2 := hmin y hy (ne_of_gt (lt_trans hx0lt hxy))
            rcases hc with ⟨_, g2⟩ | ⟨g1, _⟩ | ⟨_, g2⟩ <;> linarith
      · rintro ⟨hx0, hy0⟩
        rcases hy0.eq_or_lt with rfl | hy0lt
        · exact hmin x hx (ne_of_lt hx0)
        · have hc := hσCyc x x₀ y (cyc_of_lt hx0 hy0lt)
          have h1 := hmin x hx (ne_of_lt hx0)
          have h2 := hmin y hy (ne_of_gt hy0lt)
          rcases hc with ⟨g1, _⟩ | ⟨_, g2⟩ | ⟨_, g2⟩ <;> linarith
    by_cases hL : ∃ x ∈ A, x < x₀
    · let t : ℚ → ℚ := fun x =>
        if x < x₀ then a - (x₀ - x) else b + (x - x₀)
      have ht_mono : ∀ x ∈ A, ∀ y ∈ A, x < y → t x < t y := by
        intro x _ y _ hxy
        simp only [t]
        by_cases hx : x < x₀ <;> by_cases hy : y < x₀
        · simp only [if_pos hx, if_pos hy]; linarith
        · simp only [if_pos hx, if_neg hy]; linarith
        · linarith
        · simp only [if_neg hx, if_neg hy]; linarith
      obtain ⟨α₁, hα₁, hα₁_eq⟩ := exists_autOrd_agree_finset A t ht_mono
      have hcomp_ord : ∀ x ∈ A, ∀ y ∈ A, σ x < σ y ↔ h (α₁ x) < h (α₁ y) := by
        intro x hx y hy
        have hdir : ∀ u ∈ A, ∀ v ∈ A, σ u < σ v → h (α₁ u) < h (α₁ v) := by
          intro u hu v hv huv
          have hne : u ≠ v := fun hEq => (ne_of_lt huv) (congrArg σ hEq)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · by_cases hu0 : u < x₀ <;> by_cases hv0 : v < x₀
            · rw [hα₁_eq u hu, hα₁_eq v hv]
              apply h_incL (t u) (t v) (ht_mono u hu v hv hlt)
              simp only [t, if_pos hv0]; linarith
            · push Not at hv0
              have hbad := (hσ_ord u hu v hv hlt).2 ⟨hu0, hv0⟩
              linarith
            · linarith
            · push Not at hu0 hv0
              rw [hα₁_eq u hu, hα₁_eq v hv]
              apply h_incR (t u) (t v) (by simp only [t, if_neg (not_lt.mpr hu0)]; linarith)
                (ht_mono u hu v hv hlt)
          · by_cases hu0 : u < x₀ <;> by_cases hv0 : v < x₀
            · have hbad := (hσ_ord v hv u hu hgt).1 (Or.inl ⟨hv0, hu0⟩)
              linarith
            · linarith
            · push Not at hu0
              rw [hα₁_eq u hu, hα₁_eq v hv]
              exact h_gt (t v) (t u) (by simp only [t, if_pos hv0]; linarith)
                (by simp only [t, if_neg (not_lt.mpr hu0)]; linarith)
            · push Not at hu0 hv0
              have hbad := (hσ_ord v hv u hu hgt).1 (Or.inr ⟨hv0, hu0⟩)
              linarith
        constructor
        · exact hdir x hx y hy
        · intro hlt
          have hne : x ≠ y := fun hEq => (ne_of_lt hlt) (by rw [hEq])
          rcases lt_or_gt_of_ne (fun hEq => hne (σ.injective hEq)) with h1 | h1
          · exact h1
          · have h2 := hdir y hy x hx h1
            linarith
      let f : ℚ → ℚ := fun z => σ (α₁⁻¹ (h⁻¹ z))
      have hf_mono : ∀ z₁ ∈ A.image (h ∘ α₁), ∀ z₂ ∈ A.image (h ∘ α₁), z₁ < z₂ → f z₁ < f z₂ := by
        intro z₁ hz₁ z₂ hz₂ hz12
        rcases Finset.mem_image.mp hz₁ with ⟨x, hxA, rfl⟩
        rcases Finset.mem_image.mp hz₂ with ⟨y, hyA, rfl⟩
        have hxy : σ x < σ y := (hcomp_ord x hxA y hyA).mpr hz12
        simpa [f] using hxy
      obtain ⟨α₂, hα₂, hα₂_eq⟩ := exists_autOrd_agree_finset (A.image (h ∘ α₁)) f hf_mono
      refine ⟨α₂ * h * α₁, H.mul_mem (H.mul_mem (hOrd hα₂) hhH) (hOrd hα₁), fun x hx => ?_⟩
      have h1 := hα₂_eq (h (α₁ x)) (Finset.mem_image_of_mem (h ∘ α₁) hx)
      simpa [f] using h1
    · push Not at hL
      obtain ⟨α, hα, hα_eq⟩ := exists_autOrd_agree_finset A σ (fun x hx y hy hxy =>
        (hσ_ord x hx y hy hxy).1 (Or.inr ⟨hL x hx, hL y hy⟩))
      exact ⟨α, hOrd hα, hα_eq⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    exact ⟨1, H.one_mem, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩

private lemma autSep_classification {H : Subgroup (Equiv.Perm ℚ)}
    (hclosed : IsClosedPerm H) (hOrd : AutOrd ≤ H) (hSep : H ≤ AutSep) :
    H = AutOrd ∨ H = AutBetw ∨ H = AutCyc ∨ H = AutSep := by
  by_cases hCyc : H ≤ AutCyc
  · by_cases hO : H ≤ AutOrd
    · exact Or.inl (le_antisymm hO hOrd)
    · obtain ⟨h, hhH, hhNotOrd⟩ := SetLike.not_le_iff_exists.mp hO
      have hle := autCyc_le_of_mem_diff hclosed hOrd hhH (hCyc hhH) hhNotOrd
      exact Or.inr (Or.inr (Or.inl (le_antisymm hCyc hle)))
  · obtain ⟨r, hrH, hrNotCyc⟩ := SetLike.not_le_iff_exists.mp hCyc
    have hrRev : ∀ x y z : ℚ, Cyc x y z → Cyc (r z) (r y) (r x) :=
      (hSep hrH).resolve_left hrNotCyc
    by_cases hBetw : H ≤ AutBetw
    · refine Or.inr (Or.inl (le_antisymm hBetw ?_))
      have hrAnti : StrictAnti r := (hBetw hrH).resolve_left fun hmono =>
        hrNotCyc (fun _ _ _ hc => cyc_strictMono hmono hc)
      intro g hg
      rcases hg with hmono | hanti
      · exact hOrd hmono
      · have hprod : r⁻¹ * g ∈ AutOrd := (strictAnti_inv hrAnti).comp hanti
        have hEq : g = r * (r⁻¹ * g) := by simp
        rw [hEq]
        exact H.mul_mem hrH (hOrd hprod)
    · refine Or.inr (Or.inr (Or.inr (le_antisymm hSep ?_)))
      obtain ⟨h, hhH, hhNotBetw⟩ := SetLike.not_le_iff_exists.mp hBetw
      have hCyc_le : AutCyc ≤ H := by
        rcases hSep hhH with hhCyc | hhRev
        · have hhNotOrd : h ∉ AutOrd := fun hO => hhNotBetw (Or.inl hO)
          exact autCyc_le_of_mem_diff hclosed hOrd hhH hhCyc hhNotOrd
        · have hnotAnti : ¬ StrictAnti h := fun ha => hhNotBetw (Or.inr ha)
          have hab : ∃ a b : ℚ, a < b ∧ h a < h b := by
            by_contra hno
            push Not at hno
            apply hnotAnti
            intro x y hxy
            exact lt_of_le_of_ne (hno x y hxy) (fun hEq => (ne_of_lt hxy) (h.injective hEq).symm)
          rcases hab with ⟨a, b, hab_lt, hhab⟩
          let c : ℚ := a - 1
          have hcab : Cyc c a b := cyc_of_lt (by linarith) hab_lt
          have hhc : h a < h c ∧ h c < h b := by
            have hrev := hhRev c a b hcab
            rcases hrev with ⟨g1, _⟩ | ⟨g1, g2⟩ | ⟨_, g2⟩ <;> [linarith; exact ⟨g1, g2⟩; linarith]
          let p : Fin 2 → ℚ := ![h a, h b]
          let q : Fin 2 → ℚ := ![h a, h c]
          have hp : StrictMono p := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [p, hhab] at hij ⊢
          have hq : StrictMono q := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [q, hhc.1] at hij ⊢
          obtain ⟨α, hα, hαeq⟩ := exists_autOrd_agree p q hp hq
          let g : Equiv.Perm ℚ := h⁻¹ * α * h
          have hgH : g ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hhH) (hOrd hα)) hhH
          have hgCyc : g ∈ AutCyc := by
            intro x y z hc
            exact cyc_rev_inv hhRev _ _ _ (cyc_strictMono hα (hhRev x y z hc))
          have hgNotOrd : g ∉ AutOrd := by
            intro hO
            have hga : g a = a := by
              have h0 := hαeq 0
              simp only [p, q, Matrix.cons_val_zero] at h0
              simp [g, h0]
            have hgb : g b = c := by
              have h1 := hαeq 1
              simp only [p, q, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
              simp [g, h1]
            have hlt := hO hab_lt
            rw [hga, hgb] at hlt
            linarith
          exact autCyc_le_of_mem_diff hclosed hOrd hgH hgCyc hgNotOrd
      intro σ hσSep
      rcases hσSep with hσCyc | hσRev
      · exact hCyc_le hσCyc
      · have hprod : r⁻¹ * σ ∈ AutCyc := by
          intro x y z hc
          exact cyc_rev_inv hrRev _ _ _ (hσRev x y z hc)
        have hEq : σ = r * (r⁻¹ * σ) := by simp
        rw [hEq]
        exact H.mul_mem hrH (hCyc_le hprod)

/-! #### Induced finite permutation groups `P H k` and deletion operators -/

private def P (H : Subgroup (Equiv.Perm ℚ)) (k : ℕ) : Subgroup (Equiv.Perm (Fin k)) where
  carrier := {π | ∃ g ∈ H, ∀ i : Fin k, g (i : ℚ) = ((π i : ℕ) : ℚ)}
  one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, hg₁, h1⟩ ⟨g₂, hg₂, h2⟩
    refine ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, fun i => ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2 i, h1 (π₂ i)]
  inv_mem' := by
    rintro π ⟨g, hg, h⟩
    refine ⟨g⁻¹, H.inv_mem hg, fun i => ?_⟩
    have h1 := h (π⁻¹ i)
    have h2 : π (π⁻¹ i) = i := Equiv.apply_symm_apply π i
    rw [h2] at h1
    calc
      g⁻¹ (i : ℚ) = g⁻¹ (g ((π⁻¹ i : ℕ) : ℚ)) := by rw [h1]
      _ = ((π⁻¹ i : ℕ) : ℚ) := by simp

private lemma perm_eq_of_lt_iff {k : ℕ} {π₁ π₂ : Equiv.Perm (Fin k)}
    (h : ∀ i j : Fin k, π₁ i < π₁ j ↔ π₂ i < π₂ j) : π₁ = π₂ := by
  have hmono_id : ∀ (τ : Equiv.Perm (Fin k)), StrictMono τ → ∀ x : Fin k, x ≤ τ x := by
    intro τ hτ x
    cases k with
    | zero => exact Fin.elim0 x
    | succ m =>
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ x ih =>
        have hlt : τ x.castSucc < τ x.succ := hτ Fin.castSucc_lt_succ
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  have hmono1 : StrictMono (π₂ * π₁⁻¹) := by
    intro a b hab
    have h1 : π₁ (π₁⁻¹ a) < π₁ (π₁⁻¹ b) := by
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hab
    exact (h (π₁⁻¹ a) (π₁⁻¹ b)).mp h1
  have hmono2 : StrictMono (π₁ * π₂⁻¹) := by
    intro a b hab
    have h1 : π₂ (π₂⁻¹ a) < π₂ (π₂⁻¹ b) := by
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hab
    exact (h (π₂⁻¹ a) (π₂⁻¹ b)).mpr h1
  have hid : π₂ * π₁⁻¹ = 1 := by
    ext i
    have hle := hmono_id (π₂ * π₁⁻¹) hmono1 i
    have hge : (π₂ * π₁⁻¹) i ≤ i := by
      have h2 := hmono_id (π₁ * π₂⁻¹) hmono2 ((π₂ * π₁⁻¹) i)
      simpa [mul_assoc] using h2
    exact le_antisymm hge hle
  have hmul := congrArg (· * π₁) hid
  simpa [mul_assoc] using hmul.symm

private lemma exists_relOrder_perm {k : ℕ} {f : Fin k → ℚ} (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j : Fin k, f i < f j ↔ π i < π j := by
  let S : Finset ℚ := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let e : Fin k ≃o S := S.orderIsoOfFin hcard
  let toFun : Fin k → Fin k := fun i => e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hinj : Function.Injective toFun := by
    intro i j hEq
    have h1 := congrArg (fun x => (e x : ℚ)) hEq
    simp only [toFun, OrderIso.apply_symm_apply] at h1
    exact hf h1
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, fun i j => ?_⟩
  change f i < f j ↔ toFun i < toFun j
  rw [← e.lt_iff_lt]
  simp [toFun]

private lemma mem_P_of_relOrder {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    {k : ℕ} {a : Fin k → ℚ} (ha : StrictMono a) {g : Equiv.Perm ℚ} (hg : g ∈ H)
    {π : Equiv.Perm (Fin k)} (hord : ∀ i j : Fin k, g (a i) < g (a j) ↔ π i < π j) :
    π ∈ P H k := by
  let ι : Fin k → ℚ := fun i => (i : ℚ)
  have hι : StrictMono ι := fun i j hij => Nat.cast_lt.mpr hij
  let b : Fin k → ℚ := fun j => g (a (π.symm j))
  have hb : StrictMono b := by
    intro j₁ j₂ h12
    have hlt : π (π.symm j₁) < π (π.symm j₂) := by simpa using h12
    exact (hord (π.symm j₁) (π.symm j₂)).mpr hlt
  obtain ⟨α₁, hα₁, h1⟩ := exists_autOrd_agree ι a hι ha
  obtain ⟨α₂, hα₂, h2⟩ := exists_autOrd_agree b ι hb hι
  refine ⟨α₂ * g * α₁, H.mul_mem (H.mul_mem (hOrd hα₂) hg) (hOrd hα₁), fun i => ?_⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [h1 i]
  have hga : g (a i) = b (π i) := by simp [b]
  rw [hga, h2 (π i)]

private noncomputable def equivRemove {k : ℕ} (p : Fin (k + 1)) :
    Fin k ≃ {x : Fin (k + 1) // x ≠ p} :=
  Equiv.ofBijective (fun i => ⟨p.succAbove i, Fin.succAbove_ne p i⟩) <| by
    have hinj : Function.Injective (fun i : Fin k => (⟨p.succAbove i, Fin.succAbove_ne p i⟩ :
        {x : Fin (k + 1) // x ≠ p})) := by
      intro i j hEq
      exact Fin.succAbove_right_injective (congrArg Subtype.val hEq)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [Fintype.card_subtype_compl]

private lemma equivRemove_lt_iff {k : ℕ} (p : Fin (k + 1)) (i j : Fin k) :
    (equivRemove p i).1 < (equivRemove p j).1 ↔ i < j := by
  change p.succAbove i < p.succAbove j ↔ i < j
  exact Fin.succAbove_lt_succAbove_iff

private noncomputable def delPerm {k : ℕ} (j : Fin (k + 1)) (π : Equiv.Perm (Fin (k + 1))) :
    Equiv.Perm (Fin k) :=
  (equivRemove j).trans <|
    (Equiv.subtypeEquiv π (fun x => by simp [π.injective.eq_iff])).trans (equivRemove (π j)).symm

private lemma delPerm_lt_iff {k : ℕ} (j : Fin (k + 1)) (π : Equiv.Perm (Fin (k + 1)))
    (i₁ i₂ : Fin k) :
    delPerm j π i₁ < delPerm j π i₂ ↔ π (j.succAbove i₁) < π (j.succAbove i₂) := by
  rw [← equivRemove_lt_iff (π j)]
  simp only [delPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.subtypeEquiv_apply]
  rfl

private lemma delPerm_apply_eq {k : ℕ} (j : Fin (k + 1)) (π : Equiv.Perm (Fin (k + 1))) (i : Fin k) :
    (π j).succAbove (delPerm j π i) = π (j.succAbove i) := by
  have h : (equivRemove (π j) (delPerm j π i)).1 = π (j.succAbove i) := by
    simp [delPerm, equivRemove]
  exact h

private def liftPerm {k : ℕ} (j r : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) where
  toFun x :=
    if h : x.val < j.val then r.succAbove (σ ⟨x.val, by omega⟩)
    else if h2 : x.val = j.val then r
    else r.succAbove (σ ⟨x.val - 1, by omega⟩)
  invFun y :=
    if h : y.val < r.val then j.succAbove (σ.symm ⟨y.val, by omega⟩)
    else if h2 : y.val = r.val then j
    else j.succAbove (σ.symm ⟨y.val - 1, by omega⟩)
  left_inv x := by
    have hinv_succ : ∀ (p q : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) (i : Fin k),
        (if h : (q.succAbove i).val < q.val then p.succAbove (τ ⟨(q.succAbove i).val, by omega⟩)
          else if h2 : (q.succAbove i).val = q.val then p
          else p.succAbove (τ ⟨(q.succAbove i).val - 1, by omega⟩)) = p.succAbove (τ i) := by
      intro p q τ i
      by_cases hi : i.val < q.val
      · have hs : q.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt q i hi
        simp only [hs, Fin.val_castSucc, hi, ↓reduceDIte]
      · have hs : q.succAbove i = i.succ := Fin.succAbove_of_le_castSucc q i (not_lt.mp hi)
        simp only [hs, Fin.val_succ, Nat.add_sub_cancel]
        have h1 : ¬ i.val + 1 < q.val := by omega
        have h2 : i.val + 1 ≠ q.val := by omega
        simp only [h1, h2, ↓reduceDIte]
    by_cases h1 : x.val < j.val
    · simp only [h1, ↓reduceDIte]
      rw [hinv_succ j r σ.symm (σ ⟨x.val, by omega⟩), Equiv.symm_apply_apply]
      ext
      have hs : j.succAbove ⟨x.val, by omega⟩ = (⟨x.val, by omega⟩ : Fin k).castSucc :=
        Fin.succAbove_of_castSucc_lt j ⟨x.val, by omega⟩ h1
      simp [hs]
    · by_cases h2 : x.val = j.val
      · simp only [h2, ↓reduceDIte, lt_irrefl]
        exact (Fin.ext h2).symm
      · simp only [h1, h2, ↓reduceDIte]
        rw [hinv_succ j r σ.symm (σ ⟨x.val - 1, by omega⟩), Equiv.symm_apply_apply]
        ext
        have hge : j.val ≤ x.val - 1 := by omega
        have hs : j.succAbove ⟨x.val - 1, by omega⟩ = (⟨x.val - 1, by omega⟩ : Fin k).succ :=
          Fin.succAbove_of_le_castSucc j ⟨x.val - 1, by omega⟩ hge
        simp only [hs, Fin.val_succ]
        omega
  right_inv y := by
    have hinv_succ : ∀ (p q : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) (i : Fin k),
        (if h : (q.succAbove i).val < q.val then p.succAbove (τ ⟨(q.succAbove i).val, by omega⟩)
          else if h2 : (q.succAbove i).val = q.val then p
          else p.succAbove (τ ⟨(q.succAbove i).val - 1, by omega⟩)) = p.succAbove (τ i) := by
      intro p q τ i
      by_cases hi : i.val < q.val
      · have hs : q.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt q i hi
        simp only [hs, Fin.val_castSucc, hi, ↓reduceDIte]
      · have hs : q.succAbove i = i.succ := Fin.succAbove_of_le_castSucc q i (not_lt.mp hi)
        simp only [hs, Fin.val_succ, Nat.add_sub_cancel]
        have h1 : ¬ i.val + 1 < q.val := by omega
        have h2 : i.val + 1 ≠ q.val := by omega
        simp only [h1, h2, ↓reduceDIte]
    by_cases h1 : y.val < r.val
    · simp only [h1, ↓reduceDIte]
      rw [hinv_succ r j σ (σ.symm ⟨y.val, by omega⟩), Equiv.apply_symm_apply]
      ext
      have hs : r.succAbove ⟨y.val, by omega⟩ = (⟨y.val, by omega⟩ : Fin k).castSucc :=
        Fin.succAbove_of_castSucc_lt r ⟨y.val, by omega⟩ h1
      simp [hs]
    · by_cases h2 : y.val = r.val
      · simp only [h2, ↓reduceDIte, lt_irrefl]
        exact (Fin.ext h2).symm
      · simp only [h1, h2, ↓reduceDIte]
        rw [hinv_succ r j σ (σ.symm ⟨y.val - 1, by omega⟩), Equiv.apply_symm_apply]
        ext
        have hge : r.val ≤ y.val - 1 := by omega
        have hs : r.succAbove ⟨y.val - 1, by omega⟩ = (⟨y.val - 1, by omega⟩ : Fin k).succ :=
          Fin.succAbove_of_le_castSucc r ⟨y.val - 1, by omega⟩ hge
        simp only [hs, Fin.val_succ]
        omega

private lemma eq_liftPerm_of_delPerm {k : ℕ} {j : Fin (k + 1)} {π : Equiv.Perm (Fin (k + 1))}
    {σ : Equiv.Perm (Fin k)} (hdel : delPerm j π = σ) : π = liftPerm j (π j) σ := by
  ext x
  by_cases hxj : x = j
  · subst hxj
    simp [liftPerm]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    rw [← hdel, ← delPerm_apply_eq j π i]
    by_cases hi : i.val < j.val
    · have hs : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i hi
      simp only [liftPerm, Equiv.coe_fn_mk, hs, Fin.val_castSucc, hi, ↓reduceDIte]
    · have hs : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i (not_lt.mp hi)
      simp only [liftPerm, Equiv.coe_fn_mk, hs, Fin.val_succ, Nat.add_sub_cancel]
      have h1 : ¬ i.val + 1 < j.val := by omega
      have h2 : i.val + 1 ≠ j.val := by omega
      simp only [h1, h2, ↓reduceDIte]

private lemma del_mem {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H) {k : ℕ}
    (j : Fin (k + 1)) {π : Equiv.Perm (Fin (k + 1))} (hπ : π ∈ P H (k + 1)) :
    delPerm j π ∈ P H k := by
  rcases hπ with ⟨g, hg, hgeq⟩
  let a : Fin k → ℚ := fun i => ((j.succAbove i : ℕ) : ℚ)
  have ha : StrictMono a := fun i₁ i₂ h12 => Nat.cast_lt.mpr (Fin.succAbove_lt_succAbove_iff.mpr h12)
  refine mem_P_of_relOrder hOrd ha hg (fun i₁ i₂ => ?_)
  rw [hgeq (j.succAbove i₁), hgeq (j.succAbove i₂), Nat.cast_lt, ← Fin.lt_def]
  exact (delPerm_lt_iff j π i₁ i₂).symm

private lemma del_surj {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H) {k : ℕ}
    (j : Fin (k + 1)) {σ : Equiv.Perm (Fin k)} (hσ : σ ∈ P H k) :
    ∃ π ∈ P H (k + 1), delPerm j π = σ := by
  rcases hσ with ⟨g, hg, hgeq⟩
  let a : Fin (k + 1) → ℚ := fun x =>
    if x < j then (x.val : ℚ)
    else if x = j then (j.val : ℚ) - 1 / 2
    else ((x.val - 1 : ℕ) : ℚ)
  have ha_succAbove : ∀ i : Fin k, a (j.succAbove i) = (i : ℚ) := by
    intro i
    by_cases h : i.castSucc < j
    · have hs : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i h
      rw [hs]
      simp [a, h]
    · have hs : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i (not_lt.mp h)
      have hgt : ¬ i.succ < j := by
        rw [Fin.lt_def] at h ⊢
        simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
        omega
      have hne : i.succ ≠ j := by
        intro hEq
        rw [Fin.lt_def] at h
        have := congrArg Fin.val hEq
        simp only [Fin.val_castSucc, Fin.val_succ] at h this
        omega
      rw [hs]
      simp [a, hgt, hne]
  have ha_mono : StrictMono a := by
    intro x y hxy
    simp only [a]
    by_cases hx1 : x < j <;> by_cases hy1 : y < j
    · simp only [if_pos hx1, if_pos hy1]; exact Nat.cast_lt.mpr hxy
    · by_cases hy2 : y = j
      · subst hy2
        simp only [if_pos hx1, if_neg hy1, ↓reduceIte]
        have hxle : (x.val : ℚ) + 1 ≤ (y.val : ℚ) := by exact_mod_cast hx1
        linarith
      · have hjy : j.val < y.val := by
          have : ¬ y.val < j.val := hy1
          have : y.val ≠ j.val := fun h => hy2 (Fin.ext h)
          omega
        simp only [if_pos hx1, if_neg hy1, if_neg hy2]
        have : x.val < y.val - 1 := by
          have : x.val < j.val := hx1
          omega
        exact_mod_cast this
    · exact absurd (lt_trans hxy hy1) hx1
    · by_cases hx2 : x = j
      · subst hx2
        have hne : y ≠ x := ne_of_gt hxy
        simp only [if_neg hx1, ↓reduceIte, if_neg hy1, if_neg hne]
        have hxy' : x.val ≤ y.val - 1 := by
          have : x.val < y.val := hxy
          omega
        have hq : (x.val : ℚ) ≤ ((y.val - 1 : ℕ) : ℚ) := by exact_mod_cast hxy'
        linarith
      · have hne : y ≠ j := by
          intro hEq
          subst hEq
          exact hx1 hxy
        simp only [if_neg hx1, if_neg hx2, if_neg hy1, if_neg hne]
        have hjx : j.val < x.val := by
          have : ¬ x.val < j.val := hx1
          have : x.val ≠ j.val := fun h => hx2 (Fin.ext h)
          omega
        have hlt : x.val - 1 < y.val - 1 := by
          have : x.val < y.val := hxy
          omega
        exact_mod_cast hlt
  obtain ⟨π, hπord⟩ := exists_relOrder_perm (g.injective.comp ha_mono.injective)
  have hπP : π ∈ P H (k + 1) := mem_P_of_relOrder hOrd ha_mono hg hπord
  refine ⟨π, hπP, perm_eq_of_lt_iff fun i₁ i₂ => ?_⟩
  rw [delPerm_lt_iff, ← hπord (j.succAbove i₁) (j.succAbove i₂)]
  simp only [Function.comp_apply, ha_succAbove, hgeq, Nat.cast_lt]
  rfl

private lemma eq_top_of_forall_P_eq_top {H : Subgroup (Equiv.Perm ℚ)}
    (hclosed : IsClosedPerm H) (hOrd : AutOrd ≤ H) (hP : ∀ k : ℕ, P H k = ⊤) : H = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  apply hclosed σ
  intro A
  let k := A.card
  let e : Fin k ↪o ℚ := A.orderEmbOfFin rfl
  obtain ⟨π, hπord⟩ := exists_relOrder_perm (σ.injective.comp e.injective)
  have hπP : π ∈ P H k := by rw [hP k]; trivial
  rcases hπP with ⟨g, hgH, hgeq⟩
  let ι : Fin k → ℚ := fun i => (i : ℚ)
  have hι : StrictMono ι := fun i j hij => Nat.cast_lt.mpr hij
  obtain ⟨α₁, hα₁, h1⟩ := exists_autOrd_agree e ι e.strictMono hι
  let b : Fin k → ℚ := fun j => σ (e (π.symm j))
  have hb : StrictMono b := by
    intro j₁ j₂ h12
    have hlt : π (π.symm j₁) < π (π.symm j₂) := by simpa using h12
    exact (hπord (π.symm j₁) (π.symm j₂)).mpr hlt
  obtain ⟨α₂, hα₂, h2⟩ := exists_autOrd_agree ι b hι hb
  refine ⟨α₂ * g * α₁, H.mul_mem (H.mul_mem (hOrd hα₂) hgH) (hOrd hα₁), fun x hx => ?_⟩
  have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin A rfl]; exact hx
  rcases hmem with ⟨i, rfl⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [h1 i, hgeq i, h2 (π i)]
  simp [b]

/-! #### Step 1: Classification of `P H 3` -/

private lemma P3_eq_top_of_swap01 {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (h01 : Equiv.swap (0 : Fin 3) 1 ∈ P H 3) : P H 3 = ⊤ := by
  classical
  obtain ⟨π, hπ, hdel0⟩ := del_surj hOrd (0 : Fin 4) h01
  have hdel3 : delPerm (3 : Fin 4) π ∈ P H 3 := del_mem hOrd 3 hπ
  have hne : delPerm (3 : Fin 4) π ≠ 1 ∧ delPerm (3 : Fin 4) π ≠ Equiv.swap (0 : Fin 3) 1 := by
    have h12 : π 2 < π 1 := by
      have hlt : Equiv.swap (0 : Fin 3) 1 1 < Equiv.swap (0 : Fin 3) 1 0 := by decide
      have h1 := (delPerm_lt_iff (0 : Fin 4) π 1 0).mp (by rw [hdel0]; exact hlt)
      have hs1 : (0 : Fin 4).succAbove 1 = 2 := by decide
      have hs0 : (0 : Fin 4).succAbove 0 = 1 := by decide
      rwa [hs1, hs0] at h1
    have h21_del3 : delPerm (3 : Fin 4) π 2 < delPerm (3 : Fin 4) π 1 := by
      rw [delPerm_lt_iff]
      have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
      have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
      rwa [hs2, hs1]
    constructor
    · intro hEq; rw [hEq] at h21_del3; exact absurd h21_del3 (by decide)
    · intro hEq; rw [hEq] at h21_del3; exact absurd h21_del3 (by decide)
  have hcard : 2 < Fintype.card (P H 3) := by
    have h1ne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
    have hsub : ({1, Equiv.swap (0 : Fin 3) 1, delPerm (3 : Fin 4) π} :
        Finset (Equiv.Perm (Fin 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.symm]
      simp [h1ne, hne.1.symm]
    have hle : ({1, Equiv.swap (0 : Fin 3) 1, delPerm (3 : Fin 4) π} :
        Finset (Equiv.Perm (Fin 3))).card ≤ Fintype.card (P H 3) := by
      have hcardEq : Fintype.card (P H 3) = (P H 3 : Set (Equiv.Perm (Fin 3))).toFinset.card :=
        (Set.toFinset_card _).symm
      rw [hcardEq]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Set.mem_toFinset, SetLike.mem_coe]
      rcases hx with rfl | rfl | rfl
      · exact (P H 3).one_mem
      · exact h01
      · exact hdel3
    omega
  have hdvd : Fintype.card (P H 3) ∣ 6 := by
    simpa [Fintype.card_perm, Nat.factorial] using Subgroup.card_subgroup_dvd_card (P H 3)
  have h2dvd : 2 ∣ Fintype.card (P H 3) := by
    have hord : orderOf (⟨Equiv.swap (0 : Fin 3) 1, h01⟩ : P H 3) = 2 := by
      rw [Subgroup.orderOf_mk]
      exact Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩
    rw [← hord]
    exact orderOf_dvd_card
  have h6 : Fintype.card (P H 3) = 6 := by
    rcases hdvd with ⟨q, hq⟩
    have hq_le : q ≤ 2 := by nlinarith
    rcases h2dvd with ⟨r, hr⟩
    interval_cases q <;> omega
  exact Subgroup.eq_top_of_card_eq (P H 3) (by simpa [Fintype.card_perm, Nat.factorial] using h6)

private lemma P3_eq_top_of_swap12 {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (h12 : Equiv.swap (1 : Fin 3) 2 ∈ P H 3) : P H 3 = ⊤ := by
  classical
  obtain ⟨π, hπ, hdel3⟩ := del_surj hOrd (3 : Fin 4) h12
  have hdel0 : delPerm (0 : Fin 4) π ∈ P H 3 := del_mem hOrd 0 hπ
  have hne : delPerm (0 : Fin 4) π ≠ 1 ∧ delPerm (0 : Fin 4) π ≠ Equiv.swap (1 : Fin 3) 2 := by
    have h21 : π 2 < π 1 := by
      have hlt : Equiv.swap (1 : Fin 3) 2 2 < Equiv.swap (1 : Fin 3) 2 1 := by decide
      have h1 := (delPerm_lt_iff (3 : Fin 4) π 2 1).mp (by rw [hdel3]; exact hlt)
      have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
      have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
      rwa [hs2, hs1] at h1
    have h10_del0 : delPerm (0 : Fin 4) π 1 < delPerm (0 : Fin 4) π 0 := by
      rw [delPerm_lt_iff]
      have hs1 : (0 : Fin 4).succAbove 1 = 2 := by decide
      have hs0 : (0 : Fin 4).succAbove 0 = 1 := by decide
      rwa [hs1, hs0]
    constructor
    · intro hEq; rw [hEq] at h10_del0; exact absurd h10_del0 (by decide)
    · intro hEq; rw [hEq] at h10_del0; exact absurd h10_del0 (by decide)
  have hcard : 2 < Fintype.card (P H 3) := by
    have h1ne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
    have hsub : ({1, Equiv.swap (1 : Fin 3) 2, delPerm (0 : Fin 4) π} :
        Finset (Equiv.Perm (Fin 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.symm]
      simp [h1ne, hne.1.symm]
    have hle : ({1, Equiv.swap (1 : Fin 3) 2, delPerm (0 : Fin 4) π} :
        Finset (Equiv.Perm (Fin 3))).card ≤ Fintype.card (P H 3) := by
      have hcardEq : Fintype.card (P H 3) = (P H 3 : Set (Equiv.Perm (Fin 3))).toFinset.card :=
        (Set.toFinset_card _).symm
      rw [hcardEq]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Set.mem_toFinset, SetLike.mem_coe]
      rcases hx with rfl | rfl | rfl
      · exact (P H 3).one_mem
      · exact h12
      · exact hdel0
    omega
  have hdvd : Fintype.card (P H 3) ∣ 6 := by
    simpa [Fintype.card_perm, Nat.factorial] using Subgroup.card_subgroup_dvd_card (P H 3)
  have h2dvd : 2 ∣ Fintype.card (P H 3) := by
    have hord : orderOf (⟨Equiv.swap (1 : Fin 3) 2, h12⟩ : P H 3) = 2 := by
      rw [Subgroup.orderOf_mk]
      exact Equiv.Perm.IsSwap.orderOf ⟨1, 2, by decide, rfl⟩
    rw [← hord]
    exact orderOf_dvd_card
  have h6 : Fintype.card (P H 3) = 6 := by
    rcases hdvd with ⟨q, hq⟩
    have hq_le : q ≤ 2 := by nlinarith
    rcases h2dvd with ⟨r, hr⟩
    interval_cases q <;> omega
  exact Subgroup.eq_top_of_card_eq (P H 3) (by simpa [Fintype.card_perm, Nat.factorial] using h6)

private lemma le_AutBetw_of_P3_betw {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (hP3 : ∀ π ∈ P H 3, π = 1 ∨ π = Equiv.swap (0 : Fin 3) 2) : H ≤ AutBetw := by
  intro g hg
  have hbetw : ∀ a b c : ℚ, a < b → b < c → (g a < g b ∧ g b < g c) ∨ (g c < g b ∧ g b < g a) := by
    intro a b c hab hbc
    let f : Fin 3 → ℚ := ![a, b, c]
    have hf : StrictMono f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [f, hab, hbc, lt_trans hab hbc] at hij ⊢
    obtain ⟨π, hπord⟩ := exists_relOrder_perm (g.injective.comp hf.injective)
    have hπP : π ∈ P H 3 := mem_P_of_relOrder hOrd hf hg hπord
    rcases hP3 π hπP with rfl | rfl
    · left
      exact ⟨(hπord 0 1).mpr (by decide), (hπord 1 2).mpr (by decide)⟩
    · right
      exact ⟨(hπord 2 1).mpr (by decide), (hπord 1 0).mpr (by decide)⟩
  rcases lt_or_gt_of_ne (fun hEq => (by norm_num : (0 : ℚ) ≠ 1) (g.injective hEq)) with h01 | h10
  · left
    have hgt1 : ∀ z : ℚ, 1 < z → g 1 < g z := fun z hz => by
      rcases hbetw 0 1 z (by norm_num) hz with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hlt0 : ∀ z : ℚ, z < 0 → g z < g 0 := fun z hz => by
      rcases hbetw z 0 1 hz (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hmid : ∀ z : ℚ, 0 < z → z < 1 → g 0 < g z ∧ g z < g 1 := fun z h0z hz1 => by
      rcases hbetw 0 z 1 h0z hz1 with h | ⟨h1, h2⟩
      · exact h
      · linarith
    have hge0 : ∀ z : ℚ, 0 < z → g 0 < g z := fun z hz => by
      rcases lt_trichotomy z 1 with h | rfl | h
      · exact (hmid z hz h).1
      · exact h01
      · exact lt_trans h01 (hgt1 z h)
    have hle1 : ∀ z : ℚ, z < 1 → g z < g 1 := fun z hz => by
      rcases lt_trichotomy z 0 with h | rfl | h
      · exact lt_trans (hlt0 z h) h01
      · exact h01
      · exact (hmid z h hz).2
    intro x y hxy
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · rcases hbetw x y 0 hxy hy0 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · have := hlt0 y hy0; linarith
    · exact hlt0 x hxy
    · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · exact lt_trans (hlt0 x hx0) (hge0 y hy0)
      · exact hge0 y hy0
      · rcases hbetw 0 x y hx0 hxy with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · have := hge0 x hx0; linarith
  · right
    have hgt1 : ∀ z : ℚ, 1 < z → g z < g 1 := fun z hz => by
      rcases hbetw 0 1 z (by norm_num) hz with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hlt0 : ∀ z : ℚ, z < 0 → g 0 < g z := fun z hz => by
      rcases hbetw z 0 1 hz (by norm_num) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hmid : ∀ z : ℚ, 0 < z → z < 1 → g 1 < g z ∧ g z < g 0 := fun z h0z hz1 => by
      rcases hbetw 0 z 1 h0z hz1 with ⟨h1, h2⟩ | h
      · linarith
      · exact h
    have hge0 : ∀ z : ℚ, 0 < z → g z < g 0 := fun z hz => by
      rcases lt_trichotomy z 1 with h | rfl | h
      · exact (hmid z hz h).2
      · exact h10
      · exact lt_trans (hgt1 z h) h10
    intro x y hxy
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · rcases hbetw x y 0 hxy hy0 with ⟨_, h⟩ | ⟨_, h⟩
      · have := hlt0 y hy0; linarith
      · exact h
    · exact hlt0 x hxy
    · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · exact lt_trans (hge0 y hy0) (hlt0 x hx0)
      · exact hge0 y hy0
      · rcases hbetw 0 x y hx0 hxy with ⟨h, _⟩ | ⟨h, _⟩
        · have := hge0 x hx0; linarith
        · exact h

private lemma le_AutCyc_of_P3_alt {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (hP3 : P H 3 ≤ alternatingGroup (Fin 3)) : H ≤ AutCyc := by
  intro g hg x y z hc
  suffices hlt : ∀ a b c : ℚ, a < b → b < c → Cyc (g a) (g b) (g c) by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hlt x y z h1 h2
    · exact cyc_rotate (cyc_rotate (hlt y z x h1 h2))
    · exact cyc_rotate (hlt z x y h1 h2)
  intro a b c hab hbc
  let f : Fin 3 → ℚ := ![a, b, c]
  have hf : StrictMono f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f, hab, hbc, lt_trans hab hbc] at hij ⊢
  obtain ⟨π, hπord⟩ := exists_relOrder_perm (g.injective.comp hf.injective)
  have hπA : π ∈ alternatingGroup (Fin 3) := hP3 (mem_P_of_relOrder hOrd hf hg hπord)
  have hcases : π = 1 ∨ π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      π = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    have hsign : Equiv.Perm.sign π = 1 := Equiv.Perm.mem_alternatingGroup.mp hπA
    have hfin : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
        τ = 1 ∨ τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    exact hfin π hsign
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨(hπord 0 1).mpr (by decide), (hπord 1 2).mpr (by decide)⟩
  · exact Or.inr (Or.inr ⟨(hπord 2 0).mpr (by decide), (hπord 0 1).mpr (by decide)⟩)
  · exact Or.inr (Or.inl ⟨(hπord 1 2).mpr (by decide), (hπord 2 0).mpr (by decide)⟩)

private lemma P3_trichotomy {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H) :
    H ≤ AutBetw ∨ H ≤ AutCyc ∨ P H 3 = ⊤ := by
  classical
  by_cases h01 : Equiv.swap (0 : Fin 3) 1 ∈ P H 3
  · exact Or.inr (Or.inr (P3_eq_top_of_swap01 hOrd h01))
  · by_cases h12 : Equiv.swap (1 : Fin 3) 2 ∈ P H 3
    · exact Or.inr (Or.inr (P3_eq_top_of_swap12 hOrd h12))
    · by_cases h02 : Equiv.swap (0 : Fin 3) 2 ∈ P H 3
      · by_cases hA : ∀ π ∈ P H 3, π = 1 ∨ π = Equiv.swap (0 : Fin 3) 2
        · exact Or.inl (le_AutBetw_of_P3_betw hOrd hA)
        · push Not at hA
          rcases hA with ⟨π, hπ, hne1, hne02⟩
          have hcard : 3 ≤ Fintype.card (P H 3) := by
            have h1ne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 := by decide
            have hsub : ({1, Equiv.swap (0 : Fin 3) 2, π} : Finset (Equiv.Perm (Fin 3))).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hne02.symm]
              simp [h1ne, hne1.symm]
            have hle : ({1, Equiv.swap (0 : Fin 3) 2, π} :
                Finset (Equiv.Perm (Fin 3))).card ≤ Fintype.card (P H 3) := by
              have hcardEq : Fintype.card (P H 3) = (P H 3 : Set (Equiv.Perm (Fin 3))).toFinset.card :=
                (Set.toFinset_card _).symm
              rw [hcardEq]
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Set.mem_toFinset, SetLike.mem_coe]
              rcases hx with rfl | rfl | rfl
              · exact (P H 3).one_mem
              · exact h02
              · exact hπ
            omega
          have hdvd : Fintype.card (P H 3) ∣ 6 := by
            simpa [Fintype.card_perm, Nat.factorial] using Subgroup.card_subgroup_dvd_card (P H 3)
          have h2dvd : 2 ∣ Fintype.card (P H 3) := by
            have hord : orderOf (⟨Equiv.swap (0 : Fin 3) 2, h02⟩ : P H 3) = 2 := by
              rw [Subgroup.orderOf_mk]
              exact Equiv.Perm.IsSwap.orderOf ⟨0, 2, by decide, rfl⟩
            rw [← hord]
            exact orderOf_dvd_card
          have h6 : Fintype.card (P H 3) = 6 := by
            rcases hdvd with ⟨q, hq⟩
            have hq_le : q ≤ 2 := by nlinarith
            rcases h2dvd with ⟨r, hr⟩
            interval_cases q <;> omega
          exact Or.inr (Or.inr (Subgroup.eq_top_of_card_eq (P H 3)
            (by simpa [Fintype.card_perm, Nat.factorial] using h6)))
      · refine Or.inr (Or.inl (le_AutCyc_of_P3_alt hOrd ?_))
        intro π hπ
        have hfin : ∀ τ : Equiv.Perm (Fin 3),
            τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 ∨
            Equiv.Perm.sign τ = 1 := by decide
        rcases hfin π with rfl | rfl | rfl | rfl | hsign
        · exact (alternatingGroup (Fin 3)).one_mem
        · exact (h01 hπ).elim
        · exact (h12 hπ).elim
        · exact (h02 hπ).elim
        · exact Equiv.Perm.mem_alternatingGroup.mpr hsign

/-! #### Step 2: Uniform elimination of `alternatingGroup (Fin n)` for all `n ≥ 4` -/

private lemma P_ne_alternatingGroup {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    {n : ℕ} (hn : 4 ≤ n) : P H n ≠ alternatingGroup (Fin n) := by
  intro hEq
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i2 i3
  have hσA : σ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by simp [i0, i1, Fin.ext_iff]),
      Equiv.Perm.sign_swap (by simp [i2, i3, Fin.ext_iff])]
    rfl
  have hσP : σ ∈ P H n := hEq ▸ hσA
  let j2 : Fin (n + 1) := ⟨2, by omega⟩
  obtain ⟨ρ, hρP, hρdel⟩ := del_surj hOrd j2 hσP
  have hsign_del : ∀ j : Fin (n + 1), Equiv.Perm.sign (delPerm j ρ) = 1 := by
    intro j
    have hm : delPerm j ρ ∈ alternatingGroup (Fin n) := hEq ▸ del_mem hOrd j hρP
    exact Equiv.Perm.mem_alternatingGroup.mp hm
  let r : ℕ := (ρ j2).val
  have hr_lt : r < n + 1 := (ρ j2).isLt
  have hρ_val : ∀ k : Fin n, ρ (j2.succAbove k) = (ρ j2).succAbove (σ k) := fun k => by
    rw [← hρdel, delPerm_apply_eq]
  have hσ_eval : ∀ k : Fin n,
      (k.val = 0 → (σ k).val = 1) ∧
      (k.val = 1 → (σ k).val = 0) ∧
      (k.val = 2 → (σ k).val = 3) ∧
      (k.val = 3 → (σ k).val = 2) ∧
      (4 ≤ k.val → (σ k).val = k.val) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hk
    · have : k = i0 := Fin.ext hk
      subst this
      simp [σ, i0, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
    · have : k = i1 := Fin.ext hk
      subst this
      simp [σ, i0, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
    · have : k = i2 := Fin.ext hk
      subst this
      simp [σ, i0, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
    · have : k = i3 := Fin.ext hk
      subst this
      simp [σ, i0, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
    · have h0 : k ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
      have h1 : k ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
      have h2 : k ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i2] at this; omega
      have h3 : k ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i3] at this; omega
      simp [σ, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hsucc : ∀ (p : Fin (n + 1)) (u : Fin n),
      (p.succAbove u).val = if u.val < p.val then u.val else u.val + 1 := by
    intro p u
    by_cases h : u.val < p.val
    · rw [Fin.succAbove_of_castSucc_lt p u h, if_pos h]; rfl
    · rw [Fin.succAbove_of_le_castSucc p u (not_lt.mp h), if_neg h]; rfl
  have hρ_eval : ∀ x : Fin (n + 1),
      (x.val = 0 → (ρ x).val = if 1 < r then 1 else 2) ∧
      (x.val = 1 → (ρ x).val = if 0 < r then 0 else 1) ∧
      (x.val = 2 → (ρ x).val = r) ∧
      (x.val = 3 → (ρ x).val = if 3 < r then 3 else 4) ∧
      (x.val = 4 → (ρ x).val = if 2 < r then 2 else 3) ∧
      (5 ≤ x.val → (ρ x).val = if x.val - 1 < r then x.val - 1 else x.val) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hx
    · have hx' : x = j2.succAbove i0 := by
        ext; rw [hsucc]; simp [j2, i0, hx]
      rw [hx', hρ_val i0, hsucc]
      have := (hσ_eval i0).1 rfl
      simp [r, this]
    · have hx' : x = j2.succAbove i1 := by
        ext; rw [hsucc]; simp [j2, i1, hx]
      rw [hx', hρ_val i1, hsucc]
      have := (hσ_eval i1).2.1 rfl
      simp [r, this]
    · have hx' : x = j2 := Fin.ext hx
      rw [hx']
    · have hx' : x = j2.succAbove i2 := by
        ext; rw [hsucc]; simp [j2, i2, hx]
      rw [hx', hρ_val i2, hsucc]
      have := (hσ_eval i2).2.2.1 rfl
      simp [r, this]
    · have hx' : x = j2.succAbove i3 := by
        ext; rw [hsucc]; simp [j2, i3, hx]
      rw [hx', hρ_val i3, hsucc]
      have := (hσ_eval i3).2.2.2.1 rfl
      simp [r, this]
    · let k : Fin n := ⟨x.val - 1, by omega⟩
      have hx' : x = j2.succAbove k := by
        ext; rw [hsucc]; simp only [j2, k]; split_ifs <;> omega
      have h1 : (ρ x).val = ((ρ j2).succAbove (σ k)).val := by rw [hx', hρ_val k]
      rw [h1, hsucc]
      have hσk : (σ k).val = x.val - 1 := (hσ_eval k).2.2.2.2 (by simp [k]; omega)
      rw [hσk]
      change (if x.val - 1 < r then x.val - 1 else x.val - 1 + 1) =
        if x.val - 1 < r then x.val - 1 else x.val
      split_ifs <;> omega
  have hdel_eq_of_val : ∀ (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
      (∀ u : Fin n, ((ρ j).succAbove (τ u)).val = (ρ (j.succAbove u)).val) →
      delPerm j ρ = τ := by
    intro j τ h
    ext u
    have h1 : (ρ j).succAbove (delPerm j ρ u) = (ρ j).succAbove (τ u) := by
      rw [delPerm_apply_eq]
      exact Fin.ext (h u).symm
    exact congrArg Fin.val (Fin.succAbove_right_injective h1)
  have hbad_sign : ∀ (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
      delPerm j ρ = τ → Equiv.Perm.sign τ = -1 → False := by
    intro j τ h1 h2
    have h3 := hsign_del j
    rw [h1, h2] at h3
    exact absurd h3 (by decide)
  by_cases hr0 : r = 0
  · apply hbad_sign ⟨3, by omega⟩ (Equiv.swap i0 i2)
    · apply hdel_eq_of_val
      intro u
      have hρ3 : (ρ ⟨3, by omega⟩).val = 4 := by
        have := (hρ_eval ⟨3, by omega⟩).2.2.2.1 rfl; simp [hr0] at this; exact this
      rw [hsucc, hρ3]
      by_cases hu0 : u.val = 0
      · have : u = i0 := Fin.ext hu0; subst this
        have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i0 = ⟨0, by omega⟩ := by
          ext; rw [hsucc]; simp [i0]
        rw [h1, (hρ_eval ⟨0, by omega⟩).1 rfl]
        simp [hr0, i0, i2]
      · by_cases hu1 : u.val = 1
        · have : u = i1 := Fin.ext hu1; subst this
          have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i1 = ⟨1, by omega⟩ := by
            ext; rw [hsucc]; simp [i1]
          rw [h1, (hρ_eval ⟨1, by omega⟩).2.1 rfl]
          simp [hr0, i0, i1, i2, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
        · by_cases hu2 : u.val = 2
          · have : u = i2 := Fin.ext hu2; subst this
            have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i2 = ⟨2, by omega⟩ := by
              ext; rw [hsucc]; simp [i2]
            rw [h1, (hρ_eval ⟨2, by omega⟩).2.2.1 rfl]
            simp [hr0, i0, i2]
          · by_cases hu3 : u.val = 3
            · have : u = i3 := Fin.ext hu3; subst this
              have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i3 = ⟨4, by omega⟩ := by
                ext; rw [hsucc]; simp [i3]
              rw [h1, (hρ_eval ⟨4, by omega⟩).2.2.2.2.1 rfl]
              simp [hr0, i0, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
            · have h4 : 4 ≤ u.val := by omega
              have hne0 : u ≠ i0 := fun h => hu0 (congrArg Fin.val h)
              have hne2 : u ≠ i2 := fun h => hu2 (congrArg Fin.val h)
              have h1 : ((⟨3, by omega⟩ : Fin (n + 1)).succAbove u).val = u.val + 1 := by
                rw [hsucc]; simp; omega
              rw [(hρ_eval _).2.2.2.2.2 (by omega), Equiv.swap_apply_of_ne_of_ne hne0 hne2]
              simp [hr0, h1]; omega
    · exact Equiv.Perm.sign_swap (by simp [i0, i2, Fin.ext_iff])
  · by_cases hr1 : r = 1
    · apply hbad_sign ⟨0, by omega⟩ (Equiv.swap i2 i3)
      · apply hdel_eq_of_val
        intro u
        have hρ0 : (ρ ⟨0, by omega⟩).val = 2 := by
          have := (hρ_eval ⟨0, by omega⟩).1 rfl; simp [hr1] at this; exact this
        rw [hsucc, hρ0]
        by_cases hu0 : u.val = 0
        · have : u = i0 := Fin.ext hu0; subst this
          have h1 : (⟨0, by omega⟩ : Fin (n + 1)).succAbove i0 = ⟨1, by omega⟩ := by
            ext; rw [hsucc]; simp [i0]
          rw [h1, (hρ_eval ⟨1, by omega⟩).2.1 rfl]
          simp [hr1, i0, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
        · by_cases hu1 : u.val = 1
          · have : u = i1 := Fin.ext hu1; subst this
            have h1 : (⟨0, by omega⟩ : Fin (n + 1)).succAbove i1 = ⟨2, by omega⟩ := by
              ext; rw [hsucc]; simp [i1]
            rw [h1, (hρ_eval ⟨2, by omega⟩).2.2.1 rfl]
            simp [hr1, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
          · by_cases hu2 : u.val = 2
            · have : u = i2 := Fin.ext hu2; subst this
              have h1 : (⟨0, by omega⟩ : Fin (n + 1)).succAbove i2 = ⟨3, by omega⟩ := by
                ext; rw [hsucc]; simp [i2]
              rw [h1, (hρ_eval ⟨3, by omega⟩).2.2.2.1 rfl]
              simp [hr1, i2, i3]
            · by_cases hu3 : u.val = 3
              · have : u = i3 := Fin.ext hu3; subst this
                have h1 : (⟨0, by omega⟩ : Fin (n + 1)).succAbove i3 = ⟨4, by omega⟩ := by
                  ext; rw [hsucc]; simp [i3]
                rw [h1, (hρ_eval ⟨4, by omega⟩).2.2.2.2.1 rfl]
                simp [hr1, i2, i3]
              · have h4 : 4 ≤ u.val := by omega
                have hne2 : u ≠ i2 := fun h => hu2 (congrArg Fin.val h)
                have hne3 : u ≠ i3 := fun h => hu3 (congrArg Fin.val h)
                have h1 : ((⟨0, by omega⟩ : Fin (n + 1)).succAbove u).val = u.val + 1 := by
                  rw [hsucc]; simp
                rw [(hρ_eval _).2.2.2.2.2 (by omega), Equiv.swap_apply_of_ne_of_ne hne2 hne3, h1]
                simp only [hr1, Nat.add_sub_cancel]
                split_ifs <;> omega
      · exact Equiv.Perm.sign_swap (by simp [i2, i3, Fin.ext_iff])
    · by_cases hr2 : r = 2
      · apply hbad_sign ⟨3, by omega⟩ (Equiv.swap i0 i1)
        · apply hdel_eq_of_val
          intro u
          have hρ3 : (ρ ⟨3, by omega⟩).val = 4 := by
            have := (hρ_eval ⟨3, by omega⟩).2.2.2.1 rfl; simp [hr2] at this; exact this
          rw [hsucc, hρ3]
          by_cases hu0 : u.val = 0
          · have : u = i0 := Fin.ext hu0; subst this
            have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i0 = ⟨0, by omega⟩ := by
              ext; rw [hsucc]; simp [i0]
            rw [h1, (hρ_eval ⟨0, by omega⟩).1 rfl]
            simp [hr2, i0, i1]
          · by_cases hu1 : u.val = 1
            · have : u = i1 := Fin.ext hu1; subst this
              have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i1 = ⟨1, by omega⟩ := by
                ext; rw [hsucc]; simp [i1]
              rw [h1, (hρ_eval ⟨1, by omega⟩).2.1 rfl]
              simp [hr2, i0, i1]
            · by_cases hu2 : u.val = 2
              · have : u = i2 := Fin.ext hu2; subst this
                have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i2 = ⟨2, by omega⟩ := by
                  ext; rw [hsucc]; simp [i2]
                rw [h1, (hρ_eval ⟨2, by omega⟩).2.2.1 rfl]
                simp [hr2, i0, i1, i2, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
              · by_cases hu3 : u.val = 3
                · have : u = i3 := Fin.ext hu3; subst this
                  have h1 : (⟨3, by omega⟩ : Fin (n + 1)).succAbove i3 = ⟨4, by omega⟩ := by
                    ext; rw [hsucc]; simp [i3]
                  rw [h1, (hρ_eval ⟨4, by omega⟩).2.2.2.2.1 rfl]
                  simp [hr2, i0, i1, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
                · have h4 : 4 ≤ u.val := by omega
                  have hne0 : u ≠ i0 := fun h => hu0 (congrArg Fin.val h)
                  have hne1 : u ≠ i1 := fun h => hu1 (congrArg Fin.val h)
                  have h1 : ((⟨3, by omega⟩ : Fin (n + 1)).succAbove u).val = u.val + 1 := by
                    rw [hsucc]; simp only [show ¬ u.val < 3 by omega, ↓reduceIte]
                  rw [(hρ_eval _).2.2.2.2.2 (by omega), Equiv.swap_apply_of_ne_of_ne hne0 hne1, h1]
                  simp only [hr2, Nat.add_sub_cancel]
                  split_ifs <;> omega
        · exact Equiv.Perm.sign_swap (by simp [i0, i1, Fin.ext_iff])
      · by_cases hr3 : r = 3
        · apply hbad_sign ⟨4, by omega⟩ (Equiv.swap i0 i1)
          · apply hdel_eq_of_val
            intro u
            have hρ4 : (ρ ⟨4, by omega⟩).val = 2 := by
              have := (hρ_eval ⟨4, by omega⟩).2.2.2.2.1 rfl; simp [hr3] at this; exact this
            rw [hsucc, hρ4]
            by_cases hu0 : u.val = 0
            · have : u = i0 := Fin.ext hu0; subst this
              have h1 : (⟨4, by omega⟩ : Fin (n + 1)).succAbove i0 = ⟨0, by omega⟩ := by
                ext; rw [hsucc]; simp [i0]
              rw [h1, (hρ_eval ⟨0, by omega⟩).1 rfl]
              simp [hr3, i0, i1]
            · by_cases hu1 : u.val = 1
              · have : u = i1 := Fin.ext hu1; subst this
                have h1 : (⟨4, by omega⟩ : Fin (n + 1)).succAbove i1 = ⟨1, by omega⟩ := by
                  ext; rw [hsucc]; simp [i1]
                rw [h1, (hρ_eval ⟨1, by omega⟩).2.1 rfl]
                simp [hr3, i0, i1]
              · by_cases hu2 : u.val = 2
                · have : u = i2 := Fin.ext hu2; subst this
                  have h1 : (⟨4, by omega⟩ : Fin (n + 1)).succAbove i2 = ⟨2, by omega⟩ := by
                    ext; rw [hsucc]; simp [i2]
                  rw [h1, (hρ_eval ⟨2, by omega⟩).2.2.1 rfl]
                  simp [hr3, i0, i1, i2, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
                · by_cases hu3 : u.val = 3
                  · have : u = i3 := Fin.ext hu3; subst this
                    have h1 : (⟨4, by omega⟩ : Fin (n + 1)).succAbove i3 = ⟨3, by omega⟩ := by
                      ext; rw [hsucc]; simp [i3]
                    rw [h1, (hρ_eval ⟨3, by omega⟩).2.2.2.1 rfl]
                    simp [hr3, i0, i1, i3, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
                  · have h4 : 4 ≤ u.val := by omega
                    have hne0 : u ≠ i0 := fun h => hu0 (congrArg Fin.val h)
                    have hne1 : u ≠ i1 := fun h => hu1 (congrArg Fin.val h)
                    have h1 : ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u).val = u.val + 1 := by
                      rw [hsucc]; simp only [show ¬ u.val < 4 by omega, ↓reduceIte]
                    rw [(hρ_eval _).2.2.2.2.2 (by omega), Equiv.swap_apply_of_ne_of_ne hne0 hne1, h1]
                    simp only [hr3, Nat.add_sub_cancel]
                    split_ifs <;> omega
          · exact Equiv.Perm.sign_swap (by simp [i0, i1, Fin.ext_iff])
        · have hr4 : 4 ≤ r := by omega
          let π₀ := delPerm ⟨0, by omega⟩ ρ
          let π₄ := delPerm ⟨4, by omega⟩ ρ
          let cyc4 : Equiv.Perm (Fin n) :=
            Equiv.swap i0 i1 * Equiv.swap i1 i2 * Equiv.swap i2 i3
          have hrel : π₄ * cyc4 = π₀ := by
            have hρ0 : (ρ ⟨0, by omega⟩).val = 1 := by
              have := (hρ_eval ⟨0, by omega⟩).1 rfl; simp only [show 1 < r by omega, ↓reduceIte] at this; exact this
            have hρ4 : (ρ ⟨4, by omega⟩).val = 2 := by
              have := (hρ_eval ⟨4, by omega⟩).2.2.2.2.1 rfl; simp only [show 2 < r by omega, ↓reduceIte] at this; exact this
            have hπ₀_val : ∀ u : Fin n,
                (π₀ u).val =
                  if u.val = 0 then 0
                  else if u.val = 1 then r - 1
                  else if u.val = 2 then 2
                  else if u.val = 3 then 1
                  else if u.val < r then u.val - 1 else u.val := by
              intro u
              have h1 : ((ρ ⟨0, by omega⟩).succAbove (π₀ u)).val =
                  (ρ ((⟨0, by omega⟩ : Fin (n + 1)).succAbove u)).val :=
                congrArg Fin.val (delPerm_apply_eq ⟨0, by omega⟩ ρ u)
              rw [hsucc, hρ0] at h1
              have hs0 : ((⟨0, by omega⟩ : Fin (n + 1)).succAbove u).val = u.val + 1 := by
                rw [hsucc]; simp
              by_cases hu0 : u.val = 0
              · rw [(hρ_eval _).2.1 (by omega)] at h1
                simp only [show 0 < r by omega, ↓reduceIte] at h1
                rw [hu0]; simp only [↓reduceIte]; (split_ifs at h1; omega)
              · by_cases hu1 : u.val = 1
                · rw [(hρ_eval _).2.2.1 (by omega)] at h1
                  rw [hu1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; split_ifs at h1 <;> omega
                · by_cases hu2 : u.val = 2
                  · rw [(hρ_eval _).2.2.2.1 (by omega)] at h1
                    simp only [show 3 < r by omega, ↓reduceIte] at h1
                    rw [hu2]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                      ↓reduceIte]; split_ifs at h1 <;> omega
                  · by_cases hu3 : u.val = 3
                    · rw [(hρ_eval _).2.2.2.2.1 (by omega)] at h1
                      simp only [show 2 < r by omega, ↓reduceIte] at h1
                      rw [hu3]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; split_ifs at h1 <;> omega
                    · rw [(hρ_eval _).2.2.2.2.2 (by omega)] at h1
                      simp only [hu0, hu1, hu2, hu3, ↓reduceIte]
                      rw [hs0] at h1
                      simp only [Nat.add_sub_cancel] at h1
                      split_ifs at h1 ⊢ <;> omega
            have hπ₄_val : ∀ u : Fin n,
                (π₄ u).val =
                  if u.val = 0 then 1
                  else if u.val = 1 then 0
                  else if u.val = 2 then r - 1
                  else if u.val = 3 then 2
                  else if u.val < r then u.val - 1 else u.val := by
              intro u
              have h1 : ((ρ ⟨4, by omega⟩).succAbove (π₄ u)).val =
                  (ρ ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u)).val :=
                congrArg Fin.val (delPerm_apply_eq ⟨4, by omega⟩ ρ u)
              rw [hsucc, hρ4] at h1
              by_cases hu0 : u.val = 0
              · have hs : ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u).val = 0 := by
                  rw [hsucc]; simp [hu0]
                rw [(hρ_eval _).1 hs] at h1
                simp only [show 1 < r by omega, ↓reduceIte] at h1
                rw [hu0]; simp only [↓reduceIte]; split_ifs at h1 <;> omega
              · by_cases hu1 : u.val = 1
                · have hs : ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u).val = 1 := by
                    rw [hsucc]; simp [hu1]
                  rw [(hρ_eval _).2.1 hs] at h1
                  simp only [show 0 < r by omega, ↓reduceIte] at h1
                  rw [hu1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; (split_ifs at h1; omega)
                · by_cases hu2 : u.val = 2
                  · have hs : ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u).val = 2 := by
                      rw [hsucc]; simp [hu2]
                    rw [(hρ_eval _).2.2.1 hs] at h1
                    rw [hu2]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                      ↓reduceIte]; split_ifs at h1 <;> omega
                  · by_cases hu3 : u.val = 3
                    · have hs : ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u).val = 3 := by
                        rw [hsucc]; simp [hu3]
                      rw [(hρ_eval _).2.2.2.1 hs] at h1
                      simp only [show 3 < r by omega, ↓reduceIte] at h1
                      rw [hu3]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; split_ifs at h1 <;> omega
                    · have hs : ((⟨4, by omega⟩ : Fin (n + 1)).succAbove u).val = u.val + 1 := by
                        rw [hsucc]; have : ¬ u.val < 4 := by omega
                        simp [this]
                      rw [(hρ_eval _).2.2.2.2.2 (by omega)] at h1
                      simp only [hu0, hu1, hu2, hu3, ↓reduceIte]
                      rw [hs] at h1
                      simp only [Nat.add_sub_cancel] at h1
                      split_ifs at h1 ⊢ <;> omega
            have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
            have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
            have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
            have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
            have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
            have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
            ext u
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            by_cases hu0 : u.val = 0
            · have : u = i0 := Fin.ext hu0; subst this
              have hc : cyc4 i0 = i1 := by
                change Equiv.swap i0 i1 (Equiv.swap i1 i2 (Equiv.swap i2 i3 i0)) = i1
                rw [Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_of_ne_of_ne h01 h02,
                  Equiv.swap_apply_left]
              rw [hc, hπ₄_val i1, hπ₀_val i0]; simp [i0, i1]
            · by_cases hu1 : u.val = 1
              · have : u = i1 := Fin.ext hu1; subst this
                have hc : cyc4 i1 = i2 := by
                  change Equiv.swap i0 i1 (Equiv.swap i1 i2 (Equiv.swap i2 i3 i1)) = i2
                  rw [Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
                rw [hc, hπ₄_val i2, hπ₀_val i1]; simp [i1, i2]
              · by_cases hu2 : u.val = 2
                · have : u = i2 := Fin.ext hu2; subst this
                  have hc : cyc4 i2 = i3 := by
                    change Equiv.swap i0 i1 (Equiv.swap i1 i2 (Equiv.swap i2 i3 i2)) = i3
                    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm,
                      Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
                  rw [hc, hπ₄_val i3, hπ₀_val i2]; simp [i2, i3]
                · by_cases hu3 : u.val = 3
                  · have : u = i3 := Fin.ext hu3; subst this
                    have hc : cyc4 i3 = i0 := by
                      change Equiv.swap i0 i1 (Equiv.swap i1 i2 (Equiv.swap i2 i3 i3)) = i0
                      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
                    rw [hc, hπ₄_val i0, hπ₀_val i3]; simp [i0, i3]
                  · have hne0 : u ≠ i0 := fun h => hu0 (congrArg Fin.val h)
                    have hne1 : u ≠ i1 := fun h => hu1 (congrArg Fin.val h)
                    have hne2 : u ≠ i2 := fun h => hu2 (congrArg Fin.val h)
                    have hne3 : u ≠ i3 := fun h => hu3 (congrArg Fin.val h)
                    have hc : cyc4 u = u := by
                      simp [cyc4, Equiv.swap_apply_of_ne_of_ne hne2 hne3,
                        Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                        Equiv.swap_apply_of_ne_of_ne hne0 hne1]
                    rw [hc, hπ₄_val u, hπ₀_val u]
                    simp [hu0, hu1, hu2, hu3]
          have hsign_c : Equiv.Perm.sign cyc4 = -1 := by
            have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
            have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
            have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
            rw [show cyc4 = Equiv.swap i0 i1 * Equiv.swap i1 i2 * Equiv.swap i2 i3 from rfl,
              map_mul, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12,
              Equiv.Perm.sign_swap h23]
            rfl
          have h1 := congrArg Equiv.Perm.sign hrel
          rw [map_mul, hsign_del ⟨4, by omega⟩, hsign_del ⟨0, by omega⟩, hsign_c] at h1
          exact absurd h1 (by decide)

/-! #### Step 3: Classification of `P H 4` when `P H 3 = ⊤` -/

private def D4 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.centralizer {Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3}

private lemma le_AutSep_of_P4_le_D4 {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (hP4 : P H 4 ≤ D4) : H ≤ AutSep := by
  intro g hg
  have h4same : ∀ a b c d : ℚ, a < b → b < c → c < d →
      (Cyc (g a) (g b) (g c) ↔ Cyc (g a) (g b) (g d)) ∧
      (Cyc (g a) (g b) (g c) ↔ Cyc (g a) (g c) (g d)) ∧
      (Cyc (g a) (g b) (g c) ↔ Cyc (g b) (g c) (g d)) := by
    intro a b c d hab hbc hcd
    let f : Fin 4 → ℚ := ![a, b, c, d]
    have hf : StrictMono f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> linarith
    obtain ⟨π, hπord⟩ := exists_relOrder_perm (g.injective.comp hf.injective)
    have hπD : π ∈ D4 := hP4 (mem_P_of_relOrder hOrd hf hg hπord)
    have hcomm : π * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) =
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) * π :=
      (Subgroup.mem_centralizer_iff.mp hπD _ rfl).symm
    have hcyc_iff : ∀ i j k : Fin 4,
        Cyc (g (f i)) (g (f j)) (g (f k)) ↔
          ((π i < π j ∧ π j < π k) ∨ (π j < π k ∧ π k < π i) ∨ (π k < π i ∧ π i < π j)) := by
      intro i j k
      simp only [Function.comp_apply] at hπord
      simp only [Cyc, hπord]
    have hfin : ∀ π : Equiv.Perm (Fin 4),
        π * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) =
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) * π →
        let c := fun i j k : Fin 4 =>
          (π i < π j ∧ π j < π k) ∨ (π j < π k ∧ π k < π i) ∨ (π k < π i ∧ π i < π j)
        (c 0 1 2 ↔ c 0 1 3) ∧ (c 0 1 2 ↔ c 0 2 3) ∧ (c 0 1 2 ↔ c 1 2 3) := by
      decide
    have hres := hfin π hcomm
    refine ⟨?_, ?_, ?_⟩
    · change Cyc (g (f 0)) (g (f 1)) (g (f 2)) ↔ Cyc (g (f 0)) (g (f 1)) (g (f 3))
      rw [hcyc_iff 0 1 2, hcyc_iff 0 1 3]; exact hres.1
    · change Cyc (g (f 0)) (g (f 1)) (g (f 2)) ↔ Cyc (g (f 0)) (g (f 2)) (g (f 3))
      rw [hcyc_iff 0 1 2, hcyc_iff 0 2 3]; exact hres.2.1
    · change Cyc (g (f 0)) (g (f 1)) (g (f 2)) ↔ Cyc (g (f 1)) (g (f 2)) (g (f 3))
      rw [hcyc_iff 0 1 2, hcyc_iff 1 2 3]; exact hres.2.2
  -- Define sign of g on any 3-element Finset T of ℚ
  let pres3 : Finset ℚ → Prop := fun T =>
    ∃ a b c : ℚ, a < b ∧ b < c ∧ T = {a, b, c} ∧ Cyc (g a) (g b) (g c)
  have htriple_unique : ∀ {a b c a' b' c' : ℚ}, a < b → b < c → a' < b' → b' < c' →
      ({a, b, c} : Finset ℚ) = {a', b', c'} → a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' hab hbc hab' hbc' hEq
    have hm1 : ({a, b, c} : Finset ℚ).min' (by simp) = a := by
      apply le_antisymm
      · exact Finset.min'_le _ a (by simp)
      · rw [Finset.le_min'_iff]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> linarith
    have hm2 : ({a', b', c'} : Finset ℚ).min' (by simp) = a' := by
      apply le_antisymm
      · exact Finset.min'_le _ a' (by simp)
      · rw [Finset.le_min'_iff]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> linarith
    have ha : a = a' := by rw [← hm1, ← hm2]; congr 1
    subst ha
    have hM1 : ({a, b, c} : Finset ℚ).max' (by simp) = c := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> linarith
      · exact Finset.le_max' _ c (by simp)
    have hM2 : ({a, b', c'} : Finset ℚ).max' (by simp) = c' := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> linarith
      · exact Finset.le_max' _ c' (by simp)
    have hc : c = c' := by rw [← hM1, ← hM2]; congr 1
    subst hc
    have hbmem : b ∈ ({a, b', c} : Finset ℚ) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
    rcases hbmem with rfl | rfl | rfl
    · linarith
    · exact ⟨rfl, rfl, rfl⟩
    · linarith
  have hpres3_iff : ∀ {a b c : ℚ}, a < b → b < c → (pres3 {a, b, c} ↔ Cyc (g a) (g b) (g c)) := by
    intro a b c hab hbc
    constructor
    · rintro ⟨a', b', c', hab', hbc', hEq, hcyc⟩
      obtain ⟨rfl, rfl, rfl⟩ := htriple_unique hab hbc hab' hbc' hEq
      exact hcyc
    · intro hcyc
      exact ⟨a, b, c, hab, hbc, rfl, hcyc⟩
  have h4set : ∀ T₁ T₂ : Finset ℚ, T₁.card = 3 → T₂.card = 3 → (T₁ ∪ T₂).card = 4 →
      (pres3 T₁ ↔ pres3 T₂) := by
    intro T₁ T₂ h1 h2 hu
    let U := T₁ ∪ T₂
    let e : Fin 4 ↪o ℚ := U.orderEmbOfFin hu
    let a := e 0; let b := e 1; let c := e 2; let d := e 3
    have hab : a < b := e.strictMono (by decide)
    have hbc : b < c := e.strictMono (by decide)
    have hcd : c < d := e.strictMono (by decide)
    have hUeq : U = {a, b, c, d} := by
      ext x
      constructor
      · intro hx
        have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin U hu]; exact hx
        rcases this with ⟨i, rfl⟩
        fin_cases i <;> simp [a, b, c, d]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          exact Finset.orderEmbOfFin_mem U hu _
    have hsub3 : ∀ T : Finset ℚ, T.card = 3 → T ⊆ U →
        (pres3 T ↔ Cyc (g a) (g b) (g c)) := by
      intro T hTc hTU
      have hcomp : (U \ T).card = 1 := by
        rw [Finset.card_sdiff_of_subset hTU, hu, hTc]
      rcases Finset.card_eq_one.mp hcomp with ⟨z, hz⟩
      have hzUT : z ∈ U \ T := by rw [hz]; exact Finset.mem_singleton_self z
      have hzU : z ∈ U := (Finset.mem_sdiff.mp hzUT).1
      have hznotT : z ∉ T := (Finset.mem_sdiff.mp hzUT).2
      have hTeq : T = U.erase z := by
        ext x
        constructor
        · intro hx
          refine Finset.mem_erase.mpr ⟨?_, hTU hx⟩
          intro hxz; exact hznotT (hxz ▸ hx)
        · intro hx
          have hx' := Finset.mem_erase.mp hx
          by_contra hxT
          have : x ∈ U \ T := Finset.mem_sdiff.mpr ⟨hx'.2, hxT⟩
          rw [hz, Finset.mem_singleton] at this
          exact hx'.1 this
      rw [hUeq] at hzU hTeq
      have hne_ab : a ≠ b := ne_of_lt hab
      have hne_ac : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have hne_ad : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hne_bc : b ≠ c := ne_of_lt hbc
      have hne_bd : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have hne_cd : c ≠ d := ne_of_lt hcd
      have h4 := h4same a b c d hab hbc hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
      rcases hzU with rfl | rfl | rfl | rfl
      · have hT : T = {b, c, d} := by
          rw [hTeq]; ext x; simp; grind
        rw [hT, hpres3_iff hbc hcd]; exact h4.2.2.symm
      · have hT : T = {a, c, d} := by
          rw [hTeq]; ext x; simp; grind
        rw [hT, hpres3_iff (lt_trans hab hbc) hcd]; exact h4.2.1.symm
      · have hT : T = {a, b, d} := by
          rw [hTeq]; ext x; simp; grind
        rw [hT, hpres3_iff hab (lt_trans hbc hcd)]; exact h4.1.symm
      · have hT : T = {a, b, c} := by
          rw [hTeq]; ext x; simp; grind
        rw [hT, hpres3_iff hab hbc]
    exact (hsub3 T₁ h1 Finset.subset_union_left).trans (hsub3 T₂ h2 Finset.subset_union_right).symm
  have hall_same : ∀ k : ℕ, ∀ T₁ T₂ : Finset ℚ, T₁.card = 3 → T₂.card = 3 →
      (T₁ \ T₂).card ≤ k → (pres3 T₁ ↔ pres3 T₂) := by
    intro k
    induction k with
    | zero =>
      intro T₁ T₂ h1 h2 hs
      have hem : T₁ \ T₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      have hsub : T₁ ⊆ T₂ := Finset.sdiff_eq_empty_iff_subset.mp hem
      have hEq : T₁ = T₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hEq]
    | succ k ih =>
      intro T₁ T₂ h1 h2 hs
      by_cases h0 : (T₁ \ T₂).card = 0
      · exact ih T₁ T₂ h1 h2 (by omega)
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have h21 : 0 < (T₂ \ T₁).card := by
          have := Finset.card_sdiff_add_card_inter T₁ T₂
          have := Finset.card_sdiff_add_card_inter T₂ T₁
          rw [Finset.inter_comm] at this
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp h21
        have hx1 : x ∈ T₁ := (Finset.mem_sdiff.mp hx).1
        have hx2 : x ∉ T₂ := (Finset.mem_sdiff.mp hx).2
        have hy2 : y ∈ T₂ := (Finset.mem_sdiff.mp hy).1
        have hy1 : y ∉ T₁ := (Finset.mem_sdiff.mp hy).2
        let T' : Finset ℚ := insert y (T₁.erase x)
        have hy_er : y ∉ T₁.erase x := fun h => hy1 (Finset.mem_of_mem_erase h)
        have hT'c : T'.card = 3 := by
          rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hx1, h1]
        have hu4 : (T₁ ∪ T').card = 4 := by
          have hU : T₁ ∪ T' = insert y T₁ := by
            ext z
            simp only [T', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [hU, Finset.card_insert_of_notMem hy1, h1]
        have hs' : (T' \ T₂).card ≤ k := by
          have hsd : T' \ T₂ = (T₁ \ T₂).erase x := by
            ext z
            simp only [T', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hzx, hz1⟩, hz2⟩
              · exact (hz2 hy2).elim
              · exact ⟨hzx, hz1, hz2⟩
            · rintro ⟨hzx, hz1, hz2⟩
              exact ⟨Or.inr ⟨hzx, hz1⟩, hz2⟩
          rw [hsd, Finset.card_erase_of_mem hx]
          omega
        exact (h4set T₁ T' h1 hT'c hu4).trans (ih T' T₂ hT'c h2 hs')
  let T₀ : Finset ℚ := {0, 1, 2}
  have hT₀ : T₀.card = 3 := by decide
  have hsorted : ∀ x y z : ℚ, Cyc x y z →
      (pres3 {x, y, z} ↔ Cyc (g x) (g y) (g z)) := by
    intro x y z hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpres3_iff h1 h2
    · have hset : ({x, y, z} : Finset ℚ) = {y, z, x} := by ext w; simp; tauto
      rw [hset, hpres3_iff h1 h2]
      exact ⟨fun h => cyc_rotate (cyc_rotate h), fun h => cyc_rotate h⟩
    · have hset : ({x, y, z} : Finset ℚ) = {z, x, y} := by ext w; simp; tauto
      rw [hset, hpres3_iff h1 h2]
      exact ⟨fun h => cyc_rotate h, fun h => cyc_rotate (cyc_rotate h)⟩
  by_cases hp0 : pres3 T₀
  · left
    intro x y z hc
    obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
    have hT : ({x, y, z} : Finset ℚ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hp := (hall_same 3 T₀ {x, y, z} hT₀ hT (by
      have := Finset.card_le_card (Finset.sdiff_subset (s := T₀) (t := {x, y, z}))
      omega)).mp hp0
    exact (hsorted x y z hc).mp hp
  · right
    intro x y z hc
    obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
    have hT : ({x, y, z} : Finset ℚ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hnp : ¬ pres3 {x, y, z} := fun hp => hp0 <|
      (hall_same 3 T₀ {x, y, z} hT₀ hT (by
        have := Finset.card_le_card (Finset.sdiff_subset (s := T₀) (t := {x, y, z}))
        omega)).mpr hp
    have hnotc : ¬ Cyc (g x) (g y) (g z) := fun h => hnp ((hsorted x y z hc).mpr h)
    have hg1 : g x ≠ g y := fun h => hxy (g.injective h)
    have hg2 : g y ≠ g z := fun h => hyz (g.injective h)
    have hg3 : g x ≠ g z := fun h => hxz (g.injective h)
    exact (cyc_or_rev hg1 hg2 hg3).resolve_left hnotc

private lemma P4_le_D4_or_eq_top {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (hP3 : P H 3 = ⊤) : P H 4 ≤ D4 ∨ P H 4 = ⊤ := by
  classical
  let K := P H 4
  have hdel3 : ∀ j : Fin 4, ∀ σ : Equiv.Perm (Fin 3), ∃ π ∈ K, delPerm j π = σ := by
    intro j σ
    exact del_surj hOrd j (by rw [hP3]; trivial)
  have hcard_ge : 6 ≤ Fintype.card K := by
    have hsurj : Function.Surjective (fun π : K => delPerm (3 : Fin 4) π.1) := by
      intro σ
      obtain ⟨π, hπ, hEq⟩ := hdel3 3 σ
      exact ⟨⟨π, hπ⟩, hEq⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simpa [Fintype.card_perm, Nat.factorial] using this
  have hdvd : Fintype.card K ∣ 24 := by
    simpa [Fintype.card_perm, Nat.factorial] using Subgroup.card_subgroup_dvd_card K
  have hcard_cases : Fintype.card K = 6 ∨ Fintype.card K = 8 ∨
      Fintype.card K = 12 ∨ Fintype.card K = 24 := by
    rcases hdvd with ⟨q, hq⟩
    have hq_le : q ≤ 4 := by nlinarith
    interval_cases q <;> omega
  rcases hcard_cases with h6 | h8 | h12 | h24
  · -- Order 6: K fixes a point of Fin 4, impossible by hdel3
    exfalso
    have h3dvd : 3 ∣ Fintype.card K := by omega
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
    have hc3 : c.1.IsThreeCycle := by
      have hord : orderOf c.1 = 3 := by simpa [Subgroup.orderOf_mk] using hc
      have hle : c.1.support.card ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
      have hcyc : c.1.IsCycle := Equiv.Perm.isCycle_of_prime_order
        (by rw [hord]; decide) (by rw [hord]; omega)
      have hsc : c.1.support.card = 3 := by rw [← hcyc.orderOf, hord]
      exact _root_.card_support_eq_three_iff.mp hsc
    have hex_fix : ∃ i₀ : Fin 4, ∀ π ∈ K, π i₀ = i₀ := by
      by_contra hnofix
      push Not at hnofix
      obtain ⟨x, hx⟩ := hc3.isCycle.nonempty_support
      let O := MulAction.orbit K x
      have hO3 : 3 ≤ Fintype.card O := by
        have hsub : ∀ y ∈ c.1.support, y ∈ O := by
          intro y hy
          have hsame : c.1.SameCycle x y :=
            hc3.isCycle.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
          rcases hsame with ⟨m, rfl⟩
          exact ⟨c ^ m, by simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩
        have hle := Fintype.card_le_of_injective
          (fun y : c.1.support => (⟨y.1, hsub y.1 y.2⟩ : O))
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : O → Fin 4) h))
        rw [Fintype.card_coe, hc3.card_support] at hle
        exact hle
      have hOdvd : Fintype.card O ∣ 6 := by
        have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K x
        rw [h6] at hmul
        exact ⟨Fintype.card (MulAction.stabilizer K x), hmul.symm⟩
      have hOle : Fintype.card O ≤ 4 := by
        have := Fintype.card_subtype_le (fun y : Fin 4 => y ∈ O)
        simpa using this
      have hOeq3 : Fintype.card O = 3 := by
        rcases hOdvd with ⟨q, hq⟩
        have : q ≤ 2 := by nlinarith
        interval_cases q <;> omega
      have hcompl : (Finset.univ.filter fun y : Fin 4 => y ∉ O).card = 1 := by
        have h1 : (Finset.univ.filter fun y : Fin 4 => y ∈ O).card = 3 := by
          simpa [Fintype.card_subtype] using hOeq3
        have hdisj : Disjoint (Finset.univ.filter fun y : Fin 4 => y ∈ O)
            (Finset.univ.filter fun y : Fin 4 => y ∉ O) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hunion : (Finset.univ.filter fun y : Fin 4 => y ∈ O) ∪
            (Finset.univ.filter fun y : Fin 4 => y ∉ O) = Finset.univ := by
          ext y; simp [em]
        have h2 := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, h1] at h2
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcompl
      obtain ⟨π, hπK, hπne⟩ := hnofix i₀
      have hi₀mem : i₀ ∈ Finset.univ.filter (fun y : Fin 4 => y ∉ O) := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hi₀not : i₀ ∉ O := (Finset.mem_filter.mp hi₀mem).2
      have hπi₀_not : π i₀ ∉ O := by
        intro hmem
        rcases hmem with ⟨⟨g, hgK⟩, hgEq⟩
        apply hi₀not
        refine ⟨⟨π⁻¹ * g, K.mul_mem (K.inv_mem hπK) hgK⟩, ?_⟩
        simp only [Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.Perm.coe_mul, Function.comp_apply]
        have hgEq' : g x = π i₀ := hgEq
        rw [hgEq']
        exact Equiv.symm_apply_apply π i₀
      have hmem2 : π i₀ ∈ Finset.univ.filter (fun y : Fin 4 => y ∉ O) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπi₀_not⟩
      rw [hi₀, Finset.mem_singleton] at hmem2
      exact hπne hmem2
    rcases hex_fix with ⟨i₀, hi₀⟩
    have hs30 : (3 : Fin 4).succAbove 0 = 0 := by decide
    have hs31 : (3 : Fin 4).succAbove 1 = 1 := by decide
    have hs32 : (3 : Fin 4).succAbove 2 = 2 := by decide
    have hs00 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have hs01 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have hs02 : (0 : Fin 4).succAbove 2 = 3 := by decide
    fin_cases i₀
    · have hi0 : ∀ π ∈ K, π 0 = 0 := hi₀
      obtain ⟨π, hπK, hdel⟩ := hdel3 3 (Equiv.swap 0 2)
      have h20 : π 2 < π 0 := by
        have hlt : Equiv.swap (0 : Fin 3) 2 2 < Equiv.swap (0 : Fin 3) 2 0 := by decide
        have h1 := (delPerm_lt_iff (3 : Fin 4) π 2 0).mp (by rw [hdel]; exact hlt)
        rwa [hs32, hs30] at h1
      rw [hi0 π hπK] at h20
      exact not_lt.mpr (Fin.zero_le _) h20
    · have hi1 : ∀ π ∈ K, π 1 = 1 := hi₀
      let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      obtain ⟨π, hπK, hdel⟩ := hdel3 3 c3
      have h01 : π 0 < π 1 := by
        have hlt : c3 0 < c3 1 := by decide
        have h1 := (delPerm_lt_iff (3 : Fin 4) π 0 1).mp (by rw [hdel]; exact hlt)
        rwa [hs30, hs31] at h1
      have h21 : π 2 < π 1 := by
        have hlt : c3 2 < c3 1 := by decide
        have h1 := (delPerm_lt_iff (3 : Fin 4) π 2 1).mp (by rw [hdel]; exact hlt)
        rwa [hs32, hs31] at h1
      rw [hi1 π hπK] at h01 h21
      have hne : π 0 ≠ π 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (π.injective h)
      omega
    · have hi2 : ∀ π ∈ K, π 2 = 2 := hi₀
      let c3' : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
      obtain ⟨π, hπK, hdel⟩ := hdel3 0 c3'
      have h21 : π 2 < π 1 := by
        have hlt : c3' 1 < c3' 0 := by decide
        have h1 := (delPerm_lt_iff (0 : Fin 4) π 1 0).mp (by rw [hdel]; exact hlt)
        rwa [hs01, hs00] at h1
      have h23 : π 2 < π 3 := by
        have hlt : c3' 1 < c3' 2 := by decide
        have h1 := (delPerm_lt_iff (0 : Fin 4) π 1 2).mp (by rw [hdel]; exact hlt)
        rwa [hs01, hs02] at h1
      rw [hi2 π hπK] at h21 h23
      have hne : π 1 ≠ π 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (π.injective h)
      omega
    · have hi3 : ∀ π ∈ K, π 3 = 3 := hi₀
      obtain ⟨π, hπK, hdel⟩ := hdel3 0 (Equiv.swap 0 2)
      have h31 : π 3 < π 1 := by
        have hlt : Equiv.swap (0 : Fin 3) 2 2 < Equiv.swap (0 : Fin 3) 2 0 := by decide
        have h1 := (delPerm_lt_iff (0 : Fin 4) π 2 0).mp (by rw [hdel]; exact hlt)
        rwa [hs02, hs00] at h1
      rw [hi3 π hπK] at h31
      have hle : π 1 ≤ 3 := Fin.le_last _
      exact not_lt.mpr hle h31
  · -- Order 8: K fixes one of the 3 pairings in V_4 under conjugation
    let v01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let v02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let v03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    have hfix_pair : K ≤ Subgroup.centralizer {v01} ∨
        K ≤ Subgroup.centralizer {v02} ∨
        K ≤ Subgroup.centralizer {v03} := by
      have hconj_closed : ∀ π : Equiv.Perm (Fin 4), ∀ v ∈ ({v01, v02, v03} : Finset (Equiv.Perm (Fin 4))),
          π * v * π⁻¹ ∈ ({v01, v02, v03} : Finset (Equiv.Perm (Fin 4))) := by
        have h22 : ∀ τ : Equiv.Perm (Fin 4), τ * τ = 1 → (∀ x : Fin 4, τ x ≠ x) →
            τ = v01 ∨ τ = v02 ∨ τ = v03 := by decide
        intro π v hv
        have hv2 : v * v = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> decide
        have hvfpf : ∀ x : Fin 4, v x ≠ x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> decide
        have hc2 : (π * v * π⁻¹) * (π * v * π⁻¹) = 1 := by
          calc (π * v * π⁻¹) * (π * v * π⁻¹) = π * (v * v) * π⁻¹ := by group
            _ = π * 1 * π⁻¹ := by rw [hv2]
            _ = 1 := by group
        have hcfpf : ∀ x : Fin 4, (π * v * π⁻¹) x ≠ x := by
          intro x hEq
          have h1 : v (π⁻¹ x) = π⁻¹ x := by
            have h2 := congrArg (fun z => π⁻¹ z) hEq
            simpa [Equiv.Perm.coe_mul] using h2
          exact hvfpf (π⁻¹ x) h1
        have hres := h22 (π * v * π⁻¹) hc2 hcfpf
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hres
      by_contra hno
      push Not at hno
      rcases hno with ⟨h1, h2, h3⟩
      have hnotfix : ∀ v ∈ ({v01, v02, v03} : Finset (Equiv.Perm (Fin 4))),
          ∃ π ∈ K, π * v * π⁻¹ ≠ v := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · obtain ⟨π, hπK, hπC⟩ := SetLike.not_le_iff_exists.mp h1
          refine ⟨π, hπK, fun hEq => hπC (Subgroup.mem_centralizer_iff.mpr ?_)⟩
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          have := congrArg (· * π) hEq; simpa [mul_assoc] using this.symm
        · obtain ⟨π, hπK, hπC⟩ := SetLike.not_le_iff_exists.mp h2
          refine ⟨π, hπK, fun hEq => hπC (Subgroup.mem_centralizer_iff.mpr ?_)⟩
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          have := congrArg (· * π) hEq; simpa [mul_assoc] using this.symm
        · obtain ⟨π, hπK, hπC⟩ := SetLike.not_le_iff_exists.mp h3
          refine ⟨π, hπK, fun hEq => hπC (Subgroup.mem_centralizer_iff.mpr ?_)⟩
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          have := congrArg (· * π) hEq; simpa [mul_assoc] using this.symm
      let V : Finset (Equiv.Perm (Fin 4)) := {v01, v02, v03}
      let orb : Finset (Equiv.Perm (Fin 4)) :=
        Finset.univ.image (fun π : K => π.1 * v01 * π.1⁻¹)
      have horb_sub : orb ⊆ V := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨π, _, rfl⟩
        exact hconj_closed π.1 v01 (by simp)
      have horb_ge2 : 2 ≤ orb.card := by
        obtain ⟨π, hπK, hπne⟩ := hnotfix v01 (by simp)
        have hm1 : v01 ∈ orb := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
        have hm2 : π * v01 * π⁻¹ ∈ orb :=
          Finset.mem_image.mpr ⟨⟨π, hπK⟩, Finset.mem_univ _, rfl⟩
        have hpair : ({v01, π * v01 * π⁻¹} : Finset (Equiv.Perm (Fin 4))) ⊆ orb := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hpair
        rwa [Finset.card_pair hπne.symm] at hc
      have horb_dvd : orb.card ∣ 8 := by
        let S0 : Subgroup K :=
          { carrier := {π : K | π.1 * v01 * π.1⁻¹ = v01}
            one_mem' := by simp
            mul_mem' := fun {a b} ha hb => by
              have ha' : a.1 * v01 * a.1⁻¹ = v01 := ha
              have hb' : b.1 * v01 * b.1⁻¹ = v01 := hb
              change (a.1 * b.1) * v01 * (a.1 * b.1)⁻¹ = v01
              calc (a.1 * b.1) * v01 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * v01 * b.1⁻¹) * a.1⁻¹ := by group
                _ = a.1 * v01 * a.1⁻¹ := by rw [hb']
                _ = v01 := ha'
            inv_mem' := fun {a} ha => by
              have ha' : a.1 * v01 * a.1⁻¹ = v01 := ha
              change a.1⁻¹ * v01 * a.1⁻¹⁻¹ = v01
              have h1 := congrArg (fun z => a.1⁻¹ * z * a.1) ha'
              simpa [mul_assoc] using h1.symm }
        have hbij : Fintype.card (K ⧸ S0) = orb.card := by
          rw [← Fintype.card_coe orb]
          apply Fintype.card_of_bijective (f := Quotient.lift
            (fun π : K => (⟨π.1 * v01 * π.1⁻¹,
              Finset.mem_image.mpr ⟨π, Finset.mem_univ _, rfl⟩⟩ : orb)) (by
              intro a b hab
              have hmem : a⁻¹ * b ∈ S0 := QuotientGroup.leftRel_apply.mp hab
              apply Subtype.ext
              change a.1 * v01 * a.1⁻¹ = b.1 * v01 * b.1⁻¹
              have hm : (a.1⁻¹ * b.1) * v01 * (a.1⁻¹ * b.1)⁻¹ = v01 := hmem
              have h1 := congrArg (fun z => a.1 * z * a.1⁻¹) hm
              simpa [mul_assoc] using h1.symm))
          constructor
          · intro q₁ q₂ hEq
            induction q₁ using Quotient.inductionOn with | h a =>
            induction q₂ using Quotient.inductionOn with | h b =>
            apply Quotient.sound
            change (QuotientGroup.leftRel S0) a b
            rw [QuotientGroup.leftRel_apply]
            have h1 : a.1 * v01 * a.1⁻¹ = b.1 * v01 * b.1⁻¹ := congrArg Subtype.val hEq
            change (a.1⁻¹ * b.1) * v01 * (a.1⁻¹ * b.1)⁻¹ = v01
            have h2 := congrArg (fun z => a.1⁻¹ * z * a.1) h1
            simpa [mul_assoc] using h2.symm
          · rintro ⟨x, hx⟩
            rcases Finset.mem_image.mp hx with ⟨π, _, rfl⟩
            exact ⟨Quotient.mk _ π, rfl⟩
        rw [← hbij]
        have hmul := Subgroup.card_mul_index S0
        simp only [Subgroup.index, Nat.card_eq_fintype_card, h8] at hmul
        exact ⟨Fintype.card S0, by linarith⟩
      have hVc : V.card = 3 := by decide
      have horb_le3 : orb.card ≤ 3 := hVc ▸ Finset.card_le_card horb_sub
      have horb2 : orb.card = 2 := by
        rcases horb_dvd with ⟨q, hq⟩
        have : q ≤ 4 := by nlinarith
        interval_cases q <;> omega
      have hsdiff1 : (V \ orb).card = 1 := by
        rw [Finset.card_sdiff_of_subset horb_sub, hVc, horb2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff1
      have hwmem : w ∈ V \ orb := by rw [hw]; exact Finset.mem_singleton_self w
      have hwV : w ∈ V := (Finset.mem_sdiff.mp hwmem).1
      have hwnot : w ∉ orb := (Finset.mem_sdiff.mp hwmem).2
      obtain ⟨π, hπK, hπne⟩ := hnotfix w hwV
      have hπwV : π * w * π⁻¹ ∈ V := hconj_closed π w hwV
      have hπwnot : π * w * π⁻¹ ∉ orb := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨ρ, _, hEq⟩
        apply hwnot
        refine Finset.mem_image.mpr ⟨⟨π⁻¹ * ρ.1, K.mul_mem (K.inv_mem hπK) ρ.2⟩,
          Finset.mem_univ _, ?_⟩
        have h1 := congrArg (fun z => π⁻¹ * z * π) hEq
        simpa [mul_assoc] using h1
      have hmem3 : π * w * π⁻¹ ∈ V \ orb := Finset.mem_sdiff.mpr ⟨hπwV, hπwnot⟩
      rw [hw, Finset.mem_singleton] at hmem3
      exact hπne hmem3
    rcases hfix_pair with hC01 | hC02 | hC03
    · exfalso
      let c3' : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
      obtain ⟨π, hπK, hdel⟩ := hdel3 3 c3'
      have hcomm : π * v01 = v01 * π := (Subgroup.mem_centralizer_iff.mp (hC01 hπK) _ rfl).symm
      have hs30 : (3 : Fin 4).succAbove 0 = 0 := by decide
      have hs31 : (3 : Fin 4).succAbove 1 = 1 := by decide
      have hs32 : (3 : Fin 4).succAbove 2 = 2 := by decide
      have hlt1 : π 1 < π 2 := by
        have hlt : c3' 1 < c3' 2 := by decide
        have h1 := (delPerm_lt_iff (3 : Fin 4) π 1 2).mp (by rw [hdel]; exact hlt)
        rwa [hs31, hs32] at h1
      have hlt2 : π 2 < π 0 := by
        have hlt : c3' 2 < c3' 0 := by decide
        have h1 := (delPerm_lt_iff (3 : Fin 4) π 2 0).mp (by rw [hdel]; exact hlt)
        rwa [hs32, hs30] at h1
      have himp : ∀ π : Equiv.Perm (Fin 4),
          π * v01 = v01 * π → π 1 < π 2 → π 2 < π 0 → False := by decide
      exact himp π hcomm hlt1 hlt2
    · exact Or.inl hC02
    · exfalso
      have hC03card : Nat.card (Subgroup.centralizer ({v03} : Set (Equiv.Perm (Fin 4)))) = 8 := by
        rw [Equiv.Perm.nat_card_centralizer v03]
        have hct : v03.cycleType = {2, 2} := by
          have hd : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 3) (Equiv.swap 1 2) := by
            intro x; fin_cases x <;> decide
          rw [hd.cycleType_mul, Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 3, by decide, rfl⟩,
            Equiv.Perm.isSwap_iff_cycleType.mp ⟨1, 2, by decide, rfl⟩]
          rfl
        rw [hct]
        decide
      have hKeq : K = Subgroup.centralizer {v03} :=
        Subgroup.eq_of_le_of_card_ge hC03 (by rw [hC03card, Nat.card_eq_fintype_card, h8])
      have hv01K : v01 ∈ K := by
        rw [hKeq, Subgroup.mem_centralizer_iff]
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; decide
      obtain ⟨ρ, hρP, hρdel⟩ := del_surj hOrd (2 : Fin 5) hv01K
      have hρ_eq : ρ = liftPerm (2 : Fin 5) (ρ 2) v01 := eq_liftPerm_of_delPerm hρdel
      have hall : ∀ i : Fin 5, delPerm i ρ * v03 = v03 * delPerm i ρ := by
        intro i
        have hm : delPerm i ρ ∈ Subgroup.centralizer {v03} := hKeq ▸ del_mem hOrd i hρP
        exact (Subgroup.mem_centralizer_iff.mp hm _ rfl).symm
      have hcheck : ∀ r : Fin 5,
          let i : Fin 5 := if r.val ≤ 2 then 3 else 1
          ¬ (∃ τ : Equiv.Perm (Fin 4),
            τ * v03 = v03 * τ ∧
            ∀ a b : Fin 4, τ a < τ b ↔
              liftPerm (2 : Fin 5) r v01 (i.succAbove a) <
              liftPerm (2 : Fin 5) r v01 (i.succAbove b)) := by
        decide
      exact hcheck (ρ 2)
        ⟨delPerm (if (ρ 2).val ≤ 2 then 3 else 1) ρ,
          hall (if (ρ 2).val ≤ 2 then 3 else 1),
          fun a b => by rw [delPerm_lt_iff, ← hρ_eq]⟩
  · -- Order 12: index 2, so K = alternatingGroup (Fin 4), eliminated by P_ne_alternatingGroup
    exfalso
    have hidx : K.index = 2 := by
      have hmul := Subgroup.card_mul_index K
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        at hmul
      norm_num [Nat.factorial] at hmul
      rw [h12] at hmul
      omega
    exact P_ne_alternatingGroup hOrd (by omega) (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx)
  · exact Or.inr (Subgroup.eq_top_of_card_eq K (by simpa [Fintype.card_perm, Nat.factorial] using h24))

/-! #### Step 4: Induction step `P H k = ⊤ → P H (k + 1) = ⊤` for all `k ≥ 4` -/

private lemma P_transitive_of_prev_top {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    {k : ℕ} (hk : 4 ≤ k) (hPk : P H k = ⊤) :
    ∀ x y : Fin (k + 1), ∃ π ∈ P H (k + 1), π x = y := by
  classical
  let K := P H (k + 1)
  have hdel : ∀ j : Fin (k + 1), ∀ σ : Equiv.Perm (Fin k), ∃ π ∈ K, delPerm j π = σ :=
    fun j σ => del_surj hOrd j (by rw [hPk]; trivial)
  have hnofix : ∀ m : Fin (k + 1), ∃ π ∈ K, π m ≠ m := by
    intro m
    by_cases hm : m.val ≤ k - 2
    · let m' : Fin k := ⟨m.val, by omega⟩
      let lastk : Fin k := ⟨k - 1, by omega⟩
      let σ : Equiv.Perm (Fin k) := Equiv.swap m' lastk
      obtain ⟨π, hπK, hπdel⟩ := hdel (Fin.last k) σ
      refine ⟨π, hπK, fun hfix => ?_⟩
      have hm_lt : ∀ i : Fin k, i ≠ m' → π i.castSucc < π m := by
        intro i hi
        have hsi : σ i < σ m' := by
          simp only [σ, Equiv.swap_apply_left]
          have hne : σ i ≠ lastk := fun h => hi (σ.injective (by simpa [σ] using h))
          have hle : (σ i).val ≤ lastk.val := by have := (σ i).isLt; simp [lastk]; omega
          exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun hEq => hne (Fin.ext hEq)))
        have h1 := (delPerm_lt_iff (Fin.last k) π i m').mp (by rw [hπdel]; exact hsi)
        have hcast : ∀ u : Fin k, (Fin.last k).succAbove u = u.castSucc := fun u =>
          congrFun Fin.succAbove_last u
        rw [hcast i, hcast m'] at h1
        have hm'eq : m'.castSucc = m := Fin.ext rfl
        rwa [hm'eq] at h1
      let S : Finset (Fin (k + 1)) := (Finset.univ.erase m').image (fun i => π i.castSucc)
      have hSc : S.card = k - 1 := by
        dsimp only [S]
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective k (π.injective h)),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hSsub : S ⊆ Finset.univ.filter (fun z : Fin (k + 1) => z < m) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hfix ▸ hm_lt i (Finset.mem_erase.mp hi).1⟩
      have hfilt : (Finset.univ.filter (fun z : Fin (k + 1) => z < m)).card = m.val := by
        have hbij : (Finset.univ.filter (fun z : Fin (k + 1) => z < m)).card =
            (Finset.range m.val).card := by
          refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
          · intro z hz; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hz).2
          · intro z₁ _ z₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hSsub
      omega
    · have hm2 : 2 ≤ m.val := by omega
      let m' : Fin k := ⟨m.val - 1, by omega⟩
      let zeroK : Fin k := ⟨0, by omega⟩
      let σ : Equiv.Perm (Fin k) := Equiv.swap m' zeroK
      obtain ⟨π, hπK, hπdel⟩ := hdel (0 : Fin (k + 1)) σ
      refine ⟨π, hπK, fun hfix => ?_⟩
      have hm_lt : ∀ i : Fin k, i ≠ m' → π m < π i.succ := by
        intro i hi
        have hsi : σ m' < σ i := by
          simp only [σ, Equiv.swap_apply_left]
          have hne : σ i ≠ zeroK := fun h => hi (σ.injective (by simpa [σ] using h))
          have hle : zeroK.val ≤ (σ i).val := by simp [zeroK]
          exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun hEq => hne (Fin.ext hEq.symm)))
        have h1 := (delPerm_lt_iff (0 : Fin (k + 1)) π m' i).mp (by rw [hπdel]; exact hsi)
        have hsucc0 : ∀ u : Fin k, (0 : Fin (k + 1)).succAbove u = u.succ := fun u =>
          congrFun Fin.succAbove_zero u
        rw [hsucc0 m', hsucc0 i] at h1
        have hm'eq : m'.succ = m := Fin.ext (by simp [m']; omega)
        rwa [hm'eq] at h1
      let S : Finset (Fin (k + 1)) := (Finset.univ.erase m').image (fun i => π i.succ)
      have hSc : S.card = k - 1 := by
        dsimp only [S]
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective k (π.injective h)),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hSsub : S ⊆ Finset.univ.filter (fun z : Fin (k + 1) => m < z) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hfix ▸ hm_lt i (Finset.mem_erase.mp hi).1⟩
      have hfilt : (Finset.univ.filter (fun z : Fin (k + 1) => m < z)).card = k - m.val := by
        have hbij : (Finset.univ.filter (fun z : Fin (k + 1) => m < z)).card =
            (Finset.Ioo m.val (k + 1)).card := by
          refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
          · intro z hz
            rw [Finset.mem_Ioo]
            exact ⟨(Finset.mem_filter.mp hz).2, z.isLt⟩
          · intro z₁ _ z₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_Ioo] at hn
            exact ⟨⟨n, hn.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]
        omega
      have := Finset.card_le_card hSsub
      omega
  -- Show no nonempty proper K-invariant Finset O exists
  intro x y
  let O : Finset (Fin (k + 1)) := Finset.univ.filter (fun z => ∃ π ∈ K, π x = z)
  suffices hO : O = Finset.univ by
    have hy : y ∈ O := by rw [hO]; exact Finset.mem_univ y
    exact (Finset.mem_filter.mp hy).2
  by_contra hne
  have hOinv : ∀ π ∈ K, ∀ z ∈ O, π z ∈ O := by
    intro π hπ z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨ρ, hρ, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π * ρ, K.mul_mem hπ hρ, rfl⟩
  have hO_ne_empty : O.Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, K.one_mem, rfl⟩⟩
  have hOc_ne_empty : (Finset.univ \ O).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    apply hne
    ext z
    simp only [Finset.mem_univ, iff_true]
    by_contra hz
    have : z ∈ Finset.univ \ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
    rw [hem] at this
    exact Finset.notMem_empty z this
  have hOge2 : 2 ≤ O.card := by
    by_contra hlt
    have h1 : O.card = 1 := by have := hO_ne_empty.card_pos; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨π, hπK, hπne⟩ := hnofix a
    have hmem : π a ∈ O := hOinv π hπK a (by rw [ha]; simp)
    rw [ha, Finset.mem_singleton] at hmem
    exact hπne hmem
  have hOle : O.card ≤ k - 1 := by
    by_contra hgt
    have h1 : (Finset.univ \ O).card = 1 := by
      have hsub : O ⊆ Finset.univ := Finset.subset_univ O
      have hs := Finset.card_sdiff_of_subset hsub
      have hpos := hOc_ne_empty.card_pos
      simp only [Finset.card_univ, Fintype.card_fin] at hs
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨π, hπK, hπne⟩ := hnofix a
    have hanot : a ∉ O := (Finset.mem_sdiff.mp (by rw [ha]; simp)).2
    have hπanot : π a ∉ O := fun hmem =>
      hanot (by simpa using hOinv π⁻¹ (K.inv_mem hπK) (π a) hmem)
    have hmem : π a ∈ Finset.univ \ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hπanot⟩
    rw [ha, Finset.mem_singleton] at hmem
    exact hπne hmem
  obtain ⟨j, hj⟩ := hOc_ne_empty
  have hjnot : j ∉ O := (Finset.mem_sdiff.mp hj).2
  let s := O.card
  let A : Finset (Fin k) := Finset.univ.filter (fun i => j.succAbove i ∈ O)
  have hAc : A.card = s := by
    have hbij : A.card = O.card := by
      refine Finset.card_bij (fun i _ => j.succAbove i) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.succAbove_right_injective h
      · intro z hz
        have hzj : z ≠ j := fun h => hjnot (h ▸ hz)
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hzj
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hz⟩, hi⟩
    exact hbij
  -- Every s-subset T of Fin k is obtained from O by deleting some element r ∉ O
  let eraseO : Fin (k + 1) → Finset (Fin k) := fun r =>
    Finset.univ.filter (fun u => r.succAbove u ∈ O)
  have hcover : (Finset.univ : Finset (Fin k)).powersetCard s ⊆
      (Finset.univ \ O).image eraseO := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hTc⟩
    have hcard_eq : Fintype.card A = Fintype.card T := by simp [hAc, hTc]
    have hcard_compl : Fintype.card {x : Fin k // x ∉ A} = Fintype.card {x : Fin k // x ∉ T} := by
      simp [Fintype.card_subtype_compl, hAc, hTc]
    let e1 : {x : Fin k // x ∈ A} ≃ {x : Fin k // x ∈ T} := Fintype.equivOfCardEq hcard_eq
    let e2 : {x : Fin k // x ∉ A} ≃ {x : Fin k // x ∉ T} := Fintype.equivOfCardEq hcard_compl
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
    have hσA : ∀ i : Fin k, σ i ∈ T ↔ i ∈ A := by
      intro i
      by_cases hi : i ∈ A
      · have : σ i = (e1 ⟨i, hi⟩).1 := by simp [σ, hi]
        rw [this]; exact iff_of_true (e1 ⟨i, hi⟩).2 hi
      · have : σ i = (e2 ⟨i, hi⟩).1 := by simp [σ, hi]
        rw [this]; exact iff_of_false (e2 ⟨i, hi⟩).2 hi
    obtain ⟨π, hπK, hπdel⟩ := hdel j σ
    have hπjnot : π j ∉ O := fun hmem =>
      hjnot (by simpa using hOinv π⁻¹ (K.inv_mem hπK) (π j) hmem)
    refine Finset.mem_image.mpr ⟨π j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hπjnot⟩, ?_⟩
    ext u
    simp only [eraseO, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEq := delPerm_apply_eq j π (σ⁻¹ u)
    have hinv : σ (σ⁻¹ u) = u := Equiv.apply_symm_apply σ u
    rw [hπdel, hinv] at hEq
    rw [hEq]
    constructor
    · intro hmem
      have h1 : j.succAbove (σ⁻¹ u) ∈ O := by
        simpa using hOinv π⁻¹ (K.inv_mem hπK) (π (j.succAbove (σ⁻¹ u))) hmem
      have h2 : σ⁻¹ u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      simpa using (hσA (σ⁻¹ u)).mpr h2
    · intro huT
      have h2 : σ⁻¹ u ∈ A := (hσA (σ⁻¹ u)).mp (by simpa using huT)
      exact hOinv π hπK _ (Finset.mem_filter.mp h2).2
  have hcard_le := Finset.card_le_card hcover
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_le
  have himg_le : ((Finset.univ \ O).image eraseO).card ≤ k + 1 - s := by
    calc
      ((Finset.univ \ O).image eraseO).card ≤ (Finset.univ \ O).card := Finset.card_image_le
      _ = k + 1 - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ O), Finset.card_univ, Fintype.card_fin]
  have hchoose_ge : k ≤ Nat.choose k s := by
    have hge_all : ∀ n t : ℕ, 1 ≤ t → t ≤ n - 1 → n ≤ Nat.choose n t := by
      intro n
      induction n with
      | zero => intro t h1 h2; omega
      | succ n ih =>
        intro t h1 h2
        rcases t with _ | t
        · omega
        · by_cases ht0 : t = 0
          · subst ht0; simp
          · by_cases htn : t + 1 = n
            · rw [htn, ← Nat.choose_symm (by omega : n ≤ n + 1)]
              have : n + 1 - n = 1 := by omega
              rw [this]; simp
            · rw [Nat.choose_succ_succ]
              have hA : n ≤ Nat.choose n (t + 1) := ih (t + 1) (by omega) (by omega)
              have hB : 1 ≤ Nat.choose n t := Nat.choose_pos (by omega)
              change n + 1 ≤ Nat.choose n t + Nat.choose n (t + 1)
              omega
    exact hge_all k s (by omega) hOle
  omega

private lemma centralizer_involution_arith {n m : ℕ} (hn : 5 ≤ n) (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (heq : Nat.factorial (n - 2 * m) * 2 ^ m * Nat.factorial m = 2 * Nat.factorial (n - 2)) :
    m = 1 ∨ (m = 3 ∧ n = 6) := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  · by_cases hm2 : m = 2
    · exfalso
      subst hm2
      have hfac : Nat.factorial (n - 2) = (n - 2) * (n - 3) * Nat.factorial (n - 4) := by
        have h1 : n - 2 = (n - 3) + 1 := by omega
        have h2 : n - 3 = (n - 4) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        ring
      rw [hfac] at heq
      have hpos : 0 < Nat.factorial (n - 4) := Nat.factorial_pos _
      have hcancel : Nat.factorial (n - 4) * (2 ^ 2 * Nat.factorial 2) =
          Nat.factorial (n - 4) * (2 * ((n - 2) * (n - 3))) := by linarith
      have h4 : 4 = (n - 2) * (n - 3) := by
        have := Nat.eq_of_mul_eq_mul_left hpos hcancel
        norm_num [Nat.factorial] at this
        omega
      have : n = 5 ∨ 6 ≤ n := by omega
      rcases this with rfl | h6
      · omega
      · have ha : 4 ≤ n - 2 := by omega
        have hb : 3 ≤ n - 3 := by omega
        have hprod : 4 * 3 ≤ (n - 2) * (n - 3) := by gcongr
        omega
    · by_cases hm3 : m = 3
      · right
        refine ⟨hm3, ?_⟩
        subst hm3
        have hn6 : 6 ≤ n := by omega
        have hfac : Nat.factorial (n - 2) =
            (n - 2) * (n - 3) * (n - 4) * (n - 5) * Nat.factorial (n - 6) := by
          have h1 : n - 2 = (n - 3) + 1 := by omega
          have h2 : n - 3 = (n - 4) + 1 := by omega
          have h3 : n - 4 = (n - 5) + 1 := by omega
          have h4 : n - 5 = (n - 6) + 1 := by omega
          rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ,
            h3, Nat.factorial_succ, h4, Nat.factorial_succ]
          ring
        rw [hfac] at heq
        have hpos : 0 < Nat.factorial (n - 6) := Nat.factorial_pos _
        have hcancel : Nat.factorial (n - 6) * (2 ^ 3 * Nat.factorial 3) =
            Nat.factorial (n - 6) * (2 * ((n - 2) * (n - 3) * (n - 4) * (n - 5))) := by linarith
        have h24 : 24 = (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
          have := Nat.eq_of_mul_eq_mul_left hpos hcancel
          norm_num [Nat.factorial] at this
          omega
        by_contra hne6
        have hn7 : 7 ≤ n := by omega
        have h1 : 5 ≤ n - 2 := by omega
        have h2 : 4 ≤ n - 3 := by omega
        have h3 : 3 ≤ n - 4 := by omega
        have h4 : 2 ≤ n - 5 := by omega
        have hprod : 5 * 4 * 3 * 2 ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
          gcongr
        omega
      · exfalso
        have hm4 : 4 ≤ m := by omega
        have hbase : ∀ k : ℕ, 4 ≤ k → 2 ^ k * Nat.factorial k < 2 * Nat.factorial (2 * k - 2) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num [Nat.factorial]
          | succ k hk ih =>
            have hfac : Nat.factorial (2 * (k + 1) - 2) =
                (2 * k) * (2 * k - 1) * Nat.factorial (2 * k - 2) := by
              have h1 : 2 * (k + 1) - 2 = (2 * k - 1) + 1 := by omega
              have h2 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
              have h3 : (2 * k - 1) + 1 = 2 * k := by omega
              rw [h1, Nat.factorial_succ, h3, h2, Nat.factorial_succ]
              ring
            rw [hfac, pow_succ, Nat.factorial_succ]
            have hmul : 2 * (k + 1) ≤ (2 * k) * (2 * k - 1) := by
              have h7 : 7 ≤ 2 * k - 1 := by omega
              have hprod : (2 * k) * 7 ≤ (2 * k) * (2 * k - 1) := by gcongr
              omega
            have hstep : 2 ^ k * Nat.factorial k * (2 * (k + 1)) <
                2 * Nat.factorial (2 * k - 2) * (2 * (k + 1)) :=
              Nat.mul_lt_mul_of_pos_right ih (by omega)
            have hstep2 : 2 * Nat.factorial (2 * k - 2) * (2 * (k + 1)) ≤
                2 * Nat.factorial (2 * k - 2) * ((2 * k) * (2 * k - 1)) :=
              Nat.mul_le_mul_left _ hmul
            linarith
        have hlt_all : ∀ d : ℕ,
            Nat.factorial d * 2 ^ m * Nat.factorial m < 2 * Nat.factorial (2 * m + d - 2) := by
          intro d
          induction d with
          | zero =>
            simpa using hbase m hm4
          | succ d ih =>
            have hfac : Nat.factorial (2 * m + (d + 1) - 2) =
                (2 * m + d - 1) * Nat.factorial (2 * m + d - 2) := by
              have h1 : 2 * m + (d + 1) - 2 = (2 * m + d - 2) + 1 := by omega
              rw [h1, Nat.factorial_succ]
              have h2 : (2 * m + d - 2) + 1 = 2 * m + d - 1 := by omega
              rw [h2]
            rw [Nat.factorial_succ, hfac]
            have hlt1 : (d + 1) * (Nat.factorial d * 2 ^ m * Nat.factorial m) <
                (d + 1) * (2 * Nat.factorial (2 * m + d - 2)) :=
              Nat.mul_lt_mul_of_pos_left ih (by omega)
            have hle2 : (d + 1) * (2 * Nat.factorial (2 * m + d - 2)) ≤
                (2 * m + d - 1) * (2 * Nat.factorial (2 * m + d - 2)) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
        have := hlt_all (n - 2 * m)
        have hsub : 2 * m + (n - 2 * m) - 2 = n - 2 := by omega
        rw [hsub] at this
        omega

private lemma swap_comm_of_disj {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext w
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_aut_star_fixes {n : ℕ} (hn : 5 ≤ n) (ψ : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n))
    (hswap : ∀ x y : Fin n, x ≠ y → (ψ (Equiv.swap x y)).IsSwap) :
    ∃ a : Fin n, ∀ σ : Equiv.Perm (Fin n), σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ψ σ a = a := by
  let z : Fin n := ⟨0, by omega⟩
  have hpair_inter : ∀ i j : Fin n, i ≠ z → j ≠ z → i ≠ j →
      ∃ a : Fin n, a ∈ (ψ (Equiv.swap z i)).support ∧ a ∈ (ψ (Equiv.swap z j)).support := by
    intro i j hi hj hij
    obtain ⟨a, b, hab, h1⟩ := hswap z i hi.symm
    obtain ⟨c, d, hcd, h2⟩ := hswap z j hj.symm
    by_contra hdisj
    push Not at hdisj
    have hcomm_img : ψ (Equiv.swap z i) * ψ (Equiv.swap z j) =
        ψ (Equiv.swap z j) * ψ (Equiv.swap z i) := by
      rw [h1, h2]
      have ha : a ∉ ({c, d} : Finset (Fin n)) := by
        intro hmem
        have ha1 : a ∈ (Equiv.swap a b).support := by rw [Equiv.Perm.support_swap hab]; simp
        have ha2 : a ∈ (Equiv.swap c d).support := by rw [Equiv.Perm.support_swap hcd]; exact hmem
        exact hdisj a (h1 ▸ ha1) (h2 ▸ ha2)
      have hb : b ∉ ({c, d} : Finset (Fin n)) := by
        intro hmem
        have hb1 : b ∈ (Equiv.swap a b).support := by rw [Equiv.Perm.support_swap hab]; simp
        have hb2 : b ∈ (Equiv.swap c d).support := by rw [Equiv.Perm.support_swap hcd]; exact hmem
        exact hdisj b (h1 ▸ hb1) (h2 ▸ hb2)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      exact swap_comm_of_disj ha.1 ha.2 hb.1 hb.2
    have hcomm : Equiv.swap z i * Equiv.swap z j = Equiv.swap z j * Equiv.swap z i :=
      ψ.injective (by simpa [map_mul] using hcomm_img)
    have hval := congrArg (fun p => p z) hcomm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hval
    rw [Equiv.swap_apply_of_ne_of_ne hj hij.symm, Equiv.swap_apply_of_ne_of_ne hi hij] at hval
    exact hij hval.symm
  let e1 : Fin n := ⟨1, by omega⟩
  obtain ⟨a, b, hab, h1⟩ := hswap z e1 (by simp [z, e1, Fin.ext_iff])
  have h1supp : (ψ (Equiv.swap z e1)).support = {a, b} := by
    rw [h1, Equiv.Perm.support_swap hab]
  have hall_ab : ∀ i : Fin n, i ≠ z → i ≠ e1 →
      a ∈ (ψ (Equiv.swap z i)).support ∨ b ∈ (ψ (Equiv.swap z i)).support := by
    intro i hi hne1
    obtain ⟨u, hu1, hui⟩ := hpair_inter e1 i (by simp [z, e1, Fin.ext_iff]) hi hne1.symm
    rw [h1supp, Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl
    · exact Or.inl hui
    · exact Or.inr hui
  have hne_pair : ∀ i j : Fin n, i ≠ z → j ≠ z → i ≠ j →
      (ψ (Equiv.swap z i)).support ≠ (ψ (Equiv.swap z j)).support := by
    intro i j hi hj hij hEq
    obtain ⟨u₁, v₁, huv₁, hsw₁⟩ := hswap z i hi.symm
    obtain ⟨u₂, v₂, huv₂, hsw₂⟩ := hswap z j hj.symm
    have hEq' : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := by
      simpa [hsw₁, hsw₂, Equiv.Perm.support_swap huv₁, Equiv.Perm.support_swap huv₂] using hEq
    have hswEq : Equiv.swap u₁ v₁ = Equiv.swap u₂ v₂ := by
      have hu1 : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← hEq']; simp
      have hv1 : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← hEq']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
      rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
      · exact (huv₁ rfl).elim
      · rfl
      · exact Equiv.swap_comm _ _
      · exact (huv₁ rfl).elim
    have hpermEq : Equiv.swap z i = Equiv.swap z j :=
      ψ.injective (by rw [hsw₁, hsw₂, hswEq])
    have := congrArg (fun p => p z) hpermEq
    simp at this
    exact hij this
  have hstar : (∀ i : Fin n, i ≠ z → a ∈ (ψ (Equiv.swap z i)).support) ∨
      (∀ i : Fin n, i ≠ z → b ∈ (ψ (Equiv.swap z i)).support) := by
    by_contra hno
    push Not at hno
    rcases hno with ⟨⟨i, hi, ha_not⟩, ⟨j, hj, hb_not⟩⟩
    have hi1 : i ≠ e1 := fun h => ha_not (by subst h; rw [h1supp]; simp)
    have hj1 : j ≠ e1 := fun h => hb_not (by subst h; rw [h1supp]; simp)
    have hb_in_i : b ∈ (ψ (Equiv.swap z i)).support := (hall_ab i hi hi1).resolve_left ha_not
    have ha_in_j : a ∈ (ψ (Equiv.swap z j)).support := (hall_ab j hj hj1).resolve_right hb_not
    have hij : i ≠ j := fun h => ha_not (h ▸ ha_in_j)
    obtain ⟨c, hci, hcj⟩ := hpair_inter i j hi hj hij
    have hca : c ≠ a := fun h => ha_not (h ▸ hci)
    have hcb : c ≠ b := fun h => hb_not (h ▸ hcj)
    have hisupp : (ψ (Equiv.swap z i)).support = {b, c} := by
      obtain ⟨u, v, huv, hsw⟩ := hswap z i hi.symm
      have hcard2 : (ψ (Equiv.swap z i)).support.card = 2 := by
        rw [hsw, Equiv.Perm.support_swap huv, Finset.card_pair huv]
      have hsub : ({b, c} : Finset (Fin n)) ⊆ (ψ (Equiv.swap z i)).support := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair hcb.symm])).symm
    have hjsupp : (ψ (Equiv.swap z j)).support = {a, c} := by
      obtain ⟨u, v, huv, hsw⟩ := hswap z j hj.symm
      have hcard2 : (ψ (Equiv.swap z j)).support.card = 2 := by
        rw [hsw, Equiv.Perm.support_swap huv, Finset.card_pair huv]
      have hsub : ({a, c} : Finset (Fin n)) ⊆ (ψ (Equiv.swap z j)).support := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair hca.symm])).symm
    have hex_k : ∃ k : Fin n, k ≠ z ∧ k ≠ e1 ∧ k ≠ i ∧ k ≠ j := by
      have hcard : ({z, e1, i, j} : Finset (Fin n)).card ≤ 4 := by
        have h1c := Finset.card_insert_le z ({e1, i, j} : Finset (Fin n))
        have h2c := Finset.card_insert_le e1 ({i, j} : Finset (Fin n))
        have h3c := Finset.card_insert_le i ({j} : Finset (Fin n))
        simp only [Finset.card_singleton] at h3c
        omega
      have hlt : ({z, e1, i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
    rcases hex_k with ⟨k, hkz, hk1, hki, hkj⟩
    obtain ⟨u1, hu1_ab, hu1_k⟩ := hpair_inter e1 k (by simp [z, e1, Fin.ext_iff]) hkz hk1.symm
    obtain ⟨u2, hu2_bc, hu2_k⟩ := hpair_inter i k hi hkz hki.symm
    obtain ⟨u3, hu3_ac, hu3_k⟩ := hpair_inter j k hj hkz hkj.symm
    rw [h1supp, Finset.mem_insert, Finset.mem_singleton] at hu1_ab
    rw [hisupp, Finset.mem_insert, Finset.mem_singleton] at hu2_bc
    rw [hjsupp, Finset.mem_insert, Finset.mem_singleton] at hu3_ac
    obtain ⟨p, q, hpq, hswk⟩ := hswap z k hkz.symm
    have hksupp_card : (ψ (Equiv.swap z k)).support.card = 2 := by
      rw [hswk, Equiv.Perm.support_swap hpq, Finset.card_pair hpq]
    have hcontra_eq : ∀ s₁ s₂ : Fin n, s₁ ≠ s₂ →
        s₁ ∈ (ψ (Equiv.swap z k)).support → s₂ ∈ (ψ (Equiv.swap z k)).support →
        (ψ (Equiv.swap z k)).support = {s₁, s₂} := by
      intro s₁ s₂ hne hs1 hs2
      have hsub : ({s₁, s₂} : Finset (Fin n)) ⊆ (ψ (Equiv.swap z k)).support := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hksupp_card, Finset.card_pair hne])).symm
    rcases hu1_ab with h1a | h1b <;> rcases hu2_bc with h2b | h2c <;> rcases hu3_ac with h3a | h3c
    · exact hne_pair e1 k (by simp [z, e1, Fin.ext_iff]) hkz hk1.symm
        (by rw [h1supp, hcontra_eq a b hab (h1a ▸ hu1_k) (h2b ▸ hu2_k)])
    · exact hne_pair e1 k (by simp [z, e1, Fin.ext_iff]) hkz hk1.symm
        (by rw [h1supp, hcontra_eq a b hab (h1a ▸ hu1_k) (h2b ▸ hu2_k)])
    · exact hne_pair j k hj hkz hkj.symm
        (by rw [hjsupp, hcontra_eq a c hca.symm (h1a ▸ hu1_k) (h2c ▸ hu2_k)])
    · exact hne_pair j k hj hkz hkj.symm
        (by rw [hjsupp, hcontra_eq a c hca.symm (h1a ▸ hu1_k) (h2c ▸ hu2_k)])
    · exact hne_pair e1 k (by simp [z, e1, Fin.ext_iff]) hkz hk1.symm
        (by rw [h1supp, hcontra_eq a b hab (h3a ▸ hu3_k) (h1b ▸ hu1_k)])
    · exact hne_pair i k hi hkz hki.symm
        (by rw [hisupp, hcontra_eq b c hcb.symm (h1b ▸ hu1_k) (h3c ▸ hu3_k)])
    · exact hne_pair i k hi hkz hki.symm
        (by rw [hisupp, hcontra_eq b c hcb.symm (h1b ▸ hu1_k) (h2c ▸ hu2_k)])
    · exact hne_pair i k hi hkz hki.symm
        (by rw [hisupp, hcontra_eq b c hcb.symm (h1b ▸ hu1_k) (h2c ▸ hu2_k)])
  have hfix_of_star : ∀ c₀ : Fin n, (∀ i : Fin n, i ≠ z → c₀ ∈ (ψ (Equiv.swap z i)).support) →
      ∀ σ : Equiv.Perm (Fin n), σ z = z → ψ σ c₀ = c₀ := by
    intro c₀ hc₀
    have hsw_fix : ∀ u v : Fin n, u ≠ z → v ≠ z → u ≠ v → ψ (Equiv.swap u v) c₀ = c₀ := by
      intro u v huz hvz huv
      have hex_w : ∃ w₁ : Fin n, w₁ ≠ z ∧ w₁ ≠ u ∧ w₁ ≠ v := by
        let F : Finset (Fin n) := Finset.univ \ {z, u, v}
        have hFc : 2 ≤ F.card := by
          have hsub : ({z, u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
          have h1c := Finset.card_insert_le z ({u, v} : Finset (Fin n))
          have h2c := Finset.card_insert_le u ({v} : Finset (Fin n))
          simp only [Finset.card_singleton] at h2c
          omega
        obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hw₁
        exact ⟨w₁, hw₁.1, hw₁.2.1, hw₁.2.2⟩
      rcases hex_w with ⟨w₁, hw1z, hw1u, hw1v⟩
      have hcomm1 : ψ (Equiv.swap u v) * ψ (Equiv.swap z w₁) =
          ψ (Equiv.swap z w₁) * ψ (Equiv.swap u v) := by
        rw [← map_mul, ← map_mul, swap_comm_of_disj huz hw1u.symm hvz hw1v.symm]
      -- If two swaps τ₁, τ₂ commute and aren't equal, they are disjoint;
      -- here ψ(swap u v) ≠ ψ(swap z w_i) because u,v ≠ z while z ∈ {z, w_i}!
      have hne1 : ψ (Equiv.swap u v) ≠ ψ (Equiv.swap z w₁) := by
        intro hEq
        have h1 := congrArg (fun p => p z) (ψ.injective hEq)
        rw [Equiv.swap_apply_of_ne_of_ne huz.symm hvz.symm, Equiv.swap_apply_left] at h1
        exact hw1z h1.symm
      have hdisj : Disjoint (ψ (Equiv.swap u v)).support (ψ (Equiv.swap z w₁)).support := by
        obtain ⟨p, q, hpq, hsw⟩ := hswap u v huv
        obtain ⟨r, s, hrs, hsw1⟩ := hswap z w₁ hw1z.symm
        rw [hsw, hsw1] at hcomm1 hne1 ⊢
        rw [Equiv.Perm.support_swap hpq, Equiv.Perm.support_swap hrs]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hp_mem : ∀ t : Fin n, t ∈ ({p, q} : Finset (Fin n)) →
            Equiv.swap p q (Equiv.swap r s t) = Equiv.swap r s (Equiv.swap p q t) := fun t _ =>
          congrArg (fun f => f t) hcomm1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        -- Two commuting distinct transpositions must be disjoint
        have hswap_disj : ∀ (p q r s : Fin n), p ≠ q → r ≠ s →
            Equiv.swap p q * Equiv.swap r s = Equiv.swap r s * Equiv.swap p q →
            Equiv.swap p q ≠ Equiv.swap r s → p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
          intro p q r s hpq hrs hc hne
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro rfl
            have hq : q ≠ s := fun h => hne (by subst h; rfl)
            have hval := congrArg (fun f => f q) hc
            simp [Equiv.swap_apply_of_ne_of_ne hpq.symm hq] at hval
            exact hrs hval
          · rintro rfl
            have hq : q ≠ r := fun h => hne (by subst h; exact Equiv.swap_comm _ _)
            have hval := congrArg (fun f => f q) hc
            simp [Equiv.swap_apply_of_ne_of_ne hq hpq.symm] at hval
            exact hrs hval.symm
          · rintro rfl
            have hp : p ≠ s := fun h => hne (by subst h; exact Equiv.swap_comm _ _)
            have hval := congrArg (fun f => f p) hc
            simp [Equiv.swap_apply_of_ne_of_ne hpq hp] at hval
            exact hrs hval
          · rintro rfl
            have hp : p ≠ r := fun h => hne (by subst h; rfl)
            have hval := congrArg (fun f => f p) hc
            simp [Equiv.swap_apply_of_ne_of_ne hp hpq] at hval
            exact hrs hval.symm
        obtain ⟨hpr, hps, hqr, hqs⟩ := hswap_disj p q r s hpq hrs hcomm1 hne1
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
      have hc0_not : c₀ ∉ (ψ (Equiv.swap u v)).support :=
        Finset.disjoint_right.mp hdisj (hc₀ w₁ hw1z)
      exact Equiv.Perm.notMem_support.mp hc0_not
    -- Now every σ fixing z is in the closure of {swap u v | u, v ≠ z}
    intro σ hσz
    classical
    let S : Subgroup (Equiv.Perm (Fin n)) :=
      { carrier := {τ | ψ τ c₀ = c₀}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          have ha' : ψ a c₀ = c₀ := ha
          have hb' : ψ b c₀ = c₀ := hb
          change ψ (a * b) c₀ = c₀
          rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hb', ha']
        inv_mem' := fun {a} ha => by
          have ha' : ψ a c₀ = c₀ := ha
          change ψ a⁻¹ c₀ = c₀
          rw [map_inv]
          have h1 := congrArg (fun x => (ψ a)⁻¹ x) ha'
          simpa using h1.symm }
    suffices σ ∈ S from this
    -- Express σ as ofSubtype on {x : Fin n // x ≠ z}, then swap_induction_on!
    let σ' : Equiv.Perm {x : Fin n // x ≠ z} :=
      Equiv.subtypeEquiv σ (fun x =>
        ⟨fun h hEq => h (σ.injective (hEq.trans hσz.symm)),
         fun h hEq => h (by rw [hEq, hσz])⟩)
    have hσeq : σ = Equiv.Perm.ofSubtype σ' := by
      ext x
      by_cases hx : x = z
      · subst hx; simp [hσz, Equiv.Perm.ofSubtype_apply_of_not_mem]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ≠ z) σ' hx]; rfl
    rw [hσeq]
    induction σ' using Equiv.Perm.swap_induction_on with
    | one => simp [S.one_mem]
    | swap_mul f u v huv ih =>
      rw [map_mul]
      refine S.mul_mem ?_ ih
      have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have heq : Equiv.Perm.ofSubtype (Equiv.swap u v) = Equiv.swap u.1 v.1 := by
        ext x
        by_cases hx : x = z
        · subst hx
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ≠ z) _ (by simp),
            Equiv.swap_apply_of_ne_of_ne u.2.symm v.2.symm]
        · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ≠ z) _ hx]
          by_cases h1 : x = u.1
          · subst h1; simp
          · by_cases h2 : x = v.1
            · subst h2; simp
            · have h1' : (⟨x, hx⟩ : {y : Fin n // y ≠ z}) ≠ u := fun h => h1 (congrArg Subtype.val h)
              have h2' : (⟨x, hx⟩ : {y : Fin n // y ≠ z}) ≠ v := fun h => h2 (congrArg Subtype.val h)
              rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [heq]
      exact hsw_fix u.1 v.1 u.2 v.2 hne
  rcases hstar with ha | hb
  · exact ⟨a, hfix_of_star a ha⟩
  · exact ⟨b, hfix_of_star b hb⟩

private lemma kill_exotic_S6 {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    (hP5 : P H 5 = ⊤) (ψ : Equiv.Perm (Fin 6) ≃* Equiv.Perm (Fin 6))
    (hK : ∀ g : Equiv.Perm (Fin 6), g ∈ P H 6 ↔ ψ.symm g (0 : Fin 6) = 0)
    (hswap3 : ∀ s : Equiv.Perm (Fin 6), s.IsSwap → (ψ s).cycleType = {2, 2, 2}) : False := by
  let K := P H 6
  have hno_swap : ∀ g ∈ K, ¬ g.IsSwap := by
    intro g hgK hgsw
    let h := ψ.symm g
    have hh0 : h 0 = 0 := (hK g).mp hgK
    have hord2 : orderOf h = 2 := by
      have h1 : orderOf g = 2 := hgsw.orderOf
      rw [← h1]
      exact MulEquiv.orderOf_eq ψ.symm g
    obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (by rw [hord2]; decide)
    rw [hord2] at hm
    have hsum : h.support.card ≤ 5 := by
      have hsub : h.support ⊆ Finset.univ.erase (0 : Fin 6) := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hx0; subst hx0
        exact Equiv.Perm.mem_support.mp hx hh0
      have := Finset.card_le_card hsub
      simpa using this
    rw [← h.sum_cycleType, hm, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · have hhsw : h.IsSwap := by
        rw [Equiv.Perm.isSwap_iff_cycleType]
        simpa using hm
      have hct := hswap3 h hhsw
      have hψh : ψ h = g := ψ.apply_symm_apply g
      rw [hψh] at hct
      have hct2 : g.cycleType = {2} := Equiv.Perm.isSwap_iff_cycleType.mp hgsw
      rw [hct2] at hct
      exact absurd (congrArg Multiset.card hct) (by decide)
    · have hhA : h ∈ alternatingGroup (Fin 6) := by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hm]
        decide
      have hgA : g ∈ alternatingGroup (Fin 6) := by
        have hchar := (inferInstance : (alternatingGroup (Fin 6)).Characteristic).fixed ψ.symm
        have hmem : g ∈ (alternatingGroup (Fin 6)).comap ψ.symm.toMonoidHom := hhA
        rwa [hchar] at hmem
      have hsign1 : Equiv.Perm.sign g = 1 := Equiv.Perm.mem_alternatingGroup.mp hgA
      have hsign2 : Equiv.Perm.sign g = -1 := hgsw.sign_eq
      rw [hsign1] at hsign2
      exact absurd hsign2 (by decide)
  have hno_three : ∀ g ∈ K, ¬ g.IsThreeCycle := by
    intro g hgK hg3
    let h := ψ.symm g
    have hh0 : h 0 = 0 := (hK g).mp hgK
    have hord3 : orderOf h = 3 := by
      have h1 : orderOf g = 3 := hg3.orderOf
      rw [← h1]
      exact MulEquiv.orderOf_eq ψ.symm g
    have hsum : h.support.card ≤ 5 := by
      have hsub : h.support ⊆ Finset.univ.erase (0 : Fin 6) := by
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨fun hx0 => Equiv.Perm.mem_support.mp hx (hx0 ▸ hh0), Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    have hhcyc : h.IsCycle := Equiv.Perm.isCycle_of_prime_order
      (by rw [hord3]; decide) (by rw [hord3]; omega)
    have hh3 : h.IsThreeCycle :=
      _root_.card_support_eq_three_iff.mp (by rw [← hhcyc.orderOf, hord3])
    -- Write h as a product of two transpositions s₁ * s₂
    obtain ⟨x, hx⟩ := hhcyc.nonempty_support
    let y := h x
    let z := h y
    have hxy : x ≠ y := (Equiv.Perm.mem_support.mp hx).symm
    have hyz : y ≠ z := fun hEq => hxy (h.injective hEq)
    have hxz : x ≠ z := by
      intro hEq
      have h2 : h (h x) = x := hEq.symm
      have h3 : (h ^ 3) x = x := by rw [← hord3, pow_orderOf_eq_one]; rfl
      have h3' : h (h (h x)) = x := by simpa [pow_succ, Equiv.Perm.coe_mul] using h3
      rw [h2] at h3'
      exact hxy h3'.symm
    have hzx : h z = x := by
      have h3 : (h ^ 3) x = x := by rw [← hord3, pow_orderOf_eq_one]; rfl
      simpa [z, y, pow_succ, Equiv.Perm.coe_mul] using h3
    have hsupp_eq : h.support = {x, y, z} := by
      have hsub : ({x, y, z} : Finset (Fin 6)) ⊆ h.support := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hx
        · exact Equiv.Perm.mem_support.mpr hyz.symm
        · exact Equiv.Perm.mem_support.mpr (by rw [hzx]; exact hxz)
      have hc3 : ({x, y, z} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
        simp [hxy, hxz]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hh3.card_support, hc3])).symm
    have h_eq : h = Equiv.swap x y * Equiv.swap y z := by
      ext w
      by_cases h1 : w = x
      · subst h1; simp [y, Equiv.swap_apply_of_ne_of_ne hxy hxz]
      · by_cases h2 : w = y
        · subst h2; simp [z, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
        · by_cases h3 : w = z
          · subst h3; simp [hzx]
          · have hwnot : w ∉ h.support := by rw [hsupp_eq]; simp [h1, h2, h3]
            rw [Equiv.Perm.notMem_support.mp hwnot]
            simp [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
    let α := ψ (Equiv.swap x y)
    let β := ψ (Equiv.swap y z)
    have hgαβ : g = α * β := by
      have h1 := congrArg ψ h_eq
      simpa [h, α, β, map_mul] using h1
    have hα_fpf : ∀ w : Fin 6, α w ≠ w := by
      have hct := hswap3 (Equiv.swap x y) ⟨x, y, hxy, rfl⟩
      have hsc : α.support.card = 6 := by
        rw [← α.sum_cycleType, hct]; decide
      intro w
      have hmem : w ∈ α.support := by
        have := Finset.eq_univ_of_card α.support (by simpa using hsc)
        rw [this]; exact Finset.mem_univ w
      exact Equiv.Perm.mem_support.mp hmem
    have hα2 : α * α = 1 := by
      have : α * α = ψ (Equiv.swap x y * Equiv.swap x y) := (map_mul _ _ _).symm
      rw [this, Equiv.swap_mul_self, map_one]
    have hβ2 : β * β = 1 := by
      have : β * β = ψ (Equiv.swap y z * Equiv.swap y z) := (map_mul _ _ _).symm
      rw [this, Equiv.swap_mul_self, map_one]
    let F : Finset (Fin 6) := Finset.univ.filter (fun w => g w = w)
    have hFc : F.card = 3 := by
      have hcomp : F = Finset.univ \ g.support := by
        ext w; simp [F, Equiv.Perm.mem_support]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hg3.card_support]
    have hα_maps_F : ∀ w ∈ F, α w ∈ F := by
      intro w hw
      have hgw : g w = w := (Finset.mem_filter.mp hw).2
      have hβα : β w = α w := by
        have h1 : α (β w) = w := by simpa [hgαβ] using hgw
        have h2 := congrArg α h1
        have hαα : α (α (β w)) = β w := by
          change (α * α) (β w) = β w; rw [hα2]; rfl
        rw [hαα] at h2
        exact h2
      have hβu : β (α w) = w := by
        rw [← hβα]
        change (β * β) w = w; rw [hβ2]; rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hgαβ]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hβu]
    -- α restricts to a fixed-point-free involution on the 3-element set F: contradiction!
    have h2dvd3 : 2 ∣ F.card := by
      let αF : Equiv.Perm F :=
        { toFun := fun u => ⟨α u.1, hα_maps_F u.1 u.2⟩
          invFun := fun u => ⟨α u.1, hα_maps_F u.1 u.2⟩
          left_inv := fun u => Subtype.ext (by change (α * α) u.1 = u.1; rw [hα2]; rfl)
          right_inv := fun u => Subtype.ext (by change (α * α) u.1 = u.1; rw [hα2]; rfl) }
      have hαF2 : αF ^ 2 = 1 := by
        apply Equiv.ext; intro u; apply Subtype.ext
        rw [pow_two]; change (α * α) u.1 = u.1; rw [hα2]; rfl
      have hsuppF : αF.support = Finset.univ := by
        ext u; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        intro hEq
        exact hα_fpf u.1 (congrArg Subtype.val hEq)
      have h2 := Equiv.Perm.two_dvd_card_support hαF2
      rw [hsuppF, Finset.card_univ, Fintype.card_coe] at h2
      exact h2
    omega
  -- Now lift (2 3) ∈ S_5 at j = 2 and (1 2 3) ∈ S_5 at j = 1!
  let s1 : Equiv.Perm (Fin 5) := Equiv.swap 2 3
  obtain ⟨π₁, hπ₁K, hπ₁del⟩ := del_surj hOrd (2 : Fin 6) (show s1 ∈ P H 5 by rw [hP5]; trivial)
  let s2 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
  obtain ⟨π₂, hπ₂K, hπ₂del⟩ := del_surj hOrd (1 : Fin 6) (show s2 ∈ P H 5 by rw [hP5]; trivial)
  have hno_pow : ∀ g ∈ K, ∀ m : ℕ, ¬ (g ^ m).IsSwap ∧ ¬ (g ^ m).IsThreeCycle :=
    fun g hgK m => ⟨hno_swap _ (K.pow_mem hgK m), hno_three _ (K.pow_mem hgK m)⟩
  have hthree : ∀ x y z : Fin 6, x ≠ y → y ≠ z → x ≠ z →
      (Equiv.swap x y * Equiv.swap y z).IsThreeCycle := by
    intro x y z hxy hyz hxz
    rw [Equiv.swap_comm x y]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hxy.symm hyz hxz
  let a : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 3 4
  let b : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  have ha_eq : π₁ = a := by
    have hπ₁_eq : π₁ = liftPerm (2 : Fin 6) (π₁ 2) s1 := eq_liftPerm_of_delPerm hπ₁del
    generalize hr : π₁ 2 = r at hπ₁_eq
    fin_cases r
    · exfalso
      have hpow : π₁ ^ 3 = Equiv.swap 3 4 := by rw [hπ₁_eq]; decide
      exact (hno_pow π₁ hπ₁K 3).1 (by rw [hpow]; exact ⟨3, 4, by decide, rfl⟩)
    · rw [hπ₁_eq]; decide
    · exfalso
      have hpow : π₁ ^ 1 = Equiv.swap 3 4 := by rw [hπ₁_eq]; decide
      exact (hno_pow π₁ hπ₁K 1).1 (by rw [hpow]; exact ⟨3, 4, by decide, rfl⟩)
    · exfalso
      have hpow : π₁ ^ 1 = Equiv.swap 2 3 * Equiv.swap 3 4 := by rw [hπ₁_eq]; decide
      exact (hno_pow π₁ hπ₁K 1).2 (by rw [hpow]; exact hthree 2 3 4 (by decide) (by decide) (by decide))
    · exfalso
      have hpow : π₁ ^ 1 = Equiv.swap 2 4 := by rw [hπ₁_eq]; decide
      exact (hno_pow π₁ hπ₁K 1).1 (by rw [hpow]; exact ⟨2, 4, by decide, rfl⟩)
    · exfalso
      have hpow : π₁ ^ 1 = Equiv.swap 2 5 * Equiv.swap 5 4 := by rw [hπ₁_eq]; decide
      exact (hno_pow π₁ hπ₁K 1).2 (by rw [hpow]; exact hthree 2 5 4 (by decide) (by decide) (by decide))
  have hb_eq : π₂ = b := by
    have hπ₂_eq : π₂ = liftPerm (1 : Fin 6) (π₂ 1) s2 := eq_liftPerm_of_delPerm hπ₂del
    generalize hr : π₂ 1 = r at hπ₂_eq
    fin_cases r
    · exfalso
      have hpow : π₂ ^ 3 = Equiv.swap 0 1 := by rw [hπ₂_eq]; decide
      exact (hno_pow π₂ hπ₂K 3).1 (by rw [hpow]; exact ⟨0, 1, by decide, rfl⟩)
    · exfalso
      have hpow : π₂ ^ 1 = Equiv.swap 2 3 * Equiv.swap 3 4 := by rw [hπ₂_eq]; decide
      exact (hno_pow π₂ hπ₂K 1).2 (by rw [hpow]; exact hthree 2 3 4 (by decide) (by decide) (by decide))
    · rw [hπ₂_eq]; decide
    · exfalso
      have hpow : π₂ ^ 1 = Equiv.swap 1 3 * Equiv.swap 3 4 := by rw [hπ₂_eq]; decide
      exact (hno_pow π₂ hπ₂K 1).2 (by rw [hpow]; exact hthree 1 3 4 (by decide) (by decide) (by decide))
    · exfalso
      have hpow : π₂ ^ 1 = Equiv.swap 1 4 := by rw [hπ₂_eq]; decide
      exact (hno_pow π₂ hπ₂K 1).1 (by rw [hpow]; exact ⟨1, 4, by decide, rfl⟩)
    · exfalso
      have hpow : π₂ ^ 1 = Equiv.swap 1 5 * Equiv.swap 5 4 := by rw [hπ₂_eq]; decide
      exact (hno_pow π₂ hπ₂K 1).2 (by rw [hpow]; exact hthree 1 5 4 (by decide) (by decide) (by decide))
  have habK : a * b ∈ K := by
    rw [← ha_eq, ← hb_eq]
    exact K.mul_mem hπ₁K hπ₂K
  have hab_swap : (a * b).IsSwap := by
    refine ⟨2, 4, by decide, ?_⟩
    decide
  exact hno_swap (a * b) habK hab_swap

private lemma P_succ_eq_top {H : Subgroup (Equiv.Perm ℚ)} (hOrd : AutOrd ≤ H)
    {k : ℕ} (hk : 4 ≤ k) (hPk : P H k = ⊤) : P H (k + 1) = ⊤ := by
  classical
  let n := k + 1
  have hn5 : 5 ≤ n := by omega
  let K : Subgroup (Equiv.Perm (Fin n)) := P H n
  have htrans : ∀ x y : Fin n, ∃ π ∈ K, π x = y := P_transitive_of_prev_top hOrd hk hPk
  have hcard_ge : Nat.factorial k ≤ Fintype.card K := by
    have hsurj : Function.Surjective (fun π : K => delPerm (Fin.last k) π.1) := by
      intro σ
      obtain ⟨π, hπ, hEq⟩ := del_surj hOrd (Fin.last k) (by rw [hPk]; trivial)
      exact ⟨⟨π, hπ⟩, hEq⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simpa [Fintype.card_perm, Fintype.card_fin] using this
  have hidx_le : K.index ≤ n := by
    have hmul := Subgroup.card_mul_index K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      at hmul
    have hfac : Nat.factorial n = n * Nat.factorial k := Nat.factorial_succ k
    rw [hfac] at hmul
    have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
    by_contra hgt
    have h1 : n + 1 ≤ K.index := by omega
    have h2 : Nat.factorial k * (n + 1) ≤ Fintype.card K * K.index := Nat.mul_le_mul hcard_ge h1
    rw [hmul] at h2
    nlinarith
  -- Left multiplication action of S_n on cosets S_n ⧸ K
  let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Equiv.Perm (Fin n) ⧸ K) :=
    MulAction.toPermHom (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n) ⧸ K)
  let c1 : Equiv.Perm (Fin n) ⧸ K := QuotientGroup.mk 1
  have hsmul_c1 : ∀ g : Equiv.Perm (Fin n),
      g • c1 = QuotientGroup.mk g := by
    intro g
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
    rw [mul_one]
  have hmk_eq_c1 : ∀ g : Equiv.Perm (Fin n),
      (QuotientGroup.mk g : Equiv.Perm (Fin n) ⧸ K) = c1 ↔ g ∈ K := by
    intro g
    change (g : Equiv.Perm (Fin n) ⧸ K) = ((1 : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) ⧸ K) ↔ g ∈ K
    rw [QuotientGroup.eq, mul_one, K.inv_mem_iff]
  have hker_le : φ.ker ≤ K := by
    intro g hg
    have h1 : g • c1 = c1 := by
      have := congrArg (fun p => p c1) (MonoidHom.mem_ker.mp hg)
      simpa [φ] using this
    rw [hsmul_c1] at h1
    exact (hmk_eq_c1 g).mp h1
  by_cases hker_bot : φ.ker = ⊥
  · -- Injectivity forces index = n and an automorphism ψ : S_n ≃* S_n sending Stab(0) onto K
    exfalso
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hcard_le : Fintype.card (Equiv.Perm (Fin n)) ≤
        Fintype.card (Equiv.Perm (Equiv.Perm (Fin n) ⧸ K)) :=
      Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_perm, Fintype.card_perm, Fintype.card_fin] at hcard_le
    have hqcard : Fintype.card (Equiv.Perm (Fin n) ⧸ K) = K.index := by
      rw [Subgroup.index, Nat.card_eq_fintype_card]
    rw [hqcard] at hcard_le
    have hidx_eq : K.index = n := by
      by_contra hne
      have hle_k : K.index ≤ k := by omega
      have hfac_le : Nat.factorial K.index ≤ Nat.factorial k := Nat.factorial_le hle_k
      have hfac_n : Nat.factorial n = n * Nat.factorial k := Nat.factorial_succ k
      have hpos_k : 0 < Nat.factorial k := Nat.factorial_pos k
      nlinarith
    -- Build an equivalence (S_n ⧸ K) ≃ Fin n sending c1 to 0
    have hqcard' : Fintype.card (Equiv.Perm (Fin n) ⧸ K) = Fintype.card (Fin n) := by
      rw [hqcard, hidx_eq, Fintype.card_fin]
    let e0 : (Equiv.Perm (Fin n) ⧸ K) ≃ Fin n := Fintype.equivOfCardEq hqcard'
    let z : Fin n := ⟨0, by omega⟩
    let e : (Equiv.Perm (Fin n) ⧸ K) ≃ Fin n := e0.trans (Equiv.swap (e0 c1) z)
    have he1 : e c1 = z := by simp [e]
    let φ' : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) := (permCongrMulEquiv e).toMonoidHom.comp φ
    have hφ'_inj : Function.Injective φ' := (permCongrMulEquiv e).injective.comp hinj
    have hφ'_bij : Function.Bijective φ' := Finite.injective_iff_bijective.mp hφ'_inj
    let Φ : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n) := MulEquiv.ofBijective φ' hφ'_bij
    let ψ : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n) := Φ.symm
    have hK_iff : ∀ g : Equiv.Perm (Fin n), g ∈ K ↔ Φ g z = z := by
      intro g
      change g ∈ K ↔ e (g • (e.symm z)) = z
      have hsymm : e.symm z = c1 := by
        rw [← he1, Equiv.symm_apply_apply]
      rw [hsymm, ← he1, e.injective.eq_iff, hsmul_c1]
      exact (hmk_eq_c1 g).symm
    -- Apply centralizer cardinality to τ = Equiv.swap 0 1
    let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hτsw : τ.IsSwap := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], rfl⟩
    have hord2 : orderOf (ψ τ) = 2 := by
      rw [MulEquiv.orderOf_eq ψ τ, hτsw.orderOf]
    obtain ⟨m0, hm0⟩ := Equiv.Perm.cycleType_prime_order (by rw [hord2]; decide)
    rw [hord2] at hm0
    let m := m0 + 1
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 * m ≤ n := by
      have hsum := (ψ τ).sum_cycleType
      have hle : (ψ τ).support.card ≤ n := by
        simpa using Finset.card_le_univ (ψ τ).support
      rw [hm0, Multiset.sum_replicate, smul_eq_mul] at hsum
      omega
    -- Compare centralizer cardinalities of τ and ψ τ
    have hcent_eq : Nat.card (Subgroup.centralizer ({ψ τ} : Set (Equiv.Perm (Fin n)))) =
        Nat.card (Subgroup.centralizer ({τ} : Set (Equiv.Perm (Fin n)))) := by
      apply Nat.card_congr
      refine Equiv.ofBijective (fun x => ⟨ψ.symm x.1, ?_⟩) ⟨?_, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have hx := Subgroup.mem_centralizer_iff.mp x.2 (ψ τ) rfl
        have := congrArg ψ.symm hx
        simpa [map_mul] using this
      · intro a b hEq
        exact Subtype.ext (ψ.symm.injective (congrArg Subtype.val hEq))
      · intro y
        refine ⟨⟨ψ y.1, ?_⟩, Subtype.ext (ψ.symm_apply_apply y.1)⟩
        rw [Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        have hy := Subgroup.mem_centralizer_iff.mp y.2 τ rfl
        have := congrArg ψ hy
        simpa [map_mul] using this
    rw [Equiv.Perm.nat_card_centralizer (ψ τ), Equiv.Perm.nat_card_centralizer τ] at hcent_eq
    have hτct : τ.cycleType = {2} := Equiv.Perm.isSwap_iff_cycleType.mp hτsw
    rw [hm0, hτct] at hcent_eq
    simp only [Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate,
      Multiset.toFinset_replicate, Multiset.count_replicate_self,
      Multiset.sum_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
      Multiset.count_singleton_self, Finset.prod_singleton, Nat.factorial_one, mul_one,
      Nat.succ_ne_zero, ↓reduceIte] at hcent_eq
    have harith : Nat.factorial (n - 2 * m) * 2 ^ m * Nat.factorial m = 2 * Nat.factorial (n - 2) := by
      have hcomm : (m0 + 1) * 2 = 2 * m := by dsimp only [m]; ring
      rw [hcomm] at hcent_eq
      change Nat.factorial (n - 2 * m) * 2 ^ (m0 + 1) * Nat.factorial (m0 + 1) =
        2 * Nat.factorial (n - 2)
      linarith
    rcases centralizer_involution_arith hn5 hm1 h2m harith with hm_eq1 | ⟨hm_eq3, hn_eq6⟩
    · -- m = 1: ψ maps every transposition to a transposition → K fixes a point!
      have hψswap : ∀ x y : Fin n, x ≠ y → (ψ (Equiv.swap x y)).IsSwap := by
        intro x y hxy
        have hconj : IsConj (Equiv.swap x y) τ :=
          Equiv.Perm.isConj_swap hxy (by simp [Fin.ext_iff])
        have hconj' : IsConj (ψ (Equiv.swap x y)) (ψ τ) := by
          rcases hconj with ⟨c, hc⟩
          refine ⟨Units.map ψ.toMonoidHom c, ?_⟩
          change ψ (c : Equiv.Perm (Fin n)) * ψ (Equiv.swap x y) = ψ τ * ψ (c : Equiv.Perm (Fin n))
          rw [← map_mul, ← map_mul, hc.eq]
        rw [Equiv.Perm.isConj_iff_cycleType_eq] at hconj'
        rw [Equiv.Perm.isSwap_iff_cycleType, hconj', hm0]
        have hm0z : m0 = 0 := by omega
        simp [hm0z]
      obtain ⟨a, ha⟩ := swap_aut_star_fixes hn5 ψ hψswap
      -- Pick b ≠ a and get π ∈ K with π a = b!
      have hex_b : ∃ b : Fin n, b ≠ a := by
        by_cases ha0 : a = z
        · exact ⟨⟨1, by omega⟩, by rw [ha0]; simp [z, Fin.ext_iff]⟩
        · exact ⟨z, Ne.symm ha0⟩
      rcases hex_b with ⟨b, hba⟩
      obtain ⟨π, hπK, hπab⟩ := htrans a b
      have hfix := ha (Φ π) ((hK_iff π).mp hπK)
      have hψΦ : ψ (Φ π) = π := Φ.symm_apply_apply π
      rw [hψΦ, hπab] at hfix
      exact hba hfix
    · -- m = 3 and n = 6: eliminated by kill_exotic_S6!
      have hk5 : k = 5 := by omega
      subst hk5
      have hψswap3 : ∀ s : Equiv.Perm (Fin 6), s.IsSwap → (ψ s).cycleType = {2, 2, 2} := by
        rintro s ⟨x, y, hxy, rfl⟩
        have hconj : IsConj (Equiv.swap x y) τ :=
          Equiv.Perm.isConj_swap hxy (by simp)
        have hconj' : IsConj (ψ (Equiv.swap x y)) (ψ τ) := by
          rcases hconj with ⟨c, hc⟩
          refine ⟨Units.map ψ.toMonoidHom c, ?_⟩
          change ψ (c : Equiv.Perm (Fin 6)) * ψ (Equiv.swap x y) = ψ τ * ψ (c : Equiv.Perm (Fin 6))
          rw [← map_mul, ← map_mul, hc.eq]
        rw [Equiv.Perm.isConj_iff_cycleType_eq] at hconj'
        rw [hconj', hm0]
        have hm02 : m0 = 2 := by omega
        rw [hm02]
        rfl
      exact kill_exotic_S6 hOrd hPk ψ hK_iff hψswap3
  · -- ker φ is a nontrivial normal subgroup of S_n (n ≥ 5), so A_n ≤ ker φ ≤ K!
    have hnt : Nontrivial φ.ker := by
      rw [Subgroup.nontrivial_iff_ne_bot]
      exact hker_bot
    have hA_le : alternatingGroup (Fin n) ≤ K :=
      le_trans (Equiv.Perm.alternatingGroup_le_of_normal (by simpa using hn5) hnt) hker_le
    have hK_ne_A : K ≠ alternatingGroup (Fin n) := P_ne_alternatingGroup hOrd (by omega)
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hidxA : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
    have hdvd2 : K.index ∣ 2 := by
      rw [← hidxA]
      exact Subgroup.index_dvd_of_le hA_le
    have hKidx_pos : 0 < K.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
    have hcases : K.index = 1 ∨ K.index = 2 := by
      rcases hdvd2 with ⟨q, hq⟩
      have hq_le : q ≤ 2 := by nlinarith
      interval_cases q <;> omega
    rcases hcases with h1 | h2
    · exact Subgroup.index_eq_one.mp h1
    · exact (hK_ne_A (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2)).elim

/-! #### Cameron's 1976 5-Reduct Classification Theorem -/

private lemma cameron_1976_classification {H : Subgroup (Equiv.Perm ℚ)}
    (hclosed : IsClosedPerm H) (hOrd : AutOrd ≤ H) :
    H = AutOrd ∨ H = AutBetw ∨ H = AutCyc ∨ H = AutSep ∨ H = ⊤ := by
  have hsep_or_top : H ≤ AutSep ∨ H = ⊤ := by
    rcases P3_trichotomy hOrd with hBetw | hCyc | hP3
    · left
      intro σ hσ
      rcases hBetw hσ with hmono | hanti
      · exact Or.inl (fun _ _ _ hc => cyc_strictMono hmono hc)
      · exact Or.inr (fun _ _ _ hc => cyc_strictAnti hanti hc)
    · left
      intro σ hσ
      exact Or.inl (hCyc hσ)
    · rcases P4_le_D4_or_eq_top hOrd hP3 with hP4 | hP4
      · exact Or.inl (le_AutSep_of_P4_le_D4 hOrd hP4)
      · right
        have hP_ge4 : ∀ k : ℕ, 4 ≤ k → P H k = ⊤ := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact hP4
          | succ k hk ih => exact P_succ_eq_top hOrd hk ih
        have hP_all : ∀ k : ℕ, P H k = ⊤ := by
          intro k
          by_cases hk4 : 4 ≤ k
          · exact hP_ge4 k hk4
          · -- For k < 4, deduce P H k = ⊤ by deleting from P H 4 = ⊤
            rw [eq_top_iff]
            intro σ _
            have hle : ∀ d : ℕ, ∀ m : ℕ, P H (m + d) = ⊤ → P H m = ⊤ := by
              intro d
              induction d with
              | zero => intro m hm; exact hm
              | succ d ih =>
                intro m hm
                apply ih m
                rw [eq_top_iff]
                intro τ _
                -- Embed τ into Equiv.Perm (Fin (m + d + 1)) fixing the last element
                let τ' : Equiv.Perm (Fin (m + d + 1)) :=
                  liftPerm (Fin.last (m + d)) (Fin.last (m + d)) τ
                have hτ'P : τ' ∈ P H (m + d + 1) := by
                  rw [show m + (d + 1) = m + d + 1 by omega] at hm
                  rw [hm]; trivial
                have hdel : delPerm (Fin.last (m + d)) τ' = τ := by
                  apply perm_eq_of_lt_iff
                  intro i j
                  rw [delPerm_lt_iff]
                  have h1 : ∀ u : Fin (m + d), τ' ((Fin.last (m + d)).succAbove u) = (τ u).castSucc := by
                    intro u
                    rw [Fin.succAbove_last]
                    have hlt : u.val < (Fin.last (m + d)).val := u.isLt
                    simp only [τ', liftPerm, Equiv.coe_fn_mk, Fin.val_castSucc, hlt, ↓reduceDIte,
                      Fin.succAbove_last]
                  rw [h1 i, h1 j]
                  exact Fin.castSucc_lt_castSucc_iff
                rw [← hdel]
                exact del_mem hOrd (Fin.last (m + d)) hτ'P
            have hEq := hle (4 - k) k (by rw [show k + (4 - k) = 4 by omega]; exact hP4)
            rw [hEq]; trivial
        exact eq_top_of_forall_P_eq_top hclosed hOrd hP_all
  rcases hsep_or_top with hSep | hTop
  · rcases autSep_classification hclosed hOrd hSep with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hTop)))

private lemma finite_closed_supergroups_of_denseLinearOrder (e : ℕ ≃ ℚ) :
    {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧
      ∀ σ : Equiv.Perm ℕ, (∀ x y : ℕ, e x < e y ↔ e (σ x) < e (σ y)) → σ ∈ H}.Finite := by
  let P : Equiv.Perm ℚ → Prop := fun τ => τ ∈ AutOrd
  have hfinQ : {K : Subgroup (Equiv.Perm ℚ) | IsClosedPerm K ∧ ∀ τ, P τ → τ ∈ K}.Finite := by
    have hsub : {K : Subgroup (Equiv.Perm ℚ) | IsClosedPerm K ∧ ∀ τ, P τ → τ ∈ K} ⊆
        ({AutOrd, AutBetw, AutCyc, AutSep, ⊤} : Set (Subgroup (Equiv.Perm ℚ))) := by
      rintro K ⟨hclosed, hOrd⟩
      rcases cameron_1976_classification hclosed (fun τ hτ => hOrd τ hτ) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    exact (Set.toFinite _).subset hsub
  have htrans := finite_closed_supergroups_transport e P hfinQ
  refine htrans.subset ?_
  rintro H ⟨hclosed, hAut⟩
  refine ⟨hclosed, fun σ hP => hAut σ fun x y => ?_⟩
  have hiff := mem_AutOrd_iff.mp hP (e x) (e y)
  simpa [Equiv.permCongr_apply] using hiff

end OMAProof.ThomasReduct

open OMA.S_wp_reduct
open OMAProof.ThomasReduct

theorem OMA.solution : OMA.R_wp_reduct_R1.H1 := by
  intro m ar M hQ _ _
  rcases hQ with har | ⟨r, c, hc⟩ | ⟨k, e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · obtain ⟨r, c, hc⟩ := unary_implies_partition har
    exact (finite_closed_supergroups_of_partition c).subset fun H hH =>
      ⟨hH.1, fun σ hσ => hH.2 σ (hc σ hσ)⟩
  · exact (finite_closed_supergroups_of_partition c).subset fun H hH =>
      ⟨hH.1, fun σ hσ => hH.2 σ (hc σ hσ)⟩
  · exact (finite_closed_supergroups_of_equivRel e).subset fun H hH =>
      ⟨hH.1, fun σ hσ => hH.2 σ (he σ hσ)⟩
  · exact (finite_closed_supergroups_of_equivRel e).subset fun H hH =>
      ⟨hH.1, fun σ hσ => hH.2 σ (he σ hσ)⟩
  · exact (finite_closed_supergroups_of_denseLinearOrder e).subset fun H hH =>
      ⟨hH.1, fun σ hσ => hH.2 σ (he σ hσ)⟩
