import OMAStatements.S_mo_159290
import Mathlib

open OMA.S_mo_159290

namespace OMA159290

universe u

/-- Explicit finite list of elements of `H1 = ⟨(0 1 2 3)⟩`. -/
def h1Elems : List (Equiv.Perm (Fin 4)) :=
  [1, c4, c4 * c4, c4 * c4 * c4]

/-- Explicit finite list of elements of `H2 = ⟨(0 2), (1 3)⟩`. -/
def h2Elems : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2 * Equiv.swap 1 3]

lemma mem_H1_iff (g : Equiv.Perm (Fin 4)) : g ∈ H1 ↔ g ∈ h1Elems := by
  constructor
  · intro hg
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
    have hc4 : c4 ^ (4 : ℕ) = 1 := by decide
    have hmod : c4 ^ n = c4 ^ (n % 4) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod n 4]
      rw [zpow_add, zpow_mul, show c4 ^ (4 : ℤ) = 1 from by exact_mod_cast hc4, one_zpow, one_mul]
    rw [hmod]
    have hlt : 0 ≤ n % 4 ∧ n % 4 < 4 := ⟨Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n (by omega)⟩
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h]
    · change (1 : Equiv.Perm (Fin 4)) ∈ h1Elems; decide
    · change c4 ∈ h1Elems; decide
    · change c4 ^ (2 : ℕ) ∈ h1Elems; decide
    · change c4 ^ (3 : ℕ) ∈ h1Elems; decide
  · intro hg
    simp only [h1Elems, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact H1.one_mem
    · exact Subgroup.mem_zpowers c4
    · exact H1.mul_mem (Subgroup.mem_zpowers c4) (Subgroup.mem_zpowers c4)
    · exact H1.mul_mem (H1.mul_mem (Subgroup.mem_zpowers c4) (Subgroup.mem_zpowers c4)) (Subgroup.mem_zpowers c4)

lemma mem_H2_iff (g : Equiv.Perm (Fin 4)) : g ∈ H2 ↔ g ∈ h2Elems := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> decide
    | one => decide
    | mul x y _ _ ihx ihy =>
      revert ihx ihy
      have : ∀ a b : Equiv.Perm (Fin 4), a ∈ h2Elems → b ∈ h2Elems → a * b ∈ h2Elems := by decide
      exact this x y
    | inv x _ ihx =>
      revert ihx
      have : ∀ a : Equiv.Perm (Fin 4), a ∈ h2Elems → a⁻¹ ∈ h2Elems := by decide
      exact this x
  · intro hg
    have hs1 : Equiv.swap (0 : Fin 4) 2 ∈ H2 := Subgroup.subset_closure (by simp)
    have hs2 : Equiv.swap (1 : Fin 4) 3 ∈ H2 := Subgroup.subset_closure (by simp)
    simp only [h2Elems, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact H2.one_mem
    · exact hs1
    · exact hs2
    · exact H2.mul_mem hs1 hs2

instance decidableMemH1 : DecidablePred (· ∈ H1) :=
  fun g => decidable_of_iff (g ∈ h1Elems) (mem_H1_iff g).symm

instance decidableMemH2 : DecidablePred (· ∈ H2) :=
  fun g => decidable_of_iff (g ∈ h2Elems) (mem_H2_iff g).symm

lemma mem_doubleCoset_iff {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    x ∈ doubleCoset H g ↔ ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = h₁ * g * h₂ := Iff.rfl

def dc1 (a : Fin 3) (x : Equiv.Perm (Fin 4)) : Bool :=
  h1Elems.any fun h₁ => h1Elems.any fun h₂ => x == h₁ * rep1 a * h₂

def dc2 (a : Fin 3) (x : Equiv.Perm (Fin 4)) : Bool :=
  h2Elems.any fun h₁ => h2Elems.any fun h₂ => x == h₁ * rep2 a * h₂

lemma mem_dc1_iff (a : Fin 3) (x : Equiv.Perm (Fin 4)) :
    x ∈ doubleCoset H1 (rep1 a) ↔ dc1 a x = true := by
  simp only [doubleCoset, Set.mem_ofPred_eq, dc1, List.any_eq_true, beq_iff_eq, mem_H1_iff]

lemma mem_dc2_iff (a : Fin 3) (x : Equiv.Perm (Fin 4)) :
    x ∈ doubleCoset H2 (rep2 a) ↔ dc2 a x = true := by
  simp only [doubleCoset, Set.mem_ofPred_eq, dc2, List.any_eq_true, beq_iff_eq, mem_H2_iff]

lemma inclEquiv_refl (G : Type*) [Group G] (H : Subgroup G) : inclEquiv G H G H :=
  ⟨MulEquiv.refl _, rfl⟩

lemma inclEquiv_symm (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁)
    (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂)
    (h : inclEquiv G₁ H₁ G₂ H₂) : inclEquiv G₂ H₂ G₁ H₁ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, ?_⟩
  have := congrArg (Subgroup.map φ.symm.toMonoidHom) hφ
  rw [Subgroup.map_map, Subgroup.map_map] at this
  have hcomp : φ.symm.toMonoidHom.comp (φ.toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)) =
      QuotientGroup.mk' H₁.normalCore := by ext g; simp
  rw [hcomp] at this
  exact this.symm

lemma inclEquiv_trans (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁)
    (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂)
    (G₃ : Type u) [Group G₃] (H₃ : Subgroup G₃)
    (h₁₂ : inclEquiv G₁ H₁ G₂ H₂) (h₂₃ : inclEquiv G₂ H₂ G₃ H₃) :
    inclEquiv G₁ H₁ G₃ H₃ := by
  obtain ⟨φ, hφ⟩ := h₁₂
  obtain ⟨ψ, hψ⟩ := h₂₃
  refine ⟨φ.trans ψ, ?_⟩
  calc Subgroup.map ((φ.trans ψ).toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)) H₁
      = Subgroup.map ψ.toMonoidHom (Subgroup.map (φ.toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)) H₁) := by
          simp [Subgroup.map_map, MonoidHom.comp_assoc]
    _ = Subgroup.map ψ.toMonoidHom (Subgroup.map (QuotientGroup.mk' H₂.normalCore) H₂) := by rw [hφ]
    _ = Subgroup.map (ψ.toMonoidHom.comp (QuotientGroup.mk' H₂.normalCore)) H₂ := by
          simp [Subgroup.map_map]
    _ = Subgroup.map (QuotientGroup.mk' H₃.normalCore) H₃ := hψ

lemma coreFree_action (G : Type*) [Group G] (H : Subgroup G) (hcore : H.normalCore = ⊥) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) ∧ MulAction.IsPretransitive G (G ⧸ H) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    have hmem : g ∈ H.normalCore := fun x => by
      have hfix : g • ((x⁻¹ : G) : G ⧸ H) = ((x⁻¹ : G) : G ⧸ H) := by
        have := congrArg (fun p : Equiv.Perm (G ⧸ H) => p ((x⁻¹ : G) : G ⧸ H)) hg
        simpa using this
      have hfix' : ((g * x⁻¹ : G) : G ⧸ H) = ((x⁻¹ : G) : G ⧸ H) := hfix
      rw [QuotientGroup.eq] at hfix'
      have := H.inv_mem hfix'
      simpa [mul_assoc] using this
    rwa [hcore] at hmem
  · infer_instance

lemma coreFree_inclEquiv_iff (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁)
    (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂)
    (hc₁ : H₁.normalCore = ⊥) (hc₂ : H₂.normalCore = ⊥) :
    inclEquiv G₁ H₁ G₂ H₂ ↔
      ∃ (φ : G₁ ≃* G₂) (e : (G₁ ⧸ H₁) ≃ (G₂ ⧸ H₂)), ∀ (g : G₁) (x : G₁ ⧸ H₁), e (g • x) = φ g • e x := by
  let q₁ : G₁ ≃* (G₁ ⧸ H₁.normalCore) :=
    MulEquiv.ofBijective (QuotientGroup.mk' H₁.normalCore)
      ⟨by rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hc₁], QuotientGroup.mk'_surjective _⟩
  let q₂ : G₂ ≃* (G₂ ⧸ H₂.normalCore) :=
    MulEquiv.ofBijective (QuotientGroup.mk' H₂.normalCore)
      ⟨by rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hc₂], QuotientGroup.mk'_surjective _⟩
  constructor
  · rintro ⟨ψ, hψ⟩
    let φ : G₁ ≃* G₂ := (q₁.trans ψ).trans q₂.symm
    have hmap : Subgroup.map φ.toMonoidHom H₁ = H₂ := by
      apply Subgroup.map_injective (f := q₂.toMonoidHom) q₂.injective
      rw [Subgroup.map_map]
      have heq : q₂.toMonoidHom.comp φ.toMonoidHom = ψ.toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore) := by
        ext g; change q₂ (q₂.symm (ψ (q₁ g))) = ψ (QuotientGroup.mk' H₁.normalCore g)
        rw [q₂.apply_symm_apply]; rfl
      rw [heq]; exact hψ
    let toF : G₁ ⧸ H₁ → G₂ ⧸ H₂ :=
      Quotient.lift (fun g => ((φ g : G₂) : G₂ ⧸ H₂)) fun a b hab => by
        change (QuotientGroup.leftRel H₁) a b at hab
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.eq]
        have : φ (a⁻¹ * b) ∈ H₂ := hmap ▸ ⟨a⁻¹ * b, hab, rfl⟩
        simpa [map_mul, map_inv] using this
    let invF : G₂ ⧸ H₂ → G₁ ⧸ H₁ :=
      Quotient.lift (fun g => ((φ.symm g : G₁) : G₁ ⧸ H₁)) fun a b hab => by
        change (QuotientGroup.leftRel H₂) a b at hab
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.eq]
        have hmem : a⁻¹ * b ∈ Subgroup.map φ.toMonoidHom H₁ := hmap.symm ▸ hab
        rcases hmem with ⟨x, hx, hx_eq⟩
        have : φ.symm (a⁻¹ * b) = x := by rw [← hx_eq]; exact φ.symm_apply_apply x
        rw [map_mul, map_inv] at this
        rwa [this]
    refine ⟨φ, ⟨toF, invF, fun x => Quotient.inductionOn' x fun g => by simp [toF, invF],
      fun y => Quotient.inductionOn' y fun g => by simp [toF, invF]⟩, fun g x => ?_⟩
    exact Quotient.inductionOn' x fun a => by
      change ((φ (g * a) : G₂) : G₂ ⧸ H₂) = φ g • ((φ a : G₂) : G₂ ⧸ H₂)
      simp [map_mul]
  · rintro ⟨φ, e, he⟩
    -- Shift `e` by an element `g₀ ∈ G₂` so that `e 1 = g₀ • 1`, giving `φ' = conj g₀⁻¹ ∘ φ` mapping `H₁` to `H₂`.
    obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep (e ((1 : G₁) : G₁ ⧸ H₁))
    let φ' : G₁ ≃* G₂ := φ.trans (MulAut.conj g₀⁻¹)
    have hmap : Subgroup.map φ'.toMonoidHom H₁ = H₂ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        have hfix : x • ((1 : G₁) : G₁ ⧸ H₁) = ((1 : G₁) : G₁ ⧸ H₁) := by
          change ((x * 1 : G₁) : G₁ ⧸ H₁) = ((1 : G₁) : G₁ ⧸ H₁)
          rw [mul_one, QuotientGroup.eq]; simpa using H₁.inv_mem hx
        have hfix2 := congrArg e hfix
        rw [he, ← hg₀] at hfix2
        change ((φ x * g₀ : G₂) : G₂ ⧸ H₂) = (g₀ : G₂ ⧸ H₂) at hfix2
        rw [QuotientGroup.eq] at hfix2
        have := H₂.inv_mem hfix2
        simpa [φ', MulAut.conj_apply, mul_assoc] using this
      · intro hy
        refine ⟨φ'.symm y, ?_, φ'.apply_symm_apply y⟩
        have hfix2 : φ (φ'.symm y) • (g₀ : G₂ ⧸ H₂) = (g₀ : G₂ ⧸ H₂) := by
          change ((φ (φ'.symm y) * g₀ : G₂) : G₂ ⧸ H₂) = (g₀ : G₂ ⧸ H₂)
          rw [QuotientGroup.eq]
          have hval : φ' (φ'.symm y) = y := φ'.apply_symm_apply y
          have hinv : (φ (φ'.symm y) * g₀)⁻¹ * g₀ = (g₀⁻¹ * φ (φ'.symm y) * g₀)⁻¹ := by group
          have hval' : g₀⁻¹ * φ (φ'.symm y) * g₀ = y := by
            simp only [φ', MulEquiv.trans_apply, MulAut.conj_apply, inv_inv, mul_assoc] at hval ⊢
            exact hval
          rw [hinv, hval']; exact H₂.inv_mem hy
        have hfix1 : e (φ'.symm y • ((1 : G₁) : G₁ ⧸ H₁)) = e ((1 : G₁) : G₁ ⧸ H₁) := by
          rw [he, ← hg₀]; exact hfix2
        have := e.injective hfix1
        change ((φ'.symm y * 1 : G₁) : G₁ ⧸ H₁) = ((1 : G₁) : G₁ ⧸ H₁) at this
        rw [mul_one, QuotientGroup.eq] at this; exact by simpa using H₁.inv_mem this
    refine ⟨(q₁.symm.trans φ').trans q₂, ?_⟩
    apply Subgroup.map_injective (f := q₂.symm.toMonoidHom) q₂.symm.injective
    have heq : q₂.symm.toMonoidHom.comp (((q₁.symm.trans φ').trans q₂).toMonoidHom.comp
        (QuotientGroup.mk' H₁.normalCore)) = φ'.toMonoidHom := by
      ext g; change q₂.symm (q₂ (φ' (q₁.symm (q₁ g)))) = φ' g; simp
    have heq2 : q₂.symm.toMonoidHom.comp (QuotientGroup.mk' H₂.normalCore) = MonoidHom.id G₂ := by
      ext g; change q₂.symm (q₂ g) = g; simp
    rw [Subgroup.map_map, heq, Subgroup.map_map, heq2, Subgroup.map_id]
    exact hmap

lemma card_H1 : Nat.card H1 = 4 := by
  have h1 : Nat.card H1 = (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ h1Elems).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem_H1_iff), ← Fintype.card_eq_nat_card, Fintype.card_subtype]
  rw [h1]; decide

lemma card_H2 : Nat.card H2 = 4 := by
  have h2 : Nat.card H2 = (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ h2Elems).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem_H2_iff), ← Fintype.card_eq_nat_card, Fintype.card_subtype]
  rw [h2]; decide

lemma H1_coreFree : H1.normalCore = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  have hall : ∀ x : Equiv.Perm (Fin 4), x * g * x⁻¹ ∈ h1Elems := fun x => (mem_H1_iff _).mp (hg x)
  revert hall
  have : ∀ a : Equiv.Perm (Fin 4), (∀ x : Equiv.Perm (Fin 4), x * a * x⁻¹ ∈ h1Elems) → a = 1 := by decide
  exact this g

lemma H2_coreFree : H2.normalCore = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  have hall : ∀ x : Equiv.Perm (Fin 4), x * g * x⁻¹ ∈ h2Elems := fun x => (mem_H2_iff _).mp (hg x)
  revert hall
  have : ∀ a : Equiv.Perm (Fin 4), (∀ x : Equiv.Perm (Fin 4), x * a * x⁻¹ ∈ h2Elems) → a = 1 := by decide
  exact this g

lemma not_inclEquiv_H1_H2 : ¬ inclEquiv (Equiv.Perm (Fin 4)) H1 (Equiv.Perm (Fin 4)) H2 := by
  intro h
  rw [coreFree_inclEquiv_iff _ H1 _ H2 H1_coreFree H2_coreFree] at h
  obtain ⟨φ, e, he⟩ := h
  obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep (e ((1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H1))
  let φ' : Equiv.Perm (Fin 4) ≃* Equiv.Perm (Fin 4) := φ.trans (MulAut.conj g₀⁻¹)
  have hc4_mem : φ' c4 ∈ H2 := by
    have hfix : c4 • ((1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H1) = ((1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H1) := by
      change ((c4 * 1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H1) = ((1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H1)
      rw [mul_one, QuotientGroup.eq]; simpa using H1.inv_mem (Subgroup.mem_zpowers c4)
    have hfix2 := congrArg e hfix
    rw [he, ← hg₀] at hfix2
    change ((φ c4 * g₀ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H2) = (g₀ : Equiv.Perm (Fin 4) ⧸ H2) at hfix2
    rw [QuotientGroup.eq] at hfix2
    have := H2.inv_mem hfix2
    simpa [φ', MulAut.conj_apply, mul_assoc] using this
  have hsq : (φ' c4) * (φ' c4) = 1 := by
    have hm := (mem_H2_iff _).mp hc4_mem
    revert hm
    have : ∀ x : Equiv.Perm (Fin 4), x ∈ h2Elems → x * x = 1 := by decide
    exact this (φ' c4)
  rw [← map_mul, show (1 : Equiv.Perm (Fin 4)) = φ' 1 from (map_one φ').symm] at hsq
  have := φ'.injective hsq
  exact absurd this (by decide)

lemma card_stab_eq_filter {H : Subgroup (Equiv.Perm (Fin 4))} [DecidablePred (· ∈ H)]
    (g : Equiv.Perm (Fin 4)) :
    Nat.card { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x } * Nat.card H =
      (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ H).card := by
  have hbij : Nat.card { a : Equiv.Perm (Fin 4) // a⁻¹ * (g * a) ∈ H } =
      Nat.card { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x } * Nat.card H := by
    let p : { a : Equiv.Perm (Fin 4) // a⁻¹ * (g * a) ∈ H } →
        { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x } :=
      fun a => ⟨(a.1 : Equiv.Perm (Fin 4) ⧸ H), by
        change ((g * a.1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = (a.1 : Equiv.Perm (Fin 4) ⧸ H)
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using H.inv_mem a.2⟩
    have hcard_fib : ∀ y : { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x },
        Nat.card { a // p a = y } = Nat.card H := by
      intro ⟨y, hy⟩
      obtain ⟨a₀, rfl⟩ := Quotient.exists_rep y
      have ha₀ : a₀⁻¹ * (g * a₀) ∈ H := by
        change ((g * a₀ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = (a₀ : Equiv.Perm (Fin 4) ⧸ H) at hy
        rw [QuotientGroup.eq] at hy
        simpa [mul_assoc] using H.inv_mem hy
      refine Nat.card_congr
        { toFun := fun ⟨⟨a, _⟩, heq⟩ => ⟨a₀⁻¹ * a, by
            have := congrArg Subtype.val heq
            change (a : Equiv.Perm (Fin 4) ⧸ H) = (a₀ : Equiv.Perm (Fin 4) ⧸ H) at this
            rw [QuotientGroup.eq] at this
            exact H.inv_mem this⟩
          invFun := fun ⟨h, hh⟩ => ⟨⟨a₀ * h, by
            have : (a₀ * h)⁻¹ * (g * (a₀ * h)) = h⁻¹ * (a₀⁻¹ * (g * a₀)) * h := by group
            rw [this]
            exact H.mul_mem (H.mul_mem (H.inv_mem hh) ha₀) hh⟩, Subtype.ext (by
              change ((a₀ * h : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = (a₀ : Equiv.Perm (Fin 4) ⧸ H)
              rw [QuotientGroup.eq]
              simpa [mul_assoc] using H.inv_mem hh)⟩
          left_inv := fun ⟨⟨a, _⟩, _⟩ => Subtype.ext (Subtype.ext (by group))
          right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
    have hbij_prod : Nat.card { a : Equiv.Perm (Fin 4) // a⁻¹ * (g * a) ∈ H } =
        Nat.card ({ x : Equiv.Perm (Fin 4) ⧸ H // g • x = x } × H) := by
      refine Nat.card_congr ?_
      have heq : ∀ y : { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x }, { a // p a = y } ≃ H := by
        intro ⟨y, hy⟩
        let a₀ := (Quotient.exists_rep y).choose
        have ha₀_rep : ((a₀ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = y := (Quotient.exists_rep y).choose_spec
        have ha₀ : a₀⁻¹ * (g * a₀) ∈ H := by
          rw [← ha₀_rep] at hy
          change ((g * a₀ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = (a₀ : Equiv.Perm (Fin 4) ⧸ H) at hy
          rw [QuotientGroup.eq] at hy
          simpa [mul_assoc] using H.inv_mem hy
        exact
          { toFun := fun ⟨⟨a, _⟩, hpa⟩ => ⟨a₀⁻¹ * a, by
              have hval : (a : Equiv.Perm (Fin 4) ⧸ H) = y := congrArg Subtype.val hpa
              rw [← ha₀_rep, QuotientGroup.eq] at hval
              exact H.inv_mem hval⟩
            invFun := fun ⟨h, hh⟩ => ⟨⟨a₀ * h, by
              have : (a₀ * h)⁻¹ * (g * (a₀ * h)) = h⁻¹ * (a₀⁻¹ * (g * a₀)) * h := by group
              rw [this]
              exact H.mul_mem (H.mul_mem (H.inv_mem hh) ha₀) hh⟩, Subtype.ext (by
                change ((a₀ * h : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = y
                rw [← ha₀_rep, QuotientGroup.eq]
                simpa [mul_assoc] using H.inv_mem hh)⟩
            left_inv := fun ⟨⟨a, _⟩, _⟩ => Subtype.ext (Subtype.ext (by group))
            right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
      have hheq : ∀ (y₁ y₂ : { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x }) (e : y₁ = y₂)
          (a₁ : { a // p a = y₁ }) (a₂ : { a // p a = y₂ }), a₁.1 = a₂.1 →
          heq y₁ a₁ = heq y₂ a₂ := by
        rintro y₁ _ rfl ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
        cases h; rfl
      exact
        { toFun := fun a => ⟨p a, heq (p a) ⟨a, rfl⟩⟩
          invFun := fun ⟨y, h⟩ => ((heq y).symm h).1
          left_inv := fun a => by
            have := (heq (p a)).symm_apply_apply ⟨a, rfl⟩
            exact congrArg Subtype.val this
          right_inv := fun ⟨y, h⟩ => by
            let z := (heq y).symm h
            refine Prod.ext z.2 ?_
            exact (hheq (p z.1) y z.2 ⟨z.1, rfl⟩ z rfl).trans ((heq y).apply_symm_apply h) }
    rw [hbij_prod, Nat.card_prod]
  rw [← hbij, ← Fintype.card_eq_nat_card, Fintype.card_subtype]

set_option maxHeartbeats 800000 in
lemma hist_eq (k : ℕ) (hk : k ≤ 6) :
    (Finset.univ.filter fun g : Equiv.Perm (Fin 4) =>
      (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card / 4 = k).card =
    (Finset.univ.filter fun g : Equiv.Perm (Fin 4) =>
      (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card / 4 = k).card := by
  have ha1 : ∀ g : Equiv.Perm (Fin 4),
      let c := (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card
      c = 0 ∨ c = 8 ∨ c = 24 := by decide
  have ha2 : ∀ g : Equiv.Perm (Fin 4),
      let c := (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card
      c = 0 ∨ c = 8 ∨ c = 24 := by decide
  have hc1_0 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card = 0).card = 14 := by decide
  have hc2_0 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card = 0).card = 14 := by decide
  have hc1_8 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card = 8).card = 9 := by decide
  have hc2_8 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card = 8).card = 9 := by decide
  have hc1_24 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card = 24).card = 1 := by decide
  have hc2_24 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card = 24).card = 1 := by decide
  interval_cases k
  · rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card / 4 = 0) =
        Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card = 0 from by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases ha1 g with h | h | h <;> omega,
      show (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card / 4 = 0) =
        Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card = 0 from by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases ha2 g with h | h | h <;> omega,
      hc1_0, hc2_0]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha1 g with h | h | h <;> omega),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha2 g with h | h | h <;> omega)]
  · rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card / 4 = 2) =
        Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card = 8 from by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases ha1 g with h | h | h <;> omega,
      show (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card / 4 = 2) =
        Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card = 8 from by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases ha2 g with h | h | h <;> omega,
      hc1_8, hc2_8]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha1 g with h | h | h <;> omega),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha2 g with h | h | h <;> omega)]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha1 g with h | h | h <;> omega),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha2 g with h | h | h <;> omega)]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha1 g with h | h | h <;> omega),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ => by rcases ha2 g with h | h | h <;> omega)]
  · rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card / 4 = 6) =
        Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h1Elems).card = 24 from by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases ha1 g with h | h | h <;> omega,
      show (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card / 4 = 6) =
        Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ h2Elems).card = 24 from by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases ha2 g with h | h | h <;> omega,
      hc1_24, hc2_24]

end OMA159290

theorem OMA.solution : type_of% @OMA.S_mo_159290.main := by
  refine ⟨OMA159290.inclEquiv_refl, OMA159290.inclEquiv_symm, OMA159290.inclEquiv_trans,
    OMA159290.coreFree_action, OMA159290.coreFree_inclEquiv_iff, ?_⟩
  refine ⟨OMA159290.card_H1, OMA159290.card_H2, OMA159290.H1_coreFree, OMA159290.H2_coreFree,
    OMA159290.not_inclEquiv_H1_H2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    constructor
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rw [OMA159290.mem_dc1_iff] at hx1 hx2
      revert a b hab x hx1 hx2; decide
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rw [OMA159290.mem_dc2_iff] at hx1 hx2
      revert a b hab x hx1 hx2; decide
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, OMA159290.mem_dc1_iff]
    revert x; decide
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, OMA159290.mem_dc2_iff]
    revert x; decide
  · intro a; constructor
    · intro x hx; rw [OMA159290.mem_dc1_iff] at hx ⊢; revert a x hx; decide
    · intro x hx; rw [OMA159290.mem_dc2_iff] at hx ⊢; revert a x hx; decide
  · intro a; constructor
    · have h1 : Nat.card (doubleCoset H1 (rep1 a)) = (Finset.univ.filter fun x => OMA159290.dc1 a x = true).card := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => OMA159290.mem_dc1_iff a x),
          ← Fintype.card_eq_nat_card, Fintype.card_subtype]
      have h2 : Nat.card (doubleCoset H2 (rep2 a)) = (Finset.univ.filter fun x => OMA159290.dc2 a x = true).card := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => OMA159290.mem_dc2_iff a x),
          ← Fintype.card_eq_nat_card, Fintype.card_subtype]
      rw [h1, h2]; clear h1 h2; revert a; decide
    · have h1 : Nat.card (↥(H1 ⊓ Subgroup.map (MulAut.conj (rep1 a)).toMonoidHom H1)) =
          (Finset.univ.filter fun x : Equiv.Perm (Fin 4) => x ∈ OMA159290.h1Elems ∧ (rep1 a)⁻¹ * x * rep1 a ∈ OMA159290.h1Elems).card := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Equiv.Perm (Fin 4) =>
            x ∈ OMA159290.h1Elems ∧ (rep1 a)⁻¹ * x * rep1 a ∈ OMA159290.h1Elems) fun x => by
              simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, OMA159290.mem_H1_iff]
              exact ⟨fun ⟨hx, y, hy, hyx⟩ => ⟨hx, by
                  have : (rep1 a)⁻¹ * x * rep1 a = y := by rw [← hyx]; group
                  rwa [this]⟩,
                fun ⟨hx, hy⟩ => ⟨hx, (rep1 a)⁻¹ * x * rep1 a, hy, by group⟩⟩),
          ← Fintype.card_eq_nat_card, Fintype.card_subtype]
      have h2 : Nat.card (↥(H2 ⊓ Subgroup.map (MulAut.conj (rep2 a)).toMonoidHom H2)) =
          (Finset.univ.filter fun x : Equiv.Perm (Fin 4) => x ∈ OMA159290.h2Elems ∧ (rep2 a)⁻¹ * x * rep2 a ∈ OMA159290.h2Elems).card := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Equiv.Perm (Fin 4) =>
            x ∈ OMA159290.h2Elems ∧ (rep2 a)⁻¹ * x * rep2 a ∈ OMA159290.h2Elems) fun x => by
              simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, OMA159290.mem_H2_iff]
              exact ⟨fun ⟨hx, y, hy, hyx⟩ => ⟨hx, by
                  have : (rep2 a)⁻¹ * x * rep2 a = y := by rw [← hyx]; group
                  rwa [this]⟩,
                fun ⟨hx, hy⟩ => ⟨hx, (rep2 a)⁻¹ * x * rep2 a, hy, by group⟩⟩),
          ← Fintype.card_eq_nat_card, Fintype.card_subtype]
      rw [h1, h2]; clear h1 h2; revert a; decide
  · intro a b c
    have h1 : Nat.card { x : Equiv.Perm (Fin 4) // x ∈ doubleCoset H1 (rep1 a) ∧ x⁻¹ * rep1 c ∈ doubleCoset H1 (rep1 b) } =
        (Finset.univ.filter fun x : Equiv.Perm (Fin 4) => OMA159290.dc1 a x = true ∧ OMA159290.dc1 b (x⁻¹ * rep1 c) = true).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Equiv.Perm (Fin 4) =>
          OMA159290.dc1 a x = true ∧ OMA159290.dc1 b (x⁻¹ * rep1 c) = true) fun x => by
            simp [OMA159290.mem_dc1_iff]),
        ← Fintype.card_eq_nat_card, Fintype.card_subtype]
    have h2 : Nat.card { x : Equiv.Perm (Fin 4) // x ∈ doubleCoset H2 (rep2 a) ∧ x⁻¹ * rep2 c ∈ doubleCoset H2 (rep2 b) } =
        (Finset.univ.filter fun x : Equiv.Perm (Fin 4) => OMA159290.dc2 a x = true ∧ OMA159290.dc2 b (x⁻¹ * rep2 c) = true).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Equiv.Perm (Fin 4) =>
          OMA159290.dc2 a x = true ∧ OMA159290.dc2 b (x⁻¹ * rep2 c) = true) fun x => by
            simp [OMA159290.mem_dc2_iff]),
        ← Fintype.card_eq_nat_card, Fintype.card_subtype]
    rw [h1, h2]; clear h1 h2; revert a b c; decide
  · have hnorm_iff : ∀ (H : Subgroup (Equiv.Perm (Fin 4))) (L : List (Equiv.Perm (Fin 4))),
        (∀ x, x ∈ H ↔ x ∈ L) → ∀ g : Equiv.Perm (Fin 4),
        g ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))) ↔
          (∀ h ∈ L, g * h * g⁻¹ ∈ L) := by
      intro H L hL g
      constructor
      · intro hg h hh; exact (hL _).mp ((hg h).mp ((hL h).mpr hh))
      · intro hg h
        refine ⟨fun hh => (hL _).mpr (hg h ((hL h).mp hh)), fun hh => ?_⟩
        let S : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun x => x ∈ L
        have hsub : S.image (fun x => g * x * g⁻¹) ⊆ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg x (Finset.mem_filter.mp hx).2⟩
        have hcard : (S.image fun x => g * x * g⁻¹).card = S.card :=
          Finset.card_image_of_injective S fun x y hxy => by
            have := congrArg (fun z => g⁻¹ * z * g) hxy; simpa [mul_assoc] using this
        have heq : S.image (fun x => g * x * g⁻¹) = S :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        have hmem_im : g * h * g⁻¹ ∈ S.image (fun x => g * x * g⁻¹) :=
          heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL _).mp hh⟩
        rcases Finset.mem_image.mp hmem_im with ⟨x, hx, hxe⟩
        have hx_eq : x = h := by
          have := congrArg (fun z => g⁻¹ * z * g) hxe; simpa [mul_assoc] using this
        exact (hL h).mpr (hx_eq ▸ (Finset.mem_filter.mp hx).2)
    have h1 : Nat.card (Subgroup.normalizer (H1 : Set (Equiv.Perm (Fin 4)))) =
        (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => OMA159290.h1Elems.all fun h => decide (g * h * g⁻¹ ∈ OMA159290.h1Elems)).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g : Equiv.Perm (Fin 4) =>
          (OMA159290.h1Elems.all fun h => decide (g * h * g⁻¹ ∈ OMA159290.h1Elems)) = true) fun g => by
            rw [hnorm_iff H1 OMA159290.h1Elems OMA159290.mem_H1_iff g]; simp),
        ← Fintype.card_eq_nat_card, Fintype.card_subtype]
    have h2 : Nat.card (Subgroup.normalizer (H2 : Set (Equiv.Perm (Fin 4)))) =
        (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => OMA159290.h2Elems.all fun h => decide (g * h * g⁻¹ ∈ OMA159290.h2Elems)).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g : Equiv.Perm (Fin 4) =>
          (OMA159290.h2Elems.all fun h => decide (g * h * g⁻¹ ∈ OMA159290.h2Elems)) = true) fun g => by
            rw [hnorm_iff H2 OMA159290.h2Elems OMA159290.mem_H2_iff g]; simp),
        ← Fintype.card_eq_nat_card, Fintype.card_subtype]
    rw [h1, h2]; clear h1 h2 hnorm_iff; decide
  · intro k
    have hs1 : ∀ g : Equiv.Perm (Fin 4), Nat.card { x : Equiv.Perm (Fin 4) ⧸ H1 // g • x = x } =
        (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ OMA159290.h1Elems).card / 4 := by
      intro g
      have h := OMA159290.card_stab_eq_filter (H := H1) g
      rw [OMA159290.card_H1] at h
      have heq : (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ H1) =
          Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ OMA159290.h1Elems := by
        ext a; simp [OMA159290.mem_H1_iff]
      rw [heq] at h; omega
    have hs2 : ∀ g : Equiv.Perm (Fin 4), Nat.card { x : Equiv.Perm (Fin 4) ⧸ H2 // g • x = x } =
        (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ OMA159290.h2Elems).card / 4 := by
      intro g
      have h := OMA159290.card_stab_eq_filter (H := H2) g
      rw [OMA159290.card_H2] at h
      have heq : (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ H2) =
          Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ OMA159290.h2Elems := by
        ext a; simp [OMA159290.mem_H2_iff]
      rw [heq] at h; omega
    simp_rw [hs1, hs2]
    by_cases hk : k ≤ 6
    · exact OMA159290.hist_eq k hk
    · have h0 : ∀ (L : List (Equiv.Perm (Fin 4))), L.length = 4 →
          (Finset.univ.filter fun g : Equiv.Perm (Fin 4) =>
            (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ L).card / 4 = k).card = 0 := by
        intro L _; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _
        have hle : (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => a⁻¹ * (g * a) ∈ L).card ≤ 24 :=
          le_trans (Finset.card_filter_le _ _) (by decide)
        omega
      rw [h0 OMA159290.h1Elems rfl, h0 OMA159290.h2Elems rfl]
