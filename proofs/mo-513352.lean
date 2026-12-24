/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 825657307b5d766f93af0e3e787fbd436ef2c4e5).
Proof from @apullin (PR #202058, commit 9976a8b100601f555b1dc8f62c51cff86c5d6a13).
Source: https://github.com/apullin/open-math-agents/blob/9976a8b100601f555b1dc8f62c51cff86c5d6a13/proofs/mo-513352.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_513352

-- Problem: Ascending HNN extensions of finite rank free groups and maximal subgroup of infinite index
-- Upstream: formal-conjectures statements/mo-513352.lean:0 (declaration OMA.S_mo_513352.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)
--
-- In the strict case we use the twisted stable letter idea of Akhmedov and
-- Mahmudov, arXiv:2609.25125v2, Section 3 (iii). A labelled coset action gives
-- the separating retraction. In the surjective case we use ping-pong for
-- affine permutations on the reduced words of the free group.

namespace OMA.Mo513352

universe u v

/-- A finitely generated group has a coatom above every proper subgroup. -/
theorem exists_coatom_ge_of_fg {G : Type u} [Group G] [Group.FG G]
    {D : Subgroup G} (hD : D ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ D ≤ M := by
  classical
  have hc : IsCompactElement (⊤ : Subgroup G) := by
    rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le]
    intro s hs hdir htop
    obtain ⟨gens, hgens⟩ := (Group.fg_def.mp (inferInstance : Group.FG G))
    have hex : ∀ t : Finset G, (↑t : Set G) ⊆ ↑(sSup s) →
        ∃ K ∈ s, (↑t : Set G) ⊆ K := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨K, hK⟩ := hs
        exact ⟨K, hK, by simp⟩
      | @insert g t hgt ih =>
        intro ht
        have hg : g ∈ sSup s := ht (by simp)
        obtain ⟨K, hK, hgK⟩ := (Subgroup.mem_sSup_of_directedOn hs hdir).mp hg
        obtain ⟨L, hL, htL⟩ := ih (fun _ hx => ht (Finset.mem_insert_of_mem hx))
        obtain ⟨J, hJ, hKJ, hLJ⟩ := hdir K hK L hL
        refine ⟨J, hJ, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hKJ hgK, fun _ hx => hLJ (htL hx)⟩
    have hgs : (↑gens : Set G) ⊆ ↑(sSup s) := fun g _ => htop (Subgroup.mem_top g)
    obtain ⟨K, hK, hgenK⟩ := hex gens hgs
    refine ⟨K, hK, ?_⟩
    rwa [← hgens, Subgroup.closure_le]
  let : IsCoatomic (Subgroup G) := CompleteLattice.coatomic_of_top_compact hc
  exact (eq_top_or_exists_le_coatom D).resolve_left hD

/-- A proper subgroup mapping onto every finite quotient is contained in an
infinite index maximal subgroup. This is the argument of Akhmedov–Mahmudov,
arXiv:2609.25125, Proposition 3.2. -/
theorem exists_isCoatom_index_zero_of_finite_images
    {G : Type u} [Group G] [Group.FG G] {D : Subgroup G} (hD : D ≠ ⊤)
    (hdense : ∀ (Q : Type u) [Group Q] [Finite Q] (f : G →* Q), D.map f = f.range) :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index = 0 := by
  obtain ⟨M, hM, hDM⟩ := exists_coatom_ge_of_fg hD
  refine ⟨M, hM, ?_⟩
  by_contra hn
  let : M.FiniteIndex := ⟨hn⟩
  let : Finite (G ⧸ M.normalCore) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let q := QuotientGroup.mk' M.normalCore
  have hmap : M.map q = ⊤ := top_unique (by
    rw [← MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective M.normalCore),
      ← hdense _ q]
    exact Subgroup.map_mono hDM)
  have hcomap := congrArg (Subgroup.comap q) hmap
  change (M.map (QuotientGroup.mk' M.normalCore)).comap
    (QuotientGroup.mk' M.normalCore) = _ at hcomap
  rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr M.normalCore_le,
    Subgroup.comap_top] at hcomap
  exact hM.ne_top hcomap

/-- Any HNN extension of a finitely generated group is finitely generated. -/
theorem groupFG_hnnExtension {F : Type u} [Group F] [Group.FG F]
    (A B : Subgroup F) (e : A ≃* B) :
    Group.FG (HNNExtension F A B e) := by
  classical
  obtain ⟨s, hs⟩ := (Group.fg_def.mp (inferInstance : Group.FG F))
  let i : F →* HNNExtension F A B e := HNNExtension.of
  let t : HNNExtension F A B e := HNNExtension.t
  let D := Subgroup.closure (↑(insert t (s.image i)) : Set (HNNExtension F A B e))
  have ht : t ∈ D := Subgroup.subset_closure (by simp)
  have hi : ∀ x : F, i x ∈ D := by
    have hle : (⊤ : Subgroup F) ≤ D.comap i := by
      rw [← hs, Subgroup.closure_le]
      intro y hy
      exact Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem i hy))
    exact fun x => hle (Subgroup.mem_top x)
  have hall (x : HNNExtension F A B e) : x ∈ D := by
    induction x using HNNExtension.induction_on with
    | of g => exact hi g
    | t => exact ht
    | mul _ _ ha hb => exact D.mul_mem ha hb
    | inv _ ha => exact D.inv_mem ha
  exact Group.fg_def.mpr ⟨insert t (s.image i), top_unique (fun x _ => hall x)⟩

/-- The two copies of the base of an ascending HNN extension have the same
image in every finite group. -/
theorem map_range_ascHNN_eq
    {F : Type u} [Group F] {P : Subgroup F} (e : (⊤ : Subgroup F) ≃* P)
    {Q : Type v} [Group Q] [Finite Q] (f : HNNExtension F ⊤ P e →* Q) :
    P.map (f.comp HNNExtension.of) = (f.comp HNNExtension.of).range := by
  let i : F →* HNNExtension F ⊤ P e := HNNExtension.of
  let t : HNNExtension F ⊤ P e := HNNExtension.t
  let R : Subgroup Q := (f.comp i).range
  let c : Q ≃* Q := MulAut.conj (f t)
  have h : P.map (f.comp i) = R.map c.toMonoidHom := by
    ext y
    change (∃ x ∈ P, f (i x) = y) ↔ ∃ z ∈ R, c z = y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
      refine ⟨f (i a), ⟨a, rfl⟩, ?_⟩
      change f t * f (i a) * (f t)⁻¹ = f (i x)
      rw [← map_mul, ← map_inv, ← map_mul, ← HNNExtension.equiv_eq_conj (φ := e) a]
      exact congrArg (fun z : P => f (i z)) ha
    · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
      let a' : (⊤ : Subgroup F) := ⟨a, Subgroup.mem_top a⟩
      refine ⟨e a', (e a').property, ?_⟩
      change f (i (e a')) = f t * f (i a) * (f t)⁻¹
      rw [HNNExtension.equiv_eq_conj (φ := e) a', map_mul, map_mul, map_inv]
  refine Subgroup.eq_of_le_of_card_ge (fun y hy => ?_) ?_
  · obtain ⟨x, _, hx⟩ := hy
    exact ⟨x, hx⟩
  · change Nat.card R ≤ Nat.card (P.map (f.comp i))
    rw [h]
    exact le_of_eq (Nat.card_congr (c.subgroupMap R).toEquiv)

/-- A subgroup containing the image of the associated subgroup and a base
element times the stable letter has full image in every finite group. -/
theorem map_eq_range_of_ascHNN
    {F : Type u} [Group F] {P : Subgroup F} (e : (⊤ : Subgroup F) ≃* P)
    {D : Subgroup (HNNExtension F ⊤ P e)}
    (hP : P.map HNNExtension.of ≤ D) (u : F)
    (ht : HNNExtension.of u * HNNExtension.t ∈ D)
    {Q : Type v} [Group Q] [Finite Q] (f : HNNExtension F ⊤ P e →* Q) :
    D.map f = f.range := by
  let i : F →* HNNExtension F ⊤ P e := HNNExtension.of
  let t : HNNExtension F ⊤ P e := HNNExtension.t
  have hbase (x : F) : f (i x) ∈ D.map f := by
    have hx : f (i x) ∈ (f.comp i).range := ⟨x, rfl⟩
    rw [← map_range_ascHNN_eq e f] at hx
    obtain ⟨y, hy, hy'⟩ := hx
    exact ⟨i y, hP ⟨y, hy, rfl⟩, hy'⟩
  have hletter : f t ∈ D.map f := by
    have hv : f (i u * t) ∈ D.map f := ⟨_, ht, rfl⟩
    simpa [map_mul] using (D.map f).mul_mem ((D.map f).inv_mem (hbase u)) hv
  apply le_antisymm
  · rintro y ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro y ⟨x, rfl⟩
    induction x using HNNExtension.induction_on with
    | of g => exact hbase g
    | t => exact hletter
    | mul _ _ ha hb => exact map_mul f _ _ ▸ (D.map f).mul_mem ha hb
    | inv _ ha => exact map_inv f _ ▸ (D.map f).inv_mem ha

open Function

/-- In an ascending conjugation relation, words generated by a
forward invariant subgroup and the stable letter have a normal form. -/
theorem exists_twisted_form_of_mem
    {F : Type u} {G : Type v} [Group F] [Group G]
    (i : F →* G) (s : G) (θ : F →* F) (K : Subgroup F)
    (hs : ∀ x, s * i x = i (θ x) * s)
    (hK : ∀ x ∈ K, θ x ∈ K)
    {y : G}
    (hy : y ∈ K.map i ⊔ Subgroup.zpowers s) :
    ∃ (a b : ℕ) (x : F), x ∈ K ∧ y = (s ^ a)⁻¹ * i x * s ^ b := by
  have hp (k : ℕ) (x : F) : s ^ k * i x = i ((θ^[k]) x) * s ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hs, mul_assoc, iterate_succ_apply']
  have hc (a b k : ℕ) (x : F) :
      (s ^ (a + k))⁻¹ * i ((θ^[k]) x) * s ^ (b + k) = (s ^ a)⁻¹ * i x * s ^ b := by
    rw [Nat.add_comm a k, Nat.add_comm b k, pow_add, pow_add, mul_inv_rev]
    calc
      _ = (s ^ a)⁻¹ * ((s ^ k)⁻¹ * (i ((θ^[k]) x) * s ^ k)) * s ^ b := by group
      _ = _ := by rw [← hp]; simp
  have hK' (x : F) (hx : x ∈ K) (k : ℕ) : (θ^[k]) x ∈ K := by
    induction k with
    | zero => exact hx
    | succ k ih => exact iterate_succ_apply' _ _ _ ▸ hK _ ih
  let R : Subgroup G :=
    { carrier := {z | ∃ (a b : ℕ) (x : F), x ∈ K ∧ z = (s ^ a)⁻¹ * i x * s ^ b}
      one_mem' := ⟨0, 0, 1, K.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, x, hx, rfl⟩
        exact ⟨b, a, x⁻¹, K.inv_mem hx, by simp [mul_inv_rev, mul_assoc]⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, x, hx, rfl⟩ ⟨c, d, w, hw, rfl⟩
        refine ⟨a + c, d + b, (θ^[c]) x * (θ^[b]) w,
          K.mul_mem (hK' x hx c) (hK' w hw b), ?_⟩
        rw [← hc a b c x, ← hc c d b w, Nat.add_comm c b, map_mul]
        group }
  have hle : K.map i ⊔ Subgroup.zpowers s ≤ R := by
    refine sup_le ?_ ((Subgroup.zpowers_le).2 ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨0, 0, x, hx, by simp⟩
    · exact ⟨0, 1, 1, K.one_mem, by simp⟩
  exact hle hy

/-- A base element in the generated subgroup has a forward iterate in the
forward invariant subgroup. -/
theorem exists_iterate_mem_of_mem_twisted
    {F : Type u} {G : Type v} [Group F] [Group G]
    (i : F →* G) (hi : Injective i) (s : G) (θ : F →* F) (K : Subgroup F)
    (hs : ∀ x, s * i x = i (θ x) * s)
    (hK : ∀ x ∈ K, θ x ∈ K)
    (χ : G →* Multiplicative ℤ) (hχi : ∀ x, χ (i x) = 1)
    (hχs : χ s = Multiplicative.ofAdd 1)
    {z : F} (hz : i z ∈ K.map i ⊔ Subgroup.zpowers s) :
    ∃ k : ℕ, (θ^[k]) z ∈ K := by
  obtain ⟨a, b, x, hx, heq⟩ := exists_twisted_form_of_mem i s θ K hs hK hz
  have hab : a = b := by
    have he := congrArg (fun y => (χ y).toAdd) heq
    simp only [map_mul, map_inv, map_pow, hχs, hχi] at he
    change (0 : ℤ) = -(a • (1 : ℤ)) + 0 + b • (1 : ℤ) at he
    simp only [nsmul_one, add_zero] at he
    omega
  subst b
  have hp (k : ℕ) : s ^ k * i z = i ((θ^[k]) z) * s ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hs, mul_assoc, iterate_succ_apply']
  have he : s ^ a * i z = i x * s ^ a := by rw [heq]; group
  have hx' := hi (mul_right_cancel ((hp a).symm.trans he))
  exact ⟨a, hx' ▸ hx⟩

/-- Properness of the subgroup generated by the associated subgroup and a
twisted stable letter, given a retraction that separates the two base copies. -/
theorem exists_isCoatom_index_zero_of_twist
    {F : Type u} [Group F] [Group.FG F] {P : Subgroup F} (e : (⊤ : Subgroup F) ≃* P)
    (u : F) (L : Subgroup F)
    (hP : P ≤ L) (hu : u ∉ L)
    (hθ : ∀ x : F, u * (e ⟨x, Subgroup.mem_top x⟩ : F) * u⁻¹ ∈ L)
    (r : L →* F) (hrP : ∀ (x : F) (hx : x ∈ P), r ⟨x, hP hx⟩ = 1)
    (hrθ : ∀ x : F, r ⟨_, hθ x⟩ = x) :
    ∃ M : Subgroup (HNNExtension F ⊤ P e), IsCoatom M ∧ M.index = 0 := by
  let : Group.FG (HNNExtension F ⊤ P e) := groupFG_hnnExtension _ _ e
  let i : F →* HNNExtension F ⊤ P e := HNNExtension.of
  let t : HNNExtension F ⊤ P e := HNNExtension.t
  let s := i u * t
  let θ : F →* F := (MulAut.conj u).toMonoidHom.comp
    (P.subtype.comp (e.toMonoidHom.comp
      (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom))
  have hθ' (x : F) : θ x ∈ L := hθ x
  have hrθ' (x : F) : r ⟨θ x, hθ' x⟩ = x := hrθ x
  have hs (x : F) : s * i x = i (θ x) * s := by
    have ht := HNNExtension.t_mul_of (φ := e) ⟨x, Subgroup.mem_top x⟩
    change t * i x = i (e ⟨x, Subgroup.mem_top x⟩ : F) * t at ht
    change (i u * t) * i x = i (u * (e ⟨x, Subgroup.mem_top x⟩ : F) * u⁻¹) * (i u * t)
    rw [mul_assoc, ht, map_mul, map_mul, map_inv]
    group
  let W : Set F := {y | ∃ (k : ℕ) (x : F), x ∈ P ∧ (θ^[k]) x = y}
  let K : Subgroup F := Subgroup.closure W
  have hPW : (P : Set F) ⊆ W := fun x hx => ⟨0, x, hx, rfl⟩
  have hPK : P ≤ K := fun _ hx => Subgroup.subset_closure (hPW hx)
  have hKL : K ≤ L := by
    change Subgroup.closure W ≤ L
    rw [Subgroup.closure_le]
    rintro _ ⟨k, x, hx, rfl⟩
    cases k with
    | zero => exact hP hx
    | succ k =>
      rw [iterate_succ_apply']
      exact hθ' _
  have hK : ∀ x ∈ K, θ x ∈ K := by
    have hle : K ≤ K.comap θ := by
      change Subgroup.closure W ≤ K.comap θ
      rw [Subgroup.closure_le]
      rintro _ ⟨k, x, hx, rfl⟩
      exact Subgroup.subset_closure ⟨k + 1, x, hx, iterate_succ_apply' _ _ _⟩
    exact fun _ hx => hle hx
  have hrK (x : F) (hx : x ∈ K) : r ⟨x, hKL hx⟩ ∈ K := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨k, x, hx, rfl⟩ := hy
      cases k with
      | zero =>
        change r ⟨x, hP hx⟩ ∈ K
        rw [hrP x hx]
        exact K.one_mem
      | succ k =>
        change r ⟨(θ^[k.succ]) x, _⟩ ∈ K
        simp only [iterate_succ_apply', hrθ']
        exact Subgroup.subset_closure ⟨k, x, hx, rfl⟩
    | one =>
      change r 1 ∈ K
      rw [map_one]
      exact K.one_mem
    | mul y z hy hz ihy ihz =>
      change r (⟨y, hKL hy⟩ * ⟨z, hKL hz⟩) ∈ K
      rw [map_mul]
      exact K.mul_mem ihy ihz
    | inv y hy ihy =>
      change r ((⟨y, hKL hy⟩ : L)⁻¹) ∈ K
      rw [map_inv]
      exact K.inv_mem ihy
  have hback (x : F) (hx : θ x ∈ K) : x ∈ K := by
    simpa only [hrθ'] using hrK (θ x) hx
  let χ : HNNExtension F ⊤ P e →* Multiplicative ℤ :=
    HNNExtension.lift 1 (Multiplicative.ofAdd 1) (by simp)
  have hχi (x : F) : χ (i x) = 1 := by simp [χ, i]
  have hχs : χ s = Multiplicative.ofAdd 1 := by simp [s, χ, i, t]
  let D := P.map i ⊔ Subgroup.zpowers s
  have hD : D ≠ ⊤ := by
    intro heq
    have hiuD : i u ∈ D := by
      rw [heq]
      exact Subgroup.mem_top _
    have huD : i u ∈ K.map i ⊔ Subgroup.zpowers s :=
      (sup_le_sup (Subgroup.map_mono hPK) le_rfl : D ≤ _) hiuD
    obtain ⟨k, hk⟩ :=
      exists_iterate_mem_of_mem_twisted i (HNNExtension.of_injective e) s θ K hs hK χ hχi hχs huD
    have hku (z : F) (n : ℕ) : (θ^[n]) z ∈ K → z ∈ K := by
      induction n with
      | zero => exact id
      | succ n ih => rw [iterate_succ_apply']; exact fun hx => ih (hback _ hx)
    exact hu (hKL (hku u k hk))
  apply exists_isCoatom_index_zero_of_finite_images hD
  intro Q _ _ f
  exact map_eq_range_of_ascHNN e le_sup_left u
    ((le_sup_right : Subgroup.zpowers s ≤ D) (Subgroup.mem_zpowers s)) f

end OMA.Mo513352

namespace OMA.Mo513352

open MulAction

section Labels

variable {α X A : Type} [Group A] [MulAction (FreeGroup α) X]

/-- Label lifts of the action on a set, with labels in an arbitrary group. -/
private def labelLift (l : α → X → A) :
    FreeGroup α →* (X → A) ⋊[mulAutArrow] FreeGroup α :=
  FreeGroup.lift fun a => ⟨fun x => l a ((FreeGroup.of a)⁻¹ • x), FreeGroup.of a⟩

private theorem labelLift_right (l : α → X → A) (g : FreeGroup α) :
    (labelLift l g).right = g := by
  have h : SemidirectProduct.rightHom.comp (labelLift l) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp [labelLift]
  exact DFunLike.congr_fun h g

/-- The label for a word following its action from a given source point. -/
private def liftedLabel (l : α → X → A) (g : FreeGroup α) (x : X) : A :=
  (labelLift l g).left (g • x)

private theorem liftedLabel_one (l : α → X → A) (x : X) :
    liftedLabel l 1 x = 1 := by
  simp [liftedLabel]

private theorem liftedLabel_of (l : α → X → A) (a : α) (x : X) :
    liftedLabel l (FreeGroup.of a) x = l a x := by
  simp [liftedLabel, labelLift]

private theorem liftedLabel_mul (l : α → X → A) (g h : FreeGroup α) (x : X) :
    liftedLabel l (g * h) x = liftedLabel l g (h • x) * liftedLabel l h x := by
  unfold liftedLabel
  rw [map_mul]
  change (labelLift l g).left ((g * h) • x) *
    (labelLift l h).left ((labelLift l g).right⁻¹ • ((g * h) • x)) = _
  rw [labelLift_right, mul_smul, inv_smul_smul]

private theorem liftedLabel_inv (l : α → X → A) (g : FreeGroup α) (x : X) :
    liftedLabel l g⁻¹ x = (liftedLabel l g (g⁻¹ • x))⁻¹ := by
  simpa [liftedLabel_one] using
    (eq_inv_of_mul_eq_one_right (by simpa [liftedLabel_one, liftedLabel_mul] using
      (liftedLabel_mul l g g⁻¹ x).symm))

private def loopLabel (l : α → X → A) (o : X) :
    MulAction.stabilizer (FreeGroup α) o →* A where
  toFun g := liftedLabel l g o
  map_one' := liftedLabel_one l o
  map_mul' g h := by
    calc
      liftedLabel l ((g : FreeGroup α) * h) o =
        liftedLabel l g ((h : FreeGroup α) • o) * liftedLabel l h o := liftedLabel_mul ..
      _ = _ := by rw [MulAction.mem_stabilizer_iff.mp h.property]

end Labels

section Cardinality

variable {n : ℕ} (H : Subgroup (FreeGroup (Fin n)))

/-- A basis injection obtained by recording the labels of loops and of paths from
the base coset to every other coset. This is the counting argument for the lower
bound in the Schreier rank formula. -/
private theorem index_le_one_of_mulEquiv [H.FiniteIndex]
    (e : H ≃* FreeGroup (Fin n)) (hn : 2 ≤ n) : H = ⊤ := by
  classical
  let G := FreeGroup (Fin n)
  let A := Multiplicative (ZMod 2)
  let X := G ⧸ H
  let o : X := ((1 : G) : G ⧸ H)
  let s : X → G := fun x => if x = o then 1 else Quotient.out x
  have hs (x : X) : s x • o = x := by
    by_cases h : x = o
    · subst x
      simp [s]
    · change s x • QuotientGroup.mk (1 : G) = x
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      simp [s, h]
  have hso : s o = 1 := by simp [s]
  let K := MulAction.stabilizer G o
  let eK : K ≃* G := (MulEquiv.subgroupCongr (MulAction.stabilizer_quotient H)).trans e
  let C := {x : X // x ≠ o}
  let E : (Fin n → X → A) → (K →* A) × (C → A) := fun l =>
    (loopLabel l o, fun x => liftedLabel l (s x) o)
  have hi : Function.Injective E := by
    intro l l' he
    have he₁ : loopLabel l o = loopLabel l' o := congrArg Prod.fst he
    have he₂ (x : X) : liftedLabel l (s x) o = liftedLabel l' (s x) o := by
      by_cases hx : x = o
      · rw [hx, hso, liftedLabel_one, liftedLabel_one]
      · exact congrFun (congrArg Prod.snd he) ⟨x, hx⟩
    funext a x
    let g : G := FreeGroup.of a
    let y := g • x
    have hk : ((s y)⁻¹ * g * s x) ∈ K := by
      change ((s y)⁻¹ * g * s x) • o = o
      rw [mul_smul, hs, mul_smul]
      exact inv_smul_eq_iff.mpr (hs y).symm
    let k : K := ⟨_, hk⟩
    have hg : g = s y * k * (s x)⁻¹ := by
      change g = s y * ((s y)⁻¹ * g * s x) * (s x)⁻¹
      simp [mul_assoc]
    have hnot (b : Fin n → X → A) :
        b a x = liftedLabel b (s y) o * loopLabel b o k * (liftedLabel b (s x) o)⁻¹ := by
      rw [← liftedLabel_of b a x]
      change liftedLabel b g x = _
      rw [hg, liftedLabel_mul, liftedLabel_mul, liftedLabel_inv, inv_smul_eq_iff.mpr (hs x).symm]
      rw [MulAction.mem_stabilizer_iff.mp k.property]
      rfl
    rw [hnot l, hnot l', he₂, he₂, he₁]
  let eHom : (K →* A) ≃ (Fin n → A) :=
    eK.monoidHomCongrLeftEquiv.trans FreeGroup.lift.symm
  have hXA : Nat.card A = 2 := by
    change Nat.card (ZMod 2) = 2
    simp
  have hXC : Nat.card C + 1 = Nat.card X := by
    simpa [C] using Nat.card_congr (Equiv.optionSubtypeNe o)
  let : Finite (K →* A) := Finite.of_injective eHom eHom.injective
  have hcards := Nat.card_le_card_of_injective E hi
  rw [Nat.card_prod, Nat.card_congr eHom] at hcards
  simp only [Nat.card_fun, Nat.card_fin, hXA, ← pow_mul, ← pow_add] at hcards
  have hd : Nat.card X * n ≤ n + Nat.card C :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcards
  have hpos : 0 < Nat.card X := Nat.card_pos
  have hc : Nat.card X = 1 := by nlinarith
  exact (Subgroup.index_eq_one).mp hc

end Cardinality

/-- An injective self-map of a finite rank nonabelian free group has range either
the whole group or a subgroup of infinite index. -/
theorem freeGroup_range_index_zero_of_not_surjective {n : ℕ} (hn : 2 ≤ n)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (hi : Function.Injective φ)
    (hs : ¬ Function.Surjective φ) : φ.range.index = 0 := by
  by_contra h
  let : φ.range.FiniteIndex := ⟨h⟩
  exact hs (MonoidHom.range_eq_top.mp (index_le_one_of_mulEquiv _ (MonoidHom.ofInjective hi).symm hn))

end OMA.Mo513352

namespace OMA.Mo513352

open MulAction

section CosetLabels

open FreeGroup

variable {α A : Type} [Group A]

/-- Extend labels from loops at the base coset to all edges by a choice
of paths to the other cosets. -/
private theorem exists_labels_on_cosets (P : Subgroup (FreeGroup α)) (f : P →* A)
    (o : FreeGroup α ⧸ P) (ho : o = QuotientGroup.mk 1) :
    ∃ l : α → (FreeGroup α ⧸ P) → A,
      ∀ (p : P), liftedLabel l p o = f p := by
  classical
  let X := FreeGroup α ⧸ P
  have hstab : stabilizer (FreeGroup α) o = P := by
    rw [ho]
    exact MulAction.stabilizer_quotient P
  let s : X → FreeGroup α := fun x => if x = o then 1 else Quotient.out x
  have hs (x : X) : s x • o = x := by
    by_cases h : x = o
    · subst x; simp [s]
    · rw [ho, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      simp [s, h]
  have hso : s o = 1 := by simp [s]
  let p (g : FreeGroup α) (x : X) : P :=
    ⟨(s (g • x))⁻¹ * g * s x, by
      apply hstab.le
      rw [MulAction.mem_stabilizer_iff, mul_smul, hs, mul_smul,
        inv_smul_eq_iff, hs]⟩
  have hp_mul (g h : FreeGroup α) (x : X) : p (g * h) x = p g (h • x) * p h x := by
    apply Subtype.ext
    change (s ((g * h) • x))⁻¹ * (g * h) * s x =
      ((s (g • h • x))⁻¹ * g * s (h • x)) * ((s (h • x))⁻¹ * h * s x)
    simp [mul_smul, mul_assoc]
  have hp_one (x : X) : p 1 x = 1 := by
    apply Subtype.ext
    simp [p]
  have hp_inv (g : FreeGroup α) (x : X) : p g⁻¹ x = (p g (g⁻¹ • x))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hp_mul, mul_inv_cancel, hp_one]
  let l : α → X → A := fun a x => f (p (of a) x)
  have hl (g : FreeGroup α) (x : X) : liftedLabel l g x = f (p g x) := by
    induction g using FreeGroup.induction_on generalizing x with
    | C1 => rw [liftedLabel_one, hp_one, _root_.map_one]
    | of a => exact liftedLabel_of l a x
    | inv_of a h => rw [liftedLabel_inv, h, hp_inv, _root_.map_inv]
    | mul g h hg hh => rw [liftedLabel_mul, hp_mul, _root_.map_mul, hg, hh]
  refine ⟨l, fun q => (hl q o).trans ?_⟩
  congr 1
  apply Subtype.ext
  have hq : (q : FreeGroup α) • o = o := by
    apply MulAction.mem_stabilizer_iff.mp
    rw [hstab]
    exact q.property
  simp [p, hq, hso]

end CosetLabels

section Paths

open FreeGroup
open scoped List

private def signed {α : Type} (p : α × Bool) : FreeGroup α :=
  if p.2 then of p.1 else (of p.1)⁻¹

private theorem mk_cons_signed {α : Type} (p : α × Bool) (w : List (α × Bool)) :
    mk (p :: w) = signed p * mk w := by
  obtain ⟨a, b⟩ := p
  cases b <;> simp [signed, of, inv_mk, invRev, mul_mk]

variable {α X Y A : Type} [Group A] [MulAction (FreeGroup α) X] [MulAction (FreeGroup α) Y]

/-- Follow a word in a copy of a labelled action when all of its
intermediate states stay in the copied part. -/
private theorem copied_path (l : α → X → A) (l' : α → Y → A)
    (j : X → Y) (S : Set X) (o : X)
    (hstep : ∀ (a : α) (x : X), x ∈ S → of a • x ∈ S → of a • j x = j (of a • x))
    (hlabel : ∀ (a : α) (x : X), x ∈ S → of a • x ∈ S → l' a (j x) = l a x)
    (w : List (α × Bool)) (hw : ∀ v, v <:+ w → mk v • o ∈ S) :
    mk w • j o = j (mk w • o) ∧ liftedLabel l' (mk w) (j o) = liftedLabel l (mk w) o := by
  induction w with
  | nil =>
    change (1 : FreeGroup α) • j o = j ((1 : FreeGroup α) • o) ∧
      liftedLabel l' 1 (j o) = liftedLabel l 1 o
    simp [liftedLabel_one]
  | cons p w ih =>
    have htail (v : List (α × Bool)) (hv : v <:+ w) : mk v • o ∈ S :=
      hw v (hv.trans (List.suffix_cons p w))
    obtain ⟨ih₁, ih₂⟩ := ih htail
    have hx := htail w List.suffix_rfl
    have hy := hw (p :: w) List.suffix_rfl
    rw [mk_cons_signed, mul_smul] at hy
    rw [mk_cons_signed, mul_smul, mul_smul, liftedLabel_mul, liftedLabel_mul, ih₁, ih₂]
    obtain ⟨a, b⟩ := p
    cases b
    · simp only [signed, Bool.false_eq_true, if_false] at hy ⊢
      have hback : of a • (of a)⁻¹ • (mk w • o) = mk w • o := smul_inv_smul ..
      have he := hstep a ((of a)⁻¹ • (mk w • o)) hy (hback.symm ▸ hx)
      rw [hback] at he
      have hf : (of a)⁻¹ • j (mk w • o) = j ((of a)⁻¹ • (mk w • o)) :=
        inv_smul_eq_iff.mpr he.symm
      refine ⟨hf, ?_⟩
      rw [liftedLabel_inv, liftedLabel_inv, hf, liftedLabel_of, liftedLabel_of,
        hlabel a _ hy (hback.symm ▸ hx)]
    · simp only [signed, if_true] at hy ⊢
      exact ⟨hstep a _ hx hy, by rw [liftedLabel_of, liftedLabel_of, hlabel a _ hx hy]⟩

/-- A finite nonempty subset of an infinite transitive free group action has an
outgoing positive edge. -/
private theorem exits_finite_set [Infinite X] [MulAction.IsPretransitive (FreeGroup α) X]
    (S : Set X) (hS : S.Finite) (o : X) (ho : o ∈ S) :
    ∃ a : α, ∃ x ∈ S, of a • x ∉ S := by
  classical
  by_contra! h
  have hpos (a : α) : Set.MapsTo (fun x : X => of a • x) S S := fun x hx => h a x hx
  have hneg (a : α) : Set.MapsTo (fun x : X => (of a)⁻¹ • x) S S := by
    have hp := ((hS.injOn_iff_bijOn_of_mapsTo (hpos a)).1
      (MulAction.injective (of a : FreeGroup α)).injOn).surjOn
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hp hx
    change of a • y = x at hxy
    simpa [← hxy] using hy
  have hmaps (g : FreeGroup α) : Set.MapsTo (fun x : X => g • x) S S := by
    induction g using FreeGroup.induction_on with
    | C1 => intro x hx; simpa using hx
    | of a => exact hpos a
    | inv_of a h => exact hneg a
    | mul g h hg hh =>
      intro x hx
      change (g * h) • x ∈ S
      rw [mul_smul]
      exact hg (hh hx)
  apply (Set.infinite_univ : (Set.univ : Set X).Infinite).not_finite
  refine hS.subset (fun x _ => ?_)
  obtain ⟨g, rfl⟩ := exists_smul_eq (FreeGroup α) o x
  exact hmaps g ho

end Paths

section TwoCopies

open scoped List

variable {α X : Type} [MulAction (FreeGroup α) X]

private def dupPerm (p : Equiv.Perm X) : Equiv.Perm (Bool × Option X) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.optionCongr p)

private theorem dupPerm_some (p : Equiv.Perm X) (i : Bool) (x : X) :
    dupPerm p (i, some x) = (i, some (p x)) := rfl

private theorem dupPerm_none (p : Equiv.Perm X) (i : Bool) :
    dupPerm p (i, none) = (i, none) := rfl

/-- Splice two copies of the action along an edge leaving the chosen set.
The copies agree with the original on each edge internal to the set. -/
private theorem splice_copies (S : Set X) (a b : α) (hab : a ≠ b)
    (x : X) (hx : FreeGroup.of a • x ∉ S) :
    ∃ π : α → Equiv.Perm (Bool × Option X),
      (∀ c i z, FreeGroup.of c • z ∈ S → π c (i, some z) = (i, some (FreeGroup.of c • z))) ∧
      (∀ i, π a (i, some x) = (i, none)) ∧ π b (true, none) = (false, none) := by
  classical
  let y : X := FreeGroup.of a • x
  let z₀ : Bool × Option X := (false, none)
  let z₁ : Bool × Option X := (true, none)
  let p₀ := Equiv.swap ((false, some y) : Bool × Option X) z₀
  let p₁ := Equiv.swap ((true, some y) : Bool × Option X) z₁
  let q := Equiv.swap z₀ z₁
  let π₀ (c : α) : Equiv.Perm (Bool × Option X) :=
    dupPerm (MulAction.toPerm (FreeGroup.of c) : Equiv.Perm X)
  let π (c : α) := if c = a then p₀ * p₁ * π₀ c else if c = b then q * π₀ c else π₀ c
  have hs (c : α) (i : Bool) (z : X) : π₀ c (i, some z) = (i, some (FreeGroup.of c • z)) := rfl
  have hn (c : α) (i : Bool) : π₀ c (i, none) = (i, none) := rfl
  refine ⟨π, ?_, ?_, ?_⟩
  · intro c i z hz
    by_cases ha : c = a
    · subst c
      have hzy : FreeGroup.of a • z ≠ y := by
        intro he
        apply hx
        change y ∈ S
        rwa [← he]
      have hpair (j : Bool) : (i, some (FreeGroup.of a • z)) ≠ (j, some y) := by
        simpa using fun (_ : i = j) => hzy
      have hnone (j : Bool) : (i, some (FreeGroup.of a • z)) ≠ (j, none) := by simp
      simp only [π, if_pos rfl, Equiv.Perm.mul_apply, hs, p₀, p₁, z₀, z₁,
        Equiv.swap_apply_of_ne_of_ne (hpair true) (hnone true),
        Equiv.swap_apply_of_ne_of_ne (hpair false) (hnone false)]
    · by_cases hb : c = b
      · subst c
        simp [π, hab.symm, Equiv.Perm.mul_apply, hs, q, z₀, z₁, Equiv.swap_apply_def]
      · simp [π, ha, hb, hs]
  · intro i
    cases i <;>
      simp [π, hs, y, Equiv.Perm.mul_apply, p₀, p₁, z₀, z₁, Equiv.swap_apply_def]
  · simp [π, hab.symm, q, hn, z₀, z₁]

end TwoCopies


section Strict

open scoped List

private theorem liftedLabel_trivial {α X A : Type} [Group A] [MulAction (FreeGroup α) X]
    (g : FreeGroup α) (x : X) : liftedLabel (fun _ _ => (1 : A)) g x = 1 := by
  induction g using FreeGroup.induction_on generalizing x with
  | C1 => exact liftedLabel_one _ _
  | of a => exact liftedLabel_of _ a x
  | inv_of _ h => rw [liftedLabel_inv, h, inv_one]
  | mul g h hg hh => rw [liftedLabel_mul, hg, hh, mul_one]

/-- The strict case, using two copies of the action on cosets of the image. -/
theorem ascHNN_of_not_surjective {n : ℕ} (hn : 2 ≤ n)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (hφ : Function.Injective φ)
    (hns : ¬ Function.Surjective φ) :
    ∃ M : Subgroup (OMA.S_mo_513352.AscHNN φ hφ), IsCoatom M ∧ M.index = 0 := by
  classical
  let F := FreeGroup (Fin n)
  let P := φ.range
  let X := F ⧸ P
  let : Infinite X := Subgroup.index_eq_zero_iff_infinite.mp
    (freeGroup_range_index_zero_of_not_surjective hn φ hφ hns)
  let o : X := QuotientGroup.mk (1 : F)
  have ho : stabilizer F o = P := MulAction.stabilizer_quotient P
  let f : P →* F := (MonoidHom.ofInjective hφ).symm.toMonoidHom
  obtain ⟨l, hl⟩ := exists_labels_on_cosets P f o rfl
  let B := Finset.univ.sup fun a : Fin n => (φ (FreeGroup.of a)).toWord.length
  let S : Set X := (fun w : List (Fin n × Bool) => FreeGroup.mk w • o) ''
    { w | w.length ≤ B }
  have hS : S.Finite := (List.finite_length_le _ B).image _
  have hbase : o ∈ S := by
    refine ⟨[], Nat.zero_le _, ?_⟩
    change (1 : F) • o = o
    exact one_smul _ _
  obtain ⟨a, x, hx, hax⟩ := exits_finite_set (α := Fin n) S hS o hbase
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨π, hπ, hπa, hπb⟩ := splice_copies S a b hb.symm x hax
  let Y := Bool × Option X
  let : MulAction F Y := MulAction.compHom _ (FreeGroup.lift π)
  let j (i : Bool) (z : X) : Y := (i, some z)
  let L (i : Bool) : Fin n → X → F := if i then l else fun _ _ => 1
  let L' : Fin n → Y → F := fun c y => (y.2.map (L y.1 c)).getD 1
  have hstep (c : Fin n) (y : Y) : FreeGroup.of c • y = π c y := by
    change FreeGroup.lift π (FreeGroup.of c) y = _
    rw [FreeGroup.lift_apply_of]
  have hcp (i : Bool) (w : List (Fin n × Bool)) (hw : w.length ≤ B) :
      FreeGroup.mk w • j i o = j i (FreeGroup.mk w • o) ∧
      liftedLabel L' (FreeGroup.mk w) (j i o) = liftedLabel (L i) (FreeGroup.mk w) o := by
    apply copied_path (L i) L' (j i) S o
    · intro c z _ hz
      exact (hstep c _).trans (hπ c i z hz)
    · intros
      rfl
    · intro v hv
      exact ⟨v, hv.length_le.trans hw, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hx
  let v : F := FreeGroup.mk w
  let u : F := v⁻¹ * (FreeGroup.of a)⁻¹ * FreeGroup.of b * FreeGroup.of a * v
  have hu : u • j true o = j false o := by
    have hmid (i : Bool) : FreeGroup.of a • j i (v • o) = (i, none) :=
      (hstep a _).trans (hπa i)
    have hb' : FreeGroup.of b • ((true, none) : Y) = (false, none) :=
      (hstep b _).trans hπb
    have hback : (FreeGroup.of a)⁻¹ • ((false, none) : Y) = j false (v • o) :=
      inv_smul_eq_iff.mpr (hmid false).symm
    simp only [u, mul_smul]
    rw [(hcp true w hw).1, hmid true, hb', hback, ← (hcp false w hw).1, inv_smul_smul]
  have hui : u⁻¹ • j false o = j true o := inv_smul_eq_iff.mpr hu.symm
  have hg (c : Fin n) (i : Bool) :
      φ (FreeGroup.of c) • j i o = j i o ∧
      liftedLabel L' (φ (FreeGroup.of c)) (j i o) =
        if i then FreeGroup.of c else 1 := by
    have hlen : (φ (FreeGroup.of c)).toWord.length ≤ B :=
      Finset.le_sup (f := fun a : Fin n => (φ (FreeGroup.of a)).toWord.length) (Finset.mem_univ c)
    have h := hcp i (φ (FreeGroup.of c)).toWord hlen
    rw [FreeGroup.mk_toWord] at h
    have hf : φ (FreeGroup.of c) • o = o := by
      apply MulAction.mem_stabilizer_iff.mp
      exact ho.ge (show φ (FreeGroup.of c) ∈ P from ⟨FreeGroup.of c, rfl⟩)
    refine ⟨h.1.trans (congrArg (j i) hf), h.2.trans ?_⟩
    cases i
    · exact liftedLabel_trivial _ _
    · exact (hl ((MonoidHom.ofInjective hφ) (FreeGroup.of c))).trans
        ((MonoidHom.ofInjective hφ).symm_apply_apply (FreeGroup.of c))
  let K (i : Bool) := stabilizer F (j i o)
  have hP (i : Bool) : P ≤ K i := by
    rintro _ ⟨g, rfl⟩
    induction g using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact (K i).one_mem
    | of c => exact MulAction.mem_stabilizer_iff.mpr (hg c i).1
    | inv_of c hc => rw [map_inv]; exact (K i).inv_mem hc
    | mul g h hg hh => rw [map_mul]; exact (K i).mul_mem hg hh
  let phiK (i : Bool) : F →* K i := φ.codRestrict (K i) fun z => hP i ⟨z, rfl⟩
  have hcomp (i : Bool) : (loopLabel L' (j i o)).comp (phiK i) =
      if i then MonoidHom.id F else 1 := by
    apply FreeGroup.ext_hom
    intro c
    change liftedLabel L' (φ (FreeGroup.of c)) (j i o) = _
    cases i <;> exact (hg c _).2
  have hfals (p : F) (hp : p ∈ P) : liftedLabel L' p (j false o) = 1 := by
    obtain ⟨z, rfl⟩ := hp
    exact DFunLike.congr_fun (hcomp false) z
  have htrue (z : F) : liftedLabel L' (φ z) (j true o) = z :=
    DFunLike.congr_fun (hcomp true) z
  let c := liftedLabel L' u (j true o)
  let r : K false →* F := (MulAut.conj c⁻¹).toMonoidHom.comp (loopLabel L' (j false o))
  have hKθ (z : F) : u * φ z * u⁻¹ ∈ K false := by
    change (u * φ z * u⁻¹) • j false o = j false o
    simp only [mul_smul, hui]
    rw [MulAction.mem_stabilizer_iff.mp (hP true (show φ z ∈ P from ⟨z, rfl⟩)), hu]
  have hun : u ∉ K false := by
    intro hd
    have hv : u • j false o = j false o := MulAction.mem_stabilizer_iff.mp hd
    have h := MulAction.injective u (hu.trans hv.symm)
    have := congrArg Prod.fst h
    cases this
  let e := OMA.S_mo_513352.ascIso φ hφ
  apply exists_isCoatom_index_zero_of_twist e u (K false) (hP false) hun hKθ r
  · intro p hp
    change c⁻¹ * liftedLabel L' p (j false o) * c⁻¹⁻¹ = 1
    rw [hfals p hp]
    simp
  · intro z
    change c⁻¹ * liftedLabel L' (u * φ z * u⁻¹) (j false o) * c⁻¹⁻¹ = z
    rw [liftedLabel_mul, hui, liftedLabel_mul,
      MulAction.mem_stabilizer_iff.mp (hP true (show φ z ∈ P from ⟨z, rfl⟩)),
      htrue, liftedLabel_inv, hui]
    change c⁻¹ * (c * z * c⁻¹) * c⁻¹⁻¹ = z
    calc
      _ = (c⁻¹ * c) * z * (c⁻¹ * c) := by rw [inv_inv]; group
      _ = z := by rw [inv_mul_cancel, one_mul, mul_one]

end Strict

end OMA.Mo513352

namespace OMA.Mo513352

open scoped Function Pointwise

private theorem finite_hom_of_fg {G Q : Type} [Group G] [Group.FG G] [Group Q] [Finite Q] :
    Finite (G →* Q) := by
  classical
  obtain ⟨s, hs⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
  refine Finite.of_injective (fun (f : G →* Q) (x : s) => f x) ?_
  intro f g he
  ext x
  have h : Subgroup.closure (↑s : Set G) ≤ f.eqLocus g := by
    rw [Subgroup.closure_le]
    intro y hy
    exact congrFun he ⟨y, hy⟩
  rw [hs] at h
  exact h (Subgroup.mem_top x)

private theorem countable_of_groupFG (G : Type) [Group G] [Group.FG G] : Countable G := by
  classical
  obtain ⟨s, hs⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
  let F : FreeGroup s →* G := FreeGroup.lift (fun x : s => (x : G))
  have h : Subgroup.closure (↑s : Set G) ≤ F.range := by
    rw [Subgroup.closure_le]
    intro x hx
    exact ⟨FreeGroup.of ⟨x, hx⟩, FreeGroup.lift_apply_of⟩
  rw [hs] at h
  have : Countable (FreeGroup s) := by unfold FreeGroup; infer_instance
  exact (MonoidHom.range_eq_top.mp (top_unique h)).countable

private theorem embed_finite_permutations (Q : Type) [Group Q] [Finite Q] :
    ∃ k, ∃ f : Q →* Equiv.Perm (Fin k), Function.Injective f := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let f := MulAction.toPermHom Q Q
  refine ⟨_, e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp ?_⟩
  intro x y h
  have h' : x * 1 = y * 1 := Equiv.congr_fun h 1
  simpa using h'

/-- Choose one ping-pong element in each coset of every finite quotient.
Reserve one additional ping-pong element to witness properness. -/
private theorem exists_isCoatom_index_zero_of_padded_cosets
    {G X : Type} [Group G] [Group.FG G] [MulAction G X] (U V : ℕ → Set X)
    (hU : ∀ k, (U k).Nonempty)
    (hUU : Pairwise (Disjoint on U)) (hVV : Pairwise (Disjoint on V))
    (hUV : ∀ i j, Disjoint (U i) (V j))
    (hpad : ∀ k n (q : G →* Equiv.Perm (Fin n)) (g : G),
      ∃ w : G, q w = q g ∧ ∀ x ∉ V k, w • x ∈ U k) :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index = 0 := by
  classical
  let : Countable G := countable_of_groupFG G
  let : ∀ n : ℕ, Finite (G →* Equiv.Perm (Fin n)) := fun _ => finite_hom_of_fg
  let R := Σ n : ℕ, (G →* Equiv.Perm (Fin n)) × G
  let r₀ : R := ⟨0, 1, 1⟩
  let : Nonempty R := ⟨r₀⟩
  let : Countable (Option R) := by dsimp [R]; infer_instance
  obtain ⟨idx, hidx⟩ := exists_injective_nat (Option R)
  let req (i : Option R) : R := i.getD r₀
  have ex (i : Option R) :
      ∃ w : G, (req i).2.1 w = (req i).2.1 (req i).2.2 ∧
        ∀ x ∉ V (idx i), w • x ∈ U (idx i) :=
    hpad (idx i) _ _ _
  choose a ha hact using ex
  have h₁ (i : Option R) : a i • (V (idx i))ᶜ ⊆ U (idx i) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hact i x hx
  have h₂ (i : Option R) : (a i)⁻¹ • (U (idx i))ᶜ ⊆ V (idx i) := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hh
    exact hx (by simpa using hact i ((a i)⁻¹ • x) hh)
  let F := FreeGroup (Option R)
  let A : F →* G := FreeGroup.lift a
  have hA : Function.Injective A :=
    FreeGroup.injective_lift_of_ping_pong a (U ∘ idx) (V ∘ idx) (fun i => hU (idx i))
      (fun _ _ h => hUU (hidx.ne h)) (fun _ _ h => hVV (hidx.ne h))
      (fun i j => hUV (idx i) (idx j)) h₁ h₂
  let D := Subgroup.closure (Set.range fun r : R => a (some r))
  let w (i : Option R) : Multiplicative ℤ := if i = none then Multiplicative.ofAdd (1 : ℤ) else 1
  let δ : F →* Multiplicative ℤ := FreeGroup.lift w
  have hδ (i : Option R) : δ (FreeGroup.of i) = w i := FreeGroup.lift_apply_of
  have hD : D ≤ δ.ker.map A := by
    rw [Subgroup.closure_le]
    rintro _ ⟨r, rfl⟩
    refine ⟨FreeGroup.of (some r), ?_, FreeGroup.lift_apply_of⟩
    change δ (FreeGroup.of (some r)) = 1
    rw [hδ]
    simp [w]
  have hne : D ≠ ⊤ := by
    intro hd
    have hmem : a none ∈ δ.ker.map A := hD (hd ▸ Subgroup.mem_top (a none))
    obtain ⟨x, hx, hAx⟩ := hmem
    have hgen : A (FreeGroup.of none) = a none := FreeGroup.lift_apply_of
    have hx' : x = FreeGroup.of none := hA (hAx.trans hgen.symm)
    change δ x = 1 at hx
    rw [hx', hδ] at hx
    have hh : w none = Multiplicative.ofAdd (1 : ℤ) := by simp [w]
    rw [hh] at hx
    have h10 : (1 : ℤ) = 0 := congrArg (fun a : Multiplicative ℤ => a.toAdd) hx
    exact one_ne_zero h10
  apply exists_isCoatom_index_zero_of_finite_images hne
  intro Q _ _ q
  obtain ⟨n, f, hf⟩ := embed_finite_permutations Q
  refine le_antisymm (D.map_le_range q) ?_
  rintro _ ⟨g, rfl⟩
  let r : R := ⟨n, f.comp q, g⟩
  exact ⟨a (some r), Subgroup.subset_closure ⟨r, rfl⟩, hf (ha (some r))⟩

end OMA.Mo513352

namespace OMA.Mo513352

open FreeGroup hiding map_one map_mul map_inv
open scoped List

section ReducedWords

variable {α : Type}

private def flipLetter (a : α × Bool) : α × Bool := (a.1, !a.2)

private theorem flipLetter_twice (a : α × Bool) : flipLetter (flipLetter a) = a := by
  cases a
  simp [flipLetter]

private theorem follow_iff (a b : α × Bool) :
    (a.1 = b.1 → a.2 = b.2) ↔ a ≠ flipLetter b := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  cases x <;> cases y <;> simp [flipLetter]

private theorem invRev_singleton (b : α × Bool) : invRev [b] = [flipLetter b] := rfl

variable [DecidableEq α]

/-- On multiplying reduced words, the deleted suffix and prefix are inverse. -/
private theorem reduce_concat {u v : List (α × Bool)} (hu : IsReduced u) (hv : IsReduced v) :
    ∃ (p c q : List (α × Bool)), u = p ++ invRev c ∧ v = c ++ q ∧
      FreeGroup.reduce (u ++ v) = p ++ q := by
  induction v generalizing u with
  | nil => exact ⟨u, [], [], by simp [hu.reduce_eq]⟩
  | cons b v ih =>
    cases u using List.reverseRecOn with
    | nil => exact ⟨[], [], b :: v, by simp [hv.reduce_eq]⟩
    | append_singleton p a =>
      by_cases h : a = flipLetter b
      · subst a
        obtain ⟨p', c, q, hp, hc, hq⟩ := ih (u := p)
          (List.IsChain.left_of_append hu) (List.IsChain.tail hv)
        have hs : Red ((p ++ [flipLetter b]) ++ b :: v) (p ++ v) := by
          obtain ⟨a, s⟩ := b
          simpa [flipLetter] using
            (Red.Step.not_rev (L₁ := p) (L₂ := v) (x := a) (b := s)).to_red
        refine ⟨p', b :: c, q, ?_, by simp [hc], (FreeGroup.reduce.eq_of_red hs).trans hq⟩
        rw [hp, invRev_cons, invRev_singleton, List.append_assoc]
      · have hh : IsReduced ((p ++ [a]) ++ b :: v) := by
          apply List.IsChain.append hu hv
          simpa [List.getLast?_concat] using (follow_iff a b).mpr h
        exact ⟨p ++ [a], [], b :: v, by simpa using hh.reduce_eq⟩

private def wordCone (w : List (α × Bool)) : Set (FreeGroup α) :=
  {x | w <+: x.toWord}

/-- A prefix is unchanged if cancellation stops before reaching it. -/
private theorem cone_mul_of_compl {u v : List (α × Bool)} {x y : FreeGroup α}
    (hu : x ∈ wordCone u) (hv : x⁻¹ ∈ wordCone v)
    (hlen : u.length + v.length ≤ x.norm + 1) (hy : y ∉ wordCone v) :
    x * y ∈ wordCone u := by
  obtain ⟨p, c, q, hp, hc, hq⟩ := reduce_concat (u := x.toWord) (v := y.toWord) isReduced_toWord isReduced_toWord
  change u <+: x.toWord at hu
  change v <+: x⁻¹.toWord at hv
  change ¬ v <+: y.toWord at hy
  change u <+: (x * y).toWord
  have hcv : c <+: x⁻¹.toWord := by
    rw [toWord_inv, hp, invRev_append, invRev_invRev]
    exact ⟨_, rfl⟩
  have hclt : c.length < v.length := by
    by_contra! h
    exact hy ((List.prefix_of_prefix_length_le hv hcv h).trans ⟨q, hc.symm⟩)
  have hpl : u.length ≤ p.length := by
    change u.length + v.length ≤ x.toWord.length + 1 at hlen
    rw [hp, List.length_append, invRev_length] at hlen
    omega
  rw [toWord_mul, hq]
  exact (List.prefix_of_prefix_length_le hu ⟨_, hp.symm⟩ hpl).trans ⟨q, rfl⟩

private theorem first_letter_mul_short {a : α × Bool} {x y : FreeGroup α}
    (hx : x ∈ wordCone [a]) (hy : y.norm < x.norm) :
    x * y ∈ wordCone [a] := by
  refine cone_mul_of_compl (v := x⁻¹.toWord) hx List.prefix_rfl ?_ ?_
  · change 1 + x⁻¹.norm ≤ x.norm + 1
    rw [norm_inv_eq, Nat.add_comm]
  · intro h
    have hl := (show x⁻¹.toWord <+: y.toWord from h).length_le
    change x⁻¹.norm ≤ y.norm at hl
    rw [norm_inv_eq] at hl
    omega

private theorem norm_ball_finite [Finite α] (M : ℕ) :
    {x : FreeGroup α | x.norm ≤ M}.Finite :=
  (List.finite_length_le (α × Bool) M).preimage FreeGroup.toWord_injective.injOn

/-- An affine permutation of the free group sends a sufficiently deep cone
along any generator ray into a single first-letter cone. The proof uses only
finiteness of balls and the fact that it maps each edge to a bounded step. -/
private theorem affine_long_cone [Fintype α]
    (p : Equiv.Perm (FreeGroup α)) (ψ : FreeGroup α ≃* FreeGroup α)
    (ha : ∀ x y, p (x * y) = p x * ψ y) (b : α) :
    ∃ r : ℕ, 0 < r ∧ ∃ d : α × Bool,
      Set.MapsTo p (wordCone (List.replicate r (b, true))) (wordCone [d]) := by
  classical
  let M := Finset.univ.sup fun a : α × Bool => (ψ (FreeGroup.mk [a])).norm
  have hM (a : α × Bool) : (ψ (FreeGroup.mk [a])).norm ≤ M :=
    Finset.le_sup (f := fun a : α × Bool => (ψ (FreeGroup.mk [a])).norm) (Finset.mem_univ a)
  let S : Set (FreeGroup α) := {x | (p x).norm ≤ M}
  have hS : S.Finite := (norm_ball_finite M).preimage p.injective.injOn
  let r := hS.toFinset.sup FreeGroup.norm + 1
  have hr (x : FreeGroup α) (hx : r ≤ x.norm) : M < (p x).norm := by
    by_contra! h
    have hl : x.norm ≤ hS.toFinset.sup FreeGroup.norm :=
      Finset.le_sup (f := FreeGroup.norm) (hS.mem_toFinset.mpr h)
    exact Nat.not_succ_le_self _ (hx.trans hl)
  let w := List.replicate r (b, true)
  have hw : IsReduced w := IsReduced.of_reduce_eq (FreeGroup.reduce_replicate ..)
  have hn (v : List (α × Bool)) (hv : IsReduced (w ++ v)) :
      r ≤ (FreeGroup.mk (w ++ v)).norm := by
    rw [FreeGroup.norm, toWord_mk, hv.reduce_eq, List.length_append]
    simp [w]
  have hnon : (p (FreeGroup.mk w)).toWord ≠ [] := by
    intro he
    have hh := hr (FreeGroup.mk w) (by simpa using hn [] (by simpa using hw))
    change M < (p (FreeGroup.mk w)).toWord.length at hh
    simp [he] at hh
  obtain ⟨d, u, hu⟩ := List.exists_cons_of_ne_nil hnon
  refine ⟨r, Nat.succ_pos _, d, ?_⟩
  have ht (v : List (α × Bool)) (hv : IsReduced (w ++ v)) :
      p (FreeGroup.mk (w ++ v)) ∈ wordCone [d] := by
    induction v using List.reverseRecOn with
    | nil =>
      simp only [List.append_nil, wordCone, Set.mem_ofPred_eq, hu]
      exact ⟨u, rfl⟩
    | append_singleton v a ih =>
      rw [← List.append_assoc] at hv ⊢
      have hh : IsReduced (w ++ v) := List.IsChain.left_of_append hv
      rw [← mul_mk, ha]
      exact first_letter_mul_short (ih hh) ((hM a).trans_lt (hr _ (hn _ hh)))
  intro x hx
  obtain ⟨v, hv⟩ := hx
  have he : FreeGroup.mk (w ++ v) = x := hv ▸ mk_toWord
  exact he ▸ ht v (hv ▸ isReduced_toWord)

end ReducedWords


section KernelContractions

variable {α : Type} [DecidableEq α]

private theorem mk_pow_word_prefix {w : List (α × Bool)} (hw : IsCyclicallyReduced w)
    {m : ℕ} (hm : 0 < m) :
    w <+: ((FreeGroup.mk w) ^ m).toWord ∧
      invRev w <+: (((FreeGroup.mk w) ^ m)⁻¹).toWord := by
  have hword : ((FreeGroup.mk w) ^ m).toWord = (List.replicate m w).flatten := by
    rw [pow_mk, toWord_mk, (hw.flatten_replicate m).isReduced.reduce_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  refine ⟨?_, ?_⟩
  · rw [hword, List.replicate_succ, List.flatten_cons]
    exact ⟨_, rfl⟩
  · rw [toWord_inv, hword, show k.succ = k + 1 from rfl, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton, invRev_append]
    exact ⟨_, rfl⟩

private theorem kernel_contraction {G Q : Type} [Group G] [Group Q] [Finite Q]
    (i : FreeGroup α →* G) (q : G →* Q) (u v : List (α × Bool))
    (h : IsCyclicallyReduced (u ++ invRev v)) :
    ∃ x : FreeGroup α, q (i x) = 1 ∧ ∀ z ∉ wordCone v, x * z ∈ wordCone u := by
  let y := FreeGroup.mk (u ++ invRev v)
  let m := orderOf (q (i y))
  have hm : 0 < m := orderOf_pos _
  let x := y ^ m
  obtain ⟨hp, hq⟩ := mk_pow_word_prefix h hm
  change u ++ invRev v <+: x.toWord at hp
  change invRev (u ++ invRev v) <+: x⁻¹.toWord at hq
  have hu : x ∈ wordCone u := (show u <+: u ++ invRev v from ⟨_, rfl⟩).trans hp
  have hv : x⁻¹ ∈ wordCone v := by
    rw [invRev_append, invRev_invRev] at hq
    exact (show v <+: v ++ invRev u from ⟨_, rfl⟩).trans hq
  have hlen : u.length + v.length ≤ x.norm + 1 := by
    have hl := hp.length_le
    rw [List.length_append, invRev_length] at hl
    exact hl.trans (Nat.le_succ _)
  refine ⟨x, ?_, fun z hz => cone_mul_of_compl hu hv hlen hz⟩
  change q (i (y ^ m)) = 1
  rw [map_pow, map_pow, pow_orderOf_eq_one]

omit [DecidableEq α] in
private theorem invRev_head (w : List (α × Bool)) :
    (invRev w).head? = w.getLast?.map flipLetter := by
  rw [invRev, List.head?_reverse, List.getLast?_map]
  rfl

omit [DecidableEq α] in
private theorem invRev_last (w : List (α × Bool)) :
    (invRev w).getLast? = w.head?.map flipLetter := by
  rw [invRev, List.getLast?_reverse, List.head?_map]
  rfl

private theorem cyclic_join {u v : List (α × Bool)} {a a' b b' : α × Bool}
    (hu : IsReduced u) (hv : IsReduced v)
    (hua : u.head? = some a) (hua' : u.getLast? = some a')
    (hvb : v.head? = some b) (hvb' : v.getLast? = some b')
    (hne : a ≠ b) (hne' : a' ≠ b') : IsCyclicallyReduced (u ++ invRev v) := by
  have hv' : IsReduced (invRev v) := IsReduced.of_reduce_eq (by rw [reduce_invRev, hv.reduce_eq])
  have hh : (invRev v).head? = some (flipLetter b') := by rw [invRev_head, hvb']; rfl
  have ht : (invRev v).getLast? = some (flipLetter b) := by rw [invRev_last, hvb]; rfl
  refine ⟨List.IsChain.append hu hv' ?_, ?_⟩
  · simpa [hua', hh] using (follow_iff a' (flipLetter b')).2 (by simpa [flipLetter_twice])
  · have h' : flipLetter b ≠ flipLetter a := by
      intro h
      have hh' := congrArg flipLetter h
      simp only [flipLetter_twice] at hh'
      exact hne hh'.symm
    simpa [List.head?_append, List.getLast?_append, hua, ht] using (follow_iff (flipLetter b) a).2 h'

private def marker (a b : α) (k : ℕ) : List (α × Bool) :=
  List.replicate (k + 1) (a, true) ++ [(b, true), (a, true)]

omit [DecidableEq α] in
private theorem marker_first (a b : α) (k : ℕ) : (marker a b k).head? = some (a, true) := by
  simp [marker, List.replicate_succ]

omit [DecidableEq α] in
private theorem marker_last (a b : α) (k : ℕ) : (marker a b k).getLast? = some (a, true) := by
  simp [marker, List.getLast?_append]

omit [DecidableEq α] in
private theorem marker_reduced (a b : α) (k : ℕ) : IsReduced (marker a b k) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro x y p t hh _
  have hsg (z : α × Bool) (hz : z ∈ marker a b k) : z.2 = true := by
    simp only [marker, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with ⟨_, rfl⟩ | rfl | rfl <;> rfl
  exact (hsg _ (by rw [hh]; simp)).trans (hsg _ (by rw [hh]; simp)).symm

private theorem marker_cone_nonempty (a b : α) (k : ℕ) : (wordCone (marker a b k)).Nonempty := by
  refine ⟨FreeGroup.mk (marker a b k), ?_⟩
  change marker a b k <+: (FreeGroup.mk (marker a b k)).toWord
  rw [toWord_mk, (marker_reduced a b k).reduce_eq]

omit [DecidableEq α] in
private theorem marker_ne_prefix {a b : α} (hab : a ≠ b) {i j : ℕ} (hij : i < j) :
    ¬ marker a b i <+: marker a b j := by
  intro h
  have hl : i + 1 < (marker a b i).length := by simp [marker]
  have hL : i + 1 < (marker a b j).length := hl.trans_le h.length_le
  have hh : (marker a b i)[i + 1]? = (marker a b j)[i + 1]? := by
    rw [getElem?_pos (marker a b i) (i + 1) hl, getElem?_pos (marker a b j) (i + 1) hL]
    exact congrArg some (h.getElem hl)
  have hi : (marker a b i)[i + 1]? = some (b, true) := by
    rw [marker, List.getElem?_append_right (by simp)]
    simp
  have hj : (marker a b j)[i + 1]? = some (a, true) := by
    rw [marker, List.getElem?_append_left (by simp; omega)]
    simp [show i + 1 < j + 1 by omega]
  rw [hi, hj] at hh
  exact hab (congrArg Prod.fst (Option.some.inj hh)).symm

private theorem marker_cone_disjoint {a b : α} (hab : a ≠ b) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (wordCone (marker a b i)) (wordCone (marker a b j)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  change marker a b i <+: x.toWord at hi
  change marker a b j <+: x.toWord at hj
  rcases lt_or_gt_of_ne hij with h | h
  · apply marker_ne_prefix hab h
    exact List.prefix_of_prefix_length_le hi hj (by simp [marker]; omega)
  · apply marker_ne_prefix hab h
    exact List.prefix_of_prefix_length_le hj hi (by simp [marker]; omega)

end KernelContractions


section AffineAction

open scoped Function Pointwise

/-- A group acting by affine permutations on a nonabelian free group and
containing its left translations has a proper profinitely dense subgroup. -/
private theorem infinite_maximal_of_affine_action
    {G α : Type} [Group G] [Group.FG G] [Fintype α] {a b : α} (hab : a ≠ b)
    (i : FreeGroup α →* G) (ρ : G →* Equiv.Perm (FreeGroup α))
    (hi : ∀ x z, ρ (i x) z = x * z)
    (hρ : ∀ g, ∃ ψ : FreeGroup α ≃* FreeGroup α,
      ∀ x y, ρ g (x * y) = ρ g x * ψ y) :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index = 0 := by
  classical
  let : MulAction G (FreeGroup α) := MulAction.compHom _ ρ
  let U (k : ℕ) := wordCone (marker a b (2 * k))
  let V (k : ℕ) := wordCone (marker a b (2 * k + 1))
  apply exists_isCoatom_index_zero_of_padded_cosets U V
  · exact fun k => marker_cone_nonempty a b _
  · intro k l h
    exact marker_cone_disjoint hab (by omega)
  · intro k l h
    exact marker_cone_disjoint hab (by omega)
  · intro k l
    exact marker_cone_disjoint hab (by omega)
  · intro k n q g
    obtain ⟨ψ, hψ⟩ := hρ g
    obtain ⟨r, hr, d, hmaps⟩ := affine_long_cone (ρ g) ψ hψ b
    let e : α × Bool := (b, !d.2)
    have hed : e ≠ d := by
      intro he
      have h := congrArg Prod.snd he
      change (!d.2) = d.2 at h
      cases d.2 <;> simp_all
    have hae : (a, true) ≠ e := fun h => hab (congrArg Prod.fst h)
    have hba : (b, true) ≠ (a, true) := fun h => hab (congrArg Prod.fst h).symm
    let w := List.replicate r (b, true)
    have hw : IsReduced w := IsReduced.of_reduce_eq (FreeGroup.reduce_replicate ..)
    have hw₁ : w.head? = some (b, true) := by
      obtain ⟨r', he⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      simp [w, he, List.replicate_succ]
    have hw₂ : w.getLast? = some (b, true) := by
      simp [w, List.getLast?_replicate, hr.ne']
    have hR : IsCyclicallyReduced (w ++ invRev (marker a b (2 * k + 1))) :=
      cyclic_join hw (marker_reduced ..) hw₁ hw₂ (marker_first ..) (marker_last ..) hba hba
    have hL : IsCyclicallyReduced (marker a b (2 * k) ++ invRev [e]) :=
      cyclic_join (marker_reduced ..) IsReduced.singleton (marker_first ..) (marker_last ..)
        rfl rfl hae hae
    obtain ⟨x, hx, hxc⟩ := kernel_contraction i q _ _ hR
    obtain ⟨y, hy, hyc⟩ := kernel_contraction i q _ _ hL
    refine ⟨i y * g * i x, by rw [map_mul, map_mul, hx, hy, one_mul, mul_one], ?_⟩
    intro z hz
    change ρ (i y * g * i x) z ∈ U k
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hi]
    apply hyc
    intro hbad
    have hok : ρ g (x * z) ∈ wordCone [d] := hmaps (hxc z hz)
    change [e] <+: (ρ g (x * z)).toWord at hbad
    change [d] <+: (ρ g (x * z)).toWord at hok
    have h := List.prefix_of_prefix_length_le hbad hok (by rfl)
    exact hed (List.singleton_inj.mp (h.eq_of_length rfl))

/-- The mapping torus of a free group automorphism acts by affine permutations. -/
theorem ascHNN_of_surjective {n : ℕ} (hn : 2 ≤ n)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (hφ : Function.Injective φ)
    (hs : Function.Surjective φ) :
    ∃ M : Subgroup (OMA.S_mo_513352.AscHNN φ hφ), IsCoatom M ∧ M.index = 0 := by
  let F := FreeGroup (Fin n)
  let G := OMA.S_mo_513352.AscHNN φ hφ
  let e := OMA.S_mo_513352.ascIso φ hφ
  let : Group.FG G := groupFG_hnnExtension _ _ e
  let i : F →* G := HNNExtension.of
  let t : G := HNNExtension.t
  let ψ := MulEquiv.ofBijective φ ⟨hφ, hs⟩
  let ρ₀ := MulAction.toPermHom F F
  let ρ : G →* Equiv.Perm F :=
    HNNExtension.lift (φ := e) ρ₀ ψ.toEquiv (by
      intro a
      ext z
      change ψ ((a : F) * z) = φ (a : F) * ψ z
      exact φ.map_mul _ _)
  have hi (x z : F) : ρ (i x) z = x * z := by
    dsimp only [ρ, i]
    rw [HNNExtension.lift_of]
    rfl
  have ht (z : F) : ρ t z = ψ z := by
    dsimp only [ρ, t]
    rw [HNNExtension.lift_t]
    rfl
  have ha (g : G) : ∃ η : F ≃* F, ∀ x y, ρ g (x * y) = ρ g x * η y := by
    induction g using HNNExtension.induction_on with
    | of g =>
      refine ⟨MulEquiv.refl _, fun x y => ?_⟩
      change ρ (i g) (x * y) = ρ (i g) x * y
      rw [hi, hi, mul_assoc]
    | t =>
      refine ⟨ψ, fun x y => ?_⟩
      change ρ t (x * y) = ρ t x * ψ y
      rw [ht, ht, ψ.map_mul]
    | mul g h hg hh =>
      obtain ⟨η, hη⟩ := hg
      obtain ⟨ν, hν⟩ := hh
      refine ⟨ν.trans η, fun x y => ?_⟩
      simp only [map_mul ρ g h, Equiv.Perm.mul_apply, hν, hη, MulEquiv.trans_apply]
    | inv g hg =>
      obtain ⟨η, hη⟩ := hg
      refine ⟨η.symm, fun x y => (ρ g).injective ?_⟩
      have hcan (z : F) : ρ g (ρ g⁻¹ z) = z := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      rw [hcan, hη, hcan, MulEquiv.apply_symm_apply]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  exact infinite_maximal_of_affine_action hab i ρ hi ha

end AffineAction

end OMA.Mo513352

theorem OMA.solution : type_of% @OMA.S_mo_513352.main := by
  intro n hn φ hφ
  by_cases h : Function.Surjective φ
  · exact Mo513352.ascHNN_of_surjective hn φ hφ h
  · exact Mo513352.ascHNN_of_not_surjective hn φ hφ h
