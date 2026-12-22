import OMAStatements.S_mo_39431

open CategoryTheory Limits OMA.S_mo_39431
open scoped ZeroObject

namespace OMA.P_mo_39431

abbrev R8 := ZMod 8
abbrev Mod8 : Type 1 := ModuleCat.{0} R8

/-! ### Part 1: Basic `ZMod 8` arithmetic and `ZMod 2`, `ZMod 4` as `ZMod 8`-modules -/

lemma r8_even_of_not_one (I : Ideal R8) (h1 : (1 : R8) ∉ I) :
    ∀ x ∈ I, x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
  intro x hx
  have h1' : x ≠ 1 := fun h => h1 (h ▸ hx)
  have h3' : x ≠ 3 := fun h => h1 (by
    rw [show (1 : R8) = (3 : R8) • (3 : R8) by decide]
    exact I.smul_mem 3 (h ▸ hx))
  have h5' : x ≠ 5 := fun h => h1 (by
    rw [show (1 : R8) = (5 : R8) • (5 : R8) by decide]
    exact I.smul_mem 5 (h ▸ hx))
  have h7' : x ≠ 7 := fun h => h1 (by
    rw [show (1 : R8) = (7 : R8) • (7 : R8) by decide]
    exact I.smul_mem 7 (h ▸ hx))
  clear I h1 hx
  revert x h1' h3' h5' h7'; decide

lemma r8_div2_val (y : R8) : 2 * y = 0 → 4 * (if y = 0 then (0 : R8) else 1) = y := by
  revert y; decide

lemma r8_div4_val (y : R8) :
    4 * y = 0 → 2 * (if y = 0 then (0 : R8) else if y = 2 then 1 else if y = 4 then 2 else 3) = y := by
  revert y; decide

lemma r8_mod2_decomp (r : R8) : ∃ k : R8, r = ((r.val % 2 : ℕ) : R8) + 2 * k :=
  ⟨((r.val / 2 : ℕ) : R8), by revert r; decide⟩

lemma r8_half_mul2 (r : R8) (h : r.val % 2 = 0) : 2 * ((r.val / 2 : ℕ) : R8) = r := by
  revert r h; decide

lemma r8_zero_of_halves (r : R8) (h1 : r.val % 2 = 0)
    (h2 : (((r.val / 2 : ℕ) : R8)).val % 2 = 0)
    (h3 : (((((r.val / 2 : ℕ) : R8)).val / 2 : ℕ) : R8).val % 2 = 0) : r = 0 := by
  revert r h1 h2 h3; decide

lemma zmod2_val_mod2 (n : ℕ) : (((n % 2 : ℕ) : ZMod 2).val : R8) = ((n % 2 : ℕ) : R8) := by
  have : n % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (n % 2) <;> decide

lemma zmod2_eq_zero_of_mod2 {n : ℕ} (h : ((n % 2 : ℕ) : ZMod 2) = 0) : n % 2 = 0 := by
  have : n % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (n % 2)
  · rfl
  · exact absurd h (by decide)

instance modR8_ZMod2 : Module R8 (ZMod 2) where
  smul r x := ⟨(r.val * x.val) % 2, Nat.mod_lt _ (by decide)⟩
  one_smul x := by fin_cases x <;> rfl
  mul_smul r s x := by fin_cases r <;> fin_cases s <;> fin_cases x <;> rfl
  smul_zero r := by fin_cases r <;> rfl
  smul_add r x y := by fin_cases r <;> fin_cases x <;> fin_cases y <;> rfl
  add_smul r s x := by fin_cases r <;> fin_cases s <;> fin_cases x <;> rfl
  zero_smul x := by fin_cases x <;> rfl

instance modR8_ZMod4 : Module R8 (ZMod 4) where
  smul r x := ⟨(r.val * x.val) % 4, Nat.mod_lt _ (by decide)⟩
  one_smul x := by fin_cases x <;> rfl
  mul_smul r s x := by fin_cases r <;> fin_cases s <;> fin_cases x <;> rfl
  smul_zero r := by fin_cases r <;> rfl
  smul_add r x y := by fin_cases r <;> fin_cases x <;> fin_cases y <;> rfl
  add_smul r s x := by fin_cases r <;> fin_cases s <;> fin_cases x <;> rfl
  zero_smul x := by fin_cases x <;> rfl

abbrev Z2 : Mod8 := ModuleCat.of R8 (ZMod 2)
abbrev Z4 : Mod8 := ModuleCat.of R8 (ZMod 4)
abbrev Z8 : Mod8 := ModuleCat.of R8 R8

lemma z4_mul4_zero (z : ZMod 4) : (4 : R8) • z = 0 := by fin_cases z <;> rfl
lemma z2_mul2_zero (z : ZMod 2) : (2 : R8) • z = 0 := by fin_cases z <;> rfl

/-! ### Part 2: `ModuleCat.{0} (ZMod 8)` is a Frobenius abelian category (`Projective ↔ Injective`) -/

/-- Every free `ZMod 8`-module `ι →₀ ZMod 8` satisfies Baer's criterion, hence is injective. -/
lemma baer_free (ι : Type) : Module.Baer R8 (ι →₀ R8) := by
  classical
  intro I g
  by_cases h1 : (1 : R8) ∈ I
  · refine ⟨LinearMap.toSpanSingleton R8 (ι →₀ R8) (g ⟨1, h1⟩), fun x hx => ?_⟩
    have hxeq : (⟨x, hx⟩ : I) = x • ⟨1, h1⟩ := Subtype.ext (by simp)
    rw [hxeq, map_smul, LinearMap.toSpanSingleton_apply]
  · have heven := r8_even_of_not_one I h1
    by_cases h2 : (2 : R8) ∈ I
    · let y : ι →₀ R8 := g ⟨2, h2⟩
      have h4I : (4 : R8) • (⟨2, h2⟩ : I) = 0 :=
        Subtype.ext (show (4 : R8) * 2 = 0 by decide)
      have h4y0 : (4 : R8) • y = 0 := by
        change (4 : R8) • g ⟨2, h2⟩ = 0; rw [← map_smul, h4I, map_zero]
      have h4y : ∀ i, (4 : R8) * y i = 0 := fun i => by
        simpa [Finsupp.smul_apply, smul_eq_mul] using congrArg (fun f : ι →₀ R8 => f i) h4y0
      let a : ι →₀ R8 :=
        Finsupp.onFinset y.support
          (fun i => if y i = 0 then 0 else if y i = 2 then 1 else if y i = 4 then 2 else 3)
          (fun i hi => by
            by_contra hnot
            simp [Finsupp.notMem_support_iff.mp hnot] at hi)
      have h2a : (2 : R8) • a = y := by
        ext i; simp only [Finsupp.smul_apply, smul_eq_mul, a, Finsupp.onFinset_apply]
        exact r8_div4_val (y i) (h4y i)
      refine ⟨LinearMap.toSpanSingleton R8 (ι →₀ R8) a, fun x hx => ?_⟩
      simp only [LinearMap.toSpanSingleton_apply]
      rcases heven x hx with rfl | rfl | rfl | rfl
      · simpa using (congrArg g (Subtype.ext rfl : (⟨0, hx⟩ : I) = 0)).symm
      · exact h2a
      · have h4eq : (⟨4, hx⟩ : I) = (2 : R8) • ⟨2, h2⟩ :=
          Subtype.ext (show (4 : R8) = 2 * 2 by decide)
        rw [h4eq, map_smul]; change (4 : R8) • a = (2 : R8) • y
        rw [← h2a, smul_smul]; rfl
      · have h6eq : (⟨6, hx⟩ : I) = (3 : R8) • ⟨2, h2⟩ :=
          Subtype.ext (show (6 : R8) = 3 * 2 by decide)
        rw [h6eq, map_smul]; change (6 : R8) • a = (3 : R8) • y
        rw [← h2a, smul_smul]; rfl
    · by_cases h6 : (6 : R8) ∈ I
      · exact absurd (by simpa [show (3 : R8) * 6 = 2 by decide] using I.smul_mem (3 : R8) h6) h2
      · by_cases h4 : (4 : R8) ∈ I
        · let y : ι →₀ R8 := g ⟨4, h4⟩
          have h2I : (2 : R8) • (⟨4, h4⟩ : I) = 0 :=
            Subtype.ext (show (2 : R8) * 4 = 0 by decide)
          have h2y0 : (2 : R8) • y = 0 := by
            change (2 : R8) • g ⟨4, h4⟩ = 0; rw [← map_smul, h2I, map_zero]
          have h2y : ∀ i, (2 : R8) * y i = 0 := fun i => by
            simpa [Finsupp.smul_apply, smul_eq_mul] using congrArg (fun f : ι →₀ R8 => f i) h2y0
          let a : ι →₀ R8 :=
            Finsupp.onFinset y.support
              (fun i => if y i = 0 then 0 else 1)
              (fun i hi => by
                by_contra hnot
                simp [Finsupp.notMem_support_iff.mp hnot] at hi)
          have h4a : (4 : R8) • a = y := by
            ext i; simp only [Finsupp.smul_apply, smul_eq_mul, a, Finsupp.onFinset_apply]
            exact r8_div2_val (y i) (h2y i)
          refine ⟨LinearMap.toSpanSingleton R8 (ι →₀ R8) a, fun x hx => ?_⟩
          simp only [LinearMap.toSpanSingleton_apply]
          rcases heven x hx with rfl | rfl | rfl | rfl
          · simpa using (congrArg g (Subtype.ext rfl : (⟨0, hx⟩ : I) = 0)).symm
          · exact absurd hx h2
          · exact h4a
          · exact absurd hx h6
        · refine ⟨0, fun x hx => ?_⟩
          rcases heven x hx with rfl | rfl | rfl | rfl
          · simpa using (congrArg g (Subtype.ext rfl : (⟨0, hx⟩ : I) = 0)).symm
          · exact absurd hx h2
          · exact absurd hx h4
          · exact absurd hx h6

lemma inj_of_split {C : Type*} [Category* C] {X Y : C} (i : X ⟶ Y) (s : Y ⟶ X)
    (his : i ≫ s = 𝟙 X) [Injective Y] : Injective X where
  factors {A B} g f _ :=
    let ⟨l, hl⟩ := Injective.factors (g ≫ i) f
    ⟨l ≫ s, by rw [← Category.assoc, hl, Category.assoc, his, Category.comp_id]⟩

lemma proj_of_split {C : Type*} [Category* C] {X Y : C} (i : X ⟶ Y) (s : Y ⟶ X)
    (his : i ≫ s = 𝟙 X) [Projective Y] : Projective X where
  factors {A B} q f _ :=
    let ⟨l, hl⟩ := Projective.factors (s ≫ q) f
    ⟨i ≫ l, by rw [Category.assoc, hl, ← Category.assoc, his, Category.id_comp]⟩

/-- Every projective `ZMod 8`-module is injective. -/
lemma injective_of_projective (P : Mod8) [Projective P] : Injective P := by
  let F : Mod8 := ModuleCat.of R8 (P →₀ R8)
  let p : F ⟶ P := ModuleCat.ofHom (Finsupp.linearCombination R8 (id : P → P))
  have hp_surj : Function.Surjective p := fun x =>
    ⟨Finsupp.single x 1, by
      change Finsupp.linearCombination R8 (id : P → P) (Finsupp.single x (1 : R8)) = x
      rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
  have : Epi p := (ModuleCat.epi_iff_surjective p).mpr hp_surj
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) p
  have : Module.Injective R8 (P →₀ R8) := (baer_free P).injective
  have : Injective F := Module.injective_object_of_injective_module R8 (P →₀ R8)
  exact inj_of_split s p hs

/-- `ZMod 2 ↪ ZMod 8` via `1 ↦ 4`. -/
def emb28 : Z2 ⟶ Z8 := ModuleCat.ofHom
  { toFun := fun (x : ZMod 2) => ⟨(4 * x.val) % 8, Nat.mod_lt _ (by decide)⟩
    map_add' := fun x y => by fin_cases x <;> fin_cases y <;> rfl
    map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> rfl }

/-- `ZMod 4 ↪ ZMod 8` via `1 ↦ 2`. -/
def emb48 : Z4 ⟶ Z8 := ModuleCat.ofHom
  { toFun := fun (x : ZMod 4) => ⟨(2 * x.val) % 8, Nat.mod_lt _ (by decide)⟩
    map_add' := fun x y => by fin_cases x <;> fin_cases y <;> rfl
    map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> rfl }

lemma mono_emb28 : Mono emb28 :=
  (ModuleCat.mono_iff_injective emb28).mpr fun x y h => by
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

lemma mono_emb48 : Mono emb48 :=
  (ModuleCat.mono_iff_injective emb48).mpr fun x y h => by
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

/-- In an injective `ZMod 8`-module, every 2-torsion element is divisible by 4. -/
lemma inj_div_two {P : Mod8} [Injective P] {x : P} (hx : (2 : R8) • x = 0) :
    ∃ y : P, (4 : R8) • y = x := by
  have h2k : ∀ k : R8, (2 * k) • x = 0 := fun k => by rw [mul_comm, mul_smul, hx, smul_zero]
  let g : Z2 ⟶ P := ModuleCat.ofHom
    { toFun := fun (t : ZMod 2) => (t.val : R8) • x
      map_add' := fun a b => by
        rw [← add_smul]
        have hdiff : ((a + b).val : R8) = (a.val : R8) + (b.val : R8) ∨
            ((a + b).val : R8) + 2 = (a.val : R8) + (b.val : R8) := by
          revert a b; decide
        rcases hdiff with h | h
        · rw [h]
        · rw [← h, add_smul, hx, add_zero]
      map_smul' := fun r a => by
        dsimp only [RingHom.id_apply]
        rw [smul_smul]
        have hdiff : ∃ k : R8, ((r • a : ZMod 2).val : R8) = r * (a.val : R8) + 2 * k := by
          fin_cases r <;> fin_cases a
          all_goals first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
        rcases hdiff with ⟨k, hk⟩
        rw [hk, add_smul, h2k k, add_zero] }
  have : Mono emb28 := mono_emb28
  obtain ⟨φ, hφ⟩ := Injective.factors g emb28
  refine ⟨φ (1 : R8), ?_⟩
  have h1 := congrArg (fun f : Z2 ⟶ P => f (1 : ZMod 2)) hφ
  have he : emb28 (1 : ZMod 2) = (4 : R8) := rfl
  have hg : g (1 : ZMod 2) = x := by
    change ((1 : ZMod 2).val : R8) • x = x
    rw [show ((1 : ZMod 2).val : R8) = 1 by decide, one_smul]
  have h41 : (4 : R8) = (4 : R8) • (1 : R8) := rfl
  change φ (emb28 (1 : ZMod 2)) = g (1 : ZMod 2) at h1
  rw [he, hg, h41, map_smul] at h1
  exact h1

/-- In an injective `ZMod 8`-module, every 4-torsion element is divisible by 2. -/
lemma inj_div_four {P : Mod8} [Injective P] {x : P} (hx : (4 : R8) • x = 0) :
    ∃ y : P, (2 : R8) • y = x := by
  let g : Z4 ⟶ P := ModuleCat.ofHom
    { toFun := fun (t : ZMod 4) => (t.val : R8) • x
      map_add' := fun a b => by
        rw [← add_smul]
        have hdiff : ((a + b).val : R8) = (a.val : R8) + (b.val : R8) ∨
            ((a + b).val : R8) + 4 = (a.val : R8) + (b.val : R8) := by
          revert a b; decide
        rcases hdiff with h | h
        · rw [h]
        · rw [← h, add_smul, hx, add_zero]
      map_smul' := fun r a => by
        dsimp only [RingHom.id_apply]
        rw [smul_smul]
        have hdiff : ((r • a : ZMod 4).val : R8) = r * (a.val : R8) ∨
            ((r • a : ZMod 4).val : R8) = r * (a.val : R8) + 4 := by
          fin_cases r <;> fin_cases a <;> first | left; decide | right; decide
        rcases hdiff with h | h
        · rw [h]
        · rw [h, add_smul, hx, add_zero] }
  have : Mono emb48 := mono_emb48
  obtain ⟨φ, hφ⟩ := Injective.factors g emb48
  refine ⟨φ (1 : R8), ?_⟩
  have h1 := congrArg (fun f : Z4 ⟶ P => f (1 : ZMod 4)) hφ
  have he : emb48 (1 : ZMod 4) = (2 : R8) := rfl
  have hg : g (1 : ZMod 4) = x := by
    change ((1 : ZMod 4).val : R8) • x = x
    rw [show ((1 : ZMod 4).val : R8) = 1 by decide, one_smul]
  have h21 : (2 : R8) = (2 : R8) • (1 : R8) := rfl
  change φ (emb48 (1 : ZMod 4)) = g (1 : ZMod 4) at h1
  rw [he, hg, h21, map_smul] at h1
  exact h1

/-- Every injective `ZMod 8`-module is free (hence projective). -/
lemma projective_of_injective (M : Mod8) [Injective M] : Projective M := by
  classical
  let M2 : Submodule R8 M :=
    { carrier := {x : M | (2 : R8) • x = 0}
      zero_mem' := smul_zero _
      add_mem' := fun {a b} ha hb => by
        change (2 : R8) • (a + b) = 0
        rw [smul_add, ha, hb, add_zero]
      smul_mem' := fun r x hx => by
        change (2 : R8) • (r • x) = 0
        rw [smul_comm, hx, smul_zero] }
  let instMod2 : Module (ZMod 2) M2 :=
    { smul := fun c x => ⟨(c.val : R8) • x.1, by
        change (2 : R8) • ((c.val : R8) • x.1) = 0
        rw [smul_comm, x.2, smul_zero]⟩
      one_smul := fun x => Subtype.ext (by
        change ((1 : ZMod 2).val : R8) • x.1 = x.1
        rw [show ((1 : ZMod 2).val : R8) = 1 by decide, one_smul])
      mul_smul := fun a b x => Subtype.ext <| by
        change (((a * b).val : R8) • x.1) = (a.val : R8) • ((b.val : R8) • x.1)
        rw [smul_smul]
        congr 1; fin_cases a <;> fin_cases b <;> decide
      smul_zero := fun a => Subtype.ext (smul_zero _)
      smul_add := fun a x y => Subtype.ext (smul_add _ _ _)
      add_smul := fun a b x => Subtype.ext <| by
        change (((a + b).val : R8) • x.1) = (a.val : R8) • x.1 + (b.val : R8) • x.1
        rw [← add_smul]
        have hdiff : ((a + b).val : R8) = (a.val : R8) + (b.val : R8) ∨
            ((a + b).val : R8) + 2 = (a.val : R8) + (b.val : R8) := by
          revert a b; decide
        rcases hdiff with h | h
        · rw [h]
        · rw [← h, add_smul, x.2, add_zero]
      zero_smul := fun x => Subtype.ext (by
        change ((0 : ZMod 2).val : R8) • x.1 = 0
        rw [show ((0 : ZMod 2).val : R8) = 0 by decide, zero_smul]) }
  let B := Module.Basis.ofVectorSpace (ZMod 2) M2
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod 2) M2
  have hlift : ∀ i : ι, ∃ b : M, (4 : R8) • b = (B i : M) := fun i => inj_div_two (B i).2
  choose b hb using hlift
  let φ : (ι →₀ R8) →ₗ[R8] M := Finsupp.linearCombination R8 b
  have hmod_smul : ∀ (r : R8) (i : ι), r • (B i : M) = (((r.val % 2 : ℕ) : R8) • (B i : M)) := by
    intro r i
    have h2 : (2 : R8) • (B i : M) = 0 := (B i).2
    have h2k : ∀ k : R8, (2 * k) • (B i : M) = 0 := fun k => by
      rw [mul_comm, mul_smul, h2, smul_zero]
    rcases r8_mod2_decomp r with ⟨k, hk⟩
    conv_lhs => rw [hk]
    rw [add_smul, h2k k, add_zero]
  have h4_eq : ∀ f : ι →₀ R8,
      (4 : R8) • φ f = ∑ i ∈ f.support, (((f i).val % 2 : ℕ) : R8) • (B i : M) := by
    intro f
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hb i, hmod_smul]
  have hB_indep : ∀ (f : ι →₀ R8), (4 : R8) • φ f = 0 → ∀ i, (f i).val % 2 = 0 := by
    intro f hf0 i
    let g : ι →₀ ZMod 2 := Finsupp.onFinset f.support (fun j => (((f j).val % 2 : ℕ) : ZMod 2))
      (fun j hj => by by_contra hnot; simp [Finsupp.notMem_support_iff.mp hnot] at hj)
    have hg0 : Finsupp.linearCombination (ZMod 2) B g = 0 := by
      apply Subtype.ext
      have h1 : (Finsupp.linearCombination (ZMod 2) B g : M) =
          ∑ j ∈ f.support, (((f j).val % 2 : ℕ) : R8) • (B j : M) := by
        rw [Finsupp.linearCombination_apply,
            Finsupp.sum_of_support_subset g Finsupp.support_onFinset_subset
              (fun j a => a • B j) (fun _ _ => zero_smul _ _),
            AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (((g j).val : R8) • (B j : M)) = (((f j).val % 2 : ℕ) : R8) • (B j : M)
        congr 1
        simp only [g, Finsupp.onFinset_apply]
        exact zmod2_val_mod2 (f j).val
      rw [h1, ← h4_eq f, hf0]; rfl
    have hg_eq0 : g = 0 := (linearIndependent_iff.mp B.linearIndependent) g hg0
    have hgi : g i = 0 := congrArg (fun u : ι →₀ ZMod 2 => u i) hg_eq0
    simp only [g, Finsupp.onFinset_apply] at hgi
    exact zmod2_eq_zero_of_mod2 hgi
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf0
    have heven1 : ∀ i, (f i).val % 2 = 0 := hB_indep f (by rw [hf0, smul_zero])
    let f1 : ι →₀ R8 := Finsupp.onFinset f.support (fun i => (((f i).val / 2 : ℕ) : R8))
      (fun i hi => by by_contra hnot; simp [Finsupp.notMem_support_iff.mp hnot] at hi)
    have hf_eq1 : f = (2 : R8) • f1 := by
      ext i; simp only [Finsupp.smul_apply, smul_eq_mul, f1, Finsupp.onFinset_apply]
      exact (r8_half_mul2 (f i) (heven1 i)).symm
    have hf1_4 : (4 : R8) • φ f1 = 0 := by
      have h2f1 : (2 : R8) • φ f1 = 0 := by rw [← map_smul, ← hf_eq1, hf0]
      rw [show (4 : R8) = 2 * 2 by decide, mul_smul, h2f1, smul_zero]
    have heven2 : ∀ i, (f1 i).val % 2 = 0 := hB_indep f1 hf1_4
    let f2 : ι →₀ R8 := Finsupp.onFinset f1.support (fun i => (((f1 i).val / 2 : ℕ) : R8))
      (fun i hi => by by_contra hnot; simp [Finsupp.notMem_support_iff.mp hnot] at hi)
    have hf1_eq2 : f1 = (2 : R8) • f2 := by
      ext i; simp only [Finsupp.smul_apply, smul_eq_mul, f2, Finsupp.onFinset_apply]
      exact (r8_half_mul2 (f1 i) (heven2 i)).symm
    have hf2_4 : (4 : R8) • φ f2 = 0 := by
      have : (4 : R8) • f2 = f := by rw [hf_eq1, hf1_eq2, smul_smul]; rfl
      rw [← map_smul, this, hf0]
    have heven3 : ∀ i, (f2 i).val % 2 = 0 := hB_indep f2 hf2_4
    ext i
    have hf1i : f1 i = (((f i).val / 2 : ℕ) : R8) := Finsupp.onFinset_apply
    have hf2i : f2 i = (((f1 i).val / 2 : ℕ) : R8) := Finsupp.onFinset_apply
    have h2 : ((((f i).val / 2 : ℕ) : R8)).val % 2 = 0 := hf1i ▸ heven2 i
    have h3 : ((((((f i).val / 2 : ℕ) : R8)).val / 2 : ℕ) : R8).val % 2 = 0 := by
      have := heven3 i; rwa [hf2i, hf1i] at this
    exact r8_zero_of_halves (f i) (heven1 i) h2 h3
  have hM2_in_range : ∀ x : M, (2 : R8) • x = 0 → ∃ f : ι →₀ R8, (4 : R8) • φ f = x := by
    intro x hx
    let r := B.repr ⟨x, hx⟩
    let f : ι →₀ R8 := Finsupp.onFinset r.support (fun i => ((r i).val : R8))
      (fun i hi => by by_contra hnot; simp [Finsupp.notMem_support_iff.mp hnot] at hi)
    refine ⟨f, ?_⟩
    have hsum : (⟨x, hx⟩ : M2) = Finsupp.linearCombination (ZMod 2) B r :=
      (B.linearCombination_repr ⟨x, hx⟩).symm
    have hval : x = ∑ i ∈ r.support, ((r i • B i : M2) : M) := by
      have h := congrArg Subtype.val hsum
      rwa [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum] at h
    rw [hval, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset f
      Finsupp.support_onFinset_subset (fun i a => a • b i) (fun _ _ => zero_smul _ _),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hb i]; simp only [f, Finsupp.onFinset_apply]; rfl
  have hφ_surj : Function.Surjective φ := by
    intro x
    obtain ⟨f0, hf0⟩ := hM2_in_range ((4 : R8) • x) (by
      rw [smul_smul, show (2 : R8) * 4 = 0 by decide, zero_smul])
    let x1 := x - φ f0
    have h4x1 : (4 : R8) • x1 = 0 := by rw [smul_sub, hf0, sub_self]
    obtain ⟨f1, hf1⟩ := hM2_in_range ((2 : R8) • x1) (by
      rw [smul_smul, show (2 : R8) * 2 = 4 by decide]; exact h4x1)
    let x2 := x1 - (2 : R8) • φ f1
    have h2x2 : (2 : R8) • x2 = 0 := by
      rw [smul_sub, smul_smul, show (2 : R8) * 2 = 4 by decide, hf1, sub_self]
    obtain ⟨f2, hf2⟩ := hM2_in_range x2 h2x2
    refine ⟨f0 + (2 : R8) • f1 + (4 : R8) • f2, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, hf2]
    dsimp only [x2, x1]; abel
  let e : (ι →₀ R8) ≃ₗ[R8] M := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let F : Mod8 := ModuleCat.of R8 (ι →₀ R8)
  have : Projective F := F.projective_of_categoryTheory_projective
  exact proj_of_split (ModuleCat.ofHom e.symm.toLinearMap) (ModuleCat.ofHom e.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext fun x => e.apply_symm_apply x))

lemma mod8_frobenius (P : Mod8) : Projective P ↔ Injective P :=
  ⟨fun _ => injective_of_projective P, fun _ => projective_of_injective P⟩

/-! ### Part 3: Congruence structure on `bijectiveRel Mod8` and counterexample cube `G` -/

lemma proj_biprod {P₁ P₂ : Mod8} [Projective P₁] [Projective P₂] : Projective (biprod P₁ P₂) where
  factors {A B} q f _ :=
    let ⟨l₁, hl₁⟩ := Projective.factors (biprod.inl ≫ q) f
    let ⟨l₂, hl₂⟩ := Projective.factors (biprod.inr ≫ q) f
    ⟨biprod.desc l₁ l₂, biprod.hom_ext' _ _ (by simp [hl₁]) (by simp [hl₂])⟩

lemma inj_biprod {P₁ P₂ : Mod8} [Injective P₁] [Injective P₂] : Injective (biprod P₁ P₂) where
  factors {A B} g f _ :=
    let ⟨l₁, hl₁⟩ := Injective.factors (g ≫ biprod.fst) f
    let ⟨l₂, hl₂⟩ := Injective.factors (g ≫ biprod.snd) f
    ⟨biprod.lift l₁ l₂, biprod.hom_ext _ _ (by simp [hl₁]) (by simp [hl₂])⟩

instance : CategoryTheory.Congruence (bijectiveRel Mod8) where
  equivalence :=
    { refl := fun _ => ⟨0, inferInstance, inferInstance, 0, 0, by simp⟩
      symm := fun ⟨P, hP, hI, α, β, h⟩ => ⟨P, hP, hI, -α, β, by rw [← neg_sub, h]; simp⟩
      trans := fun {f g h} ⟨P₁, hP₁, hI₁, α₁, β₁, h₁⟩ ⟨P₂, hP₂, hI₂, α₂, β₂, h₂⟩ =>
        ⟨biprod P₁ P₂, @proj_biprod _ _ hP₁ hP₂, @inj_biprod _ _ hI₁ hI₂,
          biprod.lift α₁ α₂, biprod.desc β₁ β₂,
          by calc f - h = (f - g) + (g - h) := by abel
            _ = α₁ ≫ β₁ + α₂ ≫ β₂ := by rw [h₁, h₂]
            _ = biprod.lift α₁ α₂ ≫ biprod.desc β₁ β₂ := by simp⟩ }
  comp_left := fun f _ _ ⟨P, hP, hI, α, β, h⟩ =>
    ⟨P, hP, hI, f ≫ α, β, by rw [← Preadditive.comp_sub, h, Category.assoc]⟩
  comp_right := fun g ⟨P, hP, hI, α, β, h⟩ =>
    ⟨P, hP, hI, α, β ≫ g, by rw [← Preadditive.sub_comp, h, Category.assoc]⟩

def f24 : Z2 ⟶ Z4 := ModuleCat.ofHom
  { toFun := fun (x : ZMod 2) => ⟨(2 * x.val) % 4, Nat.mod_lt _ (by decide)⟩
    map_add' := fun x y => by fin_cases x <;> fin_cases y <;> rfl
    map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> rfl }

def g42 : Z4 ⟶ Z2 := ModuleCat.ofHom
  { toFun := fun (x : ZMod 4) => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
    map_add' := fun x y => by fin_cases x <;> fin_cases y <;> rfl
    map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> rfl }

lemma fg_zero : f24 ≫ g42 = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun (x : ZMod 2) => by fin_cases x <;> rfl

lemma gf_bijective : bijectiveRel Mod8 (g42 ≫ f24) 0 := by
  let b : Z8 ⟶ Z4 := ModuleCat.ofHom
    { toFun := fun (x : R8) => ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
      map_add' := fun x y => by fin_cases x <;> fin_cases y <;> rfl
      map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> rfl }
  have hP : Projective Z8 := Z8.projective_of_categoryTheory_projective
  have hI : Injective Z8 := injective_of_projective Z8
  refine ⟨Z8, hP, hI, emb48, b,
    ModuleCat.hom_ext <| LinearMap.ext fun (x : ZMod 4) => ?_⟩
  fin_cases x <;> rfl

noncomputable def GObj : Cube → Mod8
  | (0, 0, 0) => Z2 | (1, 0, 0) => Z4 | (1, 1, 0) => Z2 | (1, 1, 1) => Z4 | _ => 0

noncomputable def GHom (u v : Cube) : GObj u ⟶ GObj v :=
  if h : u = v then eqToHom (congrArg GObj h)
  else match u, v with
    | (0, 0, 0), (1, 0, 0) => f24
    | (1, 0, 0), (1, 1, 0) => g42
    | (1, 1, 0), (1, 1, 1) => f24
    | _, _ => 0

lemma gHom_cases (u v : Cube) :
    (∃ h : u = v, GHom u v = eqToHom (congrArg GObj h)) ∨
    (u = (0, 0, 0) ∧ v = (1, 0, 0)) ∨ (u = (1, 0, 0) ∧ v = (1, 1, 0)) ∨
    (u = (1, 1, 0) ∧ v = (1, 1, 1)) ∨ GHom u v = 0 := by
  by_cases huv : u = v
  · left; exact ⟨huv, dif_pos huv⟩
  · right
    rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
    fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;>
      fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;>
      simp [GHom] at huv ⊢ <;> rfl

def cubeWt (u : Cube) : ℕ := u.1.val + u.2.1.val + u.2.2.val

lemma cubeWt_lt_of_hom_ne {u v : Cube} (h : u ⟶ v) (hne : u ≠ v) : cubeWt u < cubeWt v := by
  have h1 : u.1.val ≤ v.1.val := leOfHom h.1
  have h2 : u.2.1.val ≤ v.2.1.val := leOfHom h.2.1
  have h3 : u.2.2.val ≤ v.2.2.val := leOfHom h.2.2
  have hne' : u.1.val ≠ v.1.val ∨ u.2.1.val ≠ v.2.1.val ∨ u.2.2.val ≠ v.2.2.val := by
    by_contra hall; push Not at hall
    apply hne; ext <;> simp [Fin.ext_iff, hall]
  unfold cubeWt; omega

lemma gHom_eq_zero_of_wt_ge2 {u w : Cube} (h : cubeWt u + 2 ≤ cubeWt w) : GHom u w = 0 := by
  rcases gHom_cases u w with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz
  · omega
  · simp [cubeWt] at h
  · simp [cubeWt] at h
  · simp [cubeWt] at h
  · exact hz

noncomputable def G : Cube ⥤ CategoryTheory.Quotient (bijectiveRel Mod8) where
  obj u := (CategoryTheory.Quotient.functor (bijectiveRel Mod8)).obj (GObj u)
  map {u v} _ := (CategoryTheory.Quotient.functor (bijectiveRel Mod8)).map (GHom u v)
  map_id u := by simp [GHom]
  map_comp {u v w} f g := by
    let R := CategoryTheory.Quotient.functor (bijectiveRel Mod8)
    by_cases huv : u = v
    · subst huv; simp [GHom]
    · by_cases hvw : v = w
      · subst hvw; simp [GHom]
      · have hwt1 := cubeWt_lt_of_hom_ne f huv
        have hwt2 := cubeWt_lt_of_hom_ne g hvw
        have huw0 : GHom u w = 0 := gHom_eq_zero_of_wt_ge2 (by omega)
        change R.map (GHom u w) = R.map (GHom u v) ≫ R.map (GHom v w)
        rw [huw0, ← R.map_comp]; symm
        apply CategoryTheory.Quotient.sound
        rcases gHom_cases u v with ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz1
        · exact absurd h huv
        · rcases gHom_cases (1, 0, 0) w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | hz2
          · exact absurd h hvw
          · simp at h
          · change bijectiveRel Mod8 (f24 ≫ g42) 0
            rw [fg_zero]; exact CategoryTheory.Congruence.equivalence.refl 0
          · simp at h
          · rw [hz2, comp_zero]; exact CategoryTheory.Congruence.equivalence.refl 0
        · rcases gHom_cases (1, 1, 0) w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | hz2
          · exact absurd h hvw
          · simp at h
          · simp at h
          · exact gf_bijective
          · rw [hz2, comp_zero]; exact CategoryTheory.Congruence.equivalence.refl 0
        · rcases gHom_cases (1, 1, 1) w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hz2
          · exact absurd h hvw
          · simp at h
          · simp at h
          · simp at h
          · rw [hz2, comp_zero]; exact CategoryTheory.Congruence.equivalence.refl 0
        · rw [hz1, zero_comp]; exact CategoryTheory.Congruence.equivalence.refl 0

/-! ### Part 4: Toda bracket obstruction showing `G` has no strict lift -/

def mkCubeHom {u v : Cube} (h1 : u.1 ≤ v.1) (h2 : u.2.1 ≤ v.2.1) (h3 : u.2.2 ≤ v.2.2) : u ⟶ v :=
  (homOfLE h1, homOfLE h2, homOfLE h3)

lemma cube_hom_eq {u v : Cube} (p q : u ⟶ v) : p = q := by
  rcases p with ⟨⟨⟨p1⟩⟩, ⟨⟨p2⟩⟩, ⟨⟨p3⟩⟩⟩; rcases q with ⟨⟨⟨q1⟩⟩, ⟨⟨q2⟩⟩, ⟨⟨q3⟩⟩⟩; rfl

lemma rel_of_quot_eq {X Y : Mod8} {f g : X ⟶ Y}
    (h : (CategoryTheory.Quotient.functor (bijectiveRel Mod8)).map f =
         (CategoryTheory.Quotient.functor (bijectiveRel Mod8)).map g) :
    bijectiveRel Mod8 f g :=
  (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp h

lemma inj_of_quot_iso_zero {X : Mod8}
    (e : (CategoryTheory.Quotient.functor (bijectiveRel Mod8)).obj X ≅
         (CategoryTheory.Quotient.functor (bijectiveRel Mod8)).obj (0 : Mod8)) :
    Injective X := by
  let R := CategoryTheory.Quotient.functor (bijectiveRel Mod8)
  obtain ⟨v, hv⟩ := R.map_surjective e.hom
  obtain ⟨u, hu⟩ := R.map_surjective e.inv
  have hcomp : R.map (v ≫ u) = R.map (𝟙 X) := by
    rw [R.map_comp, hv, hu, e.hom_inv_id, R.map_id]
  have h0 : v ≫ u = 0 := by
    rw [Limits.zero_of_target_iso_zero v (Iso.refl 0), zero_comp]
  rw [h0] at hcomp
  rcases rel_of_quot_eq hcomp with ⟨P, _, hI, α, β, hαβ⟩
  have hid : (-α) ≫ β = 𝟙 X := by
    have : -𝟙 X = α ≫ β := by simpa using hαβ
    rw [Preadditive.neg_comp, ← this, neg_neg]
  have : Injective P := hI
  exact inj_of_split (-α) β hid

lemma f24_one : f24 (1 : ZMod 2) = (2 : ZMod 4) := rfl
lemma g42_one : g42 (1 : ZMod 4) = (1 : ZMod 2) := rfl
lemma z4_two_mul_f24 (x : ZMod 2) : (2 : R8) • f24 x = (0 : ZMod 4) := by fin_cases x <;> rfl

lemma map_comp_apply (F : Cube ⥤ Mod8) {u v w : Cube} (f : u ⟶ v) (g : v ⟶ w) (x : F.obj u) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by
  rw [F.map_comp]; rfl

theorem disproof_proof : ¬ (type_of% @OMA.S_mo_39431.main) := by
  intro hmain
  obtain ⟨F, ⟨iso⟩⟩ := hmain Mod8 mod8_frobenius G
  let R := CategoryTheory.Quotient.functor (bijectiveRel Mod8)
  let v_ (x : Cube) : F.obj x ⟶ GObj x := (R.map_surjective (iso.hom.app x)).choose
  let u_ (x : Cube) : GObj x ⟶ F.obj x := (R.map_surjective (iso.inv.app x)).choose
  have hv_ (x : Cube) : R.map (v_ x) = iso.hom.app x := (R.map_surjective (iso.hom.app x)).choose_spec
  have hu_ (x : Cube) : R.map (u_ x) = iso.inv.app x := (R.map_surjective (iso.inv.app x)).choose_spec
  have hI1 : Injective (F.obj (0, 1, 0)) := inj_of_quot_iso_zero (iso.app (0, 1, 0))
  have hI2 : Injective (F.obj (1, 0, 1)) := inj_of_quot_iso_zero (iso.app (1, 0, 1))
  have hI3 : Injective (F.obj (0, 0, 1)) := inj_of_quot_iso_zero (iso.app (0, 0, 1))
  have hI4 : Injective (F.obj (0, 1, 1)) := inj_of_quot_iso_zero (iso.app (0, 1, 1))
  let ua : Z2 ⟶ F.obj (0, 0, 0) := u_ (0, 0, 0)
  let ub : Z4 ⟶ F.obj (1, 0, 0) := u_ (1, 0, 0)
  let vb : F.obj (1, 0, 0) ⟶ Z4 := v_ (1, 0, 0)
  let vc : F.obj (1, 1, 0) ⟶ Z2 := v_ (1, 1, 0)
  let vd : F.obj (1, 1, 1) ⟶ Z4 := v_ (1, 1, 1)
  let hab : ((0, 0, 0) : Cube) ⟶ (1, 0, 0) := mkCubeHom (by decide) (by decide) (by decide)
  let hbc : ((1, 0, 0) : Cube) ⟶ (1, 1, 0) := mkCubeHom (by decide) (by decide) (by decide)
  let hcd : ((1, 1, 0) : Cube) ⟶ (1, 1, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hap1 : ((0, 0, 0) : Cube) ⟶ (0, 1, 0) := mkCubeHom (by decide) (by decide) (by decide)
  let hap3 : ((0, 0, 0) : Cube) ⟶ (0, 0, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hp1c : ((0, 1, 0) : Cube) ⟶ (1, 1, 0) := mkCubeHom (by decide) (by decide) (by decide)
  let hp1p4 : ((0, 1, 0) : Cube) ⟶ (0, 1, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hp3p4 : ((0, 0, 1) : Cube) ⟶ (0, 1, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hp3p2 : ((0, 0, 1) : Cube) ⟶ (1, 0, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hbp2 : ((1, 0, 0) : Cube) ⟶ (1, 0, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hp2d : ((1, 0, 1) : Cube) ⟶ (1, 1, 1) := mkCubeHom (by decide) (by decide) (by decide)
  let hp4d : ((0, 1, 1) : Cube) ⟶ (1, 1, 1) := mkCubeHom (by decide) (by decide) (by decide)
  have hrel_b : bijectiveRel Mod8 (ub ≫ vb) (𝟙 Z4) := rel_of_quot_eq <| by
    change R.map (u_ (1, 0, 0) ≫ v_ (1, 0, 0)) = R.map (𝟙 (GObj (1, 0, 0)))
    rw [R.map_comp, hu_ (1, 0, 0), hv_ (1, 0, 0), R.map_id]
    exact iso.inv_hom_id_app (1, 0, 0)
  have hrel_ab : bijectiveRel Mod8 (ua ≫ F.map hab) (f24 ≫ ub) := rel_of_quot_eq <| by
    change R.map (u_ (0, 0, 0) ≫ F.map hab) = R.map (GHom (0, 0, 0) (1, 0, 0) ≫ u_ (1, 0, 0))
    rw [R.map_comp, R.map_comp, hu_ (0, 0, 0), hu_ (1, 0, 0)]
    exact (iso.inv.naturality hab).symm
  have hrel_bc : bijectiveRel Mod8 (F.map hbc ≫ vc) (vb ≫ g42) := rel_of_quot_eq <| by
    change R.map (F.map hbc ≫ v_ (1, 1, 0)) = R.map (v_ (1, 0, 0) ≫ GHom (1, 0, 0) (1, 1, 0))
    rw [R.map_comp, R.map_comp, hv_ (1, 1, 0), hv_ (1, 0, 0)]
    exact iso.hom.naturality hbc
  have hrel_cd : bijectiveRel Mod8 (F.map hcd ≫ vd) (vc ≫ f24) := rel_of_quot_eq <| by
    change R.map (F.map hcd ≫ v_ (1, 1, 1)) = R.map (v_ (1, 1, 0) ≫ GHom (1, 1, 0) (1, 1, 1))
    rw [R.map_comp, R.map_comp, hv_ (1, 1, 1), hv_ (1, 1, 0)]
    exact iso.hom.naturality hcd
  rcases hrel_b with ⟨Q0, _, hQ0, α0, β0, h0⟩
  rcases hrel_ab with ⟨Q1, _, hQ1, α1, β1, h1⟩
  rcases hrel_bc with ⟨Q2, _, hQ2, α2, β2, h2⟩
  rcases hrel_cd with ⟨Q3, _, hQ3, α3, β3, h3⟩
  let x_a : F.obj (0, 0, 0) := ua (1 : ZMod 2)
  have h2xa : (2 : R8) • x_a = 0 := by rw [← map_smul, z2_mul2_zero, map_zero]
  obtain ⟨y₁, hy₁⟩ := @inj_div_two (F.obj (0, 1, 0)) hI1 (F.map hap1 x_a) (by
    rw [← map_smul, h2xa, map_zero])
  obtain ⟨y₃, hy₃⟩ := @inj_div_two (F.obj (0, 0, 1)) hI3 (F.map hap3 x_a) (by
    rw [← map_smul, h2xa, map_zero])
  have h4p4 : (4 : R8) • (F.map hp1p4 y₁ - F.map hp3p4 y₃) = 0 := by
    rw [smul_sub, ← map_smul, ← map_smul, hy₁, hy₃,
        map_comp_apply, map_comp_apply, cube_hom_eq (hap1 ≫ hp1p4) (hap3 ≫ hp3p4), sub_self]
  obtain ⟨w₄, hw₄⟩ := @inj_div_four (F.obj (0, 1, 1)) hI4 _ h4p4
  have h2z_eq : (2 : R8) • vd (F.map (hp1c ≫ hcd) y₁) =
                (2 : R8) • vd (F.map (hp3p2 ≫ hp2d) y₃) := by
    have hdiff : vd (F.map (hp1c ≫ hcd) y₁) - vd (F.map (hp3p2 ≫ hp2d) y₃) =
                 (2 : R8) • vd (F.map hp4d w₄) := by
      rw [cube_hom_eq (hp1c ≫ hcd) (hp1p4 ≫ hp4d),
          cube_hom_eq (hp3p2 ≫ hp2d) (hp3p4 ≫ hp4d),
          ← map_comp_apply, ← map_comp_apply,
          ← map_sub, ← map_sub, ← hw₄, map_smul, map_smul]
    have hmul : (2 : R8) • (vd (F.map (hp1c ≫ hcd) y₁) - vd (F.map (hp3p2 ≫ hp2d) y₃)) = 0 := by
      rw [hdiff, smul_smul, show (2 : R8) * 2 = 4 by decide, z4_mul4_zero]
    rw [smul_sub] at hmul; exact sub_eq_zero.mp hmul
  obtain ⟨q₁, hq₁⟩ := @inj_div_two Q1 hQ1 (α1 (1 : ZMod 2)) (by
    rw [← map_smul, z2_mul2_zero, map_zero])
  let x_b : F.obj (1, 0, 0) := ub (1 : ZMod 4) + (2 : R8) • β1 q₁
  have h2xb : (2 : R8) • x_b = F.map hab x_a := by
    have hev := congrArg (fun f : Z2 ⟶ F.obj (1, 0, 0) => f (1 : ZMod 2)) h1
    change F.map hab x_a - ub (f24 (1 : ZMod 2)) = β1 (α1 (1 : ZMod 2)) at hev
    rw [f24_one, ← hq₁, map_smul] at hev
    have h2u : (2 : R8) • ub (1 : ZMod 4) = ub (2 : ZMod 4) := by rw [← map_smul]; rfl
    calc (2 : R8) • x_b = (2 : R8) • ub (1 : ZMod 4) + (4 : R8) • β1 q₁ := by
            rw [smul_add, smul_smul]; rfl
      _ = ub (2 : ZMod 4) + (4 : R8) • β1 q₁ := by rw [h2u]
      _ = F.map hab x_a := (eq_add_of_sub_eq' hev).symm
  have h4xb : (4 : R8) • x_b = 0 := by
    rw [smul_add, ← map_smul, z4_mul4_zero, map_zero, zero_add, smul_smul,
        show (4 : R8) * 2 = 0 by decide, zero_smul]
  have hg42_vb_xb : g42 (vb x_b) = (1 : ZMod 2) := by
    obtain ⟨q₀, hq₀⟩ := @inj_div_four Q0 hQ0 (α0 (1 : ZMod 4)) (by
      rw [← map_smul, z4_mul4_zero, map_zero])
    have hev0 := congrArg (fun f : Z4 ⟶ Z4 => f (1 : ZMod 4)) h0
    change vb (ub (1 : ZMod 4)) - (1 : ZMod 4) = β0 (α0 (1 : ZMod 4)) at hev0
    rw [← hq₀, map_smul] at hev0
    have hvb_ub : vb (ub (1 : ZMod 4)) = (1 : ZMod 4) + (2 : R8) • β0 q₀ := eq_add_of_sub_eq' hev0
    simp only [x_b, map_add, map_smul, hvb_ub, z2_mul2_zero, add_zero]
    exact g42_one
  have h2p2 : (2 : R8) • ((2 : R8) • F.map hp3p2 y₃ - F.map hbp2 x_b) = 0 := by
    rw [smul_sub, smul_smul, show (2 : R8) * 2 = 4 by decide, ← map_smul, ← map_smul, hy₃, h2xb,
        map_comp_apply, map_comp_apply, cube_hom_eq (hap3 ≫ hp3p2) (hab ≫ hbp2), sub_self]
  obtain ⟨w₂, hw₂⟩ := @inj_div_two (F.obj (1, 0, 1)) hI2 _ h2p2
  have hbd_eq : vd (F.map (hbc ≫ hcd) x_b) = (2 : R8) • vd (F.map (hp3p2 ≫ hp2d) y₃) := by
    rw [cube_hom_eq (hbc ≫ hcd) (hbp2 ≫ hp2d), ← map_comp_apply, ← map_comp_apply]
    have hdiff : (2 : R8) • vd (F.map hp2d (F.map hp3p2 y₃)) -
                 vd (F.map hp2d (F.map hbp2 x_b)) = 0 := by
      rw [← map_smul, ← map_smul, ← map_sub, ← map_sub, ← hw₂, map_smul, map_smul, z4_mul4_zero]
    exact (sub_eq_zero.mp hdiff).symm
  obtain ⟨q₂, hq₂⟩ := @inj_div_four Q2 hQ2 (α2 x_b) (by rw [← map_smul, h4xb, map_zero])
  have hvc_bc : vc (F.map hbc x_b) = (1 : ZMod 2) := by
    have hev2 := congrArg (fun f : F.obj (1, 0, 0) ⟶ Z2 => f x_b) h2
    change vc (F.map hbc x_b) - g42 (vb x_b) = β2 (α2 x_b) at hev2
    rw [hg42_vb_xb, ← hq₂, map_smul, z2_mul2_zero] at hev2
    exact sub_eq_zero.mp hev2
  have hbd_eq_p1 : vd (F.map (hbc ≫ hcd) x_b) = (2 : R8) • vd (F.map (hp1c ≫ hcd) y₁) :=
    hbd_eq.trans h2z_eq.symm
  have hev3_b := congrArg (fun f : F.obj (1, 1, 0) ⟶ Z4 => f (F.map hbc x_b)) h3
  change vd (F.map hcd (F.map hbc x_b)) - f24 (vc (F.map hbc x_b)) = β3 (α3 (F.map hbc x_b)) at hev3_b
  rw [hvc_bc, f24_one] at hev3_b
  have hlhs : vd (F.map (hbc ≫ hcd) x_b) = (2 : ZMod 4) + β3 (α3 (F.map hbc x_b)) := by
    rw [← map_comp_apply]; exact eq_add_of_sub_eq' hev3_b
  have hev3_p1 := congrArg (fun f : F.obj (1, 1, 0) ⟶ Z4 => f (F.map hp1c y₁)) h3
  change vd (F.map hcd (F.map hp1c y₁)) - f24 (vc (F.map hp1c y₁)) = β3 (α3 (F.map hp1c y₁)) at hev3_p1
  have hrhs : (2 : R8) • vd (F.map (hp1c ≫ hcd) y₁) =
      β3 (α3 ((2 : R8) • F.map hp1c y₁)) := by
    rw [← map_comp_apply, eq_add_of_sub_eq' hev3_p1, smul_add, z4_two_mul_f24, zero_add,
        ← map_smul, ← map_smul]
  have h2c : (2 : R8) • (F.map hbc x_b - (2 : R8) • F.map hp1c y₁) = 0 := by
    rw [smul_sub, smul_smul, show (2 : R8) * 2 = 4 by decide, ← map_smul, ← map_smul, h2xb, hy₁,
        map_comp_apply, map_comp_apply, cube_hom_eq (hab ≫ hbc) (hap1 ≫ hp1c), sub_self]
  obtain ⟨q₃, hq₃⟩ := @inj_div_two Q3 hQ3 (α3 (F.map hbc x_b - (2 : R8) • F.map hp1c y₁)) (by
    rw [← map_smul, h2c, map_zero])
  have hβ3_diff : β3 (α3 (F.map hbc x_b)) - β3 (α3 ((2 : R8) • F.map hp1c y₁)) = 0 := by
    rw [← map_sub, ← map_sub, ← hq₃, map_smul, z4_mul4_zero]
  have hcontra : (2 : ZMod 4) = 0 := by
    have hsub := sub_eq_zero.mpr hbd_eq_p1
    rw [hlhs, hrhs, add_sub_assoc, hβ3_diff, add_zero] at hsub
    exact hsub
  exact (by decide : (2 : ZMod 4) ≠ 0) hcontra

end OMA.P_mo_39431

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39431.main) :=
  OMA.P_mo_39431.disproof_proof
