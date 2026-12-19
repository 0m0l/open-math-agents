import OMAStatements.S_mo_415149

/-!
# Disproof of mo-415149 (Indecomposable objects in iterated functor categories)

Credit: @Andyi955

We disprove `OMA.S_mo_415149.main` by showing that for EVERY discrete valuation ring `O`
and EVERY integer `r >= 2`, the fourth iterated functor category
`C_4 = (IteratedFunCat (O ⧸ (maximalIdeal O ^ r)) 2).Obj` has infinitely many pairwise
non-isomorphic indecomposable objects `F_m` (`m >= 1`).

Mathematical outline (working over any Noetherian commutative ring `R` with element `π` such that
`(π)` is maximal, `π ∉ (π^2)`, and `a * π ∈ (π^2) → a ∈ (π)`, with residue field `k = R / (π)`):
1. In `C_1 = FGMod R`, take `M_1 = R/(π)` and `M_2 = R/(π^2)` with projection `p : M_2 → M_1`
   and multiplication-by-`π` map `i : M_1 → M_2` (`i ≫ p = 0`, `p ≫ i = π • 𝟙 M_2`).
2. In `C_2 = Fun_R(C_1, C_1)`, take the representables `P_1 = Hom(M_1, -)` and `P_2 = Hom(M_2, -)`
   and the pointwise cokernels `S_1 = coker(i* : P_2 → P_1)` and `H = coker(π • 𝟙 P_2 : P_2 → P_2)`,
   with canonical maps `q_S : P_1 → S_1`, `q_H : P_2 → H`, `t_H = p* ≫ q_H : P_1 → H`, and
   `j_H : S_1 → H` satisfying `q_S ≫ j_H = t_H`.
3. In `C_3 = Fun_R(C_2, C_1)`, define `A(G) = ker(G(i)) + im(G(p)) ⊆ G(M_1)` and
   `B(G) = G(M_1) / (ker(G(i)) ∩ im(G(p)))`.
4. In `C_4 = Fun_R(C_3, C_1)`, define the explicit small representables
   `Y_A(X) = {(x_1, x_2) ∈ X(S_1) × X(P_2) | X(j_H)(x_1) = X(q_H)(x_2)}` and
   `Y_B(X) = ker(X(t_H) : X(P_1) → X(H))`, with `u*, v* : Y_B → Y_A` given by
   `u*_X(x) = (X(q_S)(x), 0)` and `v*_X(x) = (0, X(p*)(x))`.
5. For each `m >= 1`, define `F_m(X) = (Fin m → Y_A(X)) / im(Φ_m X)` where
   `(Φ_m X z)_j = u*_X(z_j) + (if j + 1 < m then v*_X(z_{j+1}) else 0)`.
   Using the Yoneda lift `A → X` for every `w ∈ Y_A(X)`, every endomorphism `η` of `F_m`
   is uniquely determined by a matrix `P : Matrix (Fin m) (Fin m) k` commuting with the Jordan
   block `J_m`. Any idempotent commuting with `J_m` is `0` or `1`, so `F_m` is indecomposable.
   Moreover `F_m(A) ≃ₗ[k] (Fin m → k)`, so `F_m ≇ F_{m'}` for `m ≠ m'`.
6. Instantiating at `O = PowerSeries (ZMod 2)` and `r = 2` disproves `OMA.S_mo_415149.main`.
-/

namespace OMA.Mo415149Proof

open CategoryTheory OMA.S_mo_415149

/-- Helper: construct a morphism in `FGMod R` from an `R`-linear map. -/
def fgHom {R : Type} [CommRing R] {M N : FGMod R} (f : M.obj →ₗ[R] N.obj) : M ⟶ N :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

lemma fgHom_comp {R : Type} [CommRing R] {L M N : FGMod R}
    (f : L.obj →ₗ[R] M.obj) (g : M.obj →ₗ[R] N.obj) :
    fgHom f ≫ fgHom g = fgHom (g.comp f) := rfl

lemma fgHom_add {R : Type} [CommRing R] {M N : FGMod R} (f g : M.obj →ₗ[R] N.obj) :
    fgHom (f + g) = fgHom f + fgHom g := rfl

lemma fgHom_smul {R : Type} [CommRing R] {M N : FGMod R} (r : R) (f : M.obj →ₗ[R] N.obj) :
    fgHom (r • f) = r • fgHom f := rfl

lemma finite_of_isNoetherian {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (h : IsNoetherian R M) : Module.Finite R M :=
  ⟨h.noetherian ⊤⟩

/-- Helper: construct an object of `LinearFunCat R C`. -/
abbrev mkLinFun {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C]
    (obj : C → FGMod R)
    (map : ∀ {X Y : C}, (X ⟶ Y) → ((obj X).obj →ₗ[R] (obj Y).obj))
    (map_id : ∀ X, map (𝟙 X) = LinearMap.id)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = (map g).comp (map f))
    (map_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g)
    (map_smul : ∀ {X Y : C} (r : R) (f : X ⟶ Y), map (r • f) = r • map f) :
    LinearFunCat.{v} R C :=
  ⟨{ obj := obj
     map := fun f => fgHom (map f)
     map_id := fun X => by rw [map_id]; rfl
     map_comp := fun f g => by rw [map_comp]; rfl },
   ⟨⟨fun {_ _ f g} => by change fgHom (map (f + g)) = fgHom (map f) + fgHom (map g); rw [map_add]; rfl⟩,
    ⟨fun {_ _} f r => by change fgHom (map (r • f)) = r • fgHom (map f); rw [map_smul]; rfl⟩⟩⟩

/-- Helper: construct a morphism in `LinearFunCat R C`. -/
def mkLinNat {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C]
    {F G : LinearFunCat.{v} R C}
    (app : ∀ X : C, (F.obj.obj X).obj →ₗ[R] (G.obj.obj X).obj)
    (naturality : ∀ {X Y : C} (f : X ⟶ Y),
      (G.obj.map f).hom.hom.comp (app X) = (app Y).comp (F.obj.map f).hom.hom) :
    F ⟶ G :=
  ObjectProperty.homMk
    { app := fun X => fgHom (app X)
      naturality := fun {X Y} f => by
        apply ObjectProperty.hom_ext
        ext x
        exact LinearMap.congr_fun (naturality f).symm x }

lemma nat_map_add {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] (F : LinearFunCat.{v} R C)
    {X Y : C} (f g : X ⟶ Y) :
    (F.obj.map (f + g)).hom.hom = (F.obj.map f).hom.hom + (F.obj.map g).hom.hom := by
  have : F.obj.Additive := F.property.1
  rw [F.obj.map_add]
  rfl

lemma nat_map_smul {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] (F : LinearFunCat.{v} R C)
    {X Y : C} (r : R) (f : X ⟶ Y) :
    (F.obj.map (r • f)).hom.hom = r • (F.obj.map f).hom.hom := by
  have : F.obj.Linear R := F.property.2
  rw [F.obj.map_smul]
  rfl

lemma nat_map_comp {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] (F : LinearFunCat.{v} R C)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (F.obj.map (f ≫ g)).hom.hom = (F.obj.map g).hom.hom.comp (F.obj.map f).hom.hom := by
  rw [F.obj.map_comp]
  rfl

lemma nat_map_id {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] (F : LinearFunCat.{v} R C) (X : C) :
    (F.obj.map (𝟙 X)).hom.hom = LinearMap.id := by
  rw [F.obj.map_id]
  rfl

lemma nat_map_zero {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] (F : LinearFunCat.{v} R C) {X Y : C} :
    (F.obj.map (0 : X ⟶ Y)).hom.hom = 0 := by
  have : F.obj.Additive := F.property.1
  rw [F.obj.map_zero]
  rfl

lemma nat_naturality {R : Type} [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] {F G : LinearFunCat.{v} R C} (α : F ⟶ G)
    {X Y : C} (f : X ⟶ Y) (x : (F.obj.obj X).obj) :
    (G.obj.map f).hom.hom ((α.hom.app X).hom.hom x) =
      (α.hom.app Y).hom.hom ((F.obj.map f).hom.hom x) := by
  have h := α.hom.naturality f
  have h' : ((α.hom.app X) ≫ G.obj.map f).hom.hom x =
      ((F.obj.map f) ≫ α.hom.app Y).hom.hom x := by rw [h]
  exact h'

/-- Any object in a preadditive category whose endomorphism ring has only trivial idempotents
and which is nonzero is indecomposable. -/
lemma isIndecomposable_of_only_trivial_idempotents {C : Type u} [Category.{v} C]
    [Preadditive C] {X : C} (hX : ¬ Limits.IsZero X)
    (hidem : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) :
    IsIndecomposable X := by
  refine ⟨hX, fun Y Z c ⟨iso⟩ ⟨hb⟩ => ?_⟩
  have htot : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt := by
    apply hb.isLimit.hom_ext
    rintro ⟨_ | _⟩
    · change (c.fst ≫ c.inl + c.snd ≫ c.inr) ≫ c.fst = 𝟙 c.pt ≫ c.fst
      simp [Preadditive.add_comp, Category.assoc]
    · change (c.fst ≫ c.inl + c.snd ≫ c.inr) ≫ c.snd = 𝟙 c.pt ≫ c.snd
      simp [Preadditive.add_comp, Category.assoc]
  let e : X ⟶ X := iso.hom ≫ c.fst ≫ c.inl ≫ iso.inv
  have he : e ≫ e = e := by
    dsimp only [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.BinaryBicone.inl_fst_assoc]
  rcases hidem e he with h0 | h1
  · left
    rw [Limits.IsZero.iff_id_eq_zero]
    have hfi : c.fst ≫ c.inl = 0 := by
      have := congrArg (fun f => iso.inv ≫ f ≫ iso.hom) h0
      simpa [e, Category.assoc] using this
    calc 𝟙 Y = c.inl ≫ c.fst := c.inl_fst.symm
      _ = (c.inl ≫ c.fst) ≫ (c.inl ≫ c.fst) := by rw [c.inl_fst, Category.id_comp]
      _ = c.inl ≫ (c.fst ≫ c.inl) ≫ c.fst := by simp only [Category.assoc]
      _ = 0 := by rw [hfi, Limits.zero_comp, Limits.comp_zero]
  · right
    rw [Limits.IsZero.iff_id_eq_zero]
    have hfi : c.fst ≫ c.inl = 𝟙 c.pt := by
      have := congrArg (fun f => iso.inv ≫ f ≫ iso.hom) h1
      simpa [e, Category.assoc] using this
    have hsi : c.snd ≫ c.inr = 0 := by
      have h' := htot
      rw [hfi] at h'
      exact add_left_cancel (h'.trans (add_zero (𝟙 c.pt)).symm)
    calc 𝟙 Z = c.inr ≫ c.snd := c.inr_snd.symm
      _ = (c.inr ≫ c.snd) ≫ (c.inr ≫ c.snd) := by rw [c.inr_snd, Category.id_comp]
      _ = c.inr ≫ (c.snd ≫ c.inr) ≫ c.snd := by simp only [Category.assoc]
      _ = 0 := by rw [hsi, Limits.zero_comp, Limits.comp_zero]

/-- Elementary matrix lemma: over a field `k`, any idempotent matrix `P` commuting with the
standard upper-triangular nilpotent Jordan block `J_m` is `0` or `1`. -/
def jordanBlock (k : Type) [CommRing k] (m : ℕ) : Matrix (Fin m) (Fin m) k :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

lemma mul_jordanBlock_apply {k : Type} [CommRing k] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    (P * jordanBlock k m) i j = if h : 0 < j.val then P i ⟨j.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · simp [jordanBlock, Nat.sub_add_cancel hj]
    · intro l _ hl
      have hne : l.val + 1 ≠ j.val := by
        intro heq
        apply hl
        ext
        dsimp
        omega
      simp [jordanBlock, hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro l _
    have hne : l.val + 1 ≠ j.val := by omega
    simp [jordanBlock, hne]

lemma jordanBlock_mul_apply {k : Type} [CommRing k] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    (jordanBlock k m * P) i j = if h : i.val + 1 < m then P ⟨i.val + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp [jordanBlock]
    · intro l _ hl
      have hne : i.val + 1 ≠ l.val := by
        intro heq
        apply hl
        ext
        dsimp
        omega
      simp [jordanBlock, hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro l _
    have hne : i.val + 1 ≠ l.val := by omega
    simp [jordanBlock, hne]

lemma commute_jordanBlock_lower_zero {k : Type} [CommRing k] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) k) (hcomm : P * jordanBlock k m = jordanBlock k m * P) :
    ∀ (j : ℕ) (hj : j < m) (i : ℕ) (hi : i < m), j < i → P ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
  intro j
  induction j with
  | zero =>
    intro hj i hi hji
    have hi' : i - 1 + 1 < m := by omega
    have h1 := congrFun (congrFun hcomm ⟨i - 1, by omega⟩) ⟨0, hj⟩
    rw [mul_jordanBlock_apply, jordanBlock_mul_apply] at h1
    simp only [lt_irrefl, ↓reduceDIte, hi'] at h1
    have heq : (⟨i - 1 + 1, hi'⟩ : Fin m) = ⟨i, hi⟩ := by ext; dsimp; omega
    rw [heq] at h1
    exact h1.symm
  | succ j ih =>
    intro hj i hi hji
    have h1 := congrFun (congrFun hcomm ⟨i - 1, by omega⟩) ⟨j + 1, hj⟩
    rw [mul_jordanBlock_apply, jordanBlock_mul_apply] at h1
    have hpos : 0 < j + 1 := Nat.succ_pos j
    have hi' : i - 1 + 1 < m := by omega
    simp only [hpos, hi', ↓reduceDIte] at h1
    have heq1 : (⟨i - 1 + 1, hi'⟩ : Fin m) = ⟨i, hi⟩ := by ext; dsimp; omega
    have heq2 : (⟨j + 1 - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ := by ext; simp
    rw [heq1, heq2] at h1
    rw [← h1]
    exact ih (by omega) (i - 1) (by omega) (by omega)

lemma commute_jordanBlock_diag_const {k : Type} [CommRing k] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) k) (hcomm : P * jordanBlock k m = jordanBlock k m * P)
    (hm : 0 < m) :
    ∀ (i : ℕ) (hi : i < m), P ⟨i, hi⟩ ⟨i, hi⟩ = P ⟨0, hm⟩ ⟨0, hm⟩ := by
  intro i
  induction i with
  | zero => intro hi; rfl
  | succ i ih =>
    intro hi
    have h1 := congrFun (congrFun hcomm ⟨i, by omega⟩) ⟨i + 1, hi⟩
    rw [mul_jordanBlock_apply, jordanBlock_mul_apply] at h1
    have hpos : 0 < i + 1 := Nat.succ_pos i
    simp only [hpos, hi, ↓reduceDIte] at h1
    have heq : (⟨i + 1 - 1, by omega⟩ : Fin m) = ⟨i, by omega⟩ := by ext; simp
    rw [heq] at h1
    rw [← h1]
    exact ih (by omega)

lemma upper_triangular_nilpotent_pow {k : Type} [CommRing k] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) k) (hN : ∀ i j : Fin m, j.val ≤ i.val → N i j = 0) :
    ∀ (d : ℕ) (i j : Fin m), j.val < i.val + d → (N ^ d) i j = 0 := by
  intro d
  induction d with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne]
    intro heq
    subst heq
    omega
  | succ d ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + d
    · rw [ih i l hl, zero_mul]
    · have hjl : j.val ≤ l.val := by omega
      rw [hN l j hjl, mul_zero]

lemma idempotent_commute_jordanBlock {k : Type} [Field k] {m : ℕ} (hm : 0 < m)
    (P : Matrix (Fin m) (Fin m) k) (hcomm : P * jordanBlock k m = jordanBlock k m * P)
    (hidem : P * P = P) :
    P = 0 ∨ P = 1 := by
  have hlow := commute_jordanBlock_lower_zero P hcomm
  have hdiag := commute_jordanBlock_diag_const P hcomm hm
  let c : k := P ⟨0, hm⟩ ⟨0, hm⟩
  have hc2 : c * c = c := by
    have h00 := congrFun (congrFun hidem ⟨0, hm⟩) ⟨0, hm⟩
    rw [Matrix.mul_apply] at h00
    rw [Finset.sum_eq_single ⟨0, hm⟩] at h00
    · exact h00
    · intro l _ hl
      have hpos : 0 < l.val := by
        by_contra h0
        apply hl
        ext
        dsimp
        omega
      rw [hlow 0 hm l.val l.isLt hpos, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hc : c = 0 ∨ c = 1 := by
    have hsub : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc2, sub_self]
    rcases mul_eq_zero.mp hsub with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  rcases hc with hc0 | hc1
  · left
    have hN : ∀ i j : Fin m, j.val ≤ i.val → P i j = 0 := by
      intro i j hij
      rcases eq_or_lt_of_le hij with heq | hlt
      · have hij' : i = j := Fin.ext heq.symm
        subst hij'
        rw [hdiag i.val i.isLt]
        exact hc0
      · exact hlow j.val j.isLt i.val i.isLt hlt
    have hpow : P ^ m = 0 := by
      ext i j
      exact upper_triangular_nilpotent_pow P hN m i j (by omega)
    have hidem_pow : ∀ n : ℕ, 0 < n → P ^ n = P := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n => rw [pow_succ, ih (Nat.succ_pos n), hidem]
    rw [← hidem_pow m hm, hpow]
  · right
    let Q : Matrix (Fin m) (Fin m) k := 1 - P
    have hQidem : Q * Q = Q := by
      dsimp only [Q]
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hidem]
      abel
    have hQ : ∀ i j : Fin m, j.val ≤ i.val → Q i j = 0 := by
      intro i j hij
      dsimp only [Q]
      rw [Matrix.sub_apply]
      rcases eq_or_lt_of_le hij with heq | hlt
      · have hij' : i = j := Fin.ext heq.symm
        subst hij'
        rw [Matrix.one_apply_eq, hdiag i.val i.isLt]; exact sub_eq_zero.mpr hc1.symm
      · have hne : i ≠ j := fun h => by subst h; omega
        rw [Matrix.one_apply_ne hne, hlow j.val j.isLt i.val i.isLt hlt, sub_zero]
    have hpow : Q ^ m = 0 := by
      ext i j
      exact upper_triangular_nilpotent_pow Q hQ m i j (by omega)
    have hidem_pow : ∀ n : ℕ, 0 < n → Q ^ n = Q := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n => rw [pow_succ, ih (Nat.succ_pos n), hQidem]
    have hQ0 : Q = 0 := by rw [← hidem_pow m hm, hpow]
    exact (sub_eq_zero.mp hQ0).symm

/-! ### Core construction over any Noetherian commutative ring `R` with uniformizer-like `π` -/

structure GoodRing (R : Type) [CommRing R] [IsNoetherianRing R] where
  π : R
  hmax : (Ideal.span {π}).IsMaximal
  hpi : π ∉ Ideal.span {π ^ 2}
  hker : ∀ a : R, a * π ∈ Ideal.span {π ^ 2} → a ∈ Ideal.span {π}

section Construction

variable {R : Type} [CommRing R] [IsNoetherianRing R] (gr : GoodRing R)

abbrev I1 : Ideal R := Ideal.span {gr.π}
abbrev I2 : Ideal R := Ideal.span {gr.π ^ 2}

abbrev ResField : Type := R ⧸ I1 gr

instance : Ideal.IsMaximal (I1 gr) := gr.hmax

noncomputable instance : Field (ResField gr) := Ideal.Quotient.field (I1 gr)

lemma I2_le_I1 : I2 gr ≤ I1 gr :=
  Ideal.span_singleton_le_span_singleton.mpr ⟨gr.π, sq gr.π⟩

/-- `M_1 = R / (π)` in `C_1 = FGMod R`. -/
abbrev M1 : FGMod R :=
  ⟨ModuleCat.of R (R ⧸ I1 gr),
   Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (I1 gr)).toLinearMap
     Ideal.Quotient.mk_surjective⟩

/-- `M_2 = R / (π^2)` in `C_1 = FGMod R`. -/
abbrev M2 : FGMod R :=
  ⟨ModuleCat.of R (R ⧸ I2 gr),
   Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (I2 gr)).toLinearMap
     Ideal.Quotient.mk_surjective⟩

/-- Projection `p : M_2 → M_1`. -/
def pLin : (R ⧸ I2 gr) →ₗ[R] (R ⧸ I1 gr) :=
  (Ideal.Quotient.factorₐ R (I2_le_I1 gr)).toLinearMap

def pMap : M2 gr ⟶ M1 gr := fgHom (pLin gr)

/-- Multiplication-by-`π` inclusion `i : M_1 → M_2`. -/
def iLin : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I2 gr) :=
  Submodule.liftQ (I1 gr)
    ((Ideal.Quotient.mkₐ R (I2 gr)).toLinearMap.comp (LinearMap.mulLeft R gr.π))
    (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.mem_span_singleton] at hr ⊢
      rcases hr with ⟨a, rfl⟩
      exact ⟨a, by ring⟩)

def iMap : M1 gr ⟶ M2 gr := fgHom (iLin gr)

lemma pLin_mk (r : R) : pLin gr (Ideal.Quotient.mk (I2 gr) r) = Ideal.Quotient.mk (I1 gr) r := rfl

lemma iLin_mk (r : R) :
    iLin gr (Ideal.Quotient.mk (I1 gr) r) = Ideal.Quotient.mk (I2 gr) (gr.π * r) := rfl

lemma pi_smul_M1 (x : R ⧸ I1 gr) : gr.π • x = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I1 gr) (gr.π * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨r, rfl⟩

lemma i_comp_p : iMap gr ≫ pMap gr = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change pLin gr (iLin gr (Ideal.Quotient.mk (I1 gr) r)) = 0
  rw [iLin_mk, pLin_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨r, rfl⟩

lemma p_comp_i : pMap gr ≫ iMap gr = gr.π • 𝟙 (M2 gr) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change iLin gr (pLin gr (Ideal.Quotient.mk (I2 gr) r)) =
    gr.π • Ideal.Quotient.mk (I2 gr) r
  rw [pLin_mk, iLin_mk]
  rfl

lemma iLin_one_ne_zero : iLin gr (1 : R ⧸ I1 gr) ≠ 0 := by
  change iLin gr (Ideal.Quotient.mk (I1 gr) 1) ≠ 0
  rw [iLin_mk, mul_one, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact gr.hpi

lemma hom_M1_M2_factor (f : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I2 gr)) :
    ∃ g : (R ⧸ I2 gr) →ₗ[R] (R ⧸ I2 gr), g.comp (iLin gr) = f := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f (1 : R ⧸ I1 gr))
  have hapi : a * gr.π ∈ I2 gr := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : gr.π • f (1 : R ⧸ I1 gr) = 0 := by
      rw [← f.map_smul, pi_smul_M1, map_zero]
    rw [← ha] at h1
    have h2 : Ideal.Quotient.mk (I2 gr) (a * gr.π) = gr.π • Ideal.Quotient.mk (I2 gr) a := by
      change Ideal.Quotient.mk (I2 gr) (a * gr.π) = Ideal.Quotient.mk (I2 gr) (gr.π * a)
      rw [mul_comm]
    rw [h2, h1]
  have ha1 := gr.hker a hapi
  rw [Ideal.mem_span_singleton] at ha1
  rcases ha1 with ⟨b, rfl⟩
  refine ⟨b • LinearMap.id, ?_⟩
  apply LinearMap.ext; intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmk : Ideal.Quotient.mk (I1 gr) r = r • (1 : R ⧸ I1 gr) := by
    change Ideal.Quotient.mk (I1 gr) r = Ideal.Quotient.mk (I1 gr) (r * 1)
    rw [mul_one]
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, iLin_mk, hmk, f.map_smul,
    ← ha]
  change Ideal.Quotient.mk (I2 gr) (b * (gr.π * r)) =
    Ideal.Quotient.mk (I2 gr) (r * (gr.π * b))
  congr 1
  ring

lemma hom_M1_M2_comp_p (f : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I2 gr)) :
    (pLin gr).comp f = 0 := by
  rcases hom_M1_M2_factor gr f with ⟨g, rfl⟩
  apply LinearMap.ext; intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, iLin_mk]
  have hmk : Ideal.Quotient.mk (I2 gr) (gr.π * r) = gr.π • Ideal.Quotient.mk (I2 gr) r := rfl
  rw [hmk, g.map_smul, (pLin gr).map_smul, pi_smul_M1]
  rfl

lemma hom_M2_M1_eq_smul (f : (R ⧸ I2 gr) →ₗ[R] (R ⧸ I1 gr)) :
    ∃ r : R, f = r • pLin gr := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f (1 : R ⧸ I2 gr))
  refine ⟨r, ?_⟩
  apply LinearMap.ext; intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmk : Ideal.Quotient.mk (I2 gr) s = s • (1 : R ⧸ I2 gr) := by
    change Ideal.Quotient.mk (I2 gr) s = Ideal.Quotient.mk (I2 gr) (s * 1)
    rw [mul_one]
  rw [hmk, f.map_smul, ← hr, LinearMap.smul_apply, (pLin gr).map_smul]
  change Ideal.Quotient.mk (I1 gr) (s * r) = Ideal.Quotient.mk (I1 gr) (r * (s * 1))
  congr 1
  ring

lemma hom_M1_M1_eq_smul (f : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) :
    ∃ r : R, f = r • LinearMap.id := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f (1 : R ⧸ I1 gr))
  refine ⟨r, ?_⟩
  apply LinearMap.ext; intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmk : Ideal.Quotient.mk (I1 gr) s = s • (1 : R ⧸ I1 gr) := by
    change Ideal.Quotient.mk (I1 gr) s = Ideal.Quotient.mk (I1 gr) (s * 1)
    rw [mul_one]
  rw [hmk, f.map_smul, ← hr, LinearMap.smul_apply, LinearMap.id_apply]
  change Ideal.Quotient.mk (I1 gr) (s * r) = Ideal.Quotient.mk (I1 gr) (r * (s * 1))
  congr 1
  ring

/-! ### Objects and morphisms in `C_2 = IteratedFunCat R 0` -/

abbrev C2 (R : Type) [CommRing R] := LinearFunCat.{0} R (FGMod R)
abbrev C3 (R : Type) [CommRing R] := LinearFunCat.{1} R (C2 R)
abbrev C4 (R : Type) [CommRing R] := LinearFunCat.{1} R (C3 R)

lemma finite_hom_M1 (N : FGMod R) : Module.Finite R ((R ⧸ I1 gr) →ₗ[R] N.obj) := by
  have : Module.Finite R N.obj := N.property
  have : IsNoetherian R N.obj := isNoetherian_of_isNoetherianRing_of_finite R N.obj
  let ev : ((R ⧸ I1 gr) →ₗ[R] N.obj) →ₗ[R] N.obj :=
    { toFun := fun f => f (1 : R ⧸ I1 gr)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro f g hfg
    apply LinearMap.ext; intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmk : Ideal.Quotient.mk (I1 gr) r = r • (1 : R ⧸ I1 gr) := by
      change Ideal.Quotient.mk (I1 gr) r = Ideal.Quotient.mk (I1 gr) (r * 1)
      rw [mul_one]
    rw [hmk, f.map_smul, g.map_smul]
    exact congrArg (r • ·) hfg
  exact finite_of_isNoetherian (isNoetherian_of_injective ev hinj)

lemma finite_hom_M2 (N : FGMod R) : Module.Finite R ((R ⧸ I2 gr) →ₗ[R] N.obj) := by
  have : Module.Finite R N.obj := N.property
  have : IsNoetherian R N.obj := isNoetherian_of_isNoetherianRing_of_finite R N.obj
  let ev : ((R ⧸ I2 gr) →ₗ[R] N.obj) →ₗ[R] N.obj :=
    { toFun := fun f => f (1 : R ⧸ I2 gr)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro f g hfg
    apply LinearMap.ext; intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmk : Ideal.Quotient.mk (I2 gr) r = r • (1 : R ⧸ I2 gr) := by
      change Ideal.Quotient.mk (I2 gr) r = Ideal.Quotient.mk (I2 gr) (r * 1)
      rw [mul_one]
    rw [hmk, f.map_smul, g.map_smul]
    exact congrArg (r • ·) hfg
  exact finite_of_isNoetherian (isNoetherian_of_injective ev hinj)

/-- `P_1 = Hom_R(M_1, -)` in `C_2`. -/
abbrev P1Obj (N : FGMod R) : FGMod R :=
  ⟨ModuleCat.of R ((R ⧸ I1 gr) →ₗ[R] N.obj), finite_hom_M1 gr N⟩

abbrev P1 : C2 R :=
  mkLinFun (P1Obj gr)
    (fun {N N'} f => LinearMap.llcomp R (R ⧸ I1 gr) N.obj N'.obj f.hom.hom)
    (fun _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)

/-- `P_2 = Hom_R(M_2, -)` in `C_2`. -/
abbrev P2Obj (N : FGMod R) : FGMod R :=
  ⟨ModuleCat.of R ((R ⧸ I2 gr) →ₗ[R] N.obj), finite_hom_M2 gr N⟩

abbrev P2 : C2 R :=
  mkLinFun (P2Obj gr)
    (fun {N N'} f => LinearMap.llcomp R (R ⧸ I2 gr) N.obj N'.obj f.hom.hom)
    (fun _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)

/-- `i* : P_2 → P_1` (precomposition with `i`). -/
def iStarApp (N : FGMod R) : ((R ⧸ I2 gr) →ₗ[R] N.obj) →ₗ[R] ((R ⧸ I1 gr) →ₗ[R] N.obj) :=
  LinearMap.lcomp R N.obj (iLin gr)

def iStar : P2 gr ⟶ P1 gr :=
  mkLinNat (iStarApp gr) (fun _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)

/-- `p* : P_1 → P_2` (precomposition with `p`). -/
def pStarApp (N : FGMod R) : ((R ⧸ I1 gr) →ₗ[R] N.obj) →ₗ[R] ((R ⧸ I2 gr) →ₗ[R] N.obj) :=
  LinearMap.lcomp R N.obj (pLin gr)

def pStar : P1 gr ⟶ P2 gr :=
  mkLinNat (pStarApp gr) (fun _ => by apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl)

/-- `S_1 = coker(i* : P_2 → P_1)` in `C_2`. -/
abbrev S1Obj (N : FGMod R) : FGMod R :=
  ⟨ModuleCat.of R (((R ⧸ I1 gr) →ₗ[R] N.obj) ⧸ LinearMap.range (iStarApp gr N)),
   have : Module.Finite R ((R ⧸ I1 gr) →ₗ[R] N.obj) := finite_hom_M1 gr N
   Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)⟩

def S1Map {N N' : FGMod R} (f : N ⟶ N') : (S1Obj gr N).obj →ₗ[R] (S1Obj gr N').obj :=
  Submodule.mapQ (LinearMap.range (iStarApp gr N)) (LinearMap.range (iStarApp gr N'))
    (LinearMap.llcomp R (R ⧸ I1 gr) N.obj N'.obj f.hom.hom)
    (by
      rintro _ ⟨g, rfl⟩
      exact ⟨f.hom.hom.comp g, by apply LinearMap.ext; intro x; rfl⟩)

abbrev S1 : C2 R :=
  mkLinFun (S1Obj gr) (S1Map gr)
    (fun _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)

/-- Quotient map `q_S : P_1 → S_1`. -/
def qS : P1 gr ⟶ S1 gr :=
  mkLinNat (fun N => Submodule.mkQ (LinearMap.range (iStarApp gr N)))
    (fun _ => by apply LinearMap.ext; intro g; rfl)

/-- `H = coker(π • 𝟙 P_2 : P_2 → P_2)` in `C_2`. -/
abbrev HSub (N : FGMod R) : Submodule R ((R ⧸ I2 gr) →ₗ[R] N.obj) :=
  LinearMap.range
    (gr.π • (LinearMap.id : ((R ⧸ I2 gr) →ₗ[R] N.obj) →ₗ[R] ((R ⧸ I2 gr) →ₗ[R] N.obj)))

abbrev HObj (N : FGMod R) : FGMod R :=
  ⟨ModuleCat.of R (((R ⧸ I2 gr) →ₗ[R] N.obj) ⧸ HSub gr N),
   have : Module.Finite R ((R ⧸ I2 gr) →ₗ[R] N.obj) := finite_hom_M2 gr N
   Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)⟩

def HMap {N N' : FGMod R} (f : N ⟶ N') : (HObj gr N).obj →ₗ[R] (HObj gr N').obj :=
  Submodule.mapQ (HSub gr N) (HSub gr N')
    (LinearMap.llcomp R (R ⧸ I2 gr) N.obj N'.obj f.hom.hom)
    (by
      rintro _ ⟨g, rfl⟩
      exact ⟨f.hom.hom.comp g, by apply LinearMap.ext; intro x; simp [LinearMap.llcomp]⟩)

abbrev H : C2 R :=
  mkLinFun (HObj gr) (HMap gr)
    (fun _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)

/-- Quotient map `q_H : P_2 → H`. -/
def qH : P2 gr ⟶ H gr :=
  mkLinNat (fun N => Submodule.mkQ (HSub gr N))
    (fun _ => by apply LinearMap.ext; intro g; rfl)

/-- `t_H = p* ≫ q_H : P_1 → H`. -/
def tH : P1 gr ⟶ H gr := pStar gr ≫ qH gr

/-- `j_H : S_1 → H` induced by `t_H`. -/
def jHApp (N : FGMod R) : (S1Obj gr N).obj →ₗ[R] (HObj gr N).obj :=
  Submodule.liftQ (LinearMap.range (iStarApp gr N))
    ((Submodule.mkQ (HSub gr N)).comp (pStarApp gr N))
    (by
      rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨g, ?_⟩
      apply LinearMap.ext; intro x
      have hp := congrArg (fun h => h.hom.hom x) (p_comp_i gr)
      change (gr.π • g) x = g (iLin gr (pLin gr x))
      rw [LinearMap.smul_apply, ← g.map_smul]
      exact congrArg g hp.symm)

def jH : S1 gr ⟶ H gr :=
  mkLinNat (jHApp gr) (fun _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro g; rfl)

lemma qS_comp_jH : qS gr ≫ jH gr = tH gr := by
  apply ObjectProperty.hom_ext
  ext N g
  rfl

/-! ### Yoneda morphisms in `C_2` -/

def yonedaP1 (G : C2 R) (x : (G.obj.obj (M1 gr)).obj) : P1 gr ⟶ G :=
  mkLinNat
    (fun N =>
      { toFun := fun (f : (R ⧸ I1 gr) →ₗ[R] N.obj) => (G.obj.map (fgHom f)).hom.hom x
        map_add' := fun (f₁ f₂ : (R ⧸ I1 gr) →ₗ[R] N.obj) => by
          change (G.obj.map (fgHom (f₁ + f₂))).hom.hom x = _
          rw [fgHom_add, nat_map_add]
          rfl
        map_smul' := fun r (f : (R ⧸ I1 gr) →ₗ[R] N.obj) => by
          change (G.obj.map (fgHom (r • f))).hom.hom x = _
          rw [fgHom_smul, nat_map_smul]
          rfl })
    (fun {N N'} g => by
      apply LinearMap.ext
      intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
      change (G.obj.map g).hom.hom ((G.obj.map (fgHom f)).hom.hom x) =
        (G.obj.map (fgHom (g.hom.hom.comp f))).hom.hom x
      rw [← fgHom_comp, nat_map_comp]
      rfl)

def yonedaP2 (G : C2 R) (z : (G.obj.obj (M2 gr)).obj) : P2 gr ⟶ G :=
  mkLinNat
    (fun N =>
      { toFun := fun (f : (R ⧸ I2 gr) →ₗ[R] N.obj) => (G.obj.map (fgHom f)).hom.hom z
        map_add' := fun (f₁ f₂ : (R ⧸ I2 gr) →ₗ[R] N.obj) => by
          change (G.obj.map (fgHom (f₁ + f₂))).hom.hom z = _
          rw [fgHom_add, nat_map_add]
          rfl
        map_smul' := fun r (f : (R ⧸ I2 gr) →ₗ[R] N.obj) => by
          change (G.obj.map (fgHom (r • f))).hom.hom z = _
          rw [fgHom_smul, nat_map_smul]
          rfl })
    (fun {N N'} g => by
      apply LinearMap.ext
      intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
      change (G.obj.map g).hom.hom ((G.obj.map (fgHom f)).hom.hom z) =
        (G.obj.map (fgHom (g.hom.hom.comp f))).hom.hom z
      rw [← fgHom_comp, nat_map_comp]
      rfl)

def yonedaS1 (G : C2 R) (k : (G.obj.obj (M1 gr)).obj)
    (hk : (G.obj.map (iMap gr)).hom.hom k = 0) : S1 gr ⟶ G :=
  mkLinNat
    (fun N =>
      Submodule.liftQ (LinearMap.range (iStarApp gr N))
        ((yonedaP1 gr G k).hom.app N).hom.hom
        (by
          rintro _ ⟨g, rfl⟩
          rw [LinearMap.mem_ker]
          have hc : fgHom (M := M1 gr) (N := N) (g.comp (iLin gr)) = iMap gr ≫ fgHom (M := M2 gr) (N := N) g := rfl
          change (G.obj.map (fgHom (M := M1 gr) (N := N) (g.comp (iLin gr)))).hom.hom k = 0
          rw [hc, nat_map_comp, LinearMap.comp_apply, hk, map_zero]))
    (fun {N N'} g => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
      exact nat_naturality (yonedaP1 gr G k) g f)

def yonedaH (G : C2 R) (z : (G.obj.obj (M2 gr)).obj)
    (hz : gr.π • z = 0) : H gr ⟶ G :=
  mkLinNat
    (fun N =>
      Submodule.liftQ (HSub gr N)
        ((yonedaP2 gr G z).hom.app N).hom.hom
        (by
          rintro _ ⟨g, rfl⟩
          rw [LinearMap.mem_ker]
          change (G.obj.map (fgHom (gr.π • g))).hom.hom z = 0
          rw [fgHom_smul, nat_map_smul, LinearMap.smul_apply, ← LinearMap.map_smul, hz, map_zero]))
    (fun {N N'} g => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
      exact nat_naturality (yonedaP2 gr G z) g f)

lemma qS_comp_yonedaS1 (G : C2 R) (k : (G.obj.obj (M1 gr)).obj)
    (hk : (G.obj.map (iMap gr)).hom.hom k = 0) :
    qS gr ≫ yonedaS1 gr G k hk = yonedaP1 gr G k := by
  apply ObjectProperty.hom_ext
  ext N f
  rfl

lemma qH_comp_yonedaH (G : C2 R) (z : (G.obj.obj (M2 gr)).obj)
    (hz : gr.π • z = 0) :
    qH gr ≫ yonedaH gr G z hz = yonedaP2 gr G z := by
  apply ObjectProperty.hom_ext
  ext N f
  rfl

lemma pStar_comp_yonedaP2 (G : C2 R) (z : (G.obj.obj (M2 gr)).obj) :
    pStar gr ≫ yonedaP2 gr G z = yonedaP1 gr G ((G.obj.map (pMap gr)).hom.hom z) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext N
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
  have hc : fgHom (M := M2 gr) (N := N) (f.comp (pLin gr)) = pMap gr ≫ fgHom (M := M1 gr) (N := N) f := rfl
  change (G.obj.map (fgHom (M := M2 gr) (N := N) (f.comp (pLin gr)))).hom.hom z =
    (G.obj.map (fgHom (M := M1 gr) (N := N) f)).hom.hom ((G.obj.map (pMap gr)).hom.hom z)
  rw [hc, nat_map_comp]
  rfl

lemma jH_comp_yonedaH (G : C2 R) (z : (G.obj.obj (M2 gr)).obj)
    (hz : gr.π • z = 0) (hk : (G.obj.map (iMap gr)).hom.hom ((G.obj.map (pMap gr)).hom.hom z) = 0) :
    jH gr ≫ yonedaH gr G z hz = yonedaS1 gr G ((G.obj.map (pMap gr)).hom.hom z) hk := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext N
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
  change ((qS gr ≫ jH gr ≫ yonedaH gr G z hz).hom.app N).hom.hom f =
    ((qS gr ≫ yonedaS1 gr G ((G.obj.map (pMap gr)).hom.hom z) hk).hom.app N).hom.hom f
  rw [← Category.assoc, qS_comp_jH, tH, Category.assoc, qH_comp_yonedaH,
    pStar_comp_yonedaP2, qS_comp_yonedaS1]

lemma yonedaS1_comp {G G' : C2 R} (τ : G ⟶ G') (k : (G.obj.obj (M1 gr)).obj)
    (hk : (G.obj.map (iMap gr)).hom.hom k = 0)
    (hk' : (G'.obj.map (iMap gr)).hom.hom ((τ.hom.app (M1 gr)).hom.hom k) = 0) :
    yonedaS1 gr G k hk ≫ τ = yonedaS1 gr G' ((τ.hom.app (M1 gr)).hom.hom k) hk' := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext N
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
  change (τ.hom.app N).hom.hom ((G.obj.map (fgHom f)).hom.hom k) =
    (G'.obj.map (fgHom f)).hom.hom ((τ.hom.app (M1 gr)).hom.hom k)
  exact (nat_naturality τ (fgHom f) k).symm

lemma yonedaP2_comp {G G' : C2 R} (τ : G ⟶ G') (z : (G.obj.obj (M2 gr)).obj) :
    yonedaP2 gr G z ≫ τ = yonedaP2 gr G' ((τ.hom.app (M2 gr)).hom.hom z) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext N
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
  change (τ.hom.app N).hom.hom ((G.obj.map (fgHom f)).hom.hom z) =
    (G'.obj.map (fgHom f)).hom.hom ((τ.hom.app (M2 gr)).hom.hom z)
  exact (nat_naturality τ (fgHom f) z).symm

lemma yonedaS1_neg (G : C2 R) (k : (G.obj.obj (M1 gr)).obj)
    (hk : (G.obj.map (iMap gr)).hom.hom k = 0)
    (hkn : (G.obj.map (iMap gr)).hom.hom (-k) = 0) :
    yonedaS1 gr G (-k) hkn = -yonedaS1 gr G k hk := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext N
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
  change (G.obj.map (fgHom f)).hom.hom (-k) = -((G.obj.map (fgHom f)).hom.hom k)
  exact map_neg _ k

lemma yonedaP2_self :
    yonedaP2 gr (P2 gr) (LinearMap.id : (R ⧸ I2 gr) →ₗ[R] (R ⧸ I2 gr)) = 𝟙 (P2 gr) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext; funext N
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
  rfl

/-- Canonical generator `g_1 = q_S(id_{M_1}) ∈ S_1(M_1)`. -/
def g1 : (S1Obj gr (M1 gr)).obj :=
  Submodule.Quotient.mk (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr))

lemma S1_map_iMap_zero : ((S1 gr).obj.map (iMap gr)).hom.hom = 0 := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro (f : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr))
  change Submodule.Quotient.mk ((iLin gr).comp f) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact hom_M1_M2_factor gr ((iLin gr).comp f)

lemma g1_mem_ker : ((S1 gr).obj.map (iMap gr)).hom.hom (g1 gr) = 0 := by
  rw [S1_map_iMap_zero]
  rfl

lemma yonedaS1_self : yonedaS1 gr (S1 gr) (g1 gr) (g1_mem_ker gr) = 𝟙 (S1 gr) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext N
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
  change Submodule.Quotient.mk (f.comp LinearMap.id) = Submodule.Quotient.mk f
  rw [LinearMap.comp_id]

/-! ### Objects `A` and `B` in `C_3 = IteratedFunCat R 1` -/

abbrev KSub (G : C2 R) : Submodule R (G.obj.obj (M1 gr)).obj :=
  LinearMap.ker (G.obj.map (iMap gr)).hom.hom

abbrev ISub (G : C2 R) : Submodule R (G.obj.obj (M1 gr)).obj :=
  LinearMap.range (G.obj.map (pMap gr)).hom.hom

/-- `A(G) = K(G) + I(G) ⊆ G(M_1)` in `C_3`. -/
abbrev AObj (G : C2 R) : FGMod R :=
  ⟨ModuleCat.of R (KSub gr G ⊔ ISub gr G : Submodule R (G.obj.obj (M1 gr)).obj),
   have : Module.Finite R (G.obj.obj (M1 gr)).obj := (G.obj.obj (M1 gr)).property
   have : IsNoetherian R (G.obj.obj (M1 gr)).obj :=
     isNoetherian_of_isNoetherianRing_of_finite R (G.obj.obj (M1 gr)).obj
   finite_of_isNoetherian (isNoetherian_of_injective (Submodule.subtype _) Subtype.val_injective)⟩

def AMap {G G' : C2 R} (τ : G ⟶ G') : (AObj gr G).obj →ₗ[R] (AObj gr G').obj :=
  LinearMap.restrict ((τ.hom.app (M1 gr)).hom.hom) (by
    intro x hx
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨k, hk, y, hy, rfl⟩
    refine ⟨(τ.hom.app (M1 gr)).hom.hom k, ?_, (τ.hom.app (M1 gr)).hom.hom y, ?_,
      (map_add _ _ _).symm⟩
    · rw [LinearMap.mem_ker] at hk ⊢
      rw [nat_naturality τ (iMap gr) k, hk, map_zero]
    · rcases hy with ⟨z, rfl⟩
      exact ⟨(τ.hom.app (M2 gr)).hom.hom z, nat_naturality τ (pMap gr) z⟩)

abbrev A : C3 R :=
  mkLinFun (AObj gr) (AMap gr)
    (fun _ => by apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply LinearMap.ext; intro x; rfl)

/-- `B(G) = G(M_1) / (K(G) ∩ I(G))` in `C_3`. -/
abbrev BObj (G : C2 R) : FGMod R :=
  ⟨ModuleCat.of R ((G.obj.obj (M1 gr)).obj ⧸ (KSub gr G ⊓ ISub gr G)),
   have : Module.Finite R (G.obj.obj (M1 gr)).obj := (G.obj.obj (M1 gr)).property
   Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)⟩

def BMap {G G' : C2 R} (τ : G ⟶ G') : (BObj gr G).obj →ₗ[R] (BObj gr G').obj :=
  Submodule.mapQ (KSub gr G ⊓ ISub gr G) (KSub gr G' ⊓ ISub gr G')
    ((τ.hom.app (M1 gr)).hom.hom)
    (by
      intro x ⟨hk, hy⟩
      refine ⟨?_, ?_⟩
      · change (G.obj.map (iMap gr)).hom.hom x = 0 at hk
        change (G'.obj.map (iMap gr)).hom.hom ((τ.hom.app (M1 gr)).hom.hom x) = 0
        rw [nat_naturality τ (iMap gr) x, hk, map_zero]
      · rcases hy with ⟨z, rfl⟩
        exact ⟨(τ.hom.app (M2 gr)).hom.hom z, nat_naturality τ (pMap gr) z⟩)

abbrev B : C3 R :=
  mkLinFun (BObj gr) (BMap gr)
    (fun _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro x; rfl)
    (fun _ _ => by apply Submodule.linearMap_qext; apply LinearMap.ext; intro x; rfl)

/-! ### Explicit evaluations of `KSub` and `ISub` on `P_1, P_2, S_1, H` -/

lemma KSub_P1 : KSub gr (P1 gr) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro (f : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) hf
  rw [LinearMap.mem_ker] at hf
  rcases hom_M1_M1_eq_smul gr f with ⟨r, rfl⟩
  have h1 : (iLin gr).comp (r • LinearMap.id) (1 : R ⧸ I1 gr) = 0 :=
    LinearMap.congr_fun hf 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at h1
  have hrpi : r * gr.π ∈ I2 gr := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change r • iLin gr (Ideal.Quotient.mk (I1 gr) 1) = 0 at h1
    rw [iLin_mk, mul_one] at h1
    exact h1
  have hr1 : r ∈ I1 gr := gr.hker r hrpi
  apply LinearMap.ext; intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I1 gr) (r * s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right s (I1 gr) hr1

lemma ISub_P1 : ISub gr (P1 gr) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨f, rfl⟩
  exact hom_M1_M2_comp_p gr f

lemma AObj_P1_eq_zero (x : (AObj gr (P1 gr)).obj) : x = 0 := by
  apply Subtype.ext
  rcases x with ⟨y, hy⟩
  rw [KSub_P1, ISub_P1, sup_bot_eq, Submodule.mem_bot] at hy
  exact hy

lemma KSub_P2 : KSub gr (P2 gr) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro (f : (R ⧸ I2 gr) →ₗ[R] (R ⧸ I1 gr)) hf
  rw [LinearMap.mem_ker] at hf
  rcases hom_M2_M1_eq_smul gr f with ⟨r, rfl⟩
  have h1 : (iLin gr).comp (r • pLin gr) (1 : R ⧸ I2 gr) = 0 :=
    LinearMap.congr_fun hf 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at h1
  have hrpi : r * gr.π ∈ I2 gr := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change r • iLin gr (pLin gr (Ideal.Quotient.mk (I2 gr) 1)) = 0 at h1
    rw [pLin_mk, iLin_mk, mul_one] at h1
    exact h1
  have hr1 : r ∈ I1 gr := gr.hker r hrpi
  apply LinearMap.ext; intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I1 gr) (r * s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right s (I1 gr) hr1

lemma ISub_P2 : ISub gr (P2 gr) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro (f : (R ⧸ I2 gr) →ₗ[R] (R ⧸ I1 gr))
  rcases hom_M2_M1_eq_smul gr f with ⟨r, rfl⟩
  refine ⟨r • LinearMap.id, ?_⟩
  apply LinearMap.ext; intro x
  change pLin gr (r • x) = r • pLin gr x
  exact map_smul (pLin gr) r x

lemma KSub_S1 : KSub gr (S1 gr) = ⊤ := by
  show LinearMap.ker ((S1 gr).obj.map (iMap gr)).hom.hom = ⊤
  rw [S1_map_iMap_zero, LinearMap.ker_zero]

lemma ISub_S1 : ISub gr (S1 gr) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨z, rfl⟩
  induction z using Submodule.Quotient.induction_on with
  | _ f =>
    change Submodule.Quotient.mk ((pLin gr).comp f) = 0
    rw [hom_M1_M2_comp_p gr f]
    rfl

lemma KSub_H : KSub gr (H gr) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    rw [LinearMap.mem_ker]
    rcases hom_M2_M1_eq_smul gr f with ⟨r, rfl⟩
    change Submodule.Quotient.mk ((iLin gr).comp (r • pLin gr)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨r • LinearMap.id, ?_⟩
    apply LinearMap.ext; intro x
    have hp := congrArg (fun h => h.hom.hom x) (p_comp_i gr)
    change gr.π • (r • x) = iLin gr (r • pLin gr x)
    rw [map_smul, smul_comm]
    exact congrArg (r • ·) hp.symm

lemma ISub_H : ISub gr (H gr) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    rcases hom_M2_M1_eq_smul gr f with ⟨r, rfl⟩
    refine ⟨Submodule.Quotient.mk (r • LinearMap.id), ?_⟩
    change Submodule.Quotient.mk ((pLin gr).comp (r • LinearMap.id)) =
      Submodule.Quotient.mk (r • pLin gr)
    congr 1
    apply LinearMap.ext; intro x
    simp

lemma BObj_H_eq_zero (x : (BObj gr (H gr)).obj) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rw [Submodule.Quotient.mk_eq_zero, KSub_H, ISub_H, inf_top_eq]
    trivial

/-! ### Objects `Y_A`, `Y_B`, `u*`, `v*`, and `F_m` in `C_4 = IteratedFunCat R 2` -/

abbrev YASub (X : C3 R) : Submodule R ((X.obj.obj (S1 gr)).obj × (X.obj.obj (P2 gr)).obj) :=
  LinearMap.ker
    (((X.obj.map (jH gr)).hom.hom.comp (LinearMap.fst R _ _)) -
     ((X.obj.map (qH gr)).hom.hom.comp (LinearMap.snd R _ _)))

lemma mem_YASub {X : C3 R} (w : (X.obj.obj (S1 gr)).obj × (X.obj.obj (P2 gr)).obj) :
    w ∈ YASub gr X ↔ (X.obj.map (jH gr)).hom.hom w.1 = (X.obj.map (qH gr)).hom.hom w.2 := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]

abbrev YAObj (X : C3 R) : FGMod R :=
  ⟨ModuleCat.of R (YASub gr X),
   have : Module.Finite R (X.obj.obj (S1 gr)).obj := (X.obj.obj (S1 gr)).property
   have : Module.Finite R (X.obj.obj (P2 gr)).obj := (X.obj.obj (P2 gr)).property
   have : Module.Finite R ((X.obj.obj (S1 gr)).obj × (X.obj.obj (P2 gr)).obj) := inferInstance
   have : IsNoetherian R ((X.obj.obj (S1 gr)).obj × (X.obj.obj (P2 gr)).obj) :=
     isNoetherian_of_isNoetherianRing_of_finite R _
   finite_of_isNoetherian (isNoetherian_of_injective (Submodule.subtype _) Subtype.val_injective)⟩

def YAMap {X X' : C3 R} (φ : X ⟶ X') : (YAObj gr X).obj →ₗ[R] (YAObj gr X').obj :=
  LinearMap.restrict (LinearMap.prodMap ((φ.hom.app (S1 gr)).hom.hom) ((φ.hom.app (P2 gr)).hom.hom))
    (by
      intro w hw
      rw [mem_YASub] at hw ⊢
      dsimp only [LinearMap.prodMap_apply]
      rw [nat_naturality φ (jH gr) w.1, nat_naturality φ (qH gr) w.2, hw])

abbrev YBSub (X : C3 R) : Submodule R (X.obj.obj (P1 gr)).obj :=
  LinearMap.ker (X.obj.map (tH gr)).hom.hom

abbrev YBObj (X : C3 R) : FGMod R :=
  ⟨ModuleCat.of R (YBSub gr X),
   have : Module.Finite R (X.obj.obj (P1 gr)).obj := (X.obj.obj (P1 gr)).property
   have : IsNoetherian R (X.obj.obj (P1 gr)).obj :=
     isNoetherian_of_isNoetherianRing_of_finite R _
   finite_of_isNoetherian (isNoetherian_of_injective (Submodule.subtype _) Subtype.val_injective)⟩

def YBMap {X X' : C3 R} (φ : X ⟶ X') : (YBObj gr X).obj →ₗ[R] (YBObj gr X').obj :=
  LinearMap.restrict ((φ.hom.app (P1 gr)).hom.hom) (by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [nat_naturality φ (tH gr) x, hx, map_zero])

def uStarApp (X : C3 R) : (YBObj gr X).obj →ₗ[R] (YAObj gr X).obj :=
  LinearMap.codRestrict (YASub gr X)
    (LinearMap.prod ((X.obj.map (qS gr)).hom.hom.comp (YBSub gr X).subtype) 0)
    (by
      intro x
      rw [mem_YASub]
      change (X.obj.map (jH gr)).hom.hom ((X.obj.map (qS gr)).hom.hom x.val) =
        (X.obj.map (qH gr)).hom.hom 0
      rw [map_zero, ← LinearMap.comp_apply, ← nat_map_comp, qS_comp_jH]
      exact x.property)

def vStarApp (X : C3 R) : (YBObj gr X).obj →ₗ[R] (YAObj gr X).obj :=
  LinearMap.codRestrict (YASub gr X)
    (LinearMap.prod 0 ((X.obj.map (pStar gr)).hom.hom.comp (YBSub gr X).subtype))
    (by
      intro x
      rw [mem_YASub]
      change (X.obj.map (jH gr)).hom.hom 0 =
        (X.obj.map (qH gr)).hom.hom ((X.obj.map (pStar gr)).hom.hom x.val)
      rw [map_zero]
      rw [← LinearMap.comp_apply, ← nat_map_comp]
      change 0 = (X.obj.map (tH gr)).hom.hom x.val
      exact x.property.symm)

lemma uStar_natural {X X' : C3 R} (φ : X ⟶ X') (x : (YBObj gr X).obj) :
    YAMap gr φ (uStarApp gr X x) = uStarApp gr X' (YBMap gr φ x) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (nat_naturality φ (qS gr) x.val).symm
  · simp [YAMap, uStarApp]

lemma vStar_natural {X X' : C3 R} (φ : X ⟶ X') (x : (YBObj gr X).obj) :
    YAMap gr φ (vStarApp gr X x) = vStarApp gr X' (YBMap gr φ x) := by
  apply Subtype.ext
  apply Prod.ext
  · simp [YAMap, vStarApp]
  · exact (nat_naturality φ (pStar gr) x.val).symm

/-- The Kronecker map `Φ_m X : (Fin m → Y_B(X)) →ₗ[R] (Fin m → Y_A(X))`. -/
def PhiMap (m : ℕ) (X : C3 R) : (Fin m → (YBObj gr X).obj) →ₗ[R] (Fin m → (YAObj gr X).obj) :=
  LinearMap.pi fun i =>
    (uStarApp gr X).comp (LinearMap.proj i) +
      if h : i.val + 1 < m then (vStarApp gr X).comp (LinearMap.proj ⟨i.val + 1, h⟩) else 0

lemma PhiMap_natural (m : ℕ) {X X' : C3 R} (φ : X ⟶ X') (z : Fin m → (YBObj gr X).obj) :
    (fun i => YAMap gr φ (PhiMap gr m X z i)) = PhiMap gr m X' (fun i => YBMap gr φ (z i)) := by
  funext i
  simp only [PhiMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_add]
  rw [uStar_natural]
  split_ifs with h
  · exact congrArg (_ + ·) (vStar_natural gr φ (z ⟨i.val + 1, h⟩))
  · simp

/-- The functor `F_m` in `C_4`: `F_m(X) = (Fin m → Y_A(X)) / range(Φ_m X)`. -/
abbrev FmObj (m : ℕ) (X : C3 R) : FGMod R :=
  ⟨ModuleCat.of R ((Fin m → (YAObj gr X).obj) ⧸ LinearMap.range (PhiMap gr m X)),
   have : Module.Finite R (YAObj gr X).obj := (YAObj gr X).property
   have : Module.Finite R (Fin m → (YAObj gr X).obj) := inferInstance
   Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)⟩

def FmMap (m : ℕ) {X X' : C3 R} (φ : X ⟶ X') : (FmObj gr m X).obj →ₗ[R] (FmObj gr m X').obj :=
  Submodule.mapQ (LinearMap.range (PhiMap gr m X)) (LinearMap.range (PhiMap gr m X'))
    (LinearMap.pi fun i => (YAMap gr φ).comp (LinearMap.proj i))
    (by
      rintro _ ⟨z, rfl⟩
      exact ⟨fun i => YBMap gr φ (z i), (PhiMap_natural gr m φ z).symm⟩)

abbrev Fm (m : ℕ) : C4 R :=
  mkLinFun (FmObj gr m) (FmMap gr m)
    (fun _ => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext; intro v
      rfl)
    (fun _ _ => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext; intro v
      rfl)
    (fun {X Y} f g => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext; intro v
      change Submodule.Quotient.mk (p := LinearMap.range (PhiMap gr m Y))
          (fun i => YAMap gr (f + g) (v i)) =
        Submodule.Quotient.mk (p := LinearMap.range (PhiMap gr m Y))
          (fun i => YAMap gr f (v i)) +
        Submodule.Quotient.mk (p := LinearMap.range (PhiMap gr m Y))
          (fun i => YAMap gr g (v i))
      rw [← Submodule.Quotient.mk_add]
      rfl)
    (fun {X Y} r f => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext; intro v
      change Submodule.Quotient.mk (p := LinearMap.range (PhiMap gr m Y))
          (fun i => YAMap gr (r • f) (v i)) =
        r • Submodule.Quotient.mk (p := LinearMap.range (PhiMap gr m Y))
          (fun i => YAMap gr f (v i))
      rw [← Submodule.Quotient.mk_smul]
      rfl)

/-! ### Yoneda lift `phiOfYA : ∀ (X : C3 R) (w : YAObj gr X), A gr ⟶ X` -/

def sumToA (G : C2 R) : (KSub gr G × (G.obj.obj (M2 gr)).obj) →ₗ[R] (AObj gr G).obj :=
  LinearMap.codRestrict (KSub gr G ⊔ ISub gr G)
    (((KSub gr G).subtype.comp (LinearMap.fst R _ _)) +
     ((G.obj.map (pMap gr)).hom.hom.comp (LinearMap.snd R _ _)))
    (by
      intro kz
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, LinearMap.snd_apply]
      exact Submodule.add_mem_sup kz.1.property ⟨kz.2, rfl⟩)

lemma sumToA_surjective (G : C2 R) : Function.Surjective (sumToA gr G) := by
  intro a
  have ha := a.property
  rw [Submodule.mem_sup] at ha
  rcases ha with ⟨k, hk, y, ⟨z, rfl⟩, hky⟩
  refine ⟨(⟨k, hk⟩, z), ?_⟩
  apply Subtype.ext
  exact hky

def psiMap (X : C3 R) (w : (YAObj gr X).obj) (G : C2 R) :
    (KSub gr G × (G.obj.obj (M2 gr)).obj) →ₗ[R] (X.obj.obj G).obj :=
  { toFun := fun kz =>
      (X.obj.map (yonedaS1 gr G kz.1.val kz.1.property)).hom.hom w.val.1 +
      (X.obj.map (yonedaP2 gr G kz.2)).hom.hom w.val.2
    map_add' := fun kz₁ kz₂ => by
      have hS : yonedaS1 gr G (kz₁.1.val + kz₂.1.val) (by rw [map_add, kz₁.1.property, kz₂.1.property, add_zero]) =
          yonedaS1 gr G kz₁.1.val kz₁.1.property + yonedaS1 gr G kz₂.1.val kz₂.1.property := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext N
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
        change (G.obj.map (fgHom f)).hom.hom (kz₁.1.val + kz₂.1.val) =
          (G.obj.map (fgHom f)).hom.hom kz₁.1.val + (G.obj.map (fgHom f)).hom.hom kz₂.1.val
        exact map_add _ _ _
      have hP : yonedaP2 gr G (kz₁.2 + kz₂.2) =
          yonedaP2 gr G kz₁.2 + yonedaP2 gr G kz₂.2 := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext N
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
        change (G.obj.map (fgHom f)).hom.hom (kz₁.2 + kz₂.2) =
          (G.obj.map (fgHom f)).hom.hom kz₁.2 + (G.obj.map (fgHom f)).hom.hom kz₂.2
        exact map_add _ _ _
      dsimp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      rw [hS, hP, nat_map_add, nat_map_add]
      simp only [LinearMap.add_apply]
      abel
    map_smul' := fun r kz => by
      have hS : yonedaS1 gr G (r • kz.1.val) (by rw [map_smul, kz.1.property, smul_zero]) =
          r • yonedaS1 gr G kz.1.val kz.1.property := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext N
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
        change (G.obj.map (fgHom f)).hom.hom (r • kz.1.val) =
          r • (G.obj.map (fgHom f)).hom.hom kz.1.val
        exact map_smul _ _ _
      have hP : yonedaP2 gr G (r • kz.2) = r • yonedaP2 gr G kz.2 := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext N
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
        change (G.obj.map (fgHom f)).hom.hom (r • kz.2) =
          r • (G.obj.map (fgHom f)).hom.hom kz.2
        exact map_smul _ _ _
      dsimp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply]
      rw [hS, hP, nat_map_smul, nat_map_smul]
      simp only [LinearMap.smul_apply, smul_add] }

lemma ker_sumToA_le_ker_psi (X : C3 R) (w : (YAObj gr X).obj) (G : C2 R) :
    LinearMap.ker (sumToA gr G) ≤ LinearMap.ker (psiMap gr X w G) := by
  intro kz hkz
  rw [LinearMap.mem_ker] at hkz ⊢
  have hsum : kz.1.val + (G.obj.map (pMap gr)).hom.hom kz.2 = 0 := congrArg Subtype.val hkz
  have hpz : (G.obj.map (pMap gr)).hom.hom kz.2 = -kz.1.val := eq_neg_of_add_eq_zero_right hsum
  have hk2 : (G.obj.map (iMap gr)).hom.hom ((G.obj.map (pMap gr)).hom.hom kz.2) = 0 := by
    rw [hpz, map_neg, kz.1.property, neg_zero]
  have hpiz : gr.π • kz.2 = 0 := by
    have hcomp := LinearMap.congr_fun (nat_map_comp G (pMap gr) (iMap gr)) kz.2
    rw [p_comp_i, nat_map_smul, nat_map_id] at hcomp
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply] at hcomp
    rw [hcomp, hk2]
  let yH := yonedaH gr G kz.2 hpiz
  have hjH : jH gr ≫ yH = -yonedaS1 gr G kz.1.val kz.1.property := by
    rw [jH_comp_yonedaH gr G kz.2 hpiz hk2]
    have heq : yonedaS1 gr G ((G.obj.map (pMap gr)).hom.hom kz.2) hk2 =
        yonedaS1 gr G (-kz.1.val) (by rw [map_neg, kz.1.property, neg_zero]) := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext; funext N
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
      apply Submodule.linearMap_qext; apply LinearMap.ext
      intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
      change (G.obj.map (fgHom f)).hom.hom ((G.obj.map (pMap gr)).hom.hom kz.2) =
        (G.obj.map (fgHom f)).hom.hom (-kz.1.val)
      rw [hpz]
    rw [heq, yonedaS1_neg gr G kz.1.val kz.1.property]
  have hqH : qH gr ≫ yH = yonedaP2 gr G kz.2 := qH_comp_yonedaH gr G kz.2 hpiz
  have hw := (mem_YASub gr w.val).mp w.property
  dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (X.obj.map (yonedaS1 gr G kz.1.val kz.1.property)).hom.hom w.val.1 =
      -((X.obj.map yH).hom.hom ((X.obj.map (jH gr)).hom.hom w.val.1)) := by
    have hneg : yonedaS1 gr G kz.1.val kz.1.property = -(jH gr ≫ yH) := by
      rw [hjH, neg_neg]
    have hmn : (X.obj.map (-(jH gr ≫ yH))).hom.hom = -(X.obj.map (jH gr ≫ yH)).hom.hom := by
      have : X.obj.Additive := X.property.1
      rw [X.obj.map_neg]
      rfl
    rw [hneg, hmn, LinearMap.neg_apply, nat_map_comp, LinearMap.comp_apply]
  have h2 : (X.obj.map (yonedaP2 gr G kz.2)).hom.hom w.val.2 =
      (X.obj.map yH).hom.hom ((X.obj.map (qH gr)).hom.hom w.val.2) := by
    rw [← hqH, nat_map_comp, LinearMap.comp_apply]
  rw [h1, h2, hw, neg_add_cancel]

noncomputable def phiOfYAApp (X : C3 R) (w : (YAObj gr X).obj) (G : C2 R) :
    (AObj gr G).obj →ₗ[R] (X.obj.obj G).obj :=
  (Submodule.liftQ (LinearMap.ker (sumToA gr G)) (psiMap gr X w G)
    (ker_sumToA_le_ker_psi gr X w G)).comp
    (LinearEquiv.ofBijective
      (Submodule.liftQ (LinearMap.ker (sumToA gr G)) (sumToA gr G) le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
       fun a => by
         rcases sumToA_surjective gr G a with ⟨kz, rfl⟩
         exact ⟨Submodule.Quotient.mk kz, rfl⟩⟩).symm.toLinearMap

lemma phiOfYAApp_sumToA (X : C3 R) (w : (YAObj gr X).obj) (G : C2 R)
    (kz : KSub gr G × (G.obj.obj (M2 gr)).obj) :
    phiOfYAApp gr X w G (sumToA gr G kz) = psiMap gr X w G kz := by
  dsimp only [phiOfYAApp, LinearMap.comp_apply]
  set e := LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.ker (sumToA gr G)) (sumToA gr G) le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
     fun a => by
       rcases sumToA_surjective gr G a with ⟨kz', rfl⟩
       exact ⟨Submodule.Quotient.mk kz', rfl⟩⟩
  have he : e (Submodule.Quotient.mk kz) = sumToA gr G kz := rfl
  rw [← he, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

noncomputable def phiOfYA (X : C3 R) (w : (YAObj gr X).obj) : A gr ⟶ X :=
  mkLinNat (phiOfYAApp gr X w) (by
    intro G G' τ
    apply LinearMap.ext
    intro a
    rcases sumToA_surjective gr G a with ⟨⟨⟨k, hk⟩, z⟩, rfl⟩
    change (X.obj.map τ).hom.hom (phiOfYAApp gr X w G (sumToA gr G (⟨k, hk⟩, z))) =
      phiOfYAApp gr X w G' (((A gr).obj.map τ).hom.hom (sumToA gr G (⟨k, hk⟩, z)))
    rw [phiOfYAApp_sumToA]
    have hk0 : (G.obj.map (iMap gr)).hom.hom k = 0 := hk
    have hk' : (G'.obj.map (iMap gr)).hom.hom ((τ.hom.app (M1 gr)).hom.hom k) = 0 := by
      rw [nat_naturality τ (iMap gr) k, hk0, map_zero]
    have hτa : ((A gr).obj.map τ).hom.hom (sumToA gr G (⟨k, hk⟩, z)) =
        sumToA gr G' (⟨(τ.hom.app (M1 gr)).hom.hom k, hk'⟩,
          (τ.hom.app (M2 gr)).hom.hom z) := by
      apply Subtype.ext
      change (τ.hom.app (M1 gr)).hom.hom (k + (G.obj.map (pMap gr)).hom.hom z) =
        (τ.hom.app (M1 gr)).hom.hom k + (G'.obj.map (pMap gr)).hom.hom ((τ.hom.app (M2 gr)).hom.hom z)
      rw [map_add, nat_naturality τ (pMap gr) z]
    rw [hτa, phiOfYAApp_sumToA]
    dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_add]
    have h1 : (X.obj.map τ).hom.hom ((X.obj.map (yonedaS1 gr G k hk)).hom.hom w.val.1) =
        (X.obj.map (yonedaS1 gr G' ((τ.hom.app (M1 gr)).hom.hom k) hk')).hom.hom w.val.1 := by
      rw [← LinearMap.comp_apply, ← nat_map_comp, yonedaS1_comp gr τ k hk0 hk']
    have h2 : (X.obj.map τ).hom.hom ((X.obj.map (yonedaP2 gr G z)).hom.hom w.val.2) =
        (X.obj.map (yonedaP2 gr G' ((τ.hom.app (M2 gr)).hom.hom z))).hom.hom w.val.2 := by
      rw [← LinearMap.comp_apply, ← nat_map_comp, yonedaP2_comp]
    rw [h1, h2])

/-- Canonical generator `e_A = (g_1, p) ∈ Y_A(A)`. -/
def g1InA : (AObj gr (S1 gr)).obj :=
  ⟨g1 gr, by rw [KSub_S1, top_sup_eq]; trivial⟩

def pInA : (AObj gr (P2 gr)).obj :=
  ⟨pLin gr, by rw [ISub_P2, sup_top_eq]; trivial⟩

def eA : (YAObj gr (A gr)).obj :=
  ⟨(g1InA gr, pInA gr), by
    rw [mem_YASub]
    apply Subtype.ext
    rfl⟩

lemma YAMap_phiOfYA_eA (X : C3 R) (w : (YAObj gr X).obj) :
    YAMap gr (phiOfYA gr X w) (eA gr) = w := by
  apply Subtype.ext
  apply Prod.ext
  · change phiOfYAApp gr X w (S1 gr) (g1InA gr) = w.val.1
    have hg : g1InA gr = sumToA gr (S1 gr) (⟨g1 gr, g1_mem_ker gr⟩, 0) := by
      apply Subtype.ext
      change g1 gr = g1 gr + (S1Map gr (pMap gr)) 0
      rw [map_zero, add_zero]
    rw [hg, phiOfYAApp_sumToA]
    dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : yonedaP2 gr (S1 gr) 0 = 0 := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext; funext N
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
      intro (f : (R ⧸ I2 gr) →ₗ[R] N.obj)
      change ((S1 gr).obj.map (fgHom (M := M2 gr) (N := N) f)).hom.hom 0 = 0
      exact map_zero _
    rw [yonedaS1_self, nat_map_id, h0, nat_map_zero]
    simp
  · change phiOfYAApp gr X w (P2 gr) (pInA gr) = w.val.2
    have hp : pInA gr = sumToA gr (P2 gr) (0, LinearMap.id) := by
      apply Subtype.ext
      change pLin gr = 0 + (pLin gr).comp LinearMap.id
      rw [zero_add, LinearMap.comp_id]
    rw [hp, phiOfYAApp_sumToA]
    dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : yonedaS1 gr (P2 gr) (0 : KSub gr (P2 gr)).val (0 : KSub gr (P2 gr)).property = 0 := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext; funext N
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
      apply Submodule.linearMap_qext; apply LinearMap.ext
      intro (f : (R ⧸ I1 gr) →ₗ[R] N.obj)
      change ((P2 gr).obj.map (fgHom (M := M1 gr) (N := N) f)).hom.hom 0 = 0
      exact map_zero _
    rw [h0, nat_map_zero, yonedaP2_self, nat_map_id]
    simp

lemma pi_smul_eA : gr.π • eA gr = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change Submodule.Quotient.mk (gr.π • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr))) = 0
    have h0 : gr.π • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) = 0 := by
      apply LinearMap.ext; intro x; exact pi_smul_M1 gr x
    rw [h0]; rfl
  · apply Subtype.ext
    change gr.π • pLin gr = 0
    apply LinearMap.ext; intro x; exact pi_smul_M1 gr (pLin gr x)

lemma pi_smul_YA (X : C3 R) (w : (YAObj gr X).obj) : gr.π • w = 0 := by
  rw [← YAMap_phiOfYA_eA gr X w, ← map_smul, pi_smul_eA, map_zero]

/-! ### `ResField`-module structure on `Y_A(X)` and `F_m(X)` -/

lemma YA_I1_annihilates (X : C3 R) (r : R) (hr : r ∈ I1 gr) (w : (YAObj gr X).obj) :
    r • w = 0 := by
  rw [Ideal.mem_span_singleton] at hr
  rcases hr with ⟨s, rfl⟩
  rw [mul_comm, mul_smul, pi_smul_YA, smul_zero]

def resSmulYA (X : C3 R) (c : ResField gr) (w : (YAObj gr X).obj) : (YAObj gr X).obj :=
  Quotient.liftOn' c (fun r => r • w) (by
    intro r₁ r₂ h
    rw [Submodule.quotientRel_def] at h
    have h0 : (r₁ - r₂) • w = 0 := YA_I1_annihilates gr X (r₁ - r₂) h w
    exact sub_eq_zero.mp ((sub_smul r₁ r₂ w).symm.trans h0))

lemma resSmulYA_mk (X : C3 R) (r : R) (w : (YAObj gr X).obj) :
    resSmulYA gr X (Ideal.Quotient.mk (I1 gr) r) w = r • w := rfl

lemma YAMap_resSmul {X X' : C3 R} (φ : X ⟶ X') (c : ResField gr) (w : (YAObj gr X).obj) :
    YAMap gr φ (resSmulYA gr X c w) = resSmulYA gr X' c (YAMap gr φ w) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact map_smul (YAMap gr φ) r w

lemma g1_ne_zero : g1 gr ≠ 0 := by
  intro h
  rw [g1, Submodule.Quotient.mk_eq_zero] at h
  rcases h with ⟨g, hg⟩
  have h1 := LinearMap.congr_fun hg (1 : R ⧸ I1 gr)
  change g (iLin gr (1 : R ⧸ I1 gr)) = 1 at h1
  have h0 : g (iLin gr (1 : R ⧸ I1 gr)) = 0 := by
    change g (iLin gr (Ideal.Quotient.mk (I1 gr) 1)) = 0
    rw [iLin_mk, mul_one]
    have hmk : Ideal.Quotient.mk (I2 gr) gr.π = gr.π • (1 : R ⧸ I2 gr) := by
      change Ideal.Quotient.mk (I2 gr) gr.π = Ideal.Quotient.mk (I2 gr) (gr.π * 1)
      rw [mul_one]
    rw [hmk, g.map_smul, pi_smul_M1]
  rw [h0] at h1
  exact zero_ne_one h1

lemma pLin_ne_zero : pLin gr ≠ 0 := by
  intro h
  have h1 : pLin gr (1 : R ⧸ I2 gr) = 0 := LinearMap.congr_fun h 1
  change (1 : ResField gr) = 0 at h1
  exact one_ne_zero h1

lemma YA_A_eq_span (w : (YAObj gr (A gr)).obj) :
    ∃! c : ResField gr, resSmulYA gr (A gr) c (eA gr) = w := by
  rcases hom_M2_M1_eq_smul gr w.val.2.val with ⟨r, hr⟩
  refine ⟨Ideal.Quotient.mk (I1 gr) r, ?_, ?_⟩
  · dsimp only
    rw [resSmulYA_mk]
    have h2 : (r • eA gr).val.2 = w.val.2 := by
      apply Subtype.ext
      apply LinearMap.ext; intro x
      change (r • pLin gr) x = w.val.2.val x
      rw [hr]
    have hw := (mem_YASub gr w.val).mp w.property
    have he := (mem_YASub gr (r • eA gr).val).mp (r • eA gr).property
    have h1H : ((A gr).obj.map (jH gr)).hom.hom (r • eA gr).val.1 =
        ((A gr).obj.map (jH gr)).hom.hom w.val.1 := by
      rw [he, hw, h2]
    rcases Submodule.Quotient.mk_surjective _ w.val.1.val with ⟨f, hf⟩
    rcases hom_M1_M1_eq_smul gr f with ⟨s, rfl⟩
    have hH_eq : Submodule.Quotient.mk (r • pLin gr) =
        (Submodule.Quotient.mk (s • pLin gr) : (HObj gr (M1 gr)).obj) := by
      have h1H' := congrArg Subtype.val h1H
      change jHApp gr (M1 gr) (r • g1 gr) = jHApp gr (M1 gr) w.val.1.val at h1H'
      rw [← hf] at h1H'
      exact h1H'
    rw [Submodule.Quotient.eq] at hH_eq
    rcases hH_eq with ⟨g, hg⟩
    have hg0 : gr.π • g = 0 := by
      apply LinearMap.ext; intro x; exact pi_smul_M1 gr (g x)
    change gr.π • g = r • pLin gr - s • pLin gr at hg
    rw [hg0] at hg
    have hrs : (r - s) • pLin gr = 0 := by
      apply LinearMap.ext; intro x
      rw [LinearMap.smul_apply, sub_smul]
      exact LinearMap.congr_fun hg.symm x
    have hrs1 : Ideal.Quotient.mk (I1 gr) (r - s) = 0 := by
      have := LinearMap.congr_fun hrs (1 : R ⧸ I2 gr)
      change Ideal.Quotient.mk (I1 gr) ((r - s) * 1) = 0 at this
      rwa [mul_one] at this
    rw [Ideal.Quotient.eq_zero_iff_mem] at hrs1
    have h1 : (r • eA gr).val.1 = w.val.1 := by
      apply Subtype.ext
      change r • g1 gr = w.val.1.val
      rw [← hf]
      have hdiff : (r - s) • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) = 0 := by
        apply LinearMap.ext; intro x
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (I1 gr) ((r - s) * t) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right t (I1 gr) hrs1
      have hreq : r • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) = s • LinearMap.id := by
        apply LinearMap.ext; intro x
        have hx := LinearMap.congr_fun hdiff x
        rw [LinearMap.smul_apply, LinearMap.zero_apply, sub_smul, sub_eq_zero] at hx
        exact hx
      change Submodule.Quotient.mk (r • LinearMap.id) = Submodule.Quotient.mk (s • LinearMap.id)
      rw [hreq]
    apply Subtype.ext
    apply Prod.ext
    · exact h1
    · exact h2
  · intro c hc
    dsimp only at hc
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [resSmulYA_mk] at hc
    have h2 := congrArg (fun u => u.val.2.val (1 : R ⧸ I2 gr)) hc
    have h2' := LinearMap.congr_fun hr (1 : R ⧸ I2 gr)
    change Ideal.Quotient.mk (I1 gr) (r' * 1) = w.val.2.val 1 at h2
    change w.val.2.val 1 = Ideal.Quotient.mk (I1 gr) (r * 1) at h2'
    rw [h2', mul_one, mul_one] at h2
    exact h2

lemma YBObj_A_eq_zero (x : (YBObj gr (A gr)).obj) : x = 0 := by
  apply Subtype.ext
  exact AObj_P1_eq_zero gr x.val

lemma PhiMap_A_eq_zero (m : ℕ) : PhiMap gr m (A gr) = 0 := by
  apply LinearMap.ext
  intro z
  have hz : z = 0 := funext fun j => YBObj_A_eq_zero gr (z j)
  rw [hz, map_zero, LinearMap.zero_apply]

/-- Inner `R`-linear map `(Fin m → ResField gr) →ₗ[R] (Fin m → YAObj gr (A gr))`. -/
def resToYA (m : ℕ) : (Fin m → ResField gr) →ₗ[R] (Fin m → (YAObj gr (A gr)).obj) where
  toFun v i := resSmulYA gr (A gr) (v i) (eA gr)
  map_add' v₁ v₂ := by
    funext i
    obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective (v₁ i)
    obtain ⟨r₂, hr₂⟩ := Ideal.Quotient.mk_surjective (v₂ i)
    change resSmulYA gr (A gr) (v₁ i + v₂ i) (eA gr) =
      resSmulYA gr (A gr) (v₁ i) (eA gr) + resSmulYA gr (A gr) (v₂ i) (eA gr)
    rw [← hr₁, ← hr₂]
    change resSmulYA gr (A gr) (Ideal.Quotient.mk (I1 gr) (r₁ + r₂)) (eA gr) = _
    rw [resSmulYA_mk, resSmulYA_mk, resSmulYA_mk, add_smul]
  map_smul' r v := by
    funext i
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (v i)
    change resSmulYA gr (A gr) (r • v i) (eA gr) = r • resSmulYA gr (A gr) (v i) (eA gr)
    rw [← hs]
    change resSmulYA gr (A gr) (Ideal.Quotient.mk (I1 gr) (r * s)) (eA gr) = _
    rw [resSmulYA_mk, resSmulYA_mk, mul_smul]

/-- Canonical `R`-linear equivalence `(Fin m → ResField gr) ≃ₗ[R] FmObj gr m (A gr)`. -/
def resToFmA (m : ℕ) : (Fin m → ResField gr) →ₗ[R] (FmObj gr m (A gr)).obj :=
  (Submodule.mkQ (LinearMap.range (PhiMap gr m (A gr)))).comp (resToYA gr m)

lemma resToFmA_bijective (m : ℕ) : Function.Bijective (resToFmA gr m) := by
  constructor
  · intro v₁ v₂ h
    change Submodule.Quotient.mk (fun i => resSmulYA gr (A gr) (v₁ i) (eA gr)) =
      Submodule.Quotient.mk (fun i => resSmulYA gr (A gr) (v₂ i) (eA gr)) at h
    rw [Submodule.Quotient.eq, PhiMap_A_eq_zero, LinearMap.range_zero,
      Submodule.mem_bot, sub_eq_zero] at h
    funext i
    have hi := congrFun h i
    exact (YA_A_eq_span gr (resSmulYA gr (A gr) (v₂ i) (eA gr))).unique hi rfl
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ w =>
      refine ⟨fun i => (YA_A_eq_span gr (w i)).choose, ?_⟩
      change Submodule.Quotient.mk
          (fun i => resSmulYA gr (A gr) ((YA_A_eq_span gr (w i)).choose) (eA gr)) =
        Submodule.Quotient.mk w
      congr 1
      funext i
      exact (YA_A_eq_span gr (w i)).choose_spec.1

noncomputable def fmAEquiv (m : ℕ) : (Fin m → ResField gr) ≃ₗ[R] (FmObj gr m (A gr)).obj :=
  LinearEquiv.ofBijective (resToFmA gr m) (resToFmA_bijective gr m)

lemma fmAEquiv_apply (m : ℕ) (v : Fin m → ResField gr) :
    fmAEquiv gr m v = Submodule.Quotient.mk (fun i => resSmulYA gr (A gr) (v i) (eA gr)) := rfl

/-! ### Action of an endomorphism `η : Fm m ⟶ Fm m` -/

noncomputable def matrixOfEnd {m : ℕ} (η : Fm gr m ⟶ Fm gr m) :
    Matrix (Fin m) (Fin m) (ResField gr) :=
  Matrix.of fun i j =>
    (fmAEquiv gr m).symm ((η.hom.app (A gr)).hom.hom (fmAEquiv gr m (Pi.single j (1 : ResField gr)))) i

lemma resSmulYA_add (X : C3 R) (c₁ c₂ : ResField gr) (w : (YAObj gr X).obj) :
    resSmulYA gr X (c₁ + c₂) w = resSmulYA gr X c₁ w + resSmulYA gr X c₂ w := by
  obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
  obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
  change resSmulYA gr X (Ideal.Quotient.mk (I1 gr) (r₁ + r₂)) w = _
  rw [resSmulYA_mk, resSmulYA_mk, resSmulYA_mk, add_smul]

lemma resSmulYA_zero (X : C3 R) (w : (YAObj gr X).obj) :
    resSmulYA gr X 0 w = 0 := by
  change resSmulYA gr X (Ideal.Quotient.mk (I1 gr) 0) w = 0
  rw [resSmulYA_mk, zero_smul]

lemma resSmulYA_one (X : C3 R) (w : (YAObj gr X).obj) :
    resSmulYA gr X 1 w = w := by
  change resSmulYA gr X (Ideal.Quotient.mk (I1 gr) 1) w = w
  rw [resSmulYA_mk, one_smul]

lemma resSmulYA_mul (X : C3 R) (c₁ c₂ : ResField gr) (w : (YAObj gr X).obj) :
    resSmulYA gr X (c₁ * c₂) w = resSmulYA gr X c₁ (resSmulYA gr X c₂ w) := by
  obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
  obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
  change resSmulYA gr X (Ideal.Quotient.mk (I1 gr) (r₁ * r₂)) w = _
  rw [resSmulYA_mk, resSmulYA_mk, resSmulYA_mk, mul_smul]

lemma end_app_formula {m : ℕ} (η : Fm gr m ⟶ Fm gr m) (X : C3 R)
    (v : Fin m → (YAObj gr X).obj) :
    (η.hom.app X).hom.hom (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (fun i => ∑ j : Fin m, resSmulYA gr X (matrixOfEnd gr η i j) (v j)) := by
  have hv : v = ∑ j : Fin m, Pi.single j (v j) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hmk_sum : (Submodule.Quotient.mk v : (FmObj gr m X).obj) =
      ∑ j : Fin m, Submodule.Quotient.mk (Pi.single j (v j)) := by
    conv_lhs => rw [hv]
    exact map_sum (Submodule.mkQ (LinearMap.range (PhiMap gr m X))) _ _
  rw [hmk_sum, map_sum]
  have hterm : ∀ j : Fin m,
      (η.hom.app X).hom.hom (Submodule.Quotient.mk (Pi.single j (v j))) =
        Submodule.Quotient.mk (fun i => resSmulYA gr X (matrixOfEnd gr η i j) (v j)) := by
    intro j
    let φ := phiOfYA gr X (v j)
    have hsrc : FmMap gr m φ (fmAEquiv gr m (Pi.single j (1 : ResField gr))) =
        Submodule.Quotient.mk (Pi.single j (v j)) := by
      rw [fmAEquiv_apply]
      change Submodule.Quotient.mk
          (fun i => YAMap gr φ (resSmulYA gr (A gr) ((Pi.single j (1 : ResField gr) : Fin m → ResField gr) i) (eA gr))) =
        Submodule.Quotient.mk (Pi.single j (v j))
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, resSmulYA_one]
        exact YAMap_phiOfYA_eA gr X (v i)
      · simp [Pi.single_eq_of_ne hij, resSmulYA_zero]
    rw [← hsrc]
    have hnat := nat_naturality η φ (fmAEquiv gr m (Pi.single j (1 : ResField gr)))
    change (η.hom.app X).hom.hom (((Fm gr m).obj.map φ).hom.hom (fmAEquiv gr m (Pi.single j (1 : ResField gr)))) = _
    rw [← hnat]
    have hA : (η.hom.app (A gr)).hom.hom (fmAEquiv gr m (Pi.single j (1 : ResField gr))) =
        fmAEquiv gr m (fun i => matrixOfEnd gr η i j) := by
      apply (fmAEquiv gr m).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [hA, fmAEquiv_apply]
    change Submodule.Quotient.mk
        (fun i => YAMap gr φ (resSmulYA gr (A gr) (matrixOfEnd gr η i j) (eA gr))) = _
    congr 1
    funext i
    rw [YAMap_resSmul, YAMap_phiOfYA_eA]
  simp_rw [hterm]
  change ∑ j : Fin m, Submodule.mkQ (LinearMap.range (PhiMap gr m X))
      (fun i => resSmulYA gr X (matrixOfEnd gr η i j) (v j)) =
    Submodule.mkQ (LinearMap.range (PhiMap gr m X))
      (fun i => ∑ j : Fin m, resSmulYA gr X (matrixOfEnd gr η i j) (v j))
  rw [← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply]

lemma matrixOfEnd_comp {m : ℕ} (η₁ η₂ : Fm gr m ⟶ Fm gr m) :
    matrixOfEnd gr (η₁ ≫ η₂) = matrixOfEnd gr η₂ * matrixOfEnd gr η₁ := by
  ext i j
  change (fmAEquiv gr m).symm
      ((η₂.hom.app (A gr)).hom.hom ((η₁.hom.app (A gr)).hom.hom (fmAEquiv gr m (Pi.single j (1 : ResField gr))))) i =
    (matrixOfEnd gr η₂ * matrixOfEnd gr η₁) i j
  have hη1 : (η₁.hom.app (A gr)).hom.hom (fmAEquiv gr m (Pi.single j (1 : ResField gr))) =
      Submodule.Quotient.mk (fun k => resSmulYA gr (A gr) (matrixOfEnd gr η₁ k j) (eA gr)) := by
    rw [← fmAEquiv_apply]
    apply (fmAEquiv gr m).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [hη1, end_app_formula]
  have heq : Submodule.Quotient.mk
      (fun k => ∑ l : Fin m, resSmulYA gr (A gr) (matrixOfEnd gr η₂ k l)
        (resSmulYA gr (A gr) (matrixOfEnd gr η₁ l j) (eA gr))) =
      fmAEquiv gr m (fun k => (matrixOfEnd gr η₂ * matrixOfEnd gr η₁) k j) := by
    rw [fmAEquiv_apply]
    congr 1
    funext k
    rw [Matrix.mul_apply]
    have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → ResField gr),
        resSmulYA gr (A gr) (∑ l ∈ s, f l) (eA gr) = ∑ l ∈ s, resSmulYA gr (A gr) (f l) (eA gr) := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp [resSmulYA_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, resSmulYA_add, ih, Finset.sum_insert ha]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro l _
    exact (resSmulYA_mul gr (A gr) _ _ _).symm
  rw [heq, LinearEquiv.symm_apply_apply]

lemma matrixOfEnd_inj {m : ℕ} {η₁ η₂ : Fm gr m ⟶ Fm gr m}
    (h : matrixOfEnd gr η₁ = matrixOfEnd gr η₂) : η₁ = η₂ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro v
  change (η₁.hom.app X).hom.hom (Submodule.Quotient.mk v) =
    (η₂.hom.app X).hom.hom (Submodule.Quotient.mk v)
  rw [end_app_formula, end_app_formula, h]

lemma matrixOfEnd_zero {m : ℕ} : matrixOfEnd gr (0 : Fm gr m ⟶ Fm gr m) = 0 := by
  ext i j
  change (fmAEquiv gr m).symm 0 i = 0
  rw [LinearEquiv.map_zero]
  rfl

lemma matrixOfEnd_id {m : ℕ} : matrixOfEnd gr (𝟙 (Fm gr m)) = 1 := by
  ext i j
  dsimp only [matrixOfEnd, Matrix.of_apply]
  change (fmAEquiv gr m).symm (fmAEquiv gr m (Pi.single j (1 : ResField gr))) i =
    (1 : Matrix (Fin m) (Fin m) (ResField gr)) i j
  rw [LinearEquiv.symm_apply_apply, Pi.single_apply, Matrix.one_apply]

/-! ### Evaluation at `B` proves `P * J_m = J_m * P` -/

def eB : (YBObj gr (B gr)).obj :=
  ⟨Submodule.Quotient.mk (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)), by
    rw [LinearMap.mem_ker]
    exact BObj_H_eq_zero gr _⟩

lemma YBObj_B_eq_span (y : (YBObj gr (B gr)).obj) : ∃ r : R, y = r • eB gr := by
  rcases Submodule.Quotient.mk_surjective _ y.val with ⟨f, hf⟩
  rcases hom_M1_M1_eq_smul gr f with ⟨r, rfl⟩
  refine ⟨r, ?_⟩
  apply Subtype.ext
  change y.val = r • Submodule.Quotient.mk (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr))
  rw [← hf]
  rfl

lemma B_S1_g1_ne_zero :
    (Submodule.Quotient.mk (g1 gr) : (BObj gr (S1 gr)).obj) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, KSub_S1, ISub_S1, top_inf_eq, Submodule.mem_bot] at h
  exact g1_ne_zero gr h

lemma B_P2_pLin_ne_zero :
    (Submodule.Quotient.mk (pLin gr) : (BObj gr (P2 gr)).obj) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, KSub_P2, ISub_P2, bot_inf_eq, Submodule.mem_bot] at h
  exact pLin_ne_zero gr h

lemma smul_B_S1_eq_zero_iff (r : R) :
    r • (Submodule.Quotient.mk (g1 gr) : (BObj gr (S1 gr)).obj) = 0 ↔ r ∈ I1 gr := by
  constructor
  · intro h
    by_contra hr
    have hunit : IsUnit (Ideal.Quotient.mk (I1 gr) r) :=
      isUnit_iff_ne_zero.mpr (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hr)
    rcases hunit.exists_left_inv with ⟨u, hu⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hsr : s * r - 1 ∈ I1 gr := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
      exact sub_eq_zero.mpr hu
    have h1 : (s * r) • (Submodule.Quotient.mk (g1 gr) : (BObj gr (S1 gr)).obj) = 0 := by
      rw [mul_smul, h, smul_zero]
    have h2 : (s * r - 1) • (Submodule.Quotient.mk (g1 gr) : (BObj gr (S1 gr)).obj) = 0 := by
      rw [Ideal.mem_span_singleton] at hsr
      rcases hsr with ⟨t, ht⟩
      rw [ht, mul_comm, mul_smul]
      have hpi_g1 : gr.π • g1 gr = 0 := by
        change Submodule.Quotient.mk (gr.π • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr))) = 0
        have : gr.π • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) = 0 := by
          apply LinearMap.ext; intro x; exact pi_smul_M1 gr x
        rw [this]; rfl
      rw [← Submodule.Quotient.mk_smul, hpi_g1, Submodule.Quotient.mk_zero, smul_zero]
    rw [sub_smul, one_smul, h1, zero_sub, neg_eq_zero] at h2
    exact B_S1_g1_ne_zero gr h2
  · intro hr
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨t, rfl⟩
    rw [mul_comm, mul_smul]
    have hpi_g1 : gr.π • g1 gr = 0 := by
      change Submodule.Quotient.mk (gr.π • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr))) = 0
      have : gr.π • (LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)) = 0 := by
        apply LinearMap.ext; intro x; exact pi_smul_M1 gr x
      rw [this]; rfl
    rw [← Submodule.Quotient.mk_smul, hpi_g1, Submodule.Quotient.mk_zero, smul_zero]

lemma smul_B_P2_eq_zero_iff (r : R) :
    r • (Submodule.Quotient.mk (pLin gr) : (BObj gr (P2 gr)).obj) = 0 ↔ r ∈ I1 gr := by
  constructor
  · intro h
    by_contra hr
    have hunit : IsUnit (Ideal.Quotient.mk (I1 gr) r) :=
      isUnit_iff_ne_zero.mpr (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hr)
    rcases hunit.exists_left_inv with ⟨u, hu⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hsr : s * r - 1 ∈ I1 gr := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
      exact sub_eq_zero.mpr hu
    have h1 : (s * r) • (Submodule.Quotient.mk (pLin gr) : (BObj gr (P2 gr)).obj) = 0 := by
      rw [mul_smul, h, smul_zero]
    have h2 : (s * r - 1) • (Submodule.Quotient.mk (pLin gr) : (BObj gr (P2 gr)).obj) = 0 := by
      rw [Ideal.mem_span_singleton] at hsr
      rcases hsr with ⟨t, ht⟩
      rw [ht, mul_comm, mul_smul]
      have hpi_p : gr.π • pLin gr = 0 := by
        apply LinearMap.ext; intro x; exact pi_smul_M1 gr (pLin gr x)
      rw [← Submodule.Quotient.mk_smul, hpi_p, Submodule.Quotient.mk_zero, smul_zero]
    rw [sub_smul, one_smul, h1, zero_sub, neg_eq_zero] at h2
    exact B_P2_pLin_ne_zero gr h2
  · intro hr
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨t, rfl⟩
    rw [mul_comm, mul_smul]
    have hpi_p : gr.π • pLin gr = 0 := by
      apply LinearMap.ext; intro x; exact pi_smul_M1 gr (pLin gr x)
    rw [← Submodule.Quotient.mk_smul, hpi_p, Submodule.Quotient.mk_zero, smul_zero]

lemma PhiMap_B_val_1 {m : ℕ} (w : Fin m → (YBObj gr (B gr)).obj) (a : Fin m) :
    (PhiMap gr m (B gr) w a).val.1 = (uStarApp gr (B gr) (w a)).val.1 := by
  simp only [PhiMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  split_ifs with hlt
  · change (uStarApp gr (B gr) (w a)).val.1 + 0 = (uStarApp gr (B gr) (w a)).val.1
    rw [add_zero]
  · change (uStarApp gr (B gr) (w a)).val.1 + 0 = (uStarApp gr (B gr) (w a)).val.1
    rw [add_zero]

lemma PhiMap_B_val_2 {m : ℕ} (w : Fin m → (YBObj gr (B gr)).obj) (a : Fin m) :
    (PhiMap gr m (B gr) w a).val.2 =
      if hlt : a.val + 1 < m then (vStarApp gr (B gr) (w ⟨a.val + 1, hlt⟩)).val.2 else 0 := by
  simp only [PhiMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  split_ifs with hlt
  · change 0 + (vStarApp gr (B gr) (w ⟨a.val + 1, hlt⟩)).val.2 =
      (vStarApp gr (B gr) (w ⟨a.val + 1, hlt⟩)).val.2
    rw [zero_add]
  · change (0 : (BObj gr (P2 gr)).obj) + 0 = 0
    rw [zero_add]

lemma matrixOfEnd_commute_jordan {m : ℕ} (η : Fm gr m ⟶ Fm gr m) :
    matrixOfEnd gr η * jordanBlock (ResField gr) m =
      jordanBlock (ResField gr) m * matrixOfEnd gr η := by
  let P := matrixOfEnd gr η
  ext i k
  let z : Fin m → (YBObj gr (B gr)).obj := Pi.single k (eB gr)
  have hzero : (Submodule.Quotient.mk (PhiMap gr m (B gr) z) : (FmObj gr m (B gr)).obj) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨z, rfl⟩
  have hη0 : (η.hom.app (B gr)).hom.hom (Submodule.Quotient.mk (PhiMap gr m (B gr) z)) = 0 := by
    rw [hzero, map_zero]
  rw [end_app_formula, Submodule.Quotient.mk_eq_zero] at hη0
  rcases hη0 with ⟨z', hz'⟩
  have hz'_span : ∀ l : Fin m, ∃ r : R, z' l = r • eB gr := fun l => YBObj_B_eq_span gr (z' l)
  have h1 : ∀ a : Fin m,
      (PhiMap gr m (B gr) z' a).val.1 =
        (∑ j : Fin m, resSmulYA gr (B gr) (P a j) (PhiMap gr m (B gr) z j)).val.1 := fun a =>
    congrArg (fun w => w.val.1) (congrFun hz' a)
  have h2 : ∀ a : Fin m,
      (PhiMap gr m (B gr) z' a).val.2 =
        (∑ j : Fin m, resSmulYA gr (B gr) (P a j) (PhiMap gr m (B gr) z j)).val.2 := fun a =>
    congrArg (fun w => w.val.2) (congrFun hz' a)
  have hu1 : (uStarApp gr (B gr) (eB gr)).val.1 = Submodule.Quotient.mk (g1 gr) := rfl
  have hv2 : (vStarApp gr (B gr) (eB gr)).val.2 = Submodule.Quotient.mk (pLin gr) := by
    change Submodule.Quotient.mk ((LinearMap.id : (R ⧸ I1 gr) →ₗ[R] (R ⧸ I1 gr)).comp (pLin gr)) =
      Submodule.Quotient.mk (pLin gr)
    rw [LinearMap.id_comp]
  have hy : ∀ a : Fin m, Ideal.Quotient.mk (I1 gr) (hz'_span a).choose = P a k := by
    intro a
    have ha := h1 a
    rw [PhiMap_B_val_1, (hz'_span a).choose_spec, map_smul] at ha
    change (hz'_span a).choose • (uStarApp gr (B gr) (eB gr)).val.1 = _ at ha
    rw [hu1] at ha
    obtain ⟨pak, hpak⟩ := Ideal.Quotient.mk_surjective (P a k)
    have hrhs : (∑ j : Fin m, resSmulYA gr (B gr) (P a j) (PhiMap gr m (B gr) z j)).val.1 =
        pak • (Submodule.Quotient.mk (g1 gr) : (BObj gr (S1 gr)).obj) := by
      rw [AddSubmonoidClass.coe_finsetSum, Prod.fst_sum]
      rw [Finset.sum_eq_single k]
      · rw [← hpak, resSmulYA_mk]
        change pak • (PhiMap gr m (B gr) z k).val.1 = _
        rw [PhiMap_B_val_1]
        dsimp only [z]
        rw [Pi.single_eq_same, hu1]
      · intro j _ hjk
        obtain ⟨paj, hpaj⟩ := Ideal.Quotient.mk_surjective (P a j)
        rw [← hpaj, resSmulYA_mk]
        change paj • (PhiMap gr m (B gr) z j).val.1 = 0
        rw [PhiMap_B_val_1]
        dsimp only [z]
        rw [Pi.single_eq_of_ne hjk, map_zero]
        exact smul_zero paj
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hrhs] at ha
    have hdiff : ((hz'_span a).choose - pak) •
        (Submodule.Quotient.mk (g1 gr) : (BObj gr (S1 gr)).obj) = 0 := by
      rw [sub_smul, ha, sub_self]
    have hmem := (smul_B_S1_eq_zero_iff gr _).mp hdiff
    rw [← hpak]
    exact Ideal.Quotient.eq.mpr hmem
  have hi2 := h2 i
  rw [mul_jordanBlock_apply, jordanBlock_mul_apply]
  rw [PhiMap_B_val_2] at hi2
  obtain ⟨rRHS, hrRHS⟩ := Ideal.Quotient.mk_surjective
    (if h : 0 < k.val then P i ⟨k.val - 1, by omega⟩ else 0)
  have hrhs2 : (∑ j : Fin m, resSmulYA gr (B gr) (P i j) (PhiMap gr m (B gr) z j)).val.2 =
      rRHS • (Submodule.Quotient.mk (pLin gr) : (BObj gr (P2 gr)).obj) := by
    rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]
    split_ifs at hrRHS with hk0
    · rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [← hrRHS, resSmulYA_mk]
        change rRHS • (PhiMap gr m (B gr) z ⟨k.val - 1, by omega⟩).val.2 = _
        rw [PhiMap_B_val_2]
        have hlt : k.val - 1 + 1 < m := by omega
        rw [dif_pos hlt]
        have heqk : (⟨k.val - 1 + 1, hlt⟩ : Fin m) = k := by ext; dsimp; omega
        rw [heqk]
        dsimp only [z]
        rw [Pi.single_eq_same, hv2]
      · intro j _ hjne
        obtain ⟨pij, hpij⟩ := Ideal.Quotient.mk_surjective (P i j)
        rw [← hpij, resSmulYA_mk]
        change pij • (PhiMap gr m (B gr) z j).val.2 = 0
        rw [PhiMap_B_val_2]
        split_ifs with hlt
        · have hne1 : (⟨j.val + 1, hlt⟩ : Fin m) ≠ k := fun h => by
            apply hjne; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          dsimp only [z]
          rw [Pi.single_eq_of_ne hne1, map_zero]
          exact smul_zero pij
        · exact smul_zero pij
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · have hr0 : rRHS ∈ I1 gr := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, hrRHS]
      rw [(smul_B_P2_eq_zero_iff gr rRHS).mpr hr0]
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨pij, hpij⟩ := Ideal.Quotient.mk_surjective (P i j)
      rw [← hpij, resSmulYA_mk]
      change pij • (PhiMap gr m (B gr) z j).val.2 = 0
      rw [PhiMap_B_val_2]
      split_ifs with hlt
      · have hne1 : (⟨j.val + 1, hlt⟩ : Fin m) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [z]
        rw [Pi.single_eq_of_ne hne1, map_zero]
        exact smul_zero pij
      · exact smul_zero pij
  rw [hrhs2] at hi2
  rw [← hrRHS]
  split_ifs with hlt
  · rw [dif_pos hlt, (hz'_span ⟨i.val + 1, hlt⟩).choose_spec, map_smul] at hi2
    change (hz'_span ⟨i.val + 1, hlt⟩).choose • (vStarApp gr (B gr) (eB gr)).val.2 = _ at hi2
    rw [hv2] at hi2
    change _ = P ⟨i.val + 1, hlt⟩ k
    rw [← hy ⟨i.val + 1, hlt⟩]
    have hdiff : ((hz'_span ⟨i.val + 1, hlt⟩).choose - rRHS) •
        (Submodule.Quotient.mk (pLin gr) : (BObj gr (P2 gr)).obj) = 0 := by
      rw [sub_smul, hi2, sub_self]
    exact (Ideal.Quotient.eq.mpr ((smul_B_P2_eq_zero_iff gr _).mp hdiff)).symm
  · rw [dif_neg hlt] at hi2
    have hmem := (smul_B_P2_eq_zero_iff gr rRHS).mp hi2.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

/-! ### Indecomposability and pairwise non-isomorphism of `F_m` -/

lemma Fm_not_isZero {m : ℕ} (hm : 0 < m) : ¬ Limits.IsZero (Fm gr m) := by
  intro hz
  rw [Limits.IsZero.iff_id_eq_zero] at hz
  have h10 : matrixOfEnd gr (𝟙 (Fm gr m)) = matrixOfEnd gr (0 : Fm gr m ⟶ Fm gr m) :=
    congrArg (matrixOfEnd gr) hz
  rw [matrixOfEnd_id, matrixOfEnd_zero] at h10
  have h00 := congrFun (congrFun h10 ⟨0, hm⟩) ⟨0, hm⟩
  simp at h00

lemma Fm_isIndecomposable {m : ℕ} (hm : 0 < m) : IsIndecomposable (Fm gr m) := by
  apply isIndecomposable_of_only_trivial_idempotents (Fm_not_isZero gr hm)
  intro e he
  have hcomm := matrixOfEnd_commute_jordan gr e
  have hidem : matrixOfEnd gr e * matrixOfEnd gr e = matrixOfEnd gr e := by
    rw [← matrixOfEnd_comp, he]
  rcases idempotent_commute_jordanBlock hm (matrixOfEnd gr e) hcomm hidem with h0 | h1
  · left
    apply matrixOfEnd_inj gr
    rw [h0, matrixOfEnd_zero]
  · right
    apply matrixOfEnd_inj gr
    rw [h1, matrixOfEnd_id]

lemma Fm_noniso_of_ne {m n : ℕ} (h : Nonempty (Fm gr m ≅ Fm gr n)) : m = n := by
  rcases h with ⟨iso⟩
  have hEqObj : (FmObj gr m (A gr)).obj ≃ₗ[R] (FmObj gr n (A gr)).obj :=
    LinearEquiv.ofLinearMap ((iso.hom.hom.app (A gr)).hom.hom) ((iso.inv.hom.app (A gr)).hom.hom)
      (by
        apply LinearMap.ext; intro x
        have hcomp : ((iso.inv ≫ iso.hom).hom.app (A gr)).hom.hom x = x := by
          rw [iso.inv_hom_id]; rfl
        exact hcomp)
      (by
        apply LinearMap.ext; intro x
        have hcomp : ((iso.hom ≫ iso.inv).hom.app (A gr)).hom.hom x = x := by
          rw [iso.hom_inv_id]; rfl
        exact hcomp)
  let eR : (Fin m → ResField gr) ≃ₗ[R] (Fin n → ResField gr) :=
    (fmAEquiv gr m).trans (hEqObj.trans (fmAEquiv gr n).symm)
  let eK : (Fin m → ResField gr) ≃ₗ[ResField gr] (Fin n → ResField gr) :=
    { toFun := eR
      invFun := eR.symm
      left_inv := eR.left_inv
      right_inv := eR.right_inv
      map_add' := eR.map_add
      map_smul' := fun c v => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        change eR (r • v) = r • eR v
        exact eR.map_smul r v }
  have hfr := LinearEquiv.finrank_eq eK
  simp only [Module.finrank_fin_fun] at hfr
  exact hfr

theorem not_hasFinitelyManyIndecomposables_C4 (gr : GoodRing R) :
    ¬ HasFinitelyManyIndecomposables (C4 R) := by
  rintro ⟨s, hs⟩
  have hrep : ∀ m : ℕ, ∃ Y ∈ s, Nonempty (Fm gr (m + 1) ≅ Y) :=
    fun m => hs (Fm gr (m + 1)) (Fm_isIndecomposable gr (Nat.succ_pos m))
  let f : ℕ → {Y : C4 R // Y ∈ s} := fun m => ⟨(hrep m).choose, (hrep m).choose_spec.1⟩
  have hinj : Function.Injective f := by
    intro m₁ m₂ h
    have heq : (hrep m₁).choose = (hrep m₂).choose := congrArg Subtype.val h
    rcases (hrep m₁).choose_spec.2 with ⟨iso₁⟩
    rcases (hrep m₂).choose_spec.2 with ⟨iso₂⟩
    rw [← heq] at iso₂
    have hmn := Fm_noniso_of_ne gr ⟨iso₁.trans iso₂.symm⟩
    omega
  exact absurd (Finite.of_injective f hinj) (not_finite_iff_infinite.mpr inferInstance)

end Construction

/-! ### Instantiation for every DVR `O` and every `r ≥ 2` -/

noncomputable def goodRingOfDVR (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (r : ℕ) (hr : 2 ≤ r) :
    GoodRing (O ⧸ (IsLocalRing.maximalIdeal O ^ r)) := by
  have hex := IsDiscreteValuationRing.exists_irreducible O
  let ϖ : O := hex.choose
  have hϖ : Irreducible ϖ := hex.choose_spec
  have hspan : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let q : O →+* (O ⧸ (IsLocalRing.maximalIdeal O ^ r)) := Ideal.Quotient.mk _
  have hpow : IsLocalRing.maximalIdeal O ^ r = Ideal.span {ϖ ^ r} := by
    rw [hspan, Ideal.span_singleton_pow]
  refine ⟨q ϖ, ?_, ?_, ?_⟩
  · rw [Ideal.isMaximal_iff]
    constructor
    · intro h1
      rw [Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨c, hc⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hsub : (1 : O) - ϖ * b ∈ IsLocalRing.maximalIdeal O ^ r := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul]
        exact sub_eq_zero.mpr hc
      have h1m : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
        have hle : IsLocalRing.maximalIdeal O ^ r ≤ IsLocalRing.maximalIdeal O :=
          Ideal.pow_le_self (by omega : r ≠ 0)
        have hϖm : ϖ ∈ IsLocalRing.maximalIdeal O := by
          rw [hspan]; exact Ideal.subset_span (Set.mem_singleton ϖ)
        have hsum := Ideal.add_mem _ (hle hsub) (Ideal.mul_mem_right b _ hϖm)
        simp only [sub_add_cancel] at hsum
        exact hsum
      exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    · intro J x hle hx hxJ
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : a ∉ IsLocalRing.maximalIdeal O := by
        intro ham
        apply hx
        have ham' : a ∈ Ideal.span {ϖ} := by rwa [← hspan]
        rw [Ideal.mem_span_singleton] at ham' ⊢
        rcases ham' with ⟨b, rfl⟩
        exact ⟨q b, map_mul q ϖ b⟩
      have hu : IsUnit a := by
        by_contra hnu
        exact ha (IsLocalRing.mem_maximalIdeal a |>.mpr hnu)
      rcases hu.exists_right_inv with ⟨u, hu'⟩
      have h1 : (1 : O ⧸ IsLocalRing.maximalIdeal O ^ r) = q a * q u := by
        rw [← map_mul, hu', map_one]
      rw [h1]
      exact J.mul_mem_right (q u) hxJ
  · rw [Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hsub : ϖ - ϖ ^ 2 * a ∈ IsLocalRing.maximalIdeal O ^ r := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow]
      exact sub_eq_zero.mpr hc
    rw [hpow, Ideal.mem_span_singleton] at hsub
    rcases hsub with ⟨b, hb⟩
    have hr1 : ϖ * ϖ ^ (r - 1) = ϖ ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h1 : ϖ * 1 = ϖ * (ϖ * a + ϖ ^ (r - 1) * b) := by
      calc ϖ * 1 = ϖ := mul_one ϖ
        _ = ϖ ^ 2 * a + (ϖ - ϖ ^ 2 * a) := by ring
        _ = ϖ ^ 2 * a + ϖ ^ r * b := by rw [hb]
        _ = ϖ ^ 2 * a + (ϖ * ϖ ^ (r - 1)) * b := by rw [hr1]
        _ = ϖ * (ϖ * a + ϖ ^ (r - 1) * b) := by ring
    have hcancel := mul_left_cancel₀ hϖ.ne_zero h1
    have hunit : IsUnit ϖ := by
      have hr2 : ϖ ^ (r - 1) = ϖ * ϖ ^ (r - 2) := by
        rw [← pow_succ']; congr 1; omega
      refine isUnit_iff_exists_inv.mpr ⟨a + ϖ ^ (r - 2) * b, ?_⟩
      rw [mul_add, ← mul_assoc, ← hr2]
      exact hcancel.symm
    exact hϖ.not_isUnit hunit
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_span_singleton] at hx ⊢
    rcases hx with ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hsub : a * ϖ - ϖ ^ 2 * b ∈ IsLocalRing.maximalIdeal O ^ r := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_pow]
      exact sub_eq_zero.mpr hc
    rw [hpow, Ideal.mem_span_singleton] at hsub
    rcases hsub with ⟨d, hd⟩
    have hr1 : ϖ * ϖ ^ (r - 1) = ϖ ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h1 : ϖ * a = ϖ * (ϖ * b + ϖ ^ (r - 1) * d) := by
      calc ϖ * a = a * ϖ := mul_comm ϖ a
        _ = ϖ ^ 2 * b + (a * ϖ - ϖ ^ 2 * b) := by ring
        _ = ϖ ^ 2 * b + ϖ ^ r * d := by rw [hd]
        _ = ϖ ^ 2 * b + (ϖ * ϖ ^ (r - 1)) * d := by rw [hr1]
        _ = ϖ * (ϖ * b + ϖ ^ (r - 1) * d) := by ring
    have ha := mul_left_cancel₀ hϖ.ne_zero h1
    have hr2 : ϖ ^ (r - 1) = ϖ * ϖ ^ (r - 2) := by
      rw [← pow_succ']; congr 1; omega
    refine ⟨q (b + ϖ ^ (r - 2) * d), ?_⟩
    rw [← map_mul]
    congr 1
    rw [ha, hr2]
    ring

theorem all_dvr_fail (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (r : ℕ) (hr : 2 ≤ r) :
    ¬ HasFinitelyManyIndecomposables
      (IteratedFunCat (O ⧸ (IsLocalRing.maximalIdeal O ^ r)) 2).Obj :=
  not_hasFinitelyManyIndecomposables_C4 (goodRingOfDVR O r hr)

lemma finite_residueField_powerSeries_zmod2 :
    Finite (IsLocalRing.ResidueField (PowerSeries (ZMod 2))) := by
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := ZMod 2)) =
      IsLocalRing.maximalIdeal (PowerSeries (ZMod 2)) := by
    ext φ
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  have hsurj : Function.Surjective (PowerSeries.constantCoeff (R := ZMod 2)) :=
    fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  have e : IsLocalRing.ResidueField (PowerSeries (ZMod 2)) ≃+* ZMod 2 :=
    (Ideal.quotientEquivAlgOfEq (ZMod 2) hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hsurj)
  exact Finite.of_equiv (ZMod 2) e.symm.toEquiv

end OMA.Mo415149Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415149.main) := by
  intro hmain
  have : Finite (IsLocalRing.ResidueField (PowerSeries (ZMod 2))) :=
    OMA.Mo415149Proof.finite_residueField_powerSeries_zmod2
  have h := (hmain (PowerSeries (ZMod 2)) 2 le_rfl).2 2
  exact OMA.Mo415149Proof.all_dvr_fail (PowerSeries (ZMod 2)) 2 le_rfl h
