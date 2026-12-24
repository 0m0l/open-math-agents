import OMAStatements.S_arxiv_2503_11988
import Mathlib

namespace OMA_H_O
open OMA.S_arxiv_2503_11988
open scoped Matrix

lemma tw {G : Type} [Group G] (θ : G →* G) (a b : G) :
    twistConj θ a 1 = twistConj θ b 1 ↔ θ (a⁻¹ * b) = a⁻¹ * b := by
  unfold twistConj
  rw [map_mul, map_inv, mul_one, mul_one]
  constructor
  · intro h
    have h2 : a * (θ a)⁻¹ * θ b = b := by rw [h]; group
    calc (θ a)⁻¹ * θ b = a⁻¹ * (a * (θ a)⁻¹ * θ b) := by group
      _ = a⁻¹ * b := by rw [h2]
  · intro h
    have h2 : θ b = θ a * (a⁻¹ * b) := by rw [← h]; group
    rw [h2]; group

lemma detsplit {F 𝔤 : Type} [Field F] [AddCommGroup 𝔤] [Module F 𝔤] [FiniteDimensional F 𝔤]
    (𝔪 𝔳 : Submodule F 𝔤) (D : 𝔤 →ₗ[F] 𝔤) (hD : Function.Injective D)
    (hs : 𝔳 ⊔ 𝔪 ⊔ Submodule.map D 𝔳 = ⊤) (h1 : Disjoint 𝔳 𝔪)
    (h2 : Disjoint (𝔳 ⊔ 𝔪) (Submodule.map D 𝔳))
    (T : 𝔤 →ₗ[F] 𝔤) (A B : 𝔳 →ₗ[F] 𝔳) (hA : ∀ v : 𝔳, T v = (A v : 𝔤))
    (hB : ∀ v : 𝔳, T (D v) = D (B v : 𝔤)) (hm : ∀ m ∈ 𝔪, T m = m) :
    LinearMap.det T = LinearMap.det A * LinearMap.det B := by
  let Φ : (𝔳 × 𝔪 × 𝔳) →ₗ[F] 𝔤 := 𝔳.subtype.coprod (𝔪.subtype.coprod (D ∘ₗ 𝔳.subtype))
  have hΦ : ∀ p, Φ p = (p.1 : 𝔤) + ((p.2.1 : 𝔤) + D p.2.2) := fun p => rfl
  have hb : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨v, m, w⟩ h
      rw [hΦ] at h
      simp only at h
      have h3 : D (w : 𝔤) = 0 := by
        apply Submodule.disjoint_def.1 h2 _ _ (Submodule.mem_map_of_mem w.2)
        have : D (w : 𝔤) = -((v : 𝔤) + m) := by
          rw [eq_neg_iff_add_eq_zero, ← h]; abel
        rw [this]
        exact neg_mem (add_mem (Submodule.mem_sup_left v.2) (Submodule.mem_sup_right m.2))
      have hw : (w : 𝔤) = 0 := hD (by rw [h3, map_zero])
      rw [h3, add_zero] at h
      have hv : (v : 𝔤) = 0 := by
        apply Submodule.disjoint_def.1 h1 _ v.2
        rw [eq_neg_of_add_eq_zero_left h]
        exact neg_mem m.2
      rw [hv, zero_add] at h
      ext <;> simp [hv, hw, h]
    · intro x
      have hx : x ∈ 𝔳 ⊔ 𝔪 ⊔ Submodule.map D 𝔳 := by rw [hs]; trivial
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨v, hv, m, hm, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨(⟨v, hv⟩, ⟨m, hm⟩, ⟨w, hw⟩), by rw [hΦ, add_assoc]⟩
  let e := LinearEquiv.ofBijective Φ hb
  have hc : T = (e : (𝔳 × 𝔪 × 𝔳) →ₗ[F] 𝔤) ∘ₗ (A.prodMap ((LinearMap.id : 𝔪 →ₗ[F] 𝔪).prodMap B)) ∘ₗ (e.symm : 𝔤 →ₗ[F] _) := by
    ext x
    obtain ⟨p, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change T (Φ p) = Φ (A p.1, p.2.1, B p.2.2)
    rw [hΦ, hΦ, map_add, map_add, hA, hB, hm _ p.2.1.2]
  rw [hc, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

lemma detsc {F V : Type} [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V) (c : F)
    (h : ∀ v, T v = c • v) : LinearMap.det T = c ^ Module.finrank F V := by
  have : T = c • LinearMap.id := LinearMap.ext h
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]

lemma ad_mul {n : ℕ} {F : Type} [Field F] (g h : Matrix.GeneralLinearGroup (Fin n) F)
    (X : Matrix (Fin n) (Fin n) F) : matAd g (matAd h X) = matAd (g * h) X := by
  change g.val * (h.val * X * h⁻¹.val) * g⁻¹.val = (g * h).val * X * (g * h)⁻¹.val
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

lemma ad_one {n : ℕ} {F : Type} [Field F] 
    (X : Matrix (Fin n) (Fin n) F) : matAd 1 X = X := by
  change (1 : Matrix.GeneralLinearGroup (Fin n) F).val * X * (1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹.val = X
  simp

lemma det_ad {n : ℕ} {F : Type} [Field F] (g : Matrix.GeneralLinearGroup (Fin n) F) :
    LinearMap.det (matAd g) = 1 := by
  let L : Matrix (Fin n) (Fin n) F ≃ₗ[F] (Fin n × Fin n → F) := (LinearEquiv.curry F F (Fin n) (Fin n)).symm
  have h : (L : Matrix (Fin n) (Fin n) F →ₗ[F] _) ∘ₗ matAd g ∘ₗ (L.symm : _ →ₗ[F] Matrix (Fin n) (Fin n) F) =
      Matrix.toLin' (Matrix.kroneckerMap (· * ·) g.val (g⁻¹.val)ᵀ) := by
    apply LinearMap.ext; intro X
    funext p
    obtain ⟨i, j⟩ := p
    rw [Matrix.toLin'_apply]
    change ∑ l, (∑ k, g.val i k * X (k, l)) * g⁻¹.val l j = ∑ q : Fin n × Fin n, (g.val i q.1 * g⁻¹.val q.2 j) * X q
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← LinearMap.det_conj (matAd g) L, h, LinearMap.det_toLin', Matrix.det_kronecker, Matrix.det_transpose,
    ← mul_pow, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]
  simp

lemma part3 (F : Type) [Field F] (𝔤 : Type) [AddCommGroup 𝔤] [Module F 𝔤] [FiniteDimensional F 𝔤]
      (dθ : 𝔤 →ₗ[F] 𝔤) (hi : ∀ v : 𝔤, dθ (dθ v) = v)
      (𝔪 𝔳 𝔭 : Submodule F 𝔤) (h0 : 𝔪 ⊓ 𝔳 = ⊥) (hp : 𝔪 ⊔ 𝔳 = 𝔭) (hm : Submodule.map dθ 𝔪 = 𝔪)
      (hd : Module.finrank F 𝔤 = Module.finrank F 𝔪 + 2 * Module.finrank F 𝔳) :
        ((𝔭 ⊔ Submodule.map dθ 𝔭 = ⊤ ↔ 𝔭 ⊓ Submodule.map dθ 𝔭 = 𝔪) ∧
          (𝔭 ⊔ Submodule.map dθ 𝔭 = ⊤ →
            𝔳 ⊔ 𝔪 ⊔ Submodule.map dθ 𝔳 = ⊤ ∧
            Disjoint 𝔳 𝔪 ∧ Disjoint (𝔳 ⊔ 𝔪) (Submodule.map dθ 𝔳))) := by
  have inj : Function.Injective dθ := Function.LeftInverse.injective hi
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq 𝔪 𝔳
  rw [h0, hp, finrank_bot] at d1
  have d2 := Submodule.finrank_sup_add_finrank_inf_eq 𝔭 (Submodule.map dθ 𝔭)
  have d3 : Module.finrank F (Submodule.map dθ 𝔭) = Module.finrank F 𝔭 := (Submodule.equivMapOfInjective dθ inj 𝔭).finrank_eq.symm
  have hmp : 𝔪 ≤ 𝔭 := hp ▸ le_sup_left
  have hle : 𝔪 ≤ 𝔭 ⊓ Submodule.map dθ 𝔭 := le_inf hmp (hm ▸ Submodule.map_mono hmp)
  have iff1 : 𝔭 ⊔ Submodule.map dθ 𝔭 = ⊤ ↔ 𝔭 ⊓ Submodule.map dθ 𝔭 = 𝔪 := by
    constructor
    · intro h
      rw [h, finrank_top] at d2
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    · intro h
      rw [h] at d2
      exact Submodule.eq_top_of_finrank_eq (by omega)
  refine ⟨iff1, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [← h, ← hp, Submodule.map_sup, hm]
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_left le_sup_left)) (le_sup_of_le_right le_sup_right)
    · exact sup_le (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_left le_sup_left))
        (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  · rw [disjoint_iff, inf_comm]; exact h0
  · rw [sup_comm, hp, Submodule.disjoint_def]
    intro x hx hx2
    have hxm : x ∈ 𝔪 := by
      rw [← iff1.1 h]
      exact ⟨hx, Submodule.map_mono (hp ▸ le_sup_right) hx2⟩
    rw [← hm] at hxm
    obtain ⟨a, ha, rfl⟩ := hxm
    obtain ⟨b, hb, hab⟩ := hx2
    have := inj hab
    subst this
    have : b ∈ 𝔪 ⊓ 𝔳 := ⟨ha, hb⟩
    rw [h0, Submodule.mem_bot] at this
    rw [this, map_zero]

lemma absone (x : ℝ) (h : 0 ≤ x) (h2 : x * x = 1) : x = 1 := by nlinarith

end OMA_H_O

open OMA.S_arxiv_2503_11988 OMA_H_O in
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11988.main := by
  refine ⟨?_, part3, ?_, ?_⟩
  · intro G _ θ hθ H
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx a
      have hx : θ x = x⁻¹ := hx
      change x * θ (x * θ a * x⁻¹) * x⁻¹ = a
      rw [map_mul, map_mul, map_inv, hx, hθ]; group
    · intro g x hx
      have hx : θ x = x⁻¹ := hx
      change θ (g * x * (θ g)⁻¹) = (g * x * (θ g)⁻¹)⁻¹
      rw [map_mul, map_mul, map_inv, hx, hθ]; group
    · intro g x _ a
      change (g * x * (θ g)⁻¹) * θ a * (g * x * (θ g)⁻¹)⁻¹ = g * (x * θ (g⁻¹ * a * g) * x⁻¹) * g⁻¹
      rw [map_mul, map_mul, map_inv]; group
    · intro g A
      ext a
      have key : twistInv θ (twistConj θ g 1) a = g * θ (g⁻¹ * a * g) * g⁻¹ := by
        change (g * 1 * (θ g)⁻¹) * θ a * (g * 1 * (θ g)⁻¹)⁻¹ = _
        rw [map_mul, map_mul, map_inv]; group
      constructor
      · rintro ⟨ha, h⟩
        rw [key] at h
        refine ⟨ha, g⁻¹ * a * g, ⟨trivial, ?_⟩, by group⟩
        calc θ (g⁻¹ * a * g) = g⁻¹ * (g * θ (g⁻¹ * a * g) * g⁻¹) * g := by group
          _ = _ := by rw [h]
      · rintro ⟨ha, h, hh, rfl⟩
        refine ⟨ha, ?_⟩
        have hh2 : θ h = h := hh.2
        rw [key, show g⁻¹ * (g * h * g⁻¹) * g = h by group, hh2]
    · let f : (G ⧸ H) → {x : G // ∃ g : G, twistConj θ g 1 = x} := fun q =>
        Quotient.liftOn' q (fun g => ⟨twistConj θ g 1, g, rfl⟩) (fun a b h =>
          Subtype.ext ((tw θ a b).2 (QuotientGroup.leftRel_apply.1 h).2))
      have hf : Function.Bijective f := by
        constructor
        · intro a b
          induction a using QuotientGroup.induction_on
          induction b using QuotientGroup.induction_on
          intro h
          exact QuotientGroup.eq.2 ⟨trivial, (tw θ _ _).1 (congrArg Subtype.val h)⟩
        · rintro ⟨_, g, rfl⟩
          exact ⟨QuotientGroup.mk g, rfl⟩
      exact ⟨Equiv.ofBijective f hf, fun g => rfl⟩
    · intro x _ P M V hM hV _ sM sV hu hf
      have e1 : fixedSub (twistInv θ x) (P : Set G) =
          {p : G | ∃ m ∈ fixedSub (twistInv θ x) (M : Set G),
            ∃ v ∈ fixedSub (twistInv θ x) (V : Set G), p = m * v} := by
        ext p
        constructor
        · rintro ⟨hp, h⟩
          obtain ⟨m, hm, v, hv, rfl⟩ := hf p hp
          rw [map_mul] at h
          obtain ⟨a, b⟩ := hu _ (sM m hm) _ (sV v hv) _ hm _ hv h
          exact ⟨m, ⟨hm, a⟩, v, ⟨hv, b⟩, rfl⟩
        · rintro ⟨m, ⟨hm, a⟩, v, ⟨hv, b⟩, rfl⟩
          exact ⟨P.mul_mem (hM hm) (hV hv), by rw [map_mul, a, b]⟩
      refine ⟨e1, fun hsp => ?_⟩
      have e2 : fixedSub (twistInv θ x) (V : Set G) = {1} := by
        ext v
        constructor
        · rintro ⟨hv, h⟩
          have hvm : v ∈ M := hsp v (hV hv) (by rw [h]; exact hV hv)
          exact (hu v hvm 1 V.one_mem 1 M.one_mem v hv (by simp)).1
        · intro h
          rw [Set.mem_singleton_iff] at h
          subst h
          exact ⟨V.one_mem, map_one _⟩
      refine ⟨e2, ?_⟩
      rw [e1, e2]
      ext p
      constructor
      · rintro ⟨m, hm, v, hv, rfl⟩
        rw [Set.mem_singleton_iff] at hv
        rw [hv, mul_one]; exact hm
      · intro h
        exact ⟨p, h, 1, rfl, by simp⟩
  · intro n F _ G θ hθ 𝔤 had dθ hinv hint x hx dθx 𝔪 𝔳 hs h1 h2 A hAst hvst hmt hdet abs habs δ
    have hx : θ x = x⁻¹ := hx
    have hxx : ∀ v, dθx (dθx v) = v := by
      intro v
      apply Subtype.ext
      refine (congrArg (matAd x.val) (hint x (dθ v))).trans ?_
      rw [ad_mul, hinv, hx, ← Subgroup.coe_mul, mul_inv_cancel]
      exact ad_one _
    have hinj : Function.Injective dθx := Function.LeftInverse.injective hxx
    have key : ∀ (a : G) (ha : a ∈ A), δ a ha * δ (twistInv θ x a) (hAst a ha) = 1 := by
      intro a ha
      change abs _ * abs _ = 1
      rw [← map_mul]
      refine (congrArg abs ((detsplit 𝔪 𝔳 dθx hinj hs h1 h2 _ _ _ ?_ ?_ ?_).symm.trans (hdet a ha))).trans (map_one abs)
      · intro v; rfl
      · intro v
        apply Subtype.ext
        refine Eq.trans ?_ (congrArg (matAd x.val) (hint (twistInv θ x a) v.1)).symm
        change matAd a.val (matAd x.val (dθ v.1).val) = _
        rw [ad_mul, ad_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
        congr 3
        change a * x = x * θ (x * θ a * x⁻¹)
        rw [map_mul, map_mul, map_inv, hx, hθ]; group
      · intro m hm
        exact Subtype.ext (hmt a ha m hm)
    refine ⟨fun a ha => eq_inv_of_mul_eq_one_right (key a ha), fun a ha hfix => ?_⟩
    have hc : ∀ (b : G) (hb : b ∈ A), b = a → δ b hb = δ a ha := by
      rintro b hb rfl; rfl
    have k := key a ha
    rw [hc _ (hAst a ha) hfix] at k
    exact absone _ (habs _) k
  · intro n F _
    refine ⟨det_ad, ?_⟩
    intro r hr θ dθ P M 𝔭 𝔪 𝔳
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro g hg hθg i j hij
      by_cases hi : i.val < r
      · have h := P.inv_mem hθg
        exact h j i (hij.1 hi) hi
      · exact hg i j (by omega) (by omega)
    · rw [eq_top_iff]
      intro X _
      refine Submodule.mem_sup.2 ⟨Matrix.of fun i j => if r ≤ i.val ∧ j.val < r then 0 else X i j, ?_,
        Matrix.of fun i j => if r ≤ i.val ∧ j.val < r then X i j else 0, ?_, ?_⟩
      · intro i j hi hj
        simp [hi, hj]
      · refine ⟨-(Matrix.of fun i j => if r ≤ i.val ∧ j.val < r then X i j else 0)ᵀ, ?_, ?_⟩
        · intro i j hi hj
          have : ¬ (r ≤ j.val ∧ i.val < r) := by omega
          simp [this]
        · change -(-(Matrix.of fun i j => if r ≤ i.val ∧ j.val < r then X i j else 0)ᵀ)ᵀ = _
          simp
      · ext i j
        by_cases h : r ≤ i.val ∧ j.val < r <;> simp [h]
    · ext X
      constructor
      · rintro ⟨hX, Y, hY, rfl⟩ i j hij
        by_cases hi : i.val < r
        · change -(Y j i) = 0
          rw [hY j i (hij.1 hi) hi, neg_zero]
        · exact hX i j (by omega) (by omega)
      · intro hX
        refine ⟨fun i j hi hj => hX i j (by omega), -Xᵀ, fun i j hi hj => ?_, ?_⟩
        · change -(X j i) = 0
          rw [hX j i (by omega), neg_zero]
        · change -(-Xᵀ)ᵀ = X
          simp
    · intro lam mu abs habs a δ ha hθa
      have hl : (lam : F) ≠ 0 := lam.ne_zero
      have hmu : (mu : F) ≠ 0 := mu.ne_zero
      have e1 : δ a ha = abs (((lam : F) * (mu : F)⁻¹) ^ Module.finrank F 𝔳) := by
        refine congrArg abs (detsc _ _ ?_)
        intro X
        apply Subtype.ext
        ext i j
        change (Matrix.diagonal (fun i : Fin n => if i.val < r then (lam : F) else (mu : F)) * X.1 *
          Matrix.diagonal (fun i : Fin n => if i.val < r then ((lam⁻¹ : Fˣ) : F) else ((mu⁻¹ : Fˣ) : F))) i j =
          ((lam : F) * (mu : F)⁻¹) * X.1 i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h : i.val < r ∧ r ≤ j.val
        · rw [if_pos h.1, if_neg (by omega), Units.val_inv_eq_inv_val]; ring
        · rw [X.2 i j h]; ring
      have e2 : δ (θ a) hθa = abs (((lam : F) * (mu : F)⁻¹)⁻¹ ^ Module.finrank F 𝔳) := by
        refine congrArg abs (detsc _ _ ?_)
        intro X
        apply Subtype.ext
        ext i j
        change ((Matrix.diagonal (fun i : Fin n => if i.val < r then ((lam⁻¹ : Fˣ) : F) else ((mu⁻¹ : Fˣ) : F)))ᵀ * X.1 *
          (Matrix.diagonal (fun i : Fin n => if i.val < r then (lam : F) else (mu : F)))ᵀ) i j =
          ((lam : F) * (mu : F)⁻¹)⁻¹ * X.1 i j
        rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h : i.val < r ∧ r ≤ j.val
        · rw [if_pos h.1, if_neg (by omega), Units.val_inv_eq_inv_val, mul_inv, inv_inv]; ring
        · rw [X.2 i j h]; ring
      have e3 : δ (θ a) hθa = (δ a ha)⁻¹ := by
        rw [e1, e2, inv_pow, map_inv₀]
      refine ⟨e3, fun hfix => ?_⟩
      have hc : ∀ (b : Matrix.GeneralLinearGroup (Fin n) F) (hb : ∀ X ∈ 𝔳, matAd b X ∈ 𝔳), b = a → δ b hb = δ a ha := by
        rintro b hb rfl; rfl
      rw [hc _ _ hfix] at e3
      have hne : δ a ha ≠ 0 := by
        rw [e1]
        exact (map_ne_zero abs).2 (pow_ne_zero _ (mul_ne_zero hl (inv_ne_zero hmu)))
      refine absone _ (habs _) ?_
      nth_rewrite 2 [e3]
      exact mul_inv_cancel₀ hne
