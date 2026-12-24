import OMAStatements.S_mo_453217
import Mathlib

open CategoryTheory

namespace OMA_mo_453217_proof

section LinearCategory

private noncomputable def avg {k G C : Type*} [CommRing k] [Group G] [Fintype G]
    [Category C] [Preadditive C] [Linear k C]
    {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (u : k) (f : X ⟶ Y) : X ⟶ Y :=
  u • ∑ g : G, ρX g⁻¹ ≫ f ≫ ρY g

private lemma avg_equiv {k G C : Type*} [CommRing k] [Group G] [Fintype G]
    [Category C] [Preadditive C] [Linear k C]
    {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y))
    (hX : ρX 1 = 𝟙 X ∧ ∀ g h, ρX (g * h) = ρX h ≫ ρX g)
    (hY : ρY 1 = 𝟙 Y ∧ ∀ g h, ρY (g * h) = ρY h ≫ ρY g)
    (u : k) (f : X ⟶ Y) (h : G) :
    ρX h ≫ avg ρX ρY u f = avg ρX ρY u f ≫ ρY h := by
  have hρY_inv : ρY h⁻¹ ≫ ρY h = 𝟙 Y := by rw [← hY.2 h h⁻¹, mul_inv_cancel, hY.1]
  have hstep : ρX h ≫ avg ρX ρY u f ≫ ρY h⁻¹ = avg ρX ρY u f := by
    simp only [avg, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum, Preadditive.sum_comp]
    congr 1
    have hterm : ∀ g : G, ρX h ≫ (ρX g⁻¹ ≫ f ≫ ρY g) ≫ ρY h⁻¹ =
        ρX (h⁻¹ * g)⁻¹ ≫ f ≫ ρY (h⁻¹ * g) := fun g => by
      simp only [Category.assoc]
      have h1 : ρX h ≫ ρX g⁻¹ = ρX (h⁻¹ * g)⁻¹ := by
        rw [mul_inv_rev, inv_inv, hX.2 g⁻¹ h]
      have h2 : ρY g ≫ ρY h⁻¹ = ρY (h⁻¹ * g) := by
        rw [hY.2 h⁻¹ g]
      rw [← Category.assoc (ρX h), h1, h2]
    simp_rw [hterm]
    exact Finset.sum_equiv (Equiv.mulLeft h⁻¹) (fun _ => by simp) (fun _ _ => rfl)
  calc ρX h ≫ avg ρX ρY u f
      = (ρX h ≫ avg ρX ρY u f ≫ ρY h⁻¹) ≫ ρY h := by
          simp only [Category.assoc, hρY_inv, Category.comp_id]
    _ = avg ρX ρY u f ≫ ρY h := by rw [hstep]

private lemma avg_comp_right {k G C : Type*} [CommRing k] [Group G] [Fintype G]
    [Category C] [Preadditive C] [Linear k C]
    {X Y Z : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (ρZ : G → (Z ⟶ Z))
    (hZ : ρZ 1 = 𝟙 Z ∧ ∀ g h, ρZ (g * h) = ρZ h ≫ ρZ g)
    (u : k) (hu : u * (Nat.card G : k) = 1)
    (f : X ⟶ Y) (p : Y ⟶ Z) (hp : ∀ g, ρY g ≫ p = p ≫ ρZ g) (q : X ⟶ Z)
    (hf : f ≫ p = q) (hq : ∀ g, ρX g ≫ q = q ≫ ρZ g) :
    avg ρX ρY u f ≫ p = q := by
  simp only [avg, Linear.smul_comp, Preadditive.sum_comp]
  have hterm : ∀ g : G, (ρX g⁻¹ ≫ f ≫ ρY g) ≫ p = q := fun g => by
    have hρZ_inv : ρZ g⁻¹ ≫ ρZ g = 𝟙 Z := by rw [← hZ.2 g g⁻¹, mul_inv_cancel, hZ.1]
    calc (ρX g⁻¹ ≫ f ≫ ρY g) ≫ p
        = ρX g⁻¹ ≫ f ≫ (ρY g ≫ p) := by simp only [Category.assoc]
      _ = ρX g⁻¹ ≫ (f ≫ p) ≫ ρZ g := by rw [hp g]; simp only [Category.assoc]
      _ = (ρX g⁻¹ ≫ q) ≫ ρZ g := by rw [hf]; simp only [Category.assoc]
      _ = q ≫ (ρZ g⁻¹ ≫ ρZ g) := by rw [hq g⁻¹]; simp only [Category.assoc]
      _ = q := by rw [hρZ_inv, Category.comp_id]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, hu, one_smul]

private lemma avg_comp_left {k G C : Type*} [CommRing k] [Group G] [Fintype G]
    [Category C] [Preadditive C] [Linear k C]
    {X Y Z : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (ρZ : G → (Z ⟶ Z))
    (hX : ρX 1 = 𝟙 X ∧ ∀ g h, ρX (g * h) = ρX h ≫ ρX g)
    (u : k) (hu : u * (Nat.card G : k) = 1)
    (i : X ⟶ Y) (hi : ∀ g, ρX g ≫ i = i ≫ ρY g) (f : Y ⟶ Z) (q : X ⟶ Z)
    (hf : i ≫ f = q) (hq : ∀ g, ρX g ≫ q = q ≫ ρZ g) :
    i ≫ avg ρY ρZ u f = q := by
  simp only [avg, Linear.comp_smul, Preadditive.comp_sum]
  have hterm : ∀ g : G, i ≫ (ρY g⁻¹ ≫ f ≫ ρZ g) = q := fun g => by
    calc i ≫ (ρY g⁻¹ ≫ f ≫ ρZ g)
        = (i ≫ ρY g⁻¹) ≫ f ≫ ρZ g := by simp only [Category.assoc]
      _ = ρX g⁻¹ ≫ (i ≫ f) ≫ ρZ g := by rw [← hi g⁻¹]; simp only [Category.assoc]
      _ = ρX g⁻¹ ≫ q ≫ ρZ g := by rw [hf]
      _ = ρX g⁻¹ ≫ (ρX g ≫ q) := by rw [← hq g]
      _ = (ρX g⁻¹ ≫ ρX g) ≫ q := by simp only [Category.assoc]
      _ = q := by
          have : ρX g⁻¹ ≫ ρX g = 𝟙 X := by rw [← hX.2 g g⁻¹, mul_inv_cancel, hX.1]
          rw [this, Category.id_comp]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, hu, one_smul]

end LinearCategory

theorem main_proof (k : Type u) [CommRing k] (G : Type w) [Group G] [Fintype G] :
    (IsUnit (Nat.card G : k) →
      (∀ {C : Type v} [Category.{v} C] [Preadditive C] [Linear k C],
        let isAct (X : C) (ρ : G → (X ⟶ X)) : Prop := ρ 1 = 𝟙 X ∧ ∀ g h, ρ (g * h) = ρ h ≫ ρ g
        let isEquiv {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (f : X ⟶ Y) : Prop :=
          ∀ g, ρX g ≫ f = f ≫ ρY g
        let isChainMap {X Y : ℤ → C} (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1))
            (f : ∀ n, X n ⟶ Y n) : Prop :=
          ∀ n, f n ≫ dY n = dX n ≫ f (n + 1)
        let homotopic {X Y : ℤ → C} (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1))
            (f g : ∀ n, X n ⟶ Y n) : Prop :=
          ∃ h : ∀ n : ℤ, X (n + 1) ⟶ Y n,
            ∀ n : ℤ, f (n + 1) - g (n + 1) = dX (n + 1) ≫ h (n + 1) + h n ≫ dY n
        let eqHomotopic {X Y : ℤ → C} (ρX : ∀ n, G → (X n ⟶ X n)) (ρY : ∀ n, G → (Y n ⟶ Y n))
            (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1))
            (f g : ∀ n, X n ⟶ Y n) : Prop :=
          ∃ h : ∀ n : ℤ, X (n + 1) ⟶ Y n,
            (∀ n g, ρX (n + 1) g ≫ h n = h n ≫ ρY n g) ∧
            ∀ n : ℤ, f (n + 1) - g (n + 1) = dX (n + 1) ≫ h (n + 1) + h n ≫ dY n
        (∀ {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (p : X ⟶ Y),
          isAct X ρX → isAct Y ρY → isEquiv ρX ρY p →
          (∃ s : Y ⟶ X, s ≫ p = 𝟙 Y) → ∃ s' : Y ⟶ X, isEquiv ρY ρX s' ∧ s' ≫ p = 𝟙 Y) ∧
        (∀ {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (i : X ⟶ Y),
          isAct X ρX → isAct Y ρY → isEquiv ρX ρY i →
          (∃ r : Y ⟶ X, i ≫ r = 𝟙 X) → ∃ r' : Y ⟶ X, isEquiv ρY ρX r' ∧ i ≫ r' = 𝟙 X) ∧
        (∀ {P A B : C} (ρP : G → (P ⟶ P)) (ρA : G → (A ⟶ A)) (ρB : G → (B ⟶ B))
          (p : A ⟶ B) (f : P ⟶ B),
          isAct P ρP → isAct A ρA → isAct B ρB → isEquiv ρA ρB p → isEquiv ρP ρB f →
          (∃ l : P ⟶ A, l ≫ p = f) → ∃ l' : P ⟶ A, isEquiv ρP ρA l' ∧ l' ≫ p = f) ∧
        (∀ {I A B : C} (ρI : G → (I ⟶ I)) (ρA : G → (A ⟶ A)) (ρB : G → (B ⟶ B))
          (i : A ⟶ B) (f : A ⟶ I),
          isAct I ρI → isAct A ρA → isAct B ρB → isEquiv ρA ρB i → isEquiv ρA ρI f →
          (∃ e : B ⟶ I, i ≫ e = f) → ∃ e' : B ⟶ I, isEquiv ρB ρI e' ∧ i ≫ e' = f) ∧
        (∀ {X Y : ℤ → C} (ρX : ∀ n, G → (X n ⟶ X n)) (ρY : ∀ n, G → (Y n ⟶ Y n))
          (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (f : ∀ n, X n ⟶ Y n),
          (∀ n, isAct (X n) (ρX n)) → (∀ n, isAct (Y n) (ρY n)) →
          (∀ n, isEquiv (ρX n) (ρX (n + 1)) (dX n)) → (∀ n, isEquiv (ρY n) (ρY (n + 1)) (dY n)) →
          (∀ n, isEquiv (ρX n) (ρY n) (f n)) →
          (eqHomotopic ρX ρY dX dY f (fun _ => 0) ↔ homotopic dX dY f (fun _ => 0))) ∧
        (∀ {X Y : ℤ → C} (ρX : ∀ n, G → (X n ⟶ X n)) (ρY : ∀ n, G → (Y n ⟶ Y n))
          (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (α : ∀ n, X n ⟶ Y n),
          (∀ n, isAct (X n) (ρX n)) → (∀ n, isAct (Y n) (ρY n)) →
          (∀ n, isEquiv (ρX n) (ρX (n + 1)) (dX n)) → (∀ n, isEquiv (ρY n) (ρY (n + 1)) (dY n)) →
          isChainMap dX dY α →
          (∀ g : G, homotopic dX dY (fun n => ρX n g⁻¹ ≫ α n ≫ ρY n g) α) →
          ∃ β : ∀ n, X n ⟶ Y n, isChainMap dX dY β ∧ (∀ n, isEquiv (ρX n) (ρY n) (β n)) ∧
            homotopic dX dY β α)) ∧
      (∀ (X : ℤ → Type v) [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
        [∀ n, DistribMulAction G (X n)] [∀ n, SMulCommClass G k (X n)]
        (d : ∀ n : ℤ, X n →ₗ[k] X (n + 1)),
        (∀ n, (d (n + 1)).comp (d n) = 0) →
        ∀ (hdg : ∀ n (g : G) x, d n (g • x) = g • d n x) (n : ℤ),
        let invSub (m : ℤ) : Submodule k (X m) :=
          { carrier := { x | ∀ g : G, g • x = x }
            add_mem' := fun ha hb g => by rw [smul_add, ha g, hb g]
            zero_mem' := fun g => smul_zero g
            smul_mem' := fun c _ hx g => by rw [smul_comm, hx g] }
        let Z_inv : Submodule k (invSub (n + 1)) :=
          LinearMap.ker ((d (n + 1)).restrict (p := invSub (n + 1)) (q := invSub (n + 1 + 1))
            (fun x hx g => by rw [← hdg, hx g]))
        let B_inv : Submodule k Z_inv :=
          Submodule.comap Z_inv.subtype
            (LinearMap.range ((d n).restrict (p := invSub n) (q := invSub (n + 1))
              (fun x hx g => by rw [← hdg, hx g])))
        let H_n := LinearMap.ker (d (n + 1)) ⧸
          Submodule.comap (LinearMap.ker (d (n + 1))).subtype (LinearMap.range (d n))
        let H_inv : Submodule k H_n :=
          { carrier := { q | ∀ g : G, ∃ x : LinearMap.ker (d (n + 1)),
              Submodule.Quotient.mk x = q ∧
              Submodule.Quotient.mk (⟨g • x.1, by
                rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ :
                LinearMap.ker (d (n + 1))) = q }
            add_mem' := fun ha hb g => by
              obtain ⟨x, hx1, hx2⟩ := ha g
              obtain ⟨y, hy1, hy2⟩ := hb g
              exact ⟨x + y, by rw [Submodule.Quotient.mk_add, hx1, hy1], by
                rw [show (⟨g • (x + y).1, _⟩ : LinearMap.ker (d (n + 1))) =
                    ⟨g • x.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ +
                    ⟨g • y.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp y.2, smul_zero]⟩
                    from Subtype.ext (smul_add g x.1 y.1),
                  Submodule.Quotient.mk_add, hx2, hy2]⟩
            zero_mem' := fun g => ⟨0, rfl, by congr 1; exact Subtype.ext (smul_zero g)⟩
            smul_mem' := fun c _ ha g => by
              obtain ⟨x, hx1, hx2⟩ := ha g
              exact ⟨c • x, by rw [Submodule.Quotient.mk_smul, hx1], by
                rw [show (⟨g • (c • x).1, _⟩ : LinearMap.ker (d (n + 1))) =
                    c • ⟨g • x.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩
                    from Subtype.ext (smul_comm g c x.1),
                  Submodule.Quotient.mk_smul, hx2]⟩ }
        ∃ e : (Z_inv ⧸ B_inv) ≃ₗ[k] H_inv,
          ∀ z : Z_inv, (e (Submodule.Quotient.mk z)).1 =
            Submodule.Quotient.mk ⟨z.1.1, congrArg Subtype.val z.2⟩)) ∧
    (let act : Multiplicative (ZMod 2) → (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        fun g => if Multiplicative.toAdd g = 0 then LinearMap.id
                 else { toFun := fun p => (p.2, p.1), map_add' := fun _ _ => rfl,
                        map_smul' := fun _ _ => rfl }
     let p : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => x.1 + x.2, map_add' := fun x y => by dsimp; ring,
          map_smul' := fun c x => by dsimp; ring }
     (∀ g x, p (act g x) = p x) ∧
     (∃ s : ZMod 2 →ₗ[ZMod 2] (ZMod 2 × ZMod 2), p.comp s = LinearMap.id) ∧
     (¬ ∃ s : ZMod 2 →ₗ[ZMod 2] (ZMod 2 × ZMod 2),
       (∀ g c, act g (s c) = s c) ∧ p.comp s = LinearMap.id) ∧
     (¬ ∀ c : ZMod 2, ∃ x : ZMod 2 × ZMod 2, (∀ g, act g x = x) ∧ p x = c)) := by
  refine ⟨?_, ?_⟩
  · intro hunit
    obtain ⟨unitG, hunitG⟩ := hunit
    let u : k := (unitG⁻¹ : kˣ)
    have hu : u * (Nat.card G : k) = 1 := by
      rw [← hunitG]; exact unitG.inv_mul
    refine ⟨?_, ?_⟩
    · intro C _ _ _ isAct isEquiv isChainMap homotopic eqHomotopic
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro X Y ρX ρY p hX hY hp ⟨s, hs⟩
        exact ⟨avg ρY ρX u s, avg_equiv ρY ρX hY hX u s,
          avg_comp_right ρY ρX ρY hY u hu s p hp (𝟙 Y) hs (fun g => by simp)⟩
      · rintro X Y ρX ρY i hX hY hi ⟨r, hr⟩
        exact ⟨avg ρY ρX u r, avg_equiv ρY ρX hY hX u r,
          avg_comp_left ρX ρY ρX hX u hu i hi r (𝟙 X) hr (fun g => by simp)⟩
      · rintro P A B ρP ρA ρB p f hP hA hB hp hf ⟨l, hl⟩
        exact ⟨avg ρP ρA u l, avg_equiv ρP ρA hP hA u l,
          avg_comp_right ρP ρA ρB hB u hu l p hp f hl hf⟩
      · rintro I A B ρI ρA ρB i f hI hA hB hi hf ⟨e, he⟩
        exact ⟨avg ρB ρI u e, avg_equiv ρB ρI hB hI u e,
          avg_comp_left ρA ρB ρI hA u hu i hi e f he hf⟩
      · rintro X Y ρX ρY dX dY f hX hY hdX hdY hf
        constructor
        · rintro ⟨h, _, hh⟩; exact ⟨h, hh⟩
        · rintro ⟨h, hh⟩
          simp only [sub_zero] at hh
          let h' : ∀ n : ℤ, X (n + 1) ⟶ Y n := fun n => avg (ρX (n + 1)) (ρY n) u (h n)
          refine ⟨h', fun n g => avg_equiv (ρX (n + 1)) (ρY n) (hX (n + 1)) (hY n) u (h n) g,
            fun n => ?_⟩
          rw [sub_zero]
          have hterm : ∀ g : G,
              dX (n + 1) ≫ (ρX (n + 1 + 1) g⁻¹ ≫ h (n + 1) ≫ ρY (n + 1) g) +
                (ρX (n + 1) g⁻¹ ≫ h n ≫ ρY n g) ≫ dY n = f (n + 1) := fun g => by
            have h1 : dX (n + 1) ≫ ρX (n + 1 + 1) g⁻¹ = ρX (n + 1) g⁻¹ ≫ dX (n + 1) :=
              (hdX (n + 1) g⁻¹).symm
            have h2 : ρY n g ≫ dY n = dY n ≫ ρY (n + 1) g := hdY n g
            have hρY_inv : ρY (n + 1) g⁻¹ ≫ ρY (n + 1) g = 𝟙 (Y (n + 1)) := by
              rw [← (hY (n + 1)).2 g g⁻¹, mul_inv_cancel, (hY (n + 1)).1]
            calc dX (n + 1) ≫ (ρX (n + 1 + 1) g⁻¹ ≫ h (n + 1) ≫ ρY (n + 1) g) +
                  (ρX (n + 1) g⁻¹ ≫ h n ≫ ρY n g) ≫ dY n
                = ρX (n + 1) g⁻¹ ≫ (dX (n + 1) ≫ h (n + 1) + h n ≫ dY n) ≫ ρY (n + 1) g := by
                    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
                    rw [← Category.assoc (dX (n + 1)), h1, Category.assoc, h2]
              _ = (ρX (n + 1) g⁻¹ ≫ f (n + 1)) ≫ ρY (n + 1) g := by
                    rw [← hh n]; simp only [Category.assoc]
              _ = f (n + 1) ≫ (ρY (n + 1) g⁻¹ ≫ ρY (n + 1) g) := by
                    rw [hf (n + 1) g⁻¹]; simp only [Category.assoc]
              _ = f (n + 1) := by rw [hρY_inv, Category.comp_id]
          simp only [h', avg, Linear.comp_smul, Linear.smul_comp,
            Preadditive.comp_sum, Preadditive.sum_comp, ← smul_add, ← Finset.sum_add_distrib]
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            ← Nat.cast_smul_eq_nsmul k, smul_smul, hu, one_smul]
      · rintro X Y ρX ρY dX dY α hX hY hdX hdY hα hfix
        let β : ∀ n : ℤ, X n ⟶ Y n := fun n => avg (ρX n) (ρY n) u (α n)
        refine ⟨β, ?_, fun n g => avg_equiv (ρX n) (ρY n) (hX n) (hY n) u (α n) g, ?_⟩
        · intro n
          simp only [β, avg, Linear.smul_comp, Linear.comp_smul,
            Preadditive.sum_comp, Preadditive.comp_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          calc (ρX n g⁻¹ ≫ α n ≫ ρY n g) ≫ dY n
              = ρX n g⁻¹ ≫ α n ≫ (ρY n g ≫ dY n) := by simp only [Category.assoc]
            _ = ρX n g⁻¹ ≫ (α n ≫ dY n) ≫ ρY (n + 1) g := by rw [hdY n g]; simp only [Category.assoc]
            _ = (ρX n g⁻¹ ≫ dX n) ≫ α (n + 1) ≫ ρY (n + 1) g := by rw [hα n]; simp only [Category.assoc]
            _ = dX n ≫ (ρX (n + 1) g⁻¹ ≫ α (n + 1) ≫ ρY (n + 1) g) := by
                  rw [hdX n g⁻¹]; simp only [Category.assoc]
        · let hg (g : G) : ∀ n : ℤ, X (n + 1) ⟶ Y n := (hfix g).choose
          have hhg : ∀ (g : G) (n : ℤ),
              (ρX (n + 1) g⁻¹ ≫ α (n + 1) ≫ ρY (n + 1) g) - α (n + 1) =
                dX (n + 1) ≫ hg g (n + 1) + hg g n ≫ dY n :=
            fun g => (hfix g).choose_spec
          let H : ∀ n : ℤ, X (n + 1) ⟶ Y n := fun n => u • ∑ g : G, hg g n
          refine ⟨H, fun n => ?_⟩
          have hsum_eq : β (n + 1) - α (n + 1) =
              u • ∑ g : G, ((ρX (n + 1) g⁻¹ ≫ α (n + 1) ≫ ρY (n + 1) g) - α (n + 1)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k,
              smul_sub, smul_smul, hu, one_smul]
            rfl
          rw [hsum_eq]
          simp_rw [hhg]
          simp only [H, Linear.comp_smul, Linear.smul_comp,
            Preadditive.comp_sum, Preadditive.sum_comp, ← smul_add, ← Finset.sum_add_distrib]
    · intro X _ _ _ _ d hd2 hdg n invSub Z_inv B_inv H_n H_inv
      let φ_pre : Z_inv →ₗ[k] H_inv :=
        { toFun := fun z => ⟨Submodule.Quotient.mk ⟨z.1.1, congrArg Subtype.val z.2⟩,
            fun g => ⟨⟨z.1.1, congrArg Subtype.val z.2⟩, rfl, by
              congr 1; exact Subtype.ext (z.1.2 g)⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker : B_inv ≤ LinearMap.ker φ_pre := by
        rintro z ⟨w, hw⟩
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change (Submodule.Quotient.mk ⟨z.1.1, congrArg Subtype.val z.2⟩ : H_n) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨w.1, congrArg Subtype.val hw⟩
      let φ : (Z_inv ⧸ B_inv) →ₗ[k] H_inv := B_inv.liftQ φ_pre hker
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective B_inv q
        have hz0 : (Submodule.Quotient.mk ⟨z.1.1, congrArg Subtype.val z.2⟩ : H_n) = 0 :=
          congrArg Subtype.val hq
        rw [Submodule.Quotient.mk_eq_zero] at hz0
        obtain ⟨x, hx⟩ := hz0
        have hx' : d n x = z.1.1 := hx
        let x_avg : X n := u • ∑ g : G, g • x
        have hx_inv : x_avg ∈ invSub n := fun h => by
          change h • (u • ∑ g : G, g • x) = u • ∑ g : G, g • x
          rw [smul_comm h u, Finset.smul_sum]
          congr 1
          simp_rw [smul_smul]
          exact Finset.sum_equiv (Equiv.mulLeft h) (fun _ => by simp) (fun _ _ => rfl)
        have hdx : d n x_avg = z.1.1 := by
          have hstep : d n x_avg = u • ∑ g : G, g • z.1.1 := by
            simp only [x_avg, map_smul, map_sum, hdg, hx']
          rw [hstep]
          have hterm : ∀ g : G, g • z.1.1 = z.1.1 := z.1.2
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            ← Nat.cast_smul_eq_nsmul k, smul_smul, hu, one_smul]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨⟨x_avg, hx_inv⟩, Subtype.ext hdx⟩
      have hsurj : Function.Surjective φ := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        let x_avg : X (n + 1) := u • ∑ g : G, g • x.1
        have hx_inv : x_avg ∈ invSub (n + 1) := fun h => by
          change h • (u • ∑ g : G, g • x.1) = u • ∑ g : G, g • x.1
          rw [smul_comm h u, Finset.smul_sum]
          congr 1
          simp_rw [smul_smul]
          exact Finset.sum_equiv (Equiv.mulLeft h) (fun _ => by simp) (fun _ _ => rfl)
        have hx_ker : d (n + 1) x_avg = 0 := by
          simp only [x_avg, map_smul, map_sum, hdg, LinearMap.mem_ker.mp x.2, smul_zero,
            Finset.sum_const_zero]
        let z : Z_inv := ⟨⟨x_avg, hx_inv⟩, Subtype.ext hx_ker⟩
        refine ⟨Submodule.Quotient.mk z, Subtype.ext ?_⟩
        change (Submodule.Quotient.mk ⟨x_avg, hx_ker⟩ : H_n) = Submodule.Quotient.mk x
        have hterm : ∀ g : G, (Submodule.Quotient.mk ⟨g • x.1, by
            rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ : H_n) =
            Submodule.Quotient.mk x := by
          intro g
          obtain ⟨y, hy1, hy2⟩ := hq g
          rw [Submodule.mkQ_apply] at hy1 hy2
          have hxy : y.1 - x.1 ∈ LinearMap.range (d n) := by
            have h0 : (Submodule.Quotient.mk (y - x) : H_n) = 0 := by
              rw [Submodule.Quotient.mk_sub, hy1, sub_self]
            exact (Submodule.Quotient.mk_eq_zero
              (Submodule.comap (LinearMap.ker (d (n + 1))).subtype (LinearMap.range (d n)))).mp h0
          obtain ⟨w, hw⟩ := hxy
          have hgx : g • y.1 - g • x.1 ∈ LinearMap.range (d n) :=
            ⟨g • w, by rw [hdg, hw, smul_sub]⟩
          have hdiff : (Submodule.Quotient.mk ⟨g • y.1, by
              rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp y.2, smul_zero]⟩ : H_n) =
              Submodule.Quotient.mk ⟨g • x.1, by
                rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ := by
            apply sub_eq_zero.mp
            rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
            exact hgx
          rw [← hdiff, hy2]
        have hsum_q : (Submodule.Quotient.mk ⟨x_avg, hx_ker⟩ : H_n) =
            u • ∑ g : G, (Submodule.Quotient.mk ⟨g • x.1, by
              rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ : H_n) := by
          have : (⟨x_avg, hx_ker⟩ : LinearMap.ker (d (n + 1))) =
              u • ∑ g : G, ⟨g • x.1, by
                rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ := by
            apply Subtype.ext; simp [x_avg]
          rw [this, ← Submodule.mkQ_apply, map_smul, map_sum]
          rfl
        rw [hsum_q]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← Nat.cast_smul_eq_nsmul k, smul_smul, hu, one_smul]
      exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun _ => rfl⟩
  · intro act p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g x
      dsimp only [act, p]
      split_ifs <;> simp [add_comm]
    · refine ⟨{ toFun := fun c => (c, 0), map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl }, ?_⟩
      apply LinearMap.ext; intro c; dsimp [p]; exact add_zero c
    · rintro ⟨s, hinv, hsec⟩
      have h1 := hinv (Multiplicative.ofAdd (1 : ZMod 2)) 1
      have hswap : (s 1).2 = (s 1).1 := by
        have := congrArg Prod.fst h1
        simpa [act] using this
      have hp1 : (s 1).1 + (s 1).2 = 1 := congrArg (fun f => f 1) hsec
      rw [hswap] at hp1
      have : (s 1).1 + (s 1).1 = 0 := CharTwo.add_self_eq_zero _
      rw [this] at hp1
      exact zero_ne_one hp1
    · intro hall
      obtain ⟨x, hinv, hpx⟩ := hall 1
      have hswap : x.2 = x.1 := by
        have := congrArg Prod.fst (hinv (Multiplicative.ofAdd (1 : ZMod 2)))
        simpa [act] using this
      have : x.1 + x.2 = 0 := by rw [hswap]; exact CharTwo.add_self_eq_zero _
      change x.1 + x.2 = 1 at hpx
      rw [this] at hpx
      exact zero_ne_one hpx

end OMA_mo_453217_proof

theorem OMA.solution : type_of% @OMA.S_mo_453217.main :=
  fun k _ G _ _ => OMA_mo_453217_proof.main_proof k G
