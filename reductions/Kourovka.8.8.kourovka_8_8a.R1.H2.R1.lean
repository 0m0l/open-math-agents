import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1
import Mathlib

/-! A reduction through a cyclic HNN extension and a small cancellation quotient. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1

private theorem zpow_injective {G : Type} [Group G] (ht : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) {a : G} (ha : a ≠ 1) :
    Function.Injective (fun n : ℤ => a ^ n) := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  exact ha (ht a n hn.ne' hpow)

private theorem exists_powersEquiv {G : Type} [Group G]
    (ht : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) (a : G) (ha : a ≠ 1) :
    ∃ e : Multiplicative ℤ ≃* Subgroup.zpowers a,
      e (Multiplicative.ofAdd (1 : ℤ)) = ⟨a, Subgroup.mem_zpowers a⟩ := by
  let e : Multiplicative ℤ ≃* Subgroup.zpowers a := MulEquiv.ofBijective (zpowersHom G a).rangeRestrict
    ⟨fun _ _ h => zpow_injective ht ha (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩
  refine ⟨e, Subtype.ext ?_⟩
  change a ^ (1 : ℤ) = a
  simp

private theorem primitive_ne_one {G : Type} [Group G] {a : G} (h : ∀ g : G, ∀ n : ℤ, g ^ n = a → n = 1 ∨ n = -1) : a ≠ 1 := by
  rintro rfl
  have hn := h 1 0 (by simp)
  omega

private theorem primitive_of_malnormal {G : Type} [Group G] (a : G) (ha : a ≠ 1)
    (ht : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) (hm : ∀ u x : G, x ∈ Subgroup.zpowers a → x ≠ 1 →
      u * x * u⁻¹ ∈ Subgroup.zpowers a → u ∈ Subgroup.zpowers a) :
    ∀ g : G, ∀ n : ℤ, g ^ n = a → n = 1 ∨ n = -1 := by
  intro h n he
  have hcomm : Commute h a := he ▸ (Commute.refl h).zpow_right n
  have hconj : h * a * h⁻¹ = a := by
    rw [hcomm.eq, mul_inv_cancel_right]
  have hm' : h ∈ Subgroup.zpowers a :=
    hm h a (Subgroup.mem_zpowers a) ha (hconj.symm ▸ Subgroup.mem_zpowers a)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm'
  have hkn : k * n = 1 := zpow_injective ht ha (by simpa only [zpow_mul, zpow_one] using he)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hkn with hpos | hneg
  · exact Or.inl hpos.2
  · exact Or.inr hneg.2

private theorem comm_word_ne_one {G : Type} [Group G]
    (h : ∃ x y : G, ¬ Commute x y) (f : FreeGroup (Fin 2) →* G)
    (hf : Function.Surjective f) :
    f (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ≠ 1 := by
  let a0 : FreeGroup (Fin 2) := FreeGroup.of 0
  let b0 : FreeGroup (Fin 2) := FreeGroup.of 1
  intro hc
  have hab : f a0 * f b0 = f b0 * f a0 := by
    change f (a0 * b0 * a0⁻¹ * b0⁻¹) = 1 at hc
    simp only [map_mul, map_inv] at hc
    calc
      f a0 * f b0 = ((f a0 * f b0 * (f a0)⁻¹ * (f b0)⁻¹) * f b0) * f a0 := by group
      _ = f b0 * f a0 := by rw [hc, one_mul]
  let s : Set G := Set.range (fun i : Fin 2 => f (FreeGroup.of i))
  have hs : Subgroup.closure s = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ FreeGroup.of)) = ⊤
    rw [Set.range_comp]
    rw [← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top_of_surjective f hf]
  have hsub : IsMulCommutative (Subgroup.closure s) :=
    Subgroup.isMulCommutative_closure (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      fin_cases i <;> fin_cases j
      · rfl
      · exact hab
      · exact hab.symm
      · rfl)
  obtain ⟨x, y, hxy⟩ := h
  apply hxy
  have hx : x ∈ Subgroup.closure s := hs.symm ▸ Subgroup.mem_top x
  have hy : y ∈ Subgroup.closure s := hs.symm ▸ Subgroup.mem_top y
  exact congrArg Subtype.val (isMulCommutative_iff.mp hsub ⟨x, hx⟩ ⟨y, hy⟩)

/-- HNN combination and suitability of the embedded base group.
Osin, Annals of Mathematics 172 (2010), Theorems 2.1 and 2.5 and the proof of Theorem 2.6. -/
def H1 : Prop :=
  let RH (G : Type) [Group G] (a : G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)
      let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let S (G : Type) [Group G] (a : G) (P : Subgroup G) :=
    let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P, (∀ n : ℤ, ¬ IsConj x (a ^ n)) ∧
      (∀ n : ℤ, ¬ IsConj y (a ^ n)) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, E x u → E y u → u = 1
  let FP (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G) :=
    ∃ δ : ℕ, ∀ x y z w : G,
      let d (u v : G) := sInf {k : ℕ | ∃ s, s.toWord.length = k ∧ f s = u⁻¹ * v}
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  ∀ (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G), Function.Surjective f → FP G f →
    (∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) →
    ¬ Commute (f (FreeGroup.of 0)) (f (FreeGroup.of 1)) →
    let a := f (FreeGroup.of 0)
    let P (x : G) := ∀ h : G, ∀ n : ℤ, h ^ n = x → n = 1 ∨ n = -1
    ∀ c : G, P a → P c → ¬ IsConj c a → ¬ IsConj c a⁻¹ →
      ∀ φ : Subgroup.zpowers c ≃* Subgroup.zpowers a,
        (φ ⟨c, Subgroup.mem_zpowers c⟩ : G) = a →
        let i : G →* HNNExtension G _ _ φ := HNNExtension.of
        RH _ (i a) ∧ S _ (i a) i.range

/-- Osin's small cancellation quotient for one peripheral subgroup and one new element.
The suitable image is noncommutative. See Theorem 2.4. -/
def H2 : Prop :=
  let RH (G : Type) [Group G] (a : G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)
      let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let S (G : Type) [Group G] (a : G) (P : Subgroup G) :=
    let E (g u : G) := ∃ n : ℕ, n ≠ 0 ∧
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P, (∀ n : ℤ, ¬ IsConj x (a ^ n)) ∧
      (∀ n : ℤ, ¬ IsConj y (a ^ n)) ∧
      (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
      ∀ u, E x u → E y u → u = 1
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  ∀ (G : Type) [Group G] (a t : G) (P : Subgroup G),
    TF G → RH G a → S G a P →
    ∃ (K : Type) (_ : Group K) (η : G →* K), Function.Surjective η ∧
      η t ∈ P.map η ∧ Set.InjOn η (Subgroup.zpowers a : Set G) ∧
      TF K ∧ RH K (η a) ∧ (∃ x y : K, ¬ Commute x y)

/-- Malnormality and removal of a cyclic peripheral subgroup. See Osin's Lemmas 8.2 and 8.3. -/
def H3 : Prop :=
  let RH (G : Type) [Group G] (a : G) :=
    ∃ (m : ℕ) (X : Fin m → G),
      let W := Monoid.Coprod (FreeGroup (Fin m)) (Subgroup.zpowers a)
      let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) (Subgroup.zpowers a).subtype
      ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
        ∀ l : List ((Fin m ⊕ Subgroup.zpowers a) × Bool),
          let w := (l.map fun (s, b) =>
            let x : W := s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
            cond b x x⁻¹).prod
          p w = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
            (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = (L.map fun (u, r) => u * r * u⁻¹).prod
  let FP (G : Type) [Group G] (f : FreeGroup (Fin 2) →* G) :=
    ∃ δ : ℕ, ∀ x y z w : G,
      let d (u v : G) := sInf {k : ℕ | ∃ s, s.toWord.length = k ∧ f s = u⁻¹ * v}
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  ∀ (G : Type) [Group G] (a : G), TF G → RH G a →
    (∀ u x : G, x ∈ Subgroup.zpowers a → x ≠ 1 →
      u * x * u⁻¹ ∈ Subgroup.zpowers a → u ∈ Subgroup.zpowers a) ∧
    ∀ f : FreeGroup (Fin 2) →* G, Function.Surjective f → FP G f

/-- Torsion-freeness of the HNN extension. -/
def H4 : Prop :=
  let TF (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  ∀ (G : Type) [Group G] (A B : Subgroup G) (φ : A ≃* B), TF G → TF (HNNExtension G A B φ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R1.H2 := by
  intro h1 h2 h3 h4 N hN hhyp htf hcomm hap c0 hcp hc hcInv
  let F2 := FreeGroup (Fin 2)
  let a0 : F2 := FreeGroup.of 0
  let b0 : F2 := FreeGroup.of 1
  let comm01 := a0 * b0 * a0⁻¹ * b0⁻¹
  let Q := F2 ⧸ N
  let f : F2 →* Q := QuotientGroup.mk' N
  let a := f a0
  let c := f c0
  have ha : a ≠ 1 := primitive_ne_one hap
  have hc0 : c ≠ 1 := primitive_ne_one hcp
  obtain ⟨ea, hea⟩ := exists_powersEquiv htf a ha
  obtain ⟨ec, hec⟩ := exists_powersEquiv htf c hc0
  let φ : Subgroup.zpowers c ≃* Subgroup.zpowers a := ec.symm.trans ea
  have hφ : (φ ⟨c, Subgroup.mem_zpowers c⟩ : Q) = a := by
    rw [← hec]
    change (ea (ec.symm (ec (Multiplicative.ofAdd (1 : ℤ)))) : Q) = a
    rw [MulEquiv.symm_apply_apply]
    exact congrArg Subtype.val hea
  let E := HNNExtension Q _ _ φ
  let i : Q →* E := HNNExtension.of
  let t : E := HNNExtension.t
  have hconj : t * i c * t⁻¹ = i a := by
    have hh := HNNExtension.equiv_eq_conj (φ := φ) ⟨c, Subgroup.mem_zpowers c⟩
    rw [hφ] at hh
    exact hh.symm
  have hcomm' : f comm01 ≠ 1 := fun hh => hcomm ((QuotientGroup.eq_one_iff _).mp hh)
  have hnoncomm : ¬ Commute (f a0) (f b0) := by
    intro h
    apply hcomm'
    simp only [comm01, map_mul]
    rw [map_inv, map_inv, h.eq]
    group
  have htE := h4 Q _ _ φ htf
  obtain ⟨hrE, hsE⟩ :=
    h1 Q f QuotientGroup.mk_surjective hhyp htf hnoncomm c hap hcp hc hcInv φ hφ
  obtain ⟨K, _, η, hη, hηt, hηa, htK, hrK, hsK⟩ := h2 E (i a) t i.range htE hrE hsE
  let g : F2 →* K := η.comp (i.comp f)
  have hsurj : Function.Surjective g := by
    intro k
    obtain ⟨e, rfl⟩ := hη k
    have hmem : η e ∈ i.range.map η := by
      induction e using HNNExtension.induction_on with
      | of q => exact ⟨i q, ⟨q, rfl⟩, rfl⟩
      | t => exact hηt
      | mul x y hx hy => exact (map_mul η x y).symm ▸ Subgroup.mul_mem _ hx hy
      | inv x hx => exact (map_inv η x).symm ▸ Subgroup.inv_mem _ hx
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hmem
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨w, hq⟩
  obtain ⟨hmal, hgeo⟩ := h3 K (g a0) htK hrK
  have hga : g a0 ≠ 1 := by
    intro he
    have he' : η (i a) = η 1 := he.trans (map_one η).symm
    have hi : i a = 1 := hηa (Subgroup.mem_zpowers _) (Subgroup.one_mem _) he'
    exact ha (HNNExtension.of_injective φ (hi.trans (map_one i).symm))
  have hprim := primitive_of_malnormal (g a0) hga htK hmal
  let e := QuotientGroup.quotientKerEquivOfSurjective g hsurj
  have he (w : F2) : e (QuotientGroup.mk w) = g w := rfl
  refine ⟨g.ker, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change η (i (f w)) = 1
    have hw' : f w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
    simp [hw']
  · obtain ⟨δ, hδ⟩ := hgeo g hsurj
    refine ⟨δ, fun x y z w => ?_⟩
    have hd (u v : F2 ⧸ g.ker) :
        {k : ℕ | ∃ s : F2, s.toWord.length = k ∧ QuotientGroup.mk s = u⁻¹ * v} =
        {k : ℕ | ∃ s : F2, s.toWord.length = k ∧ g s = (e u)⁻¹ * e v} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      simp_rw [← he, ← map_inv, ← map_mul, e.injective.eq_iff]
    let d (u v : F2 ⧸ g.ker) := sInf
      {k : ℕ | ∃ s : F2, s.toWord.length = k ∧ QuotientGroup.mk s = u⁻¹ * v}
    change d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ
    simpa only [d, hd] using hδ (e x) (e y) (e z) (e w)
  · intro q n hn hq
    apply e.injective
    rw [map_one]
    exact htK (e q) n hn (by rw [← map_pow, hq, map_one])
  · exact comm_word_ne_one hsK g hsurj
  · intro q n hn
    apply hprim (e q) n
    rw [← map_zpow, hn, he]
  · refine isConj_iff.mpr ⟨e.symm (η t), e.injective ?_⟩
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply, he, he]
    change η t * η (i c) * (η t)⁻¹ = η (i a)
    simpa only [map_mul, map_inv] using congrArg η hconj

end OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1
