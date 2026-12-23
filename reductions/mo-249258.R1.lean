import OMAStatements.S_mo_249258

/-!
# Fixed points for finite isometry groups

The fixed points of a subgroup inherit unique geodesics. For a normal
subgroup the quotient acts on this closed subspace, so induction on the
group order reduces the problem to simple groups. An isometric involution
fixes the midpoint of the geodesic between a point and its image.
An index-two series then gives a common fixed point for every finite
2-group acting on a nonempty uniquely geodesic metric space.

Maxime Fortier Bourque posed the finite-group question on MathOverflow
(https://mathoverflow.net/questions/249258). Florian observed the
order-two case in the related cyclic question
(https://mathoverflow.net/questions/188657).
-/

namespace OMA.R_mo_249258_R1

open OMA.S_mo_249258 MulAction

/-- The odd-prime periodic isometry case. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

/-- The nonabelian simple case in which every proper subgroup fixes a point. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
      (∀ H : Subgroup G, H ≠ ⊤ → ∃ x : X, ∀ h : H, h • x = x) →
      ∃ x : X, ∀ g : G, g • x = x

theorem isClosed_fixedLocus {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) : IsClosed (fixedPoints G X) := by
  have he : fixedPoints G X = ⋂ g : G, {x : X | g • x = x} := by
    ext x
    simp [mem_fixedPoints]
  rw [he]
  exact isClosed_iInter fun g => isClosed_eq (hiso g).continuous continuous_id

theorem uniquelyGeodesic_fixedLocus {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (hgeo : UniquelyGeodesic X) (hiso : ∀ g : G, Isometry (fun x : X => g • x)) :
    UniquelyGeodesic (fixedPoints G X) := by
  intro x y
  obtain ⟨γ, ⟨hγ, h₀, h₁⟩, huniq⟩ := hgeo (x : X) y
  have hfixed (t) : γ t ∈ fixedPoints G X := by
    intro g
    have he := huniq (fun s => g • γ s) ⟨(hiso g).comp hγ,
      (congrArg (fun z : X => g • z) h₀).trans (x.property g),
      (congrArg (fun z : X => g • z) h₁).trans (y.property g)⟩
    exact congrFun he t
  refine ⟨fun t => ⟨γ t, hfixed t⟩, ⟨hγ, Subtype.ext h₀, Subtype.ext h₁⟩, ?_⟩
  intro η hη
  have he := huniq (fun t => (η t : X)) ⟨isometry_subtype_coe.comp hη.1,
    congrArg Subtype.val hη.2.1, congrArg Subtype.val hη.2.2⟩
  exact funext fun t => Subtype.ext (congrFun he t)

theorem isometry_quotient_fixedLocus {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (N : Subgroup G) [N.Normal] (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (q : G ⧸ N) : Isometry (fun z : fixedPoints N X => q • z) := by
  induction q using QuotientGroup.induction_on with
  | _ g => exact fun a b => hiso g a.val b.val

theorem fixedPoint_of_involutive {X : Type*} [MetricSpace X] [Nonempty X]
    (hgeo : UniquelyGeodesic X) (f : X → X) (hf : Isometry f) (hff : Function.Involutive f) :
    ∃ x, f x = x := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let d := dist x (f x)
  have hd : 0 ≤ d := dist_nonneg
  let rev (t : Set.Icc 0 d) : Set.Icc 0 d :=
    ⟨d - t, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
  have hrev : Isometry rev := by
    apply Isometry.of_dist_eq
    intro s t
    change dist (d - (s : ℝ)) (d - (t : ℝ)) = dist (s : ℝ) (t : ℝ)
    simp only [Real.dist_eq]
    rw [show d - (s : ℝ) - (d - (t : ℝ)) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]
  obtain ⟨γ, ⟨hγ, h₀, h₁⟩, huniq⟩ := hgeo x (f x)
  have hr₀ : rev ⟨0, le_rfl, hd⟩ = ⟨d, hd, le_rfl⟩ := Subtype.ext (sub_zero d)
  have hr₁ : rev ⟨d, hd, le_rfl⟩ = ⟨0, le_rfl, hd⟩ := Subtype.ext (sub_self d)
  have he := huniq (fun t => f (γ (rev t))) ⟨hf.comp (hγ.comp hrev),
    (congrArg f ((congrArg γ hr₀).trans h₁)).trans (hff x),
    congrArg f ((congrArg γ hr₁).trans h₀)⟩
  let m : Set.Icc 0 d := ⟨d / 2, by constructor <;> linarith⟩
  have hrm : rev m = m := Subtype.ext (by change d - d / 2 = d / 2; ring)
  exact ⟨γ m, by simpa only [hrm] using congrFun he m⟩

theorem fixedPoint_of_card_two {G X : Type*} [Group G] [MetricSpace X] [Nonempty X]
    [MulAction G X] (hcard : Nat.card G = 2) (hgeo : UniquelyGeodesic X)
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) : ∃ x : X, ∀ g : G, g • x = x := by
  obtain ⟨g, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hcard
  have hinv : Function.Involutive (fun x : X => g • x) := by
    intro x
    change g • g • x = x
    rw [smul_smul, ← sq, ← hcard, pow_card_eq_one', one_smul]
  obtain ⟨x, hx⟩ := fixedPoint_of_involutive hgeo _ (hiso g) hinv
  refine ⟨x, fun a => ?_⟩
  rcases eq_or_ne a 1 with rfl | ha
  · exact one_smul _ _
  · exact huniq a ha ▸ hx

/-- A finite 2-group acts with a fixed point on any nonempty uniquely geodesic metric space. -/
theorem fixedPoint_of_two_power {X : Type*} [MetricSpace X] [Nonempty X]
    (hgeo : UniquelyGeodesic X) (k : ℕ) :
    ∀ (G : Type*) [Group G] [Finite G] [MulAction G X], Nat.card G = 2 ^ k →
      (∀ g : G, Isometry (fun x : X => g • x)) → ∃ x : X, ∀ g : G, g • x = x := by
  induction k with
  | zero =>
    intro G _ _ _ hcard _
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x, fun g => by rw [Subsingleton.elim g 1, one_smul]⟩
  | succ k ih =>
    intro G _ _ _ hcard hiso
    have hdvd : 2 ^ k ∣ Nat.card G := by rw [hcard, pow_succ]; exact dvd_mul_right _ _
    obtain ⟨N, hN⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
    have hindex : N.index = 2 := by
      have he := N.index_mul_card
      rw [hN, hcard, pow_succ, Nat.mul_comm (2 ^ k) 2] at he
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k) he
    have : N.Normal := Subgroup.normal_of_index_eq_two hindex
    obtain ⟨x, hx⟩ := ih N hN (fun h => hiso h.val)
    have : Nonempty (fixedPoints N X) := ⟨⟨x, hx⟩⟩
    have hQ : Nat.card (G ⧸ N) = 2 := N.index_eq_card.symm.trans hindex
    obtain ⟨z, hz⟩ := fixedPoint_of_card_two hQ
      (uniquelyGeodesic_fixedLocus hgeo (fun h : N => hiso h.val))
      (isometry_quotient_fixedLocus N hiso)
    exact ⟨z.val, fun g => congrArg Subtype.val (hz (g : G ⧸ N))⟩

/-- A proper metric space is separable, so its Kuratowski embedding gives it
an isometric model in the same universe as the reals. -/
private theorem of_small_models
    (fixed : ∀ (G : Type) [Group G] [Finite G]
      (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
      ∃ x : X, ∀ g : G, g • x = x) : type_of% @OMA.S_mo_249258.main := by
  intro G _ _ X _ _ _ _ hgeo hiso
  have : Small.{0} X := small_of_injective (kuratowskiEmbedding.isometry X).injective
  let e := (equivShrink.{0} X).symm
  let : MetricSpace (Shrink.{0} X) := e.metricSpace
  let E : Shrink.{0} X ≃ᵢ X := ⟨e, fun _ _ => rfl⟩
  have : ProperSpace (Shrink.{0} X) :=
    E.symm.isometry.antilipschitz.properSpace E.symm.continuous E.symm.surjective
  have : Nonempty (Shrink.{0} X) := ‹Nonempty X›.map e.symm
  let φ : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let : MulAction (Shrink.{0} G) X := MulAction.compHom X φ.toMonoidHom
  have hequiv (g : Shrink.{0} G) (x : Shrink.{0} X) : e (g • x) = φ g • e x :=
    equivShrink_symm_smul g x
  have iso (g : Shrink.{0} G) : Isometry (fun x : Shrink.{0} X => g • x) := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e (g • x)) (e (g • y)) = dist (e x) (e y)
    rw [hequiv, hequiv, (hiso (φ g)).dist_eq]
  have geo : UniquelyGeodesic (Shrink.{0} X) := by
    intro x y
    obtain ⟨γ, ⟨hγ, h₀, h₁⟩, huniq⟩ := hgeo (e x) (e y)
    refine ⟨fun t => e.symm (γ t), ⟨E.symm.isometry.comp hγ,
      (congrArg e.symm h₀).trans (e.symm_apply_apply x),
      (congrArg e.symm h₁).trans (e.symm_apply_apply y)⟩, ?_⟩
    intro η hη
    have he := huniq (fun t => e (η t)) ⟨E.isometry.comp hη.1,
      congrArg e hη.2.1, congrArg e hη.2.2⟩
    exact funext fun t => e.injective ((congrFun he t).trans (e.apply_symm_apply _).symm)
  obtain ⟨x, hx⟩ := fixed (Shrink.{0} G) (Shrink.{0} X) geo iso
  refine ⟨e x, fun g => ?_⟩
  obtain ⟨a, rfl⟩ := φ.surjective g
  exact (hequiv a x).symm.trans (congrArg e (hx a))

theorem main : H1 → H2 → type_of% @OMA.S_mo_249258.main := by
  intro hprime hsimple
  apply of_small_models
  suffices allGroups : ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
    ∃ x : X, ∀ g : G, g • x = x by
    intro G _ _
    exact allGroups (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn X _ _ _ _ hgeo hiso
    by_cases hpow : ∃ k : ℕ, Nat.card G = 2 ^ k
    · obtain ⟨k, hk⟩ := hpow
      exact fixedPoint_of_two_power hgeo k G hk hiso
    have : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with htriv | hnontriv
      · exact (hpow ⟨0, by simp⟩).elim
      · exact hnontriv
    have subgroupFixed (H : Subgroup G) (hH : H ≠ ⊤) : ∃ x : X, ∀ h : H, h • x = x := by
      have hlt : Nat.card H < n := by
        rw [← hn, ← H.index_mul_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (H.one_lt_index_of_ne_top hH)
      exact ih _ hlt H rfl X hgeo (fun h => hiso h.val)
    by_cases hs : IsSimpleGroup G
    · by_cases hc : IsMulCommutative G
      · have hp : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp hs
        have : Fact (Nat.card G).Prime := ⟨hp⟩
        have : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
        obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
        have htwo : Nat.card G ≠ 2 := fun h => hpow ⟨1, by simpa using h⟩
        have hperiod : (fun x : X => g • x)^[Nat.card G] = id := by
          funext x
          simp [smul_iterate_apply]
        obtain ⟨x, hx⟩ := hprime (Nat.card G) hp (lt_of_le_of_ne hp.two_le (Ne.symm htwo))
          X hgeo _ (hiso g) hperiod
        refine ⟨x, fun a => ?_⟩
        obtain ⟨k, rfl⟩ := hgen a
        exact mem_fixedBy_zpow (g := g) hx k
      · exact hsimple G hc X hgeo hiso subgroupFixed
    · obtain ⟨N, hN, hnBot, hnTop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! hnormal
        exact hs ⟨fun N hN => or_iff_not_imp_left.mpr (hnormal N hN)⟩
      obtain ⟨x, hx⟩ := subgroupFixed N hnTop
      have : Nonempty (fixedPoints N X) := ⟨⟨x, hx⟩⟩
      have hNiso (h : N) : Isometry (fun x : X => h • x) := hiso h.val
      have : ProperSpace (fixedPoints N X) := ProperSpace.of_isClosed (isClosed_fixedLocus hNiso)
      have hlt : Nat.card (G ⧸ N) < n := by
        rw [← hn, N.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hnBot)
      obtain ⟨z, hz⟩ := ih _ hlt (G ⧸ N) rfl (fixedPoints N X)
        (uniquelyGeodesic_fixedLocus hgeo hNiso) (isometry_quotient_fixedLocus N hiso)
      exact ⟨z.val, fun g => congrArg Subtype.val (hz (g : G ⧸ N))⟩

end OMA.R_mo_249258_R1
