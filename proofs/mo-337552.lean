import OMAStatements.S_mo_337552
import Mathlib

namespace OMA.P_mo_337552

open OMA.S_mo_337552

lemma delta1_exists {G P D Pic : Type _} [Group G]
    [AddCommGroup P] [AddCommGroup D] [AddCommGroup Pic]
    [DistribMulAction G P] [DistribMulAction G D] [DistribMulAction G Pic]
    (j : P →+ D) (π : D →+ Pic)
    (hj : ∀ (g : G) (a : P), j (g • a) = g • j a) (hπ : ∀ (g : G) (a : D), π (g • a) = g • π a)
    (hj_inj : Function.Injective j) (hπ_surj : Function.Surjective π)
    (hex : ∀ d, π d = 0 ↔ ∃ p, j p = d)
    (hH1D : ∀ c : Z1 G D, c ∈ B1Sub G D) :
    ∃ (δ₁ : fixedSub G Pic →+ H1 G P)
      (ι : (fixedSub G D ⧸ (mapFixed j hj).range) →+ fixedSub G Pic),
      (∀ (x : fixedSub G Pic) (d : D), π d = x.1 →
        ∃ p : Z1 G P, (∀ g, j (p.1 g) = g • d - d) ∧ δ₁ x = QuotientAddGroup.mk p) ∧
      Function.Injective ι ∧ ι.range = δ₁.ker ∧ Function.Surjective δ₁ ∧
      (∀ d : fixedSub G D, ι (QuotientAddGroup.mk d) = mapFixed π hπ d) := by
  have liftP : ∀ (x : fixedSub G Pic) (d : D), π d = x.1 →
      ∃ p : Z1 G P, ∀ g, j (p.1 g) = g • d - d := by
    intro x d hd
    have hmem : ∀ g : G, ∃ p : P, j p = g • d - d := fun g => (hex _).mp (by
      rw [map_sub, hπ, hd, x.2 g, sub_self])
    refine ⟨⟨fun g => (hmem g).choose, fun g h => hj_inj ?_⟩, fun g => (hmem g).choose_spec⟩
    rw [map_add, hj, (hmem (g * h)).choose_spec, (hmem h).choose_spec, (hmem g).choose_spec,
      smul_sub, mul_smul]
    abel
  let f : fixedSub G Pic → H1 G P := fun x =>
    let d := (hπ_surj x.1).choose
    QuotientAddGroup.mk (liftP x d (hπ_surj x.1).choose_spec).choose
  have hspec : ∀ (x : fixedSub G Pic) (d : D), π d = x.1 →
      ∃ p : Z1 G P, (∀ g, j (p.1 g) = g • d - d) ∧ f x = QuotientAddGroup.mk p := by
    intro x d hd
    obtain ⟨p, hp⟩ := liftP x d hd
    refine ⟨p, hp, ?_⟩
    set d₀ := (hπ_surj x.1).choose
    have hd₀ : π d₀ = x.1 := (hπ_surj x.1).choose_spec
    set p₀ := (liftP x d₀ hd₀).choose
    have hp₀ : ∀ g, j (p₀.1 g) = g • d₀ - d₀ := (liftP x d₀ hd₀).choose_spec
    obtain ⟨pΔ, hpΔ⟩ := (hex (d₀ - d)).mp (by rw [map_sub, hd₀, hd, sub_self])
    show QuotientAddGroup.mk p₀ = QuotientAddGroup.mk p
    rw [QuotientAddGroup.eq]
    refine ⟨-pΔ, fun g => hj_inj ?_⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
      map_add, map_neg, map_sub, hj, hp₀ g, hp g, smul_neg, hpΔ]
    rw [smul_sub]
    abel
  let δ₁ : fixedSub G Pic →+ H1 G P :=
    { toFun := f
      map_zero' := by
        obtain ⟨p, hp, hfx⟩ := hspec 0 0 (map_zero π)
        rw [hfx, QuotientAddGroup.eq_zero_iff]
        exact ⟨0, fun g => hj_inj (by rw [hp g, smul_zero, sub_self, smul_zero, sub_self, map_zero])⟩
      map_add' := fun x y => by
        obtain ⟨dx, hdx⟩ := hπ_surj x.1
        obtain ⟨dy, hdy⟩ := hπ_surj y.1
        obtain ⟨px, hpx, hfx⟩ := hspec x dx hdx
        obtain ⟨py, hpy, hfy⟩ := hspec y dy hdy
        obtain ⟨pxy, hpxy, hfxy⟩ := hspec (x + y) (dx + dy) (by rw [map_add, hdx, hdy]; rfl)
        rw [hfxy, hfx, hfy, ← QuotientAddGroup.mk_add]
        congr 1
        ext g
        exact hj_inj (by
          simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, hpxy g, hpx g, hpy g, smul_add]
          abel) }
  have hι_ker : (mapFixed j hj).range ≤ (mapFixed π hπ).ker := by
    rintro _ ⟨p, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext
    exact (hex (j p.1)).mpr ⟨p.1, rfl⟩
  let ι : (fixedSub G D ⧸ (mapFixed j hj).range) →+ fixedSub G Pic :=
    QuotientAddGroup.lift (mapFixed j hj).range (mapFixed π hπ) hι_ker
  refine ⟨δ₁, ι, hspec, ?_, ?_, ?_, fun _ => rfl⟩
  · -- ι injective
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using QuotientAddGroup.induction_on with
    | H d =>
      rw [QuotientAddGroup.lift_mk] at hz
      have h0 : π d.1 = 0 := congrArg Subtype.val hz
      obtain ⟨p, hp⟩ := (hex d.1).mp h0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨⟨p, fun g => hj_inj (by rw [hj, hp, d.2 g])⟩, ?_⟩
      ext
      exact hp
  · -- ι.range = δ₁.ker
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      induction z using QuotientAddGroup.induction_on with
      | H d =>
        rw [AddMonoidHom.mem_ker, QuotientAddGroup.lift_mk]
        obtain ⟨p, hp, hfx⟩ := hspec (mapFixed π hπ d) d.1 rfl
        show f (mapFixed π hπ d) = 0
        rw [hfx, QuotientAddGroup.eq_zero_iff]
        exact ⟨0, fun g => hj_inj (by rw [hp g, d.2 g, sub_self, smul_zero, sub_self, map_zero])⟩
    · intro hx
      rw [AddMonoidHom.mem_ker] at hx
      obtain ⟨d, hd⟩ := hπ_surj x.1
      obtain ⟨p, hp, hfx⟩ := hspec x d hd
      change f x = 0 at hx
      rw [hfx, QuotientAddGroup.eq_zero_iff] at hx
      obtain ⟨p₀, hp₀⟩ := hx
      have hfix : d - j p₀ ∈ fixedSub G D := fun g => by
        have h1 : g • d - d = j (g • p₀ - p₀) := by
          rw [← hp g, hp₀ g]
        rw [smul_sub, ← hj]
        calc g • d - j (g • p₀)
            = (g • d - d) - j (g • p₀ - p₀) + (d - j p₀) := by rw [map_sub]; abel
          _ = 0 + (d - j p₀) := by rw [h1, sub_self]
          _ = d - j p₀ := zero_add _
      refine ⟨QuotientAddGroup.mk ⟨d - j p₀, hfix⟩, ?_⟩
      rw [QuotientAddGroup.lift_mk]
      ext
      change π (d - j p₀) = x.1
      rw [map_sub, hd, (hex (j p₀)).mpr ⟨p₀, rfl⟩, sub_zero]
  · -- δ₁ surjective
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H p =>
      let jp : Z1 G D := ⟨fun g => j (p.1 g), fun g h => by
        change j (p.1 (g * h)) = g • j (p.1 h) + j (p.1 g)
        rw [p.2 g h, map_add, hj]⟩
      obtain ⟨d, hd⟩ := hH1D jp
      have hfix : π d ∈ fixedSub G Pic := fun g => by
        have h0 : π (g • d - d) = 0 := by
          rw [← hd g]
          exact (hex (j (p.1 g))).mpr ⟨p.1 g, rfl⟩
        rw [map_sub, hπ, sub_eq_zero] at h0
        exact h0
      refine ⟨⟨π d, hfix⟩, ?_⟩
      obtain ⟨p', hp', hfx⟩ := hspec ⟨π d, hfix⟩ d rfl
      show f ⟨π d, hfix⟩ = QuotientAddGroup.mk p
      rw [hfx]
      congr 1
      ext g
      exact hj_inj (by change j (p'.1 g) = j (p.1 g); rw [hp' g, ← hd g])

lemma delta2_exists {G U M P : Type _} [Group G]
    [AddCommGroup U] [AddCommGroup M] [AddCommGroup P]
    [DistribMulAction G U] [DistribMulAction G M] [DistribMulAction G P]
    (i : U →+ M) (q : M →+ P)
    (hi : ∀ (g : G) (a : U), i (g • a) = g • i a) (hq : ∀ (g : G) (a : M), q (g • a) = g • q a)
    (hi_inj : Function.Injective i) (hq_surj : Function.Surjective q)
    (hex : ∀ m, q m = 0 ↔ ∃ u, i u = m)
    (hH1M : ∀ c : Z1 G M, c ∈ B1Sub G M) :
    ∃ δ₂ : H1 G P →+ H2 G U,
      (∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) →
        ∃ u : Z2 G U, (∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g) ∧
          δ₂ (QuotientAddGroup.mk p) = QuotientAddGroup.mk u) ∧
      Function.Injective δ₂ ∧ δ₂.range = (mapH2 i hi).ker := by
  have liftU : ∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) →
      ∃ u : Z2 G U, ∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g := by
    intro p m hm
    have hmem : ∀ gh : G × G, ∃ u : U, i u = gh.1 • m gh.2 - m (gh.1 * gh.2) + m gh.1 :=
      fun ⟨g, h⟩ => (hex _).mp (by
        rw [map_add, map_sub, hq, hm h, hm (g * h), hm g, p.2 g h]
        abel)
    refine ⟨⟨fun gh => (hmem gh).choose, fun g h k => hi_inj ?_⟩, fun g h => (hmem (g, h)).choose_spec⟩
    rw [map_zero, map_sub, map_add, map_sub, hi,
      (hmem (h, k)).choose_spec, (hmem (g * h, k)).choose_spec,
      (hmem (g, h * k)).choose_spec, (hmem (g, h)).choose_spec,
      smul_add, smul_sub, mul_smul, mul_assoc]
    abel
  let fZ : Z1 G P → H2 G U := fun p =>
    let m : G → M := fun g => (hq_surj (p.1 g)).choose
    QuotientAddGroup.mk (liftU p m (fun g => (hq_surj (p.1 g)).choose_spec)).choose
  have hspecZ : ∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) →
      ∃ u : Z2 G U, (∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g) ∧
        fZ p = QuotientAddGroup.mk u := by
    intro p m hm
    obtain ⟨u, hu⟩ := liftU p m hm
    refine ⟨u, hu, ?_⟩
    set m₀ : G → M := fun g => (hq_surj (p.1 g)).choose
    have hm₀ : ∀ g, q (m₀ g) = p.1 g := fun g => (hq_surj (p.1 g)).choose_spec
    set u₀ := (liftU p m₀ hm₀).choose
    have hu₀ : ∀ g h, i (u₀.1 (g, h)) = g • m₀ h - m₀ (g * h) + m₀ g :=
      (liftU p m₀ hm₀).choose_spec
    have hv : ∀ g, ∃ v : U, i v = m₀ g - m g :=
      fun g => (hex _).mp (by rw [map_sub, hm₀ g, hm g, sub_self])
    show QuotientAddGroup.mk u₀ = QuotientAddGroup.mk u
    rw [QuotientAddGroup.eq]
    refine ⟨fun g => -(hv g).choose, fun g h => hi_inj ?_⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
      map_add, map_sub, map_neg, hi, hu₀ g h, hu g h, (hv h).choose_spec,
      (hv (g * h)).choose_spec, (hv g).choose_spec, smul_neg, smul_sub]
    abel
  let δZ : Z1 G P →+ H2 G U :=
    { toFun := fZ
      map_zero' := by
        obtain ⟨u, hu, hf⟩ := hspecZ 0 0 (fun g => map_zero q)
        rw [hf, QuotientAddGroup.eq_zero_iff]
        exact ⟨0, fun g h => hi_inj (by rw [hu g h]; simp)⟩
      map_add' := fun p₁ p₂ => by
        let m₁ : G → M := fun g => (hq_surj (p₁.1 g)).choose
        let m₂ : G → M := fun g => (hq_surj (p₂.1 g)).choose
        have hm₁ : ∀ g, q (m₁ g) = p₁.1 g := fun g => (hq_surj (p₁.1 g)).choose_spec
        have hm₂ : ∀ g, q (m₂ g) = p₂.1 g := fun g => (hq_surj (p₂.1 g)).choose_spec
        obtain ⟨u₁, hu₁, hf₁⟩ := hspecZ p₁ m₁ hm₁
        obtain ⟨u₂, hu₂, hf₂⟩ := hspecZ p₂ m₂ hm₂
        obtain ⟨u₁₂, hu₁₂, hf₁₂⟩ := hspecZ (p₁ + p₂) (m₁ + m₂)
          (fun g => by simp [Pi.add_apply, map_add, hm₁ g, hm₂ g])
        rw [hf₁₂, hf₁, hf₂, ← QuotientAddGroup.mk_add]
        congr 1
        ext ⟨g, h⟩
        exact hi_inj (by
          simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, hu₁₂ g h, hu₁ g h, hu₂ g h, smul_add]
          abel) }
  have hker_B1 : B1Sub G P ≤ δZ.ker := by
    rintro p ⟨x, hx⟩
    obtain ⟨m₀, hm₀⟩ := hq_surj x
    obtain ⟨u, hu, hf⟩ := hspecZ p (fun g => g • m₀ - m₀) (fun g => by
      rw [map_sub, hq, hm₀, hx g])
    rw [AddMonoidHom.mem_ker]
    change fZ p = 0
    rw [hf, QuotientAddGroup.eq_zero_iff]
    exact ⟨0, fun g h => hi_inj (by
      rw [hu g h, smul_sub, mul_smul]
      simp only [Pi.zero_apply, smul_zero, sub_self, add_zero, map_zero]
      abel)⟩
  let δ₂ : H1 G P →+ H2 G U := QuotientAddGroup.lift (B1Sub G P) δZ hker_B1
  refine ⟨δ₂, ?_, ?_, ?_⟩
  · intro p m hm
    obtain ⟨u, hu, hf⟩ := hspecZ p m hm
    exact ⟨u, hu, by rw [QuotientAddGroup.lift_mk]; exact hf⟩
  · -- δ₂ injective
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using QuotientAddGroup.induction_on with
    | H p =>
      rw [QuotientAddGroup.lift_mk] at hz
      let m : G → M := fun g => (hq_surj (p.1 g)).choose
      have hm : ∀ g, q (m g) = p.1 g := fun g => (hq_surj (p.1 g)).choose_spec
      obtain ⟨u, hu, hf⟩ := hspecZ p m hm
      change fZ p = 0 at hz
      rw [hf, QuotientAddGroup.eq_zero_iff] at hz
      obtain ⟨v, hv⟩ := hz
      let cM : Z1 G M := ⟨fun g => m g - i (v g), fun g h => by
        have h1 := hu g h
        rw [hv g h, map_add, map_sub, hi] at h1
        have h2 : g • m h - m (g * h) + m g = g • i (v h) - i (v (g * h)) + i (v g) := h1.symm
        have h3 : g • m h - m (g * h) + m g - (g • i (v h) - i (v (g * h)) + i (v g)) = 0 :=
          sub_eq_zero.mpr h2
        calc m (g * h) - i (v (g * h))
            = (g • (m h - i (v h)) + (m g - i (v g))) -
              (g • m h - m (g * h) + m g - (g • i (v h) - i (v (g * h)) + i (v g))) := by
              rw [smul_sub]; abel
          _ = g • (m h - i (v h)) + (m g - i (v g)) := by rw [h3, sub_zero]⟩
      obtain ⟨x, hx⟩ := hH1M cM
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨q x, fun g => ?_⟩
      have hxg := hx g
      change m g - i (v g) = g • x - x at hxg
      have hqg := congrArg q hxg
      rw [map_sub, hm g, (hex (i (v g))).mpr ⟨v g, rfl⟩, sub_zero, map_sub, hq] at hqg
      exact hqg
  · -- δ₂.range = (mapH2 i hi).ker
    ext w
    induction w using QuotientAddGroup.induction_on with
    | H u =>
      constructor
      · rintro ⟨z, hz⟩
        induction z using QuotientAddGroup.induction_on with
        | H p =>
          rw [QuotientAddGroup.lift_mk] at hz
          let m : G → M := fun g => (hq_surj (p.1 g)).choose
          have hm : ∀ g, q (m g) = p.1 g := fun g => (hq_surj (p.1 g)).choose_spec
          obtain ⟨u', hu', hf⟩ := hspecZ p m hm
          change fZ p = QuotientAddGroup.mk u at hz
          rw [hf, QuotientAddGroup.eq] at hz
          obtain ⟨v, hv⟩ := hz
          rw [AddMonoidHom.mem_ker]
          change QuotientAddGroup.mk (mapZ2 i hi u) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          refine ⟨fun g => m g + i (v g), fun g h => ?_⟩
          have h1 := hv g h
          simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply] at h1
          have h2 := congrArg i h1
          rw [map_add, map_neg, hu' g h, map_add, map_sub, hi] at h2
          change i (u.1 (g, h)) = g • (m h + i (v h)) - (m (g * h) + i (v (g * h))) + (m g + i (v g))
          rw [smul_add]
          have : i (u.1 (g, h)) = (g • i (v h) - i (v (g * h)) + i (v g)) + (g • m h - m (g * h) + m g) := by
            rw [← h2]; abel
          rw [this]; abel
      · intro hu
        rw [AddMonoidHom.mem_ker] at hu
        change QuotientAddGroup.mk (mapZ2 i hi u) = 0 at hu
        rw [QuotientAddGroup.eq_zero_iff] at hu
        obtain ⟨m, hm⟩ := hu
        change ∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g at hm
        let p : Z1 G P := ⟨fun g => q (m g), fun g h => by
          have h0 : q (g • m h - m (g * h) + m g) = 0 := by
            rw [← hm g h]
            exact (hex _).mpr ⟨u.1 (g, h), rfl⟩
          rw [map_add, map_sub, hq] at h0
          change q (m (g * h)) = g • q (m h) + q (m g)
          calc q (m (g * h))
              = (g • q (m h) + q (m g)) - (g • q (m h) - q (m (g * h)) + q (m g)) := by abel
            _ = (g • q (m h) + q (m g)) - 0 := by rw [h0]
            _ = g • q (m h) + q (m g) := sub_zero _⟩
        obtain ⟨u', hu', hf⟩ := hspecZ p m (fun _ => rfl)
        refine ⟨QuotientAddGroup.mk p, ?_⟩
        rw [QuotientAddGroup.lift_mk]
        change fZ p = QuotientAddGroup.mk u
        rw [hf]
        congr 1
        ext ⟨g, h⟩
        exact hi_inj (by rw [hu' g h, hm g h])

end OMA.P_mo_337552

theorem OMA.solution : type_of% @OMA.S_mo_337552.main := by
  intro G U M P D Pic _ _ _ _ _ _ _ _ _ _ _ i q j π hi hq hj hπ
    hi_inj hq_surj hex1 hj_inj hπ_surj hex2 hH1U hH1M hH1D
  refine ⟨?_, ?_⟩
  · -- P^G = q(M^G)
    intro p
    obtain ⟨m, hm⟩ := hq_surj p.1
    have hmem : ∀ g : G, ∃ u : U, i u = g • m - m := fun g =>
      (hex1 _).mp (by rw [map_sub, hq, hm, p.2 g, sub_self])
    let cU : OMA.S_mo_337552.Z1 G U :=
      ⟨fun g => (hmem g).choose, fun g h => hi_inj (by
        rw [map_add, hi, (hmem (g * h)).choose_spec, (hmem h).choose_spec,
          (hmem g).choose_spec, smul_sub, mul_smul]
        abel)⟩
    obtain ⟨u, hu⟩ := hH1U cU
    refine ⟨⟨m - i u, fun g => ?_⟩, ?_⟩
    · rw [smul_sub, ← hi]
      have h1 : i (cU.1 g) = i (g • u - u) := congrArg i (hu g)
      rw [(hmem g).choose_spec, map_sub, hi] at h1
      calc g • m - i (g • u)
          = g • m - g • i u := by rw [hi]
        _ = (g • m - m) - (g • i u - i u) + (m - i u) := by abel
        _ = 0 + (m - i u) := by rw [h1, sub_self]
        _ = m - i u := zero_add _
    · rw [map_sub, hm, (hex1 (i u)).mpr ⟨u, rfl⟩, sub_zero]
  · -- Connecting homomorphisms δ₁, δ₂, exactness, equivalence, restriction
    obtain ⟨δ₁, ι, hspec₁, hι_inj, hι_rng, hδ₁_surj, hι_mk⟩ :=
      OMA.P_mo_337552.delta1_exists j π hj hπ hj_inj hπ_surj hex2 hH1D
    obtain ⟨δ₂, hspec₂, hδ₂_inj, hδ₂_rng⟩ :=
      OMA.P_mo_337552.delta2_exists i q hi hq hi_inj hq_surj hex1 hH1M
    have hker : (δ₂.comp δ₁).ker = (OMA.S_mo_337552.mapFixed π hπ).range := by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        show δ₂ (δ₁ x) = 0 ↔ δ₁ x = 0 from ⟨fun h => hδ₂_inj (h.trans (map_zero δ₂).symm),
          fun h => by rw [h, map_zero]⟩,
        ← AddMonoidHom.mem_ker, ← hι_rng]
      constructor
      · rintro ⟨z, rfl⟩
        induction z using QuotientAddGroup.induction_on with
        | H d => exact ⟨d, (hι_mk d).symm⟩
      · rintro ⟨d, rfl⟩
        exact ⟨QuotientAddGroup.mk d, hι_mk d⟩
    have hrng : (δ₂.comp δ₁).range = (OMA.S_mo_337552.mapH2 i hi).ker := by
      rw [← hδ₂_rng]
      ext w
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨δ₁ x, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨x, rfl⟩ := hδ₁_surj y
        exact ⟨x, rfl⟩
    have heqv : Nonempty ((OMA.S_mo_337552.fixedSub G Pic ⧸ (OMA.S_mo_337552.mapFixed π hπ).range) ≃+
        (OMA.S_mo_337552.mapH2 i hi).ker) := by
      rw [← hker, ← hrng]
      exact ⟨QuotientAddGroup.quotientKerEquivRange (δ₂.comp δ₁)⟩
    refine ⟨δ₁, δ₂, ι, hspec₁, hspec₂, hι_inj, hι_rng, hδ₁_surj, hδ₂_inj, hδ₂_rng, hker, hrng, heqv, ?_⟩
    intro H x
    have hmem : δ₂ (δ₁ x) ∈ (OMA.S_mo_337552.mapH2 i hi).ker := by
      rw [← hrng]; exact ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker] at hmem ⊢
    induction h : δ₂ (δ₁ x) using QuotientAddGroup.induction_on with
    | H u =>
      rw [h] at hmem
      change QuotientAddGroup.mk (OMA.S_mo_337552.mapZ2 i hi u) = 0 at hmem
      rw [QuotientAddGroup.eq_zero_iff] at hmem
      obtain ⟨m, hm⟩ := hmem
      change QuotientAddGroup.mk (OMA.S_mo_337552.mapZ2 (G := H) i (fun g a => hi g.1 a)
        (OMA.S_mo_337552.resZ2 H u)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨fun g => m g.1, fun g h => hm g.1 h.1⟩
