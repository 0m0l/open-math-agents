import OMAStatements.S_mo_372407

/-!
# Proof of MathOverflow 372407 (Centralized split extensions of oligomorphic groups)

Given an exact sequence `1 → K → G → Q → 1` with a centralizing section `s : Q →* G`
(`p ∘ s = id` and `Commute (i k) (s q)`), the map `(k, q) ↦ i k * s q` yields `G ≃* K × Q`.
Let `Q` act faithfully and oligomorphically on `ℕ`.
- If `K` is finite, `K` acts faithfully by left multiplication on `K`, and every `Fin m ↪ K` lies
  in a finite set; `K ⊕ ℕ ≃ ℕ` via `Fintype.equivFin K` and `Fin c ⊕ ℕ ≃ ℕ`.
- If `K` is oligomorphic, `K` acts faithfully and oligomorphically on `ℕ`, and `ℕ ⊕ ℕ ≃ ℕ`.

In both cases, `K × Q` acts coordinatewise on `X ⊕ ℕ` faithfully and oligomorphically (partitioning
each `n`-tuple by which indices land in `X` vs `ℕ`), which conjugates along `X ⊕ ℕ ≃ ℕ` and
`G ≃* K × Q` to an oligomorphic representation of `G` on `ℕ`.
-/

namespace OMA.P_mo_372407

open OMA.S_mo_372407

private def finSumNatEquiv (c : ℕ) : Fin c ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun k => k.1) (fun n => n + c)
  invFun m := if h : m < c then Sum.inl ⟨m, h⟩ else Sum.inr (m - c)
  left_inv z := by
    rcases z with k | n
    · simp [k.isLt]
    · have hnot : ¬ n + c < c := by omega
      simp [hnot]
  right_inv m := by
    by_cases h : m < c
    · simp [h]
    · simp [h]
      omega

private def natSumNatEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  left_inv z := by
    rcases z with n | n
    · simp
    · simp [Nat.add_mod]
      omega
  right_inv m := by
    by_cases h : m % 2 = 0 <;> simp [h] <;> omega

private def conjPerm {X : Type*} (e : X ≃ ℕ) : Equiv.Perm X →* Equiv.Perm ℕ where
  toFun σ := e.symm.trans (σ.trans e)
  map_one' := by
    ext y
    simp
  map_mul' σ τ := by
    ext y
    simp [Equiv.Perm.mul_apply]

private lemma oligomorphic_of_equiv {H X : Type*} [Group H] (e : X ≃ ℕ)
    (ρ : H →* Equiv.Perm X) (hinj : Function.Injective ρ)
    (horb : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ X),
      ∀ x : Fin n ↪ X, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)) :
    Oligomorphic H := by
  classical
  refine ⟨(conjPerm e).comp ρ, ?_, ?_⟩
  · intro h₁ h₂ heq
    apply hinj
    ext a
    have heval := congrArg (fun σ : Equiv.Perm ℕ => σ (e a)) heq
    dsimp [conjPerm] at heval
    simp only [Equiv.symm_apply_apply] at heval
    exact e.injective heval
  · intro n
    obtain ⟨R, hR⟩ := horb n
    refine ⟨R.image (fun y => y.trans e.toEmbedding), ?_⟩
    intro x
    obtain ⟨y, hyR, h, hy⟩ := hR (x.trans e.symm.toEmbedding)
    refine ⟨y.trans e.toEmbedding, Finset.mem_image_of_mem _ hyR, h, fun j => ?_⟩
    have hj := hy j
    dsimp [conjPerm]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hj ⊢
    calc
      x j = e (e.symm (x j)) := (e.apply_symm_apply (x j)).symm
      _ = e (ρ h (y j)) := congrArg e hj

private lemma oligomorphic_of_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (hO : Oligomorphic H₂) : Oligomorphic H₁ := by
  obtain ⟨ρ, hinj, horb⟩ := hO
  refine ⟨ρ.comp e.toMonoidHom, fun a b hab => e.injective (hinj hab), fun n => ?_⟩
  obtain ⟨R, hR⟩ := horb n
  refine ⟨R, fun x => ?_⟩
  obtain ⟨y, hy, h₂, hx⟩ := hR x
  exact ⟨y, hy, e.symm h₂, fun j => by simpa using hx j⟩

private noncomputable def splitMulEquiv {K G Q : Type*} [Group K] [Group G] [Group Q]
    (i : K →* G) (p : G →* Q) (hi : Function.Injective i) (_hp : Function.Surjective p)
    (hrange : i.range = p.ker) (s : Q →* G) (hps : p.comp s = MonoidHom.id Q)
    (hcomm : ∀ k q, Commute (i k) (s q)) : G ≃* K × Q :=
  let ψ : K × Q →* G :=
    { toFun := fun x => i x.1 * s x.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc
          i x.1 * i y.1 * (s x.2 * s y.2) = i x.1 * (i y.1 * s x.2) * s y.2 := by group
          _ = i x.1 * (s x.2 * i y.1) * s y.2 := by rw [(hcomm y.1 x.2).eq]
          _ = i x.1 * s x.2 * (i y.1 * s y.2) := by group }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hp_eq := congrArg p hxy
    have hpx : p (i x.1) = 1 := by
      rw [← MonoidHom.mem_ker, ← hrange]
      exact ⟨x.1, rfl⟩
    have hpy : p (i y.1) = 1 := by
      rw [← MonoidHom.mem_ker, ← hrange]
      exact ⟨y.1, rfl⟩
    have hps_eq : ∀ q : Q, p (s q) = q := fun q => congrArg (fun f => f q) hps
    dsimp [ψ] at hp_eq
    rw [map_mul, map_mul, hpx, hpy, one_mul, one_mul, hps_eq, hps_eq] at hp_eq
    have hik : i x.1 = i y.1 := by
      dsimp [ψ] at hxy
      rw [hp_eq] at hxy
      exact mul_right_cancel hxy
    exact Prod.ext (hi hik) hp_eq
  have hψ_surj : Function.Surjective ψ := by
    intro g
    have hps_eq : p (s (p g)) = p g := congrArg (fun f => f (p g)) hps
    have hker : g * (s (p g))⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hps_eq, mul_inv_cancel]
    rw [← hrange] at hker
    obtain ⟨k, hk⟩ := hker
    refine ⟨(k, p g), ?_⟩
    dsimp [ψ]
    rw [hk, inv_mul_cancel_right]
  (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

private def prodPerm {K Q X : Type*} [Group K] [Group Q]
    (ρK : K →* Equiv.Perm X) (ρQ : Q →* Equiv.Perm ℕ) : K × Q →* Equiv.Perm (X ⊕ ℕ) where
  toFun x := (ρK x.1).sumCongr (ρQ x.2)
  map_one' := by
    ext z
    rcases z with a | b <;> simp
  map_mul' x y := by
    ext z
    rcases z with a | b <;> simp

private lemma oligomorphic_prod {K Q X : Type*} [Group K] [Group Q]
    (e : X ⊕ ℕ ≃ ℕ)
    (ρK : K →* Equiv.Perm X) (hKinj : Function.Injective ρK)
    (hKorb : ∀ m : ℕ, ∃ R : Finset (Fin m ↪ X),
      ∀ x : Fin m ↪ X, ∃ y ∈ R, ∃ k : K, ∀ j, x j = ρK k (y j))
    (ρQ : Q →* Equiv.Perm ℕ) (hQinj : Function.Injective ρQ)
    (hQorb : ∀ m : ℕ, ∃ R : Finset (Fin m ↪ ℕ),
      ∀ x : Fin m ↪ ℕ, ∃ y ∈ R, ∃ q : Q, ∀ j, x j = ρQ q (y j)) :
    Oligomorphic (K × Q) := by
  classical
  refine oligomorphic_of_equiv e (prodPerm ρK ρQ) ?_ ?_
  · intro x y hxy
    have h1 : ρK x.1 = ρK y.1 := by
      ext a
      have ha := congrArg (fun σ : Equiv.Perm (X ⊕ ℕ) => σ (Sum.inl a)) hxy
      dsimp [prodPerm] at ha
      simpa using ha
    have h2 : ρQ x.2 = ρQ y.2 := by
      ext b
      have hb := congrArg (fun σ : Equiv.Perm (X ⊕ ℕ) => σ (Sum.inr b)) hxy
      dsimp [prodPerm] at hb
      simpa using hb
    exact Prod.ext (hKinj h1) (hQinj h2)
  · intro n
    let combine : ∀ S : Finset (Fin n),
        (Fin S.card ↪ X) → (Fin (Finset.univ \ S).card ↪ ℕ) → (Fin n ↪ X ⊕ ℕ) :=
      fun S yL yR =>
        let eS := S.orderIsoOfFin rfl
        let Sc := Finset.univ \ S
        let eSc := Sc.orderIsoOfFin rfl
        { toFun := fun j =>
            if hj : j ∈ S then Sum.inl (yL (eS.symm ⟨j, hj⟩))
            else Sum.inr (yR (eSc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))
          inj' := fun j₁ j₂ hj => by
            by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
            · simp only [dif_pos h1, dif_pos h2, Sum.inl.injEq] at hj
              have hsub := eS.symm.injective (yL.injective hj)
              exact congrArg Subtype.val hsub
            · simp only [dif_pos h1, dif_neg h2] at hj
              cases hj
            · simp only [dif_neg h1, dif_pos h2] at hj
              cases hj
            · simp only [dif_neg h1, dif_neg h2, Sum.inr.injEq] at hj
              have hsub := eSc.symm.injective (yR.injective hj)
              exact congrArg Subtype.val hsub }
    let repsS : Finset (Fin n) → Finset (Fin n ↪ X ⊕ ℕ) := fun S =>
      let RK := (hKorb S.card).choose
      let RQ := (hQorb (Finset.univ \ S).card).choose
      RK.biUnion fun yL => RQ.image fun yR => combine S yL yR
    refine ⟨(Finset.univ : Finset (Finset (Fin n))).biUnion repsS, fun x => ?_⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j => (x j).isLeft)
    let Sc : Finset (Fin n) := Finset.univ \ S
    let eS := S.orderIsoOfFin rfl
    let eSc := Sc.orderIsoOfFin rfl
    have hL_spec : ∀ j ∈ S, ∃ a : X, x j = Sum.inl a := by
      intro j hj
      have hl : (x j).isLeft = true := (Finset.mem_filter.mp hj).2
      cases hxj : x j with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp [hxj] at hl
    have hR_spec : ∀ j ∈ Sc, ∃ b : ℕ, x j = Sum.inr b := by
      intro j hj
      have hnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hnl : ¬ (x j).isLeft = true := fun hl =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl⟩)
      cases hxj : x j with
      | inl a => simp [hxj] at hnl
      | inr b => exact ⟨b, rfl⟩
    let xL : Fin S.card ↪ X :=
      { toFun := fun t => (hL_spec (eS t).1 (eS t).2).choose
        inj' := fun t₁ t₂ ht => by
          dsimp only at ht
          have h1 := (hL_spec (eS t₁).1 (eS t₁).2).choose_spec
          have h2 := (hL_spec (eS t₂).1 (eS t₂).2).choose_spec
          have hxeq : x (eS t₁).1 = x (eS t₂).1 := by rw [h1, h2, ht]
          exact eS.injective (Subtype.ext (x.injective hxeq)) }
    let xR : Fin Sc.card ↪ ℕ :=
      { toFun := fun t => (hR_spec (eSc t).1 (eSc t).2).choose
        inj' := fun t₁ t₂ ht => by
          dsimp only at ht
          have h1 := (hR_spec (eSc t₁).1 (eSc t₁).2).choose_spec
          have h2 := (hR_spec (eSc t₂).1 (eSc t₂).2).choose_spec
          have hxeq : x (eSc t₁).1 = x (eSc t₂).1 := by rw [h1, h2, ht]
          exact eSc.injective (Subtype.ext (x.injective hxeq)) }
    obtain ⟨yL, hyL, k, hk⟩ := (hKorb S.card).choose_spec xL
    obtain ⟨yR, hyR, q, hq⟩ := (hQorb Sc.card).choose_spec xR
    refine ⟨combine S yL yR, ?_, (k, q), fun j => ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨yL, hyL, ?_⟩
      exact Finset.mem_image_of_mem _ hyR
    · by_cases hj : j ∈ S
      · have hxL_eq : x (eS (eS.symm ⟨j, hj⟩)).1 = Sum.inl (xL (eS.symm ⟨j, hj⟩)) :=
          (hL_spec _ (eS (eS.symm ⟨j, hj⟩)).2).choose_spec
        have happly : (eS (eS.symm ⟨j, hj⟩)).1 = j :=
          congrArg Subtype.val (eS.apply_symm_apply ⟨j, hj⟩)
        rw [happly] at hxL_eq
        have hcombL : combine S yL yR j = Sum.inl (yL (eS.symm ⟨j, hj⟩)) := dif_pos hj
        change x j = (Equiv.sumCongr (ρK k) (ρQ q)) (combine S yL yR j)
        rw [hcombL, Equiv.sumCongr_apply, Sum.map_inl, ← hk (eS.symm ⟨j, hj⟩)]
        exact hxL_eq
      · have hjSc : j ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        have hxR_eq : x (eSc (eSc.symm ⟨j, hjSc⟩)).1 = Sum.inr (xR (eSc.symm ⟨j, hjSc⟩)) :=
          (hR_spec _ (eSc (eSc.symm ⟨j, hjSc⟩)).2).choose_spec
        have happly : (eSc (eSc.symm ⟨j, hjSc⟩)).1 = j :=
          congrArg Subtype.val (eSc.apply_symm_apply ⟨j, hjSc⟩)
        rw [happly] at hxR_eq
        have hcombR : combine S yL yR j = Sum.inr (yR (eSc.symm ⟨j, hjSc⟩)) := dif_neg hj
        change x j = (Equiv.sumCongr (ρK k) (ρQ q)) (combine S yL yR j)
        rw [hcombR, Equiv.sumCongr_apply, Sum.map_inr, ← hq (eSc.symm ⟨j, hjSc⟩)]
        exact hxR_eq

private theorem oligomorphic_split_extension :
    ∀ (K G Q : Type*) [Group K] [Group G] [Group Q]
      [Countable K] [Countable G] [Countable Q]
      (i : K →* G) (p : G →* Q),
      Function.Injective i → Function.Surjective p → i.range = p.ker →
      Oligomorphic Q → (Finite K ∨ Oligomorphic K) →
      (∃ s : Q →* G, p.comp s = MonoidHom.id Q ∧
        ∀ k q, Commute (i k) (s q)) → Oligomorphic G := by
  intro K G Q _ _ _ _ _ _ i p hi hp hrange hQ hK hs
  obtain ⟨s, hps, hcomm⟩ := hs
  let eG : G ≃* K × Q := splitMulEquiv i p hi hp hrange s hps hcomm
  obtain ⟨ρQ, hQinj, hQorb⟩ := hQ
  apply oligomorphic_of_mulEquiv eG
  rcases hK with hKfin | hKOlig
  · let instFin : Finite K := hKfin
    let instFintype : Fintype K := Fintype.ofFinite K
    let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
    let eSum : K ⊕ ℕ ≃ ℕ := (eK.sumCongr (Equiv.refl ℕ)).trans (finSumNatEquiv (Fintype.card K))
    let ρK : K →* Equiv.Perm K := MulAction.toPermHom K K
    have hKinj : Function.Injective ρK := by
      intro k₁ k₂ h
      have h1 := congrArg (fun σ : Equiv.Perm K => σ 1) h
      simpa [ρK] using h1
    have hKorb : ∀ m : ℕ, ∃ R : Finset (Fin m ↪ K),
        ∀ x : Fin m ↪ K, ∃ y ∈ R, ∃ k : K, ∀ j, x j = ρK k (y j) := by
      intro m
      let instEmb : Fintype (Fin m ↪ K) := Fintype.ofFinite (Fin m ↪ K)
      exact ⟨Finset.univ, fun x => ⟨x, Finset.mem_univ x, 1, fun j => by simp⟩⟩
    exact oligomorphic_prod eSum ρK hKinj hKorb ρQ hQinj hQorb
  · obtain ⟨ρK, hKinj, hKorb⟩ := hKOlig
    exact oligomorphic_prod natSumNatEquiv ρK hKinj hKorb ρQ hQinj hQorb

end OMA.P_mo_372407

theorem OMA.solution : type_of% @OMA.S_mo_372407.main :=
  OMA.P_mo_372407.oligomorphic_split_extension
