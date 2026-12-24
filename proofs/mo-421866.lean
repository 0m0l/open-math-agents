import OMAStatements.S_mo_421866

namespace OMA.S_mo_421866

private lemma tate_ext {p : Nat} {A : Type} [AddCommGroup A]
    {x y : TateModule p A} (h : ∀ n : Nat, x.seq n = y.seq n) : x = y := by
  cases x
  cases y
  congr
  funext n
  exact h n

private lemma tate_p_torsion_free (p : Nat) (A : Type) [AddCommGroup A]
    (x : TateModule p A) (h : tateNSmul p x = tateZero p A) : x = tateZero p A := by
  apply tate_ext
  intro n
  have h1 : p • x.seq (n + 1) = 0 := congrArg (fun t => t.seq (n + 1)) h
  rw [← x.compat n, h1]
  rfl

private lemma tate_pow_compat {p : Nat} {A : Type} [AddCommGroup A]
    (x : TateModule p A) (k n : Nat) : (p ^ k) • x.seq (n + k) = x.seq n := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, one_smul, Nat.add_zero]
  | succ k ih =>
    rw [Nat.pow_succ, mul_smul, ← Nat.add_assoc, x.compat (n + k), ih]

private lemma tate_fixed_zero {G : Type} [Group G] {p : Nat} {A : Type}
    [AddCommGroup A] [DistribMulAction G A]
    (hbd : HasBoundedFixedPTorsion G p A)
    (x : TateModule p A) (hx : ∀ g : G, tateGSmul g x = x) : x = tateZero p A := by
  rcases hbd with ⟨m, hm⟩
  apply tate_ext
  intro n
  have hfix : ∀ g : G, g • x.seq (n + m) = x.seq (n + m) :=
    fun g => congrArg (fun t => t.seq (n + m)) (hx g)
  have htor : ∃ r : Nat, (p ^ r) • x.seq (n + m) = 0 := ⟨n + m, x.torsion (n + m)⟩
  have hm0 : (p ^ m) • x.seq (n + m) = 0 := hm (x.seq (n + m)) hfix htor
  rw [← tate_pow_compat x m n, hm0]
  rfl

private lemma ratTate_fixed_zero {G : Type} [Group G] {p : Nat} {A : Type}
    [AddCommGroup A] [DistribMulAction G A]
    (hbd : HasBoundedFixedPTorsion G p A)
    (v : TateModule p A × Nat) (hv : IsRatTateFixed G v) :
    ratTateEquiv v (tateZero p A, 0) := by
  rcases v with ⟨x, k⟩
  have hxfix : ∀ g : G, tateGSmul g x = x := by
    intro g
    apply tate_ext
    intro n
    change g • x.seq n = x.seq n
    have hgk : (p ^ k) • (g • x.seq (n + k)) = (p ^ k) • x.seq (n + k) := hv g (n + k)
    rw [← tate_pow_compat x k n, ← smul_comm, hgk]
  have hx0 : x = tateZero p A := tate_fixed_zero hbd x hxfix
  intro n
  rw [hx0]
  change (p ^ 0) • (0 : A) = (p ^ k) • (0 : A)
  rw [smul_zero, smul_zero]

private lemma ratTate_fixed_nonzero {G : Type} [Group G] {p : Nat} {A : Type}
    [AddCommGroup A] [DistribMulAction G A]
    (h : ∃ x : TateModule p A, x ≠ tateZero p A ∧ ∀ g : G, tateGSmul g x = x) :
    ∃ v : TateModule p A × Nat, IsRatTateFixed G v ∧ ¬ ratTateEquiv v (tateZero p A, 0) := by
  rcases h with ⟨x, hne, hfix⟩
  refine ⟨(x, 0), ?_, ?_⟩
  · intro g n
    change (p ^ 0) • (g • x.seq n) = (p ^ 0) • x.seq n
    have hgn : g • x.seq n = x.seq n := congrArg (fun t => t.seq n) (hfix g)
    rw [hgn]
  · intro heq
    apply hne
    apply tate_ext
    intro n
    have hn : (p ^ 0) • x.seq n = (p ^ 0) • (0 : A) := heq n
    rw [Nat.pow_zero, one_smul, one_smul] at hn
    exact hn

private lemma field_smul_eq_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {c : k} {v : V} (hc : c ≠ 0) (hcv : c • v = 0) : v = 0 := by
  have h1 : c⁻¹ • (c • v) = c⁻¹ • (0 : V) := congrArg (c⁻¹ • ·) hcv
  rw [← mul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h1
  exact h1

private lemma submodule_mem_sup {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (W₁ W₂ : Submodule k V) (v : V) :
    v ∈ W₁ ⊔ W₂ ↔ ∃ w₁ : V, w₁ ∈ W₁ ∧ ∃ w₂ : V, w₂ ∈ W₂ ∧ w₁ + w₂ = v := by
  let S : Submodule k V :=
    { carrier := { x | ∃ w₁ : V, w₁ ∈ W₁ ∧ ∃ w₂ : V, w₂ ∈ W₂ ∧ w₁ + w₂ = x }
      zero_mem' := ⟨0, W₁.zero_mem, 0, W₂.zero_mem, add_zero 0⟩
      add_mem' := by
        rintro x y ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        exact ⟨a₁ + b₁, W₁.add_mem ha₁ hb₁, a₂ + b₂, W₂.add_mem ha₂ hb₂,
          add_add_add_comm a₁ b₁ a₂ b₂⟩
      smul_mem' := by
        rintro c x ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        exact ⟨c • a₁, W₁.smul_mem c ha₁, c • a₂, W₂.smul_mem c ha₂, (smul_add c a₁ a₂).symm⟩ }
  constructor
  · intro hv
    have hle : W₁ ⊔ W₂ ≤ S := sup_le
      (fun x hx => ⟨x, hx, 0, W₂.zero_mem, add_zero x⟩)
      (fun y hy => ⟨0, W₁.zero_mem, y, hy, zero_add y⟩)
    exact hle hv
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    have h1 : w₁ ∈ W₁ ⊔ W₂ := (le_sup_left : W₁ ≤ W₁ ⊔ W₂) hw₁
    have h2 : w₂ ∈ W₁ ⊔ W₂ := (le_sup_right : W₂ ≤ W₁ ⊔ W₂) hw₂
    exact (W₁ ⊔ W₂).add_mem h1 h2

private lemma galoisFixed_stable (k G V : Type) [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V] :
    IsGaloisStable (G := G) (GaloisFixed k G V) := by
  intro g w hw h
  rw [hw g, hw h]

private lemma inter_galoisFixed_eq_bot {k G V : Type} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V]
    (W : Submodule k V) (χ : G → kˣ)
    (hχ : ActsByCharacter W χ) (hnt : ∃ g : G, χ g ≠ 1) :
    W ⊓ GaloisFixed k G V = ⊥ := by
  rcases hnt with ⟨g, hg⟩
  apply le_antisymm _ bot_le
  intro w hw
  rcases hw with ⟨hwW, hwFix⟩
  have h1 : g • w = w := hwFix g
  have h2 : g • w = (χ g : k) • w := hχ g w hwW
  have hsub : ((χ g : k) - 1) • w = 0 := by
    rw [sub_smul, one_smul, ← h2, h1, sub_self]
  have hne : (χ g : k) - 1 ≠ 0 := fun h0 => hg (Units.ext (sub_eq_zero.mp h0))
  exact field_smul_eq_zero hne hsub

private lemma direct_sum_galoisFixed_eq_bot {k G V : Type} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V]
    (W₁ W₂ : Submodule k V) (χ₁ χ₂ : G → kˣ)
    (hsup : W₁ ⊔ W₂ = ⊤) (hinf : W₁ ⊓ W₂ = ⊥)
    (hχ₁ : ActsByCharacter W₁ χ₁) (hχ₂ : ActsByCharacter W₂ χ₂)
    (hnt₁ : ∃ g : G, χ₁ g ≠ 1) (hnt₂ : ∃ g : G, χ₂ g ≠ 1) :
    GaloisFixed k G V = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  have hv_sup : v ∈ W₁ ⊔ W₂ := by
    rw [hsup]
    trivial
  rcases (submodule_mem_sup W₁ W₂ v).mp hv_sup with ⟨w₁, hw₁, w₂, hw₂, hadd⟩
  have hkill : ∀ g : G, ((χ₁ g : k) - 1) • w₁ = 0 ∧ (1 - (χ₂ g : k)) • w₂ = 0 := by
    intro g
    have hgv : g • v = v := hv g
    rw [← hadd, smul_add, hχ₁ g w₁ hw₁, hχ₂ g w₂ hw₂] at hgv
    have heq : ((χ₁ g : k) - 1) • w₁ = (1 - (χ₂ g : k)) • w₂ := by
      rw [sub_smul, sub_smul, one_smul, one_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hgv, add_comm])
    have hmem₁ : ((χ₁ g : k) - 1) • w₁ ∈ W₁ := W₁.smul_mem _ hw₁
    have hmem₂ : ((χ₁ g : k) - 1) • w₁ ∈ W₂ := by
      rw [heq]
      exact W₂.smul_mem _ hw₂
    have hmem_inf : ((χ₁ g : k) - 1) • w₁ ∈ W₁ ⊓ W₂ := ⟨hmem₁, hmem₂⟩
    rw [hinf] at hmem_inf
    have h0₁ : ((χ₁ g : k) - 1) • w₁ = 0 := hmem_inf
    exact ⟨h0₁, heq.symm.trans h0₁⟩
  rcases hnt₁ with ⟨g₁, hg₁⟩
  rcases hnt₂ with ⟨g₂, hg₂⟩
  have hw₁_zero : w₁ = 0 :=
    field_smul_eq_zero (fun h0 => hg₁ (Units.ext (sub_eq_zero.mp h0))) (hkill g₁).1
  have hw₂_zero : w₂ = 0 :=
    field_smul_eq_zero (fun h0 => hg₂ (Units.ext (sub_eq_zero.mp h0).symm)) (hkill g₂).2
  change v = 0
  rw [← hadd, hw₁_zero, hw₂_zero, add_zero]

private structure Rat2 where
  fst : Rat
  snd : Rat

private lemma rat2_ext {u v : Rat2} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u
  cases v
  congr

private lemma cm_witness :
    ∃ (G : Type) (_ : Group G) (V : Type) (_ : AddCommGroup V) (_ : Module Rat V)
      (_ : DistribMulAction G V) (_ : SMulCommClass G Rat V)
      (W₁ W₂ : Submodule Rat V),
      IsGaloisStable (G := G) W₁ ∧ IsGaloisStable (G := G) W₂ ∧
      W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧ W₂ ≠ ⊥ ∧ W₂ ≠ ⊤ ∧
      W₁ ⊔ W₂ = ⊤ ∧ W₁ ⊓ W₂ = ⊥ ∧
      GaloisFixed Rat G V = ⊥ := by
  let instAdd : AddCommGroup Rat2 :=
    { add := fun u v => ⟨u.fst + v.fst, u.snd + v.snd⟩
      add_assoc := fun u v w => rat2_ext (add_assoc _ _ _) (add_assoc _ _ _)
      zero := ⟨0, 0⟩
      zero_add := fun u => rat2_ext (zero_add _) (zero_add _)
      add_zero := fun u => rat2_ext (add_zero _) (add_zero _)
      nsmul := fun n u => ⟨n • u.fst, n • u.snd⟩
      nsmul_zero := fun u => rat2_ext (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun n u => rat2_ext (succ_nsmul _ _) (succ_nsmul _ _)
      neg := fun u => ⟨-u.fst, -u.snd⟩
      zsmul := fun n u => ⟨n • u.fst, n • u.snd⟩
      zsmul_zero' := fun u => rat2_ext (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun n u => rat2_ext (SubNegMonoid.zsmul_succ' n u.fst) (SubNegMonoid.zsmul_succ' n u.snd)
      zsmul_neg' := fun n u => rat2_ext (SubNegMonoid.zsmul_neg' n u.fst) (SubNegMonoid.zsmul_neg' n u.snd)
      neg_add_cancel := fun u => rat2_ext (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun u v => rat2_ext (add_comm _ _) (add_comm _ _) }
  let instMod : @Module Rat Rat2 _ instAdd.toAddCommMonoid :=
    { smul := fun c u => ⟨c * u.fst, c * u.snd⟩
      one_smul := fun u => rat2_ext (one_mul _) (one_mul _)
      mul_smul := fun a b u => rat2_ext (mul_assoc _ _ _) (mul_assoc _ _ _)
      smul_zero := fun c => rat2_ext (mul_zero _) (mul_zero _)
      smul_add := fun c u v => rat2_ext (mul_add _ _ _) (mul_add _ _ _)
      add_smul := fun a b u => rat2_ext (add_mul _ _ _) (add_mul _ _ _)
      zero_smul := fun u => rat2_ext (zero_mul _) (zero_mul _) }
  let instAct : @DistribMulAction Ratˣ Rat2 _ instAdd.toAddMonoid :=
    { smul := fun g u => ⟨g.val * u.fst, (g.val * g.val) * u.snd⟩
      one_smul := fun u => rat2_ext (one_mul _) (by
        change (1 * 1 : Rat) * u.snd = u.snd
        rw [one_mul, one_mul])
      mul_smul := fun g h u => rat2_ext (mul_assoc _ _ _) (by
        change ((g.val * h.val) * (g.val * h.val)) * u.snd =
          (g.val * g.val) * ((h.val * h.val) * u.snd)
        have hsq : (g.val * h.val) * (g.val * h.val) = (g.val * g.val) * (h.val * h.val) := by
          rw [mul_assoc g.val h.val (g.val * h.val), ← mul_assoc h.val g.val h.val,
            mul_comm h.val g.val, mul_assoc g.val h.val h.val, ← mul_assoc g.val g.val (h.val * h.val)]
        rw [hsq, mul_assoc])
      smul_zero := fun g => rat2_ext (mul_zero _) (mul_zero _)
      smul_add := fun g u v => rat2_ext (mul_add _ _ _) (mul_add _ _ _) }
  let instComm : @SMulCommClass Ratˣ Rat Rat2 instAct.toSMul instMod.toSMul :=
    @SMulCommClass.mk Ratˣ Rat Rat2 instAct.toSMul instMod.toSMul (fun g c u =>
      rat2_ext
        (by
          change g.val * (c * u.fst) = c * (g.val * u.fst)
          rw [← mul_assoc, mul_comm g.val c, mul_assoc])
        (by
          change (g.val * g.val) * (c * u.snd) = c * ((g.val * g.val) * u.snd)
          rw [← mul_assoc, mul_comm (g.val * g.val) c, mul_assoc]))
  let W₁ : @Submodule Rat Rat2 _ instAdd.toAddCommMonoid instMod :=
    { carrier := { u | u.snd = 0 }
      zero_mem' := rfl
      add_mem' := fun {u v} hu hv => by
        change u.snd + v.snd = 0
        rw [hu, hv, add_zero]
      smul_mem' := fun c {u} hu => by
        change c * u.snd = 0
        rw [hu, mul_zero] }
  let W₂ : @Submodule Rat Rat2 _ instAdd.toAddCommMonoid instMod :=
    { carrier := { u | u.fst = 0 }
      zero_mem' := rfl
      add_mem' := fun {u v} hu hv => by
        change u.fst + v.fst = 0
        rw [hu, hv, add_zero]
      smul_mem' := fun c {u} hu => by
        change c * u.fst = 0
        rw [hu, mul_zero] }
  refine ⟨Ratˣ, inferInstance, Rat2, instAdd, instMod, instAct, instComm, W₁, W₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g w hw
    change (g.val * g.val) * w.snd = 0
    rw [hw, mul_zero]
  · intro g w hw
    change g.val * w.fst = 0
    rw [hw, mul_zero]
  · intro h
    have hmem : (⟨1, 0⟩ : Rat2) ∈ W₁ := rfl
    rw [h] at hmem
    have h10 : (1 : Rat) = 0 := congrArg Rat2.fst hmem
    exact one_ne_zero h10
  · intro h
    have hmem : (⟨0, 1⟩ : Rat2) ∈ W₁ := by
      rw [h]
      trivial
    exact one_ne_zero hmem
  · intro h
    have hmem : (⟨0, 1⟩ : Rat2) ∈ W₂ := rfl
    rw [h] at hmem
    have h10 : (1 : Rat) = 0 := congrArg Rat2.snd hmem
    exact one_ne_zero h10
  · intro h
    have hmem : (⟨1, 0⟩ : Rat2) ∈ W₂ := by
      rw [h]
      trivial
    exact one_ne_zero hmem
  · apply le_antisymm le_top
    intro v _
    exact (@submodule_mem_sup Rat Rat2 _ instAdd instMod W₁ W₂ v).mpr
      ⟨⟨v.fst, 0⟩, rfl, ⟨0, v.snd⟩, rfl, rat2_ext (add_zero v.fst) (zero_add v.snd)⟩
  · apply le_antisymm _ bot_le
    intro v hv
    exact rat2_ext hv.2 hv.1
  · let g₀ : Ratˣ :=
      Units.mk0 ((2 : Int) : Rat) (fun h => (by decide : (2 : Int) ≠ 0) (Int.cast_eq_zero.mp h))
    refine @direct_sum_galoisFixed_eq_bot Rat Ratˣ Rat2 _ _ instAdd instMod instAct instComm
      W₁ W₂ (fun g => g) (fun g => g * g) ?_ ?_ ?_ ?_ ?_ ?_
    · apply le_antisymm le_top
      intro v _
      exact (@submodule_mem_sup Rat Rat2 _ instAdd instMod W₁ W₂ v).mpr
        ⟨⟨v.fst, 0⟩, rfl, ⟨0, v.snd⟩, rfl, rat2_ext (add_zero v.fst) (zero_add v.snd)⟩
    · apply le_antisymm _ bot_le
      intro v hv
      exact rat2_ext hv.2 hv.1
    · intro g w hw
      apply rat2_ext
      · rfl
      · change (g.val * g.val) * w.snd = g.val * w.snd
        rw [hw, mul_zero, mul_zero]
    · intro g w hw
      apply rat2_ext
      · change g.val * w.fst = (g.val * g.val) * w.fst
        rw [hw, mul_zero, mul_zero]
      · rfl
    · refine ⟨g₀, fun h => ?_⟩
      have hv : ((2 : Int) : Rat) = ((1 : Int) : Rat) := by
        simpa [g₀] using congrArg Units.val h
      exact (by decide : (2 : Int) ≠ 1) (Int.cast_injective hv)
    · refine ⟨g₀, fun h => ?_⟩
      have hv : ((2 : Int) : Rat) * ((2 : Int) : Rat) = ((1 : Int) : Rat) := by
        simpa [g₀] using congrArg Units.val h
      rw [← Int.cast_mul] at hv
      exact (by decide : (2 : Int) * 2 ≠ 1) (Int.cast_injective hv)

end OMA.S_mo_421866

theorem OMA.solution : type_of% @OMA.S_mo_421866.main :=
  ⟨OMA.S_mo_421866.tate_p_torsion_free,
   fun _ _ _ _ _ _ hbd =>
     ⟨OMA.S_mo_421866.tate_fixed_zero hbd, OMA.S_mo_421866.ratTate_fixed_zero hbd⟩,
   fun _ _ _ _ _ _ h => OMA.S_mo_421866.ratTate_fixed_nonzero h,
   fun k G V _ _ _ _ _ _ =>
     ⟨OMA.S_mo_421866.galoisFixed_stable k G V,
      fun W χ hχ hnt => OMA.S_mo_421866.inter_galoisFixed_eq_bot W χ hχ hnt,
      fun W₁ W₂ χ₁ χ₂ hsup hinf hχ₁ hχ₂ hnt₁ hnt₂ =>
        OMA.S_mo_421866.direct_sum_galoisFixed_eq_bot W₁ W₂ χ₁ χ₂ hsup hinf hχ₁ hχ₂ hnt₁ hnt₂⟩,
   OMA.S_mo_421866.cm_witness⟩
