import OMAStatements.S_mo_485088

namespace OMA.S_mo_485088

private lemma exp_burnside (d n : ℕ) (x : BurnsideGroup d n) : x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change (QuotientGroup.mk g) ^ n = 1
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨g, rfl⟩)

private lemma exp_solvable_burnside (d n m : ℕ) (x : SolvableBurnsideGroup d n m) : x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change (QuotientGroup.mk g) ^ n = 1
    rw [← QuotientGroup.mk_pow, exp_burnside]
    rfl

private def mkSolv (d n m : ℕ) : FreeGroup (Fin d) →* SolvableBurnsideGroup d n m :=
  (QuotientGroup.mk' (derivedSeries (BurnsideGroup d n) m)).comp
    (QuotientGroup.mk' (Subgroup.normalClosure {g : FreeGroup (Fin d) | ∃ x, g = x ^ n}))

private lemma mkSolv_surjective (d n m : ℕ) : Function.Surjective (mkSolv d n m) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

private lemma map_derivedSeries_le {G H : Type*} [Group G] [Group H] (φ : G →* H) (m : ℕ) :
    (derivedSeries G m).map φ ≤ derivedSeries H m := by
  induction m with
  | zero => simp [derivedSeries_zero]
  | succ m ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

private def liftSolv {d n m : ℕ} {G : Type*} [Group G] (f : Fin d → G)
    (hexp : ∀ g : G, g ^ n = 1) (hsolv : derivedSeries G m = ⊥) :
    SolvableBurnsideGroup d n m →* G := by
  let φ0 : FreeGroup (Fin d) →* G := FreeGroup.lift f
  let φ1 : BurnsideGroup d n →* G :=
    QuotientGroup.lift _ φ0 (by
      intro x hx
      have hle : Subgroup.normalClosure {g : FreeGroup (Fin d) | ∃ y, g = y ^ n} ≤ φ0.ker :=
        Subgroup.normalClosure_le_normal (fun g ⟨y, hy⟩ => by
          change φ0 g = 1
          rw [hy, map_pow, hexp])
      exact hle hx)
  exact QuotientGroup.lift _ φ1 (by
    intro x hx
    have hmem : φ1 x ∈ derivedSeries G m := map_derivedSeries_le φ1 m ⟨x, hx, rfl⟩
    rw [hsolv, Subgroup.mem_bot] at hmem
    exact hmem)

private lemma liftSolv_mkSolv {d n m : ℕ} {G : Type*} [Group G] (f : Fin d → G)
    (hexp : ∀ g : G, g ^ n = 1) (hsolv : derivedSeries G m = ⊥) (i : Fin d) :
    liftSolv f hexp hsolv (mkSolv d n m (FreeGroup.of i)) = f i := by
  change FreeGroup.lift f (FreeGroup.of i) = f i
  simp

private lemma card_B222 : Nat.card (SolvableBurnsideGroup 2 2 2) = 4 := by
  have h2 : ∀ x : SolvableBurnsideGroup 2 2 2, x ^ 2 = 1 := exp_solvable_burnside 2 2 2
  have hinv : ∀ x : SolvableBurnsideGroup 2 2 2, x⁻¹ = x := by
    intro x
    have hx := h2 x
    rw [sq] at hx
    exact inv_eq_of_mul_eq_one_right hx
  have hcomm : ∀ x y : SolvableBurnsideGroup 2 2 2, x * y = y * x := by
    intro x y
    calc x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv, hinv]
  let a := mkSolv 2 2 2 (FreeGroup.of 0)
  let b := mkSolv 2 2 2 (FreeGroup.of 1)
  let f : Fin 2 × Fin 2 → SolvableBurnsideGroup 2 2 2 := fun p => a ^ p.1.val * b ^ p.2.val
  have hsurj_f : Function.Surjective f := by
    let H : Subgroup (SolvableBurnsideGroup 2 2 2) :=
      { carrier := Set.range f
        one_mem' := ⟨(0, 0), by simp [f]⟩
        mul_mem' := by
          rintro _ _ ⟨⟨i1, j1⟩, rfl⟩ ⟨⟨i2, j2⟩, rfl⟩
          refine ⟨(⟨(i1.val + i2.val) % 2, Nat.mod_lt _ (by omega)⟩,
                   ⟨(j1.val + j2.val) % 2, Nat.mod_lt _ (by omega)⟩), ?_⟩
          dsimp [f]
          have hpow : ∀ (x : SolvableBurnsideGroup 2 2 2) (k : ℕ), x ^ (k % 2) = x ^ k := by
            intro x k
            conv_rhs => rw [← Nat.div_add_mod k 2]
            rw [pow_add, pow_mul, h2, one_pow, one_mul]
          rw [hpow, hpow, pow_add, pow_add]
          simp only [mul_assoc]
          rw [← mul_assoc (a ^ i2.val), hcomm (a ^ i2.val) (b ^ j1.val), mul_assoc]
        inv_mem' := by
          rintro x hx
          rw [hinv]
          exact hx }
    have hH : H = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases mkSolv_surjective 2 2 2 x with ⟨w, rfl⟩
      induction w using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact H.one_mem
      | of i =>
        fin_cases i
        · exact ⟨(1, 0), by simp [f, a]⟩
        · exact ⟨(0, 1), by simp [f, b]⟩
      | inv_of i ih =>
        rw [map_inv]
        exact H.inv_mem (ih trivial)
      | mul u v ihu ihv =>
        rw [map_mul]
        exact H.mul_mem (ihu trivial) (ihv trivial)
    intro x
    have hx : x ∈ H := by rw [hH]; trivial
    exact hx
  have hle : Nat.card (SolvableBurnsideGroup 2 2 2) ≤ 4 := by
    have := Nat.card_le_card_of_surjective f hsurj_f
    simpa using this
  let G := Multiplicative (ZMod 2 × ZMod 2)
  have hexpG : ∀ g : G, g ^ 2 = 1 := by
    intro g
    rw [sq, ← ofAdd_toAdd g, ← ofAdd_add]
    rcases Multiplicative.toAdd g with ⟨x, y⟩
    change Multiplicative.ofAdd ((x, y) + (x, y)) = Multiplicative.ofAdd (0, 0)
    congr 1
    ext <;> fin_cases x <;> fin_cases y <;> decide
  have hsolvG : derivedSeries G 2 = ⊥ := by
    have h1 : derivedSeries G 1 = ⊥ := by
      rw [derivedSeries_one, eq_bot_iff]
      change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ ⊥
      rw [Subgroup.commutator_le]
      intro x _ y _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm x y
    rw [derivedSeries_succ, h1, eq_bot_iff, Subgroup.commutator_le]
    intro x hx y _
    rw [Subgroup.mem_bot] at hx ⊢
    simp [hx]
  let gmap : Fin 2 → G := fun i => if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)
  let ψ := liftSolv (d := 2) (n := 2) (m := 2) gmap hexpG hsolvG
  have hsurj_ψ : Function.Surjective ψ := by
    intro y
    rcases y with ⟨x1, x2⟩
    refine ⟨a ^ x1.val * b ^ x2.val, ?_⟩
    rw [map_mul, map_pow, map_pow]
    have ha : ψ a = Multiplicative.ofAdd (1, 0) := liftSolv_mkSolv gmap hexpG hsolvG 0
    have hb : ψ b = Multiplicative.ofAdd (0, 1) := liftSolv_mkSolv gmap hexpG hsolvG 1
    rw [ha, hb]
    fin_cases x1 <;> fin_cases x2 <;> rfl
  have : Finite (SolvableBurnsideGroup 2 2 2) := Finite.of_surjective f hsurj_f
  have hge : 4 ≤ Nat.card (SolvableBurnsideGroup 2 2 2) := by
    have := Nat.card_le_card_of_surjective ψ hsurj_ψ
    simpa [G] using this
  omega

private lemma commute_conj_of_exp_three {G : Type*} [Group G] (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    x * (y * x * y⁻¹) = (y * x * y⁻¹) * x := by
  have hinv : ∀ g : G, g⁻¹ = g * g := by
    intro g
    have hg := h3 g
    rw [pow_succ, pow_two] at hg
    exact inv_eq_of_mul_eq_one_left hg
  have hinv2 : ∀ g : G, g⁻¹ * g⁻¹ = g := by
    intro g
    calc g⁻¹ * g⁻¹ = (g * g)⁻¹ := (mul_inv_rev g g).symm
      _ = (g⁻¹)⁻¹ := by rw [← hinv g]
      _ = g := inv_inv g
  have h1 : x * y * x = y⁻¹ * x⁻¹ * y⁻¹ := by
    have hxy := h3 (x * y)
    rw [pow_succ, pow_two] at hxy
    have : (x * y * x) * (y * x * y) = 1 := by
      simpa [mul_assoc] using hxy
    calc x * y * x = (y * x * y)⁻¹ := eq_inv_of_mul_eq_one_left this
      _ = y⁻¹ * x⁻¹ * y⁻¹ := by simp [mul_inv_rev, mul_assoc]
  have h2 : x * y⁻¹ * x = y * x⁻¹ * y := by
    have hxy := h3 (x * y⁻¹)
    rw [pow_succ, pow_two] at hxy
    have : (x * y⁻¹ * x) * (y⁻¹ * x * y⁻¹) = 1 := by
      simpa [mul_assoc] using hxy
    calc x * y⁻¹ * x = (y⁻¹ * x * y⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left this
      _ = y * x⁻¹ * y := by simp [mul_inv_rev, mul_assoc]
  calc x * (y * x * y⁻¹)
      = (x * y * x) * y⁻¹ := by group
    _ = (y⁻¹ * x⁻¹ * y⁻¹) * y⁻¹ := by rw [h1]
    _ = y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) := by group
    _ = y⁻¹ * x⁻¹ * y := by rw [hinv2 y]
    _ = (y * y) * x⁻¹ * y := by rw [hinv y]
    _ = y * (y * x⁻¹ * y) := by group
    _ = y * (x * y⁻¹ * x) := by rw [h2]
    _ = (y * x * y⁻¹) * x := by group

/-- The Heisenberg group of order 27 over `ZMod 3`. -/
private structure Heis3 where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
  deriving DecidableEq, Fintype

private lemma Heis3.eq_iff (a b : Heis3) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  cases a; cases b; simp

private instance : Group Heis3 where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩
  mul_assoc a b c := by
    rw [Heis3.eq_iff]
    exact ⟨by change (a.x + b.x) + c.x = a.x + (b.x + c.x); ring,
           by change (a.y + b.y) + c.y = a.y + (b.y + c.y); ring,
           by change (a.z + b.z + a.x * b.y) + c.z + (a.x + b.x) * c.y =
                a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y); ring⟩
  one_mul a := by
    rw [Heis3.eq_iff]
    exact ⟨by change 0 + a.x = a.x; ring,
           by change 0 + a.y = a.y; ring,
           by change 0 + a.z + 0 * a.y = a.z; ring⟩
  mul_one a := by
    rw [Heis3.eq_iff]
    exact ⟨by change a.x + 0 = a.x; ring,
           by change a.y + 0 = a.y; ring,
           by change a.z + 0 + a.x * 0 = a.z; ring⟩
  inv_mul_cancel a := by
    rw [Heis3.eq_iff]
    exact ⟨by change -a.x + a.x = 0; ring,
           by change -a.y + a.y = 0; ring,
           by change (-a.z + a.x * a.y) + a.z + (-a.x) * a.y = 0; ring⟩

private lemma heis3_exp_three (g : Heis3) : g ^ 3 = 1 := by
  rcases g with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma heis3_derived_two : derivedSeries Heis3 2 = ⊥ := by
  have h1 : ∀ g ∈ derivedSeries Heis3 1, g.x = 0 ∧ g.y = 0 := by
    intro g hg
    rw [derivedSeries_one] at hg
    have hle : commutator Heis3 ≤
        { carrier := {h : Heis3 | h.x = 0 ∧ h.y = 0}
          one_mem' := ⟨rfl, rfl⟩
          mul_mem' := by rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩; exact ⟨by simp [HMul.hMul, Mul.mul, ha1, hb1], by simp [HMul.hMul, Mul.mul, ha2, hb2]⟩
          inv_mem' := by rintro a ⟨ha1, ha2⟩; exact ⟨by simp [Inv.inv, ha1], by simp [Inv.inv, ha2]⟩ } := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      exact ⟨by change ((a.x + b.x) + -a.x) + -b.x = 0; ring,
             by change ((a.y + b.y) + -a.y) + -b.y = 0; ring⟩
    exact hle hg
  rw [derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  rcases h1 a ha with ⟨ha1, ha2⟩
  rcases h1 b hb with ⟨hb1, hb2⟩
  rw [Heis3.eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp [HMul.hMul, Mul.mul, ha1, ha2, hb1, hb2, add_comm]

private lemma card_B232 : Nat.card (SolvableBurnsideGroup 2 3 2) = 27 := by
  have h3 : ∀ x : SolvableBurnsideGroup 2 3 2, x ^ 3 = 1 := exp_solvable_burnside 2 3 2
  have hpow : ∀ (x : SolvableBurnsideGroup 2 3 2) (k : ℕ), x ^ (k % 3) = x ^ k := by
    intro x k
    conv_rhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, h3, one_pow, one_mul]
  let a := mkSolv 2 3 2 (FreeGroup.of 0)
  let b := mkSolv 2 3 2 (FreeGroup.of 1)
  let c := a⁻¹ * b⁻¹ * a * b
  have hac : a * c = c * a := by
    have h := commute_conj_of_exp_three h3 a b⁻¹
    simp only [inv_inv] at h
    calc a * c = b⁻¹ * a * b := by simp [c, mul_assoc]
      _ = a⁻¹ * (a * (b⁻¹ * a * b)) := by group
      _ = a⁻¹ * ((b⁻¹ * a * b) * a) := by rw [h]
      _ = c * a := by simp [c, mul_assoc]
  have hbc : b * c = c * b := by
    have h := commute_conj_of_exp_three h3 b a⁻¹
    simp only [inv_inv] at h
    have hc_inv : c⁻¹ = b⁻¹ * a⁻¹ * b * a := by simp [c, mul_inv_rev, mul_assoc]
    have hbc_inv : b * c⁻¹ = c⁻¹ * b := by
      calc b * c⁻¹ = a⁻¹ * b * a := by simp [hc_inv, mul_assoc]
        _ = b⁻¹ * (b * (a⁻¹ * b * a)) := by group
        _ = b⁻¹ * ((a⁻¹ * b * a) * b) := by rw [h]
        _ = c⁻¹ * b := by simp [hc_inv, mul_assoc]
    calc b * c = c * (c⁻¹ * b) * c := by group
      _ = c * (b * c⁻¹) * c := by rw [← hbc_inv]
      _ = c * b := by group
  have hba : b * a = a * b * c ^ 2 := by
    have hc3 : c ^ 3 = 1 := h3 c
    have hc2 : c ^ 2 = c⁻¹ := by
      rw [pow_succ, pow_two] at hc3
      exact eq_inv_of_mul_eq_one_left (by simpa [sq] using hc3)
    rw [hc2]
    simp [c, mul_inv_rev, mul_assoc]
  have hba_pow : ∀ i : ℕ, b * a ^ i = a ^ i * b * c ^ (2 * i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc b * a ^ (i + 1) = (b * a ^ i) * a := by rw [pow_succ, mul_assoc]
        _ = (a ^ i * b * c ^ (2 * i)) * a := by rw [ih]
        _ = a ^ i * b * (c ^ (2 * i) * a) := by group
        _ = a ^ i * b * (a * c ^ (2 * i)) := by rw [Commute.pow_left hac.symm]
        _ = a ^ i * (b * a) * c ^ (2 * i) := by group
        _ = a ^ i * (a * b * c ^ 2) * c ^ (2 * i) := by rw [hba]
        _ = a ^ (i + 1) * b * c ^ (2 * (i + 1)) := by
          rw [pow_succ, mul_add, pow_add]; group
  let f : Fin 3 × Fin 3 × Fin 3 → SolvableBurnsideGroup 2 3 2 :=
    fun p => a ^ p.1.val * b ^ p.2.1.val * c ^ p.2.2.val
  have hmul_a : ∀ x ∈ Set.range f, a * x ∈ Set.range f := by
    rintro _ ⟨⟨i, j, k⟩, rfl⟩
    refine ⟨(⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩, j, k), ?_⟩
    dsimp [f]
    rw [hpow, pow_succ']
    group
  have hmul_b : ∀ x ∈ Set.range f, b * x ∈ Set.range f := by
    rintro _ ⟨⟨i, j, k⟩, rfl⟩
    refine ⟨(i, ⟨(j.val + 1) % 3, Nat.mod_lt _ (by omega)⟩,
             ⟨(2 * i.val + k.val) % 3, Nat.mod_lt _ (by omega)⟩), ?_⟩
    dsimp [f]
    rw [hpow, hpow, pow_succ', pow_add]
    calc a ^ i.val * (b * b ^ j.val) * (c ^ (2 * i.val) * c ^ k.val)
        = a ^ i.val * b * (b ^ j.val * c ^ (2 * i.val)) * c ^ k.val := by group
      _ = a ^ i.val * b * (c ^ (2 * i.val) * b ^ j.val) * c ^ k.val := by
        rw [(Commute.pow_right (Commute.pow_left hbc _) _)]
      _ = (a ^ i.val * b * c ^ (2 * i.val)) * b ^ j.val * c ^ k.val := by group
      _ = (b * a ^ i.val) * b ^ j.val * c ^ k.val := by rw [← hba_pow]
      _ = b * (a ^ i.val * b ^ j.val * c ^ k.val) := by group
  have hsurj_f : Function.Surjective f := by
    have hmul_S : ∀ x : SolvableBurnsideGroup 2 3 2, ∀ y ∈ Set.range f, x * y ∈ Set.range f := by
      intro x
      rcases mkSolv_surjective 2 3 2 x with ⟨w, rfl⟩
      induction w using FreeGroup.induction_on with
      | C1 => intro y hy; simpa using hy
      | of i =>
        fin_cases i
        · exact hmul_a
        · exact hmul_b
      | inv_of i _ =>
        intro y hy
        rw [map_inv]
        have hinv_sq : ∀ g : SolvableBurnsideGroup 2 3 2, g⁻¹ = g * g := by
          intro g
          have hg := h3 g
          rw [pow_succ, pow_two] at hg
          exact inv_eq_of_mul_eq_one_left hg
        rw [hinv_sq, mul_assoc]
        fin_cases i
        · exact hmul_a _ (hmul_a _ hy)
        · exact hmul_b _ (hmul_b _ hy)
      | mul u v ihu ihv =>
        intro y hy
        rw [map_mul, mul_assoc]
        exact ihu _ (ihv _ hy)
    intro x
    have h1 : (1 : SolvableBurnsideGroup 2 3 2) ∈ Set.range f := ⟨(0, 0, 0), by simp [f]⟩
    simpa using hmul_S x 1 h1
  have hle : Nat.card (SolvableBurnsideGroup 2 3 2) ≤ 27 := by
    have := Nat.card_le_card_of_surjective f hsurj_f
    simpa using this
  let gmap : Fin 2 → Heis3 := fun i => if i = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩
  let ψ := liftSolv (d := 2) (n := 3) (m := 2) gmap heis3_exp_three heis3_derived_two
  have hsurj_ψ : Function.Surjective ψ := by
    intro ⟨x, y, z⟩
    refine ⟨a ^ x.val * b ^ y.val * c ^ (z - x * y).val, ?_⟩
    have ha : ψ a = ⟨1, 0, 0⟩ := liftSolv_mkSolv gmap heis3_exp_three heis3_derived_two 0
    have hb : ψ b = ⟨0, 1, 0⟩ := liftSolv_mkSolv gmap heis3_exp_three heis3_derived_two 1
    have hc : ψ c = ⟨0, 0, 1⟩ := by
      dsimp [c]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb]
      decide
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, ha, hb, hc]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have : Finite (SolvableBurnsideGroup 2 3 2) := Finite.of_surjective f hsurj_f
  have hge : 27 ≤ Nat.card (SolvableBurnsideGroup 2 3 2) := by
    have := Nat.card_le_card_of_surjective ψ hsurj_ψ
    have hcard : Nat.card Heis3 = 27 := by
      rw [Nat.card_eq_fintype_card]
      decide
    omega
  omega

end OMA.S_mo_485088

theorem OMA.solution : type_of% @OMA.S_mo_485088.main :=
  ⟨OMA.S_mo_485088.card_B222, OMA.S_mo_485088.card_B232⟩
