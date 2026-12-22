import OMAStatements.S_mo_294202

namespace OMA_mo_294202_Proof

open OMA.S_mo_294202

private instance {G : Type*} [AddCommGroup G] : Std.Associative (α := G) (· + ·) := ⟨add_assoc⟩
private instance {G : Type*} [AddCommGroup G] : Std.Commutative (α := G) (· + ·) := ⟨add_comm⟩
private instance {K : Type*} [Field K] : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
private instance {K : Type*} [Field K] : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

private lemma neg_add {G : Type*} [AddCommGroup G] (a b : G) : -(a + b) = -a + -b := by
  rw [neg_add_rev, add_comm]

private lemma neg_sub {G : Type*} [AddCommGroup G] (a b : G) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

private lemma add_sub_cancel {G : Type*} [AddCommGroup G] (a b : G) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm b, ← add_assoc, add_neg_cancel, zero_add]

private lemma add_add_sub_cancel {G : Type*} [AddCommGroup G] (a b : G) :
    (a + b) + (a - b) = a + a := by
  rw [sub_eq_add_neg]
  calc a + b + (a + -b) = (a + a) + (b + -b) := by ac_rfl
    _ = a + a := by rw [add_neg_cancel, add_zero]

private lemma add_sub_sub_cancel {G : Type*} [AddCommGroup G] (a b : G) :
    (a + b) - (a - b) = b + b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  calc a + b + (-a + b) = (a + -a) + (b + b) := by ac_rfl
    _ = b + b := by rw [add_neg_cancel, zero_add]

private lemma neg_zero' {G : Type*} [AddCommGroup G] : -(0 : G) = 0 :=
  (eq_neg_of_add_eq_zero_left (add_zero (0 : G))).symm

private lemma sub_zero' {G : Type*} [AddCommGroup G] (a : G) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero', add_zero]

private lemma eq_of_sub_eq_zero {G : Type*} [AddCommGroup G] {a b : G} (h : a - b = 0) : a = b := by
  have := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
  exact this

private lemma neg_ne_zero_of {G : Type*} [AddCommGroup G] {a : G} (ha : a ≠ 0) : -a ≠ 0 :=
  fun h => ha (by have := congrArg (- ·) h; rw [neg_neg, neg_zero'] at this; exact this)

private lemma neg_eq_zero_of {G : Type*} [AddCommGroup G] {a : G} (h : -a = 0) : a = 0 := by
  have := congrArg (- ·) h; rw [neg_neg, neg_zero'] at this; exact this

private lemma add_eq_zero_of_eq_neg {G : Type*} [AddCommGroup G] {a b : G} (h : a = -b) :
    a + b = 0 := by rw [h, neg_add_cancel]

private lemma mul_inv_cancel₀ {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  Field.mul_inv_cancel a ha

private lemma inv_mul_cancel₀ {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel₀ ha

private lemma inv_mul_cancel_left₀ {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b : K) :
    a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private lemma mul_inv_cancel_left₀ {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b : K) :
    a * (a⁻¹ * b) = b := by
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private lemma one_ne_zero {K : Type*} [Field K] : (1 : K) ≠ 0 := by
  rcases exists_pair_ne K with ⟨x, y, hxy⟩
  intro h
  apply hxy
  rw [← one_mul x, ← one_mul y, h, zero_mul, zero_mul]

private lemma mul_ne_zero {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := fun h => hb (by
  have := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_zero] at this
  exact this)

private lemma mul_inv₀ {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    calc (a * b) * (b⁻¹ * a⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
      _ = 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul]
  have h2 : (a * b) * (a * b)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ha hb)
  have := congrArg ((a * b)⁻¹ * ·) (h2.trans h1.symm)
  rw [inv_mul_cancel_left₀ (mul_ne_zero ha hb), inv_mul_cancel_left₀ (mul_ne_zero ha hb)] at this
  exact this

private lemma mul_eq_zero_or {K : Type*} [Field K] {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  Classical.byContradiction fun hne =>
    mul_ne_zero (fun ha => hne (Or.inl ha)) (fun hb => hne (Or.inr hb)) h

private lemma sub_ne_zero_of {G : Type*} [AddCommGroup G] {a b : G} (h : a ≠ b) : a - b ≠ 0 :=
  fun h0 => h (eq_of_sub_eq_zero h0)

private lemma three_eq_add_one {K : Type*} [Field K] : (3 : K) = 2 + 1 := by
  rw [← Nat.cast_ofNat (n := 3), show (3 : ℕ) = 2 + 1 from rfl,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

private lemma three_eq_111 {K : Type*} [Field K] : (3 : K) = 1 + 1 + 1 := by
  rw [three_eq_add_one, ← one_add_one_eq_two]

/-! ### Vector space helper lemmas -/

private lemma smul_zero' {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (a : K) : smul a 0 = 0 := by
  have h : smul a (0 + 0) = smul a 0 + smul a 0 := hvs.1 a 0 0
  rw [add_zero] at h
  have h' : smul a 0 + 0 = smul a 0 + smul a 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma zero_smul' {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (x : V) : smul 0 x = 0 := by
  have h : smul (0 + 0) x = smul 0 x + smul 0 x := hvs.2.1 0 0 x
  rw [add_zero] at h
  have h' : smul 0 x + 0 = smul 0 x + smul 0 x := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma neg_one_smul' {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (x : V) : smul (-1) x = -x := by
  have h : smul (-1) x + smul 1 x = 0 := by
    rw [← hvs.2.1 (-1) 1 x, neg_add_cancel, zero_smul' hvs]
  rw [hvs.2.2.2] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma smul_neg' {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (a : K) (x : V) :
    smul a (-x) = -smul a x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hvs.1 a (-x) x, neg_add_cancel, smul_zero' hvs]

private lemma smul_sub' {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (a : K) (x y : V) :
    smul a (x - y) = smul a x - smul a y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hvs.1, smul_neg' hvs]

private lemma linear_zero {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    {smulV : K → V → V} {smulW : K → W → W} {T : V → W}
    (hT : IsLinear smulV smulW T) : T 0 = 0 := by
  have h : T (0 + 0) = T 0 + T 0 := hT.1 0 0
  rw [add_zero] at h
  have h' : T 0 + 0 = T 0 + T 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma linear_neg {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    {smulV : K → V → V} {smulW : K → W → W} {T : V → W}
    (hT : IsLinear smulV smulW T) (x : V) : T (-x) = -T x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hT.1 (-x) x, neg_add_cancel, linear_zero hT]

private lemma linear_sub {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    {smulV : K → V → V} {smulW : K → W → W} {T : V → W}
    (hT : IsLinear smulV smulW T) (x y : V) : T (x - y) = T x - T y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hT.1, linear_neg hT]

private lemma rep_inj {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} {ρ : G → V → V} (hrep : IsGroupRep smul ρ) (g : G) {v w : V}
    (h : ρ g v = ρ g w) : v = w := by
  have := congrArg (ρ g⁻¹) h
  rw [← hrep.2.2, ← hrep.2.2, inv_mul_cancel, hrep.2.1, hrep.2.1] at this
  exact this

private lemma smul_two' {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (x : V) : smul 2 x = x + x := by
  have h2 : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, hvs.2.1, hvs.2.2.2]

private lemma fin3_exhaust (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

/-! ### Part 1a -/

private theorem part1a
    {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul)
    {ρ : G → V → V} (hrep : IsGroupRep smul ρ)
    {N : G → Prop} (_hN : IsNormalSubgroup N)
    {χ : G → K} (_hχ : IsChar χ)
    (h2 : (2 : K) ≠ 0)
    (_hquad : ∀ g, χ g * χ g = 1)
    (htriv : ∀ n, N n → χ n = 1)
    {g₀ : G} (hg₀ : χ g₀ = -1)
    {T : V → V} (hTlin : IsLinear smul smul T)
    (hTinv : ∀ v, T (T v) = v)
    (hTint : ∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v)))
    (hne : ∃ v : V, v ≠ 0) :
    let Vp : V → Prop := fun v => T v = v
    let Vm : V → Prop := fun v => T v = -v
    IsSubrep smul ρ N Vp ∧
    IsSubrep smul ρ N Vm ∧
    (∃ v, Vp v ∧ v ≠ 0) ∧
    (∃ v, Vm v ∧ v ≠ 0) ∧
    (∀ v, Vp v → Vm (ρ g₀ v)) ∧
    (∀ v, Vm v → Vp (ρ g₀ v)) ∧
    (∀ v, ∃ vp vm, Vp vp ∧ Vm vm ∧ v = vp + vm ∧
      ∀ wp wm, Vp wp → Vm wm → v = wp + wm → wp = vp ∧ wm = vm) := by
  dsimp only
  have hVp_sub : IsSubrep smul ρ N (fun v => T v = v) := by
    refine ⟨⟨linear_zero hTlin, fun x y hx hy => ?_, fun a x hx => ?_⟩, fun n v hn hv => ?_⟩
    · dsimp only at hx hy ⊢; rw [hTlin.1, hx, hy]
    · dsimp only at hx ⊢; rw [hTlin.2, hx]
    · dsimp only at hv ⊢; rw [hTint, htriv n hn, hvs.2.2.2, hv]
  have hVm_sub : IsSubrep smul ρ N (fun v => T v = -v) := by
    refine ⟨⟨by dsimp only; rw [linear_zero hTlin, neg_zero'], fun x y hx hy => ?_, fun a x hx => ?_⟩,
      fun n v hn hv => ?_⟩
    · dsimp only at hx hy ⊢; rw [hTlin.1, hx, hy, neg_add]
    · dsimp only at hx ⊢; rw [hTlin.2, hx, smul_neg' hvs]
    · dsimp only at hv ⊢; rw [hTint, htriv n hn, hvs.2.2.2, hv, linear_neg (hrep.1 n)]
  have hswap_pm : ∀ v, T v = v → T (ρ g₀ v) = -(ρ g₀ v) := by
    intro v hv
    rw [hTint, hg₀, hv, neg_one_smul' hvs]
  have hswap_mp : ∀ v, T v = -v → T (ρ g₀ v) = ρ g₀ v := by
    intro v hv
    rw [hTint, hg₀, hv, linear_neg (hrep.1 g₀), neg_one_smul' hvs, neg_neg]
  have hdecomp : ∀ v, ∃ vp vm, T vp = vp ∧ T vm = -vm ∧ v = vp + vm ∧
      ∀ wp wm, T wp = wp → T wm = -wm → v = wp + wm → wp = vp ∧ wm = vm := by
    intro v
    refine ⟨smul (2 : K)⁻¹ (v + T v), smul (2 : K)⁻¹ (v - T v), ?_, ?_, ?_, ?_⟩
    · rw [hTlin.2, hTlin.1, hTinv, add_comm]
    · rw [hTlin.2, linear_sub hTlin, hTinv, ← smul_neg' hvs, neg_sub]
    · rw [← hvs.1, add_add_sub_cancel, ← smul_two' hvs, ← hvs.2.2.1, inv_mul_cancel₀ h2, hvs.2.2.2]
    · intro wp wm hwp hwm hv
      have hTv : T v = wp - wm := by
        rw [hv, hTlin.1, hwp, hwm, sub_eq_add_neg]
      have h1 : wp = smul (2 : K)⁻¹ (v + T v) := by
        rw [hTv, hv, add_add_sub_cancel, ← smul_two' hvs, ← hvs.2.2.1,
          inv_mul_cancel₀ h2, hvs.2.2.2]
      have h2' : wm = smul (2 : K)⁻¹ (v - T v) := by
        rw [hTv, hv, add_sub_sub_cancel, ← smul_two' hvs, ← hvs.2.2.1,
          inv_mul_cancel₀ h2, hvs.2.2.2]
      exact ⟨h1, h2'⟩
  have hne_either : (∃ v, T v = v ∧ v ≠ 0) ∨ (∃ v, T v = -v ∧ v ≠ 0) := by
    rcases hne with ⟨v, hv⟩
    rcases hdecomp v with ⟨vp, vm, hvp, hvm, heq, _⟩
    by_cases hvp0 : vp = 0
    · right
      refine ⟨vm, hvm, fun hvm0 => hv ?_⟩
      rw [heq, hvp0, hvm0, add_zero]
    · left
      exact ⟨vp, hvp, hvp0⟩
  have hVp_ne : ∃ v, T v = v ∧ v ≠ 0 := by
    rcases hne_either with h | ⟨v, hv, hv0⟩
    · exact h
    · refine ⟨ρ g₀ v, hswap_mp v hv, fun h0 => hv0 ?_⟩
      apply rep_inj hrep g₀
      rw [h0, linear_zero (hrep.1 g₀)]
  have hVm_ne : ∃ v, T v = -v ∧ v ≠ 0 := by
    rcases hVp_ne with ⟨v, hv, hv0⟩
    refine ⟨ρ g₀ v, hswap_pm v hv, fun h0 => hv0 ?_⟩
    apply rep_inj hrep g₀
    rw [h0, linear_zero (hrep.1 g₀)]
  exact ⟨hVp_sub, hVm_sub, hVp_ne, hVm_ne, hswap_pm, hswap_mp, hdecomp⟩

/-! ### Part 1b -/

private theorem part1b
    {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul)
    {ρ : G → V → V} (hrep : IsGroupRep smul ρ)
    {N : G → Prop} (_hN : IsNormalSubgroup N)
    {χ : G → K} (_hχ : IsChar χ)
    (hquad : ∀ g, χ g = 1 ∨ χ g = -1)
    (_htriv : ∀ n, N n → χ n = 1)
    {V₁ V₂ : V → Prop}
    (hV₁ : IsSubrep smul ρ N V₁)
    (hV₂ : IsSubrep smul ρ N V₂)
    (hswap : ∀ g, (χ g = 1 → (∀ v, V₁ v → V₁ (ρ g v)) ∧ (∀ v, V₂ v → V₂ (ρ g v))) ∧
      (χ g = -1 → (∀ v, V₁ v → V₂ (ρ g v)) ∧ (∀ v, V₂ v → V₁ (ρ g v))))
    (hdecomp : ∀ v, ∃ v₁ v₂, V₁ v₁ ∧ V₂ v₂ ∧ v = v₁ + v₂ ∧
      ∀ w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → w₁ = v₁ ∧ w₂ = v₂) :
    ∃ T : V → V, IsLinear smul smul T ∧
      (∀ v, T (T v) = v) ∧
      (∀ v, V₁ v → T v = v) ∧
      (∀ v, V₂ v → T v = -v) ∧
      (∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v))) := by
  let p1 : V → V := fun v => Classical.choose (hdecomp v)
  let p2 : V → V := fun v => Classical.choose (Classical.choose_spec (hdecomp v))
  have hp : ∀ v, V₁ (p1 v) ∧ V₂ (p2 v) ∧ v = p1 v + p2 v ∧
      ∀ w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → w₁ = p1 v ∧ w₂ = p2 v :=
    fun v => Classical.choose_spec (Classical.choose_spec (hdecomp v))
  let T : V → V := fun v => p1 v - p2 v
  have hT_eq : ∀ v w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → T v = w₁ - w₂ := by
    intro v w₁ w₂ hw₁ hw₂ hv
    have ⟨h1, h2⟩ := (hp v).2.2.2 w₁ w₂ hw₁ hw₂ hv
    dsimp only [T]
    rw [← h1, ← h2]
  have hV₂_neg : ∀ x, V₂ x → V₂ (-x) := fun x hx => by
    rw [← neg_one_smul' hvs]; exact hV₂.1.2.2 (-1) x hx
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro x y
      have hxy : x + y = (p1 x + p1 y) + (p2 x + p2 y) := by
        calc x + y = (p1 x + p2 x) + (p1 y + p2 y) := by rw [← (hp x).2.2.1, ← (hp y).2.2.1]
          _ = (p1 x + p1 y) + (p2 x + p2 y) := by ac_rfl
      rw [hT_eq (x + y) (p1 x + p1 y) (p2 x + p2 y)
        (hV₁.1.2.1 _ _ (hp x).1 (hp y).1) (hV₂.1.2.1 _ _ (hp x).2.1 (hp y).2.1) hxy]
      dsimp only [T]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
    · intro a x
      have hax : smul a x = smul a (p1 x) + smul a (p2 x) := by
        rw [← hvs.1, ← (hp x).2.2.1]
      rw [hT_eq (smul a x) (smul a (p1 x)) (smul a (p2 x))
        (hV₁.1.2.2 a _ (hp x).1) (hV₂.1.2.2 a _ (hp x).2.1) hax]
      dsimp only [T]
      rw [smul_sub' hvs]
  · intro v
    have hTv : T v = p1 v + (-p2 v) := by dsimp only [T]; rw [sub_eq_add_neg]
    rw [hT_eq (T v) (p1 v) (-p2 v) (hp v).1 (hV₂_neg _ (hp v).2.1) hTv, sub_eq_add_neg, neg_neg]
    exact (hp v).2.2.1.symm
  · intro v hv
    rw [hT_eq v v 0 hv hV₂.1.1 (add_zero v).symm, sub_zero']
  · intro v hv
    rw [hT_eq v 0 v hV₁.1.1 hv (zero_add v).symm, zero_sub]
  · intro g v
    have hgv : ρ g v = ρ g (p1 v) + ρ g (p2 v) := by
      rw [← (hrep.1 g).1, ← (hp v).2.2.1]
    rcases hquad g with h1 | hm1
    · rw [hT_eq (ρ g v) (ρ g (p1 v)) (ρ g (p2 v))
        (((hswap g).1 h1).1 _ (hp v).1) (((hswap g).1 h1).2 _ (hp v).2.1) hgv]
      rw [h1, hvs.2.2.2]
      dsimp only [T]
      rw [linear_sub (hrep.1 g)]
    · rw [hT_eq (ρ g v) (ρ g (p2 v)) (ρ g (p1 v))
        (((hswap g).2 hm1).2 _ (hp v).2.1) (((hswap g).2 hm1).1 _ (hp v).1)
        (by rw [hgv, add_comm])]
      rw [hm1, neg_one_smul' hvs]
      dsimp only [T]
      rw [linear_sub (hrep.1 g), neg_sub]

/-! ### Part 1c -/

private theorem part1c
    {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul)
    {ρ : G → V → V} (hrep : IsGroupRep smul ρ)
    {N : G → Prop} {μ : G → K} (hμ : IsChar μ) (htriv : ∀ n, N n → μ n = 1) :
    IsGroupRep smul (twistRep smul μ ρ) ∧
    (∀ n v, N n → twistRep smul μ ρ n v = ρ n v) ∧
    (∀ U, IsIrredOn smul ρ (fun _ => True) U ↔
      IsIrredOn smul (twistRep smul μ ρ) (fun _ => True) U) := by
  have htwist_rep : IsGroupRep smul (twistRep smul μ ρ) := by
    refine ⟨fun g => ⟨fun x y => ?_, fun a x => ?_⟩, fun v => ?_, fun g h v => ?_⟩
    · dsimp only [twistRep]; rw [(hrep.1 g).1, hvs.1]
    · dsimp only [twistRep]
      rw [(hrep.1 g).2, ← hvs.2.2.1, ← hvs.2.2.1, mul_comm]
    · dsimp only [twistRep]; rw [hμ.2.1, hrep.2.1, hvs.2.2.2]
    · dsimp only [twistRep]
      rw [hμ.2.2, hrep.2.2, (hrep.1 g).2, ← hvs.2.2.1]
  have hsub_iff : ∀ W, IsSubrep smul ρ (fun _ => True) W ↔
      IsSubrep smul (twistRep smul μ ρ) (fun _ => True) W := by
    intro W
    constructor
    · intro ⟨hW, hinv⟩
      exact ⟨hW, fun g v _ hv => hW.2.2 (μ g) (ρ g v) (hinv g v trivial hv)⟩
    · intro ⟨hW, hinv⟩
      refine ⟨hW, fun g v _ hv => ?_⟩
      have h1 := hW.2.2 (μ g)⁻¹ _ (hinv g v trivial hv)
      dsimp only [twistRep] at h1
      rw [← hvs.2.2.1, inv_mul_cancel₀ (hμ.1 g), hvs.2.2.2] at h1
      exact h1
  refine ⟨htwist_rep, fun n v hn => ?_, fun U => ?_⟩
  · dsimp only [twistRep]; rw [htriv n hn, hvs.2.2.2]
  · constructor
    · intro ⟨hU, hne, hirr⟩
      exact ⟨(hsub_iff U).1 hU, hne, fun W hW hWU => hirr W ((hsub_iff W).2 hW) hWU⟩
    · intro ⟨hU, hne, hirr⟩
      exact ⟨(hsub_iff U).2 hU, hne, fun W hW hWU => hirr W ((hsub_iff W).1 hW) hWU⟩

/-! ### Part 2a, 2b, 2c -/

private theorem part2a
    {G K : Type*} [Group G] [Field K]
    (B : G → Prop) (θ χ : G → K) (hχ : IsChar χ) :
    let M : (G → K) → (G → K) := fun f x => χ x * f x
    let Minv : (G → K) → (G → K) := fun f x => (χ x)⁻¹ * f x
    (∀ f, IsParabolicInd B θ f → IsParabolicInd B (fun b => χ b * θ b) (M f)) ∧
    (∀ f, IsParabolicInd B (fun b => χ b * θ b) f → IsParabolicInd B θ (Minv f)) ∧
    (∀ f, Minv (M f) = f) ∧
    (∀ f, M (Minv f) = f) ∧
    (∀ g f, M (twistRep (fun (c : K) h x => c * h x) χ rightReg g f) = rightReg g (M f)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf b g hb
    dsimp only
    rw [hχ.2.2, hf b g hb]
    ac_rfl
  · intro f hf b g hb
    dsimp only
    rw [hχ.2.2, mul_inv₀ (hχ.1 b) (hχ.1 g), hf b g hb]
    calc (χ g)⁻¹ * (χ b)⁻¹ * (χ b * θ b * f g)
        = ((χ b)⁻¹ * χ b) * (θ b * ((χ g)⁻¹ * f g)) := by ac_rfl
      _ = θ b * ((χ g)⁻¹ * f g) := by rw [inv_mul_cancel₀ (hχ.1 b), one_mul]
  · intro f; ext x
    rw [← mul_assoc, inv_mul_cancel₀ (hχ.1 x), one_mul]
  · intro f; ext x
    rw [← mul_assoc, mul_inv_cancel₀ (hχ.1 x), one_mul]
  · intro g f; ext x
    dsimp only [twistRep, rightReg]
    rw [hχ.2.2, mul_assoc]

private lemma mat2Det_mul {F : Type*} [Field F] (A B : F × F × F × F) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  dsimp only [mat2Det, mat2Mul]
  have h1 : a1 * b1 * (a3 * b2) = a1 * b2 * (a3 * b1) := by ac_rfl
  have h2 : a2 * b3 * (a4 * b4) = a2 * b4 * (a4 * b3) := by ac_rfl
  have h3 : a1 * b1 * (a4 * b4) = a1 * a4 * (b1 * b4) := by ac_rfl
  have h4 : a2 * b3 * (a3 * b2) = a2 * a3 * (b2 * b3) := by ac_rfl
  have h5 : a1 * b2 * (a4 * b3) = a1 * a4 * (b2 * b3) := by ac_rfl
  have h6 : a2 * b4 * (a3 * b1) = a2 * a3 * (b1 * b4) := by ac_rfl
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  calc a1 * b2 * (a3 * b1) + a2 * a3 * (b2 * b3) + (a1 * a4 * (b1 * b4) + a2 * b4 * (a4 * b3)) +
        (-(a1 * b2 * (a3 * b1)) + -(a2 * a3 * (b1 * b4)) + (-(a1 * a4 * (b2 * b3)) + -(a2 * b4 * (a4 * b3))))
      = (a1 * b2 * (a3 * b1) + -(a1 * b2 * (a3 * b1))) + (a2 * b4 * (a4 * b3) + -(a2 * b4 * (a4 * b3))) +
        (a1 * a4 * (b1 * b4) + -(a2 * a3 * (b1 * b4)) + (-(a1 * a4 * (b2 * b3)) + a2 * a3 * (b2 * b3))) := by ac_rfl
    _ = a1 * a4 * (b1 * b4) + -(a2 * a3 * (b1 * b4)) + (-(a1 * a4 * (b2 * b3)) + a2 * a3 * (b2 * b3)) := by
        rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]

private theorem part2b
    {F K : Type*} [Field F] [Field K]
    (χ₁ χ₂ η : F → K)
    (hηmul : ∀ a b, a ≠ 0 → b ≠ 0 → η (a * b) = η a * η b)
    (hηsq : ∀ a, a ≠ 0 → η a * η a = 1) :
    let M : ((F × F × F × F) → K) → ((F × F × F × F) → K) := fun f x => η (mat2Det x) * f x
    (∀ f, IsGL2Ind χ₁ χ₂ f →
      IsGL2Ind (fun a => η a * χ₁ a) (fun d => η d * χ₂ d) (M f)) ∧
    (∀ g f x, IsGL2 x → IsGL2 g →
      M (fun y => η (mat2Det g) * gl2RightReg g f y) x = gl2RightReg g (M f) x) ∧
    ((∀ a, a ≠ 0 → η a * χ₁ a = χ₂ a ∧ η a * χ₂ a = χ₁ a) ↔
      (∀ a, a ≠ 0 → χ₂ a = η a * χ₁ a)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro f hf a b d ha hd g hg
    dsimp only
    have hdetB : mat2Det (a, b, 0, d) = a * d := by
      dsimp only [mat2Det]; rw [mul_zero, sub_zero']
    rw [mat2Det_mul, hdetB, hηmul (a * d) (mat2Det g) (mul_ne_zero ha hd) hg,
      hηmul a d ha hd, hf a b d ha hd g hg]
    ac_rfl
  · intro g f x hx hg
    dsimp only [gl2RightReg]
    rw [mat2Det_mul, hηmul (mat2Det x) (mat2Det g) hx hg, mul_assoc]
  · constructor
    · intro h a ha
      exact (h a ha).1.symm
    · intro h a ha
      refine ⟨(h a ha).symm, ?_⟩
      rw [h a ha, ← mul_assoc, hηsq a ha, one_mul]

private theorem part2c
    {G K : Type*} [Group G] [Field K]
    (B N : G → Prop) (θ χ : G → K) (hχ : IsChar χ) (htriv : ∀ n, N n → χ n = 1)
    (U W : (G → K) → Prop)
    (hU : IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) U)
    (hW : IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) W)
    (hWU : ∀ f, W f → U f)
    (hUind : ∀ f, U f → IsParabolicInd B θ f) :
    let M : (G → K) → (G → K) := fun f x => χ x * f x
    let U' : (G → K) → Prop := fun h => ∃ f, U f ∧ M f = h
    let W' : (G → K) → Prop := fun h => ∃ f, W f ∧ M f = h
    IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) U' ∧
    IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) W' ∧
    (∀ h, W' h → U' h) ∧
    (∀ h, U' h → IsParabolicInd B (fun b => χ b * θ b) h) ∧
    (∀ n f, N n → M (rightReg n f) = rightReg n (M f)) := by
  dsimp only
  have hsub : ∀ S : (G → K) → Prop,
      IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) S →
      IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True)
        (fun h => ∃ f, S f ∧ (fun x => χ x * f x) = h) := by
    intro S hS
    refine ⟨⟨⟨0, hS.1.1, by ext x; simp⟩, ?_, ?_⟩, ?_⟩
    · rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
      exact ⟨f₁ + f₂, hS.1.2.1 f₁ f₂ hf₁ hf₂, by ext x; simp [mul_add]⟩
    · rintro a _ ⟨f, hf, rfl⟩
      exact ⟨fun x => a * f x, hS.1.2.2 a f hf, by ext x; dsimp only; ac_rfl⟩
    · rintro g _ _ ⟨f, hf, rfl⟩
      refine ⟨fun x => χ g * rightReg g f x,
        hS.1.2.2 (χ g) _ (hS.2 g f trivial hf), ?_⟩
      ext x
      dsimp only [rightReg]
      rw [hχ.2.2, mul_assoc]
  refine ⟨hsub U hU, hsub W hW, ?_, ?_, ?_⟩
  · rintro h ⟨f, hf, rfl⟩
    exact ⟨f, hWU f hf, rfl⟩
  · rintro h ⟨f, hf, rfl⟩
    exact (part2a B θ χ hχ).1 f (hUind f hf)
  · intro n f hn
    ext x
    dsimp only [rightReg]
    rw [hχ.2.2, htriv n hn, mul_one]

/-! ### Part 3a: `[GL₂(𝔽₃), GL₂(𝔽₃)] = SL₂(𝔽₃)` -/

private abbrev M2F3 := Fin 3 × Fin 3 × Fin 3 × Fin 3

private lemma f3Add_comm : ∀ a b : Fin 3, f3Add a b = f3Add b a := by decide
private lemma f3Add_assoc : ∀ a b c : Fin 3, f3Add (f3Add a b) c = f3Add a (f3Add b c) := by decide
private lemma f3Mul_comm : ∀ a b : Fin 3, f3Mul a b = f3Mul b a := by decide
private lemma f3Mul_assoc : ∀ a b c : Fin 3, f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by decide
private lemma f3Mul_add : ∀ a b c : Fin 3, f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by decide
private lemma f3Add_mul : ∀ a b c : Fin 3, f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by decide

private lemma f3MatMul_assoc (A B C : M2F3) :
    f3MatMul (f3MatMul A B) C = f3MatMul A (f3MatMul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  dsimp only [f3MatMul]
  have h1 : ∀ x y z w u v p q : Fin 3,
      f3Add (f3Mul (f3Add (f3Mul x y) (f3Mul z w)) u) (f3Mul (f3Add (f3Mul x v) (f3Mul z p)) q) =
      f3Add (f3Mul x (f3Add (f3Mul y u) (f3Mul v q))) (f3Mul z (f3Add (f3Mul w u) (f3Mul p q))) := by
    intro x y z w u v p q
    simp only [f3Add_mul, f3Mul_add, f3Mul_assoc]
    rw [f3Add_assoc, ← f3Add_assoc (f3Mul z (f3Mul w u)), f3Add_comm (f3Mul z (f3Mul w u)),
      f3Add_assoc, ← f3Add_assoc]
  exact Prod.ext (h1 _ _ _ _ _ _ _ _)
    (Prod.ext (h1 _ _ _ _ _ _ _ _) (Prod.ext (h1 _ _ _ _ _ _ _ _) (h1 _ _ _ _ _ _ _ _)))

private lemma f3MatDet_mul_eq (A B : M2F3) :
    f3MatDet (f3MatMul A B) = f3Mul (f3MatDet A) (f3MatDet B) := by
  -- Use Fin 3 ring identity via a 4-var helper
  have hsub_eq : ∀ a b : Fin 3, f3Sub a b = f3Add a (f3Mul 2 b) := by decide
  have hcancel : ∀ x y z : Fin 3, f3Add (f3Add x y) (f3Mul 2 x) = y := by decide
  have hmul2 : ∀ a b : Fin 3, f3Mul (f3Mul 2 a) b = f3Mul 2 (f3Mul a b) := by decide
  have hmul2r : ∀ a b : Fin 3, f3Mul a (f3Mul 2 b) = f3Mul 2 (f3Mul a b) := by decide
  have hmul22 : ∀ a : Fin 3, f3Mul 2 (f3Mul 2 a) = a := by decide
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  dsimp only [f3MatDet, f3MatMul]
  rw [hsub_eq, hsub_eq, hsub_eq]
  simp only [f3Add_mul, f3Mul_add, hmul2, hmul2r, hmul22]
  have e1 : f3Mul (f3Mul a1 b1) (f3Mul a3 b2) = f3Mul (f3Mul a1 b2) (f3Mul a3 b1) := by
    rw [f3Mul_assoc, ← f3Mul_assoc b1 a3 b2, f3Mul_comm b1 a3, f3Mul_assoc a3 b1 b2,
      f3Mul_comm b1 b2, ← f3Mul_assoc a3 b2 b1, f3Mul_comm a3 b2, f3Mul_assoc b2 a3 b1, ← f3Mul_assoc]
  have e2 : f3Mul (f3Mul a2 b3) (f3Mul a4 b4) = f3Mul (f3Mul a2 b4) (f3Mul a4 b3) := by
    rw [f3Mul_assoc, ← f3Mul_assoc b3 a4 b4, f3Mul_comm b3 a4, f3Mul_assoc a4 b3 b4,
      f3Mul_comm b3 b4, ← f3Mul_assoc a4 b4 b3, f3Mul_comm a4 b4, f3Mul_assoc b4 a4 b3, ← f3Mul_assoc]
  have e3 : f3Mul (f3Mul a1 b1) (f3Mul a4 b4) = f3Mul (f3Mul a1 a4) (f3Mul b1 b4) := by
    rw [f3Mul_assoc, ← f3Mul_assoc b1 a4 b4, f3Mul_comm b1 a4, f3Mul_assoc, ← f3Mul_assoc]
  have e4 : f3Mul (f3Mul a2 b3) (f3Mul a3 b2) = f3Mul (f3Mul a2 a3) (f3Mul b2 b3) := by
    rw [f3Mul_assoc, ← f3Mul_assoc b3 a3 b2, f3Mul_comm b3 a3, f3Mul_assoc a3 b3 b2,
      f3Mul_comm b3 b2, ← f3Mul_assoc]
  have e5 : f3Mul (f3Mul a1 b2) (f3Mul a4 b3) = f3Mul (f3Mul a1 a4) (f3Mul b2 b3) := by
    rw [f3Mul_assoc, ← f3Mul_assoc b2 a4 b3, f3Mul_comm b2 a4, f3Mul_assoc, ← f3Mul_assoc]
  have e6 : f3Mul (f3Mul a2 b4) (f3Mul a3 b1) = f3Mul (f3Mul a2 a3) (f3Mul b1 b4) := by
    rw [f3Mul_assoc, ← f3Mul_assoc b4 a3 b1, f3Mul_comm b4 a3, f3Mul_assoc a3 b4 b1,
      f3Mul_comm b4 b1, ← f3Mul_assoc]
  rw [e1, e2, e3, e4, e5, e6]
  generalize f3Mul (f3Mul a1 b2) (f3Mul a3 b1) = x1
  generalize f3Mul (f3Mul a2 b4) (f3Mul a4 b3) = x2
  generalize f3Mul (f3Mul a1 a4) (f3Mul b1 b4) = y1
  generalize f3Mul (f3Mul a2 a3) (f3Mul b2 b3) = y2
  generalize f3Mul (f3Mul a1 a4) (f3Mul b2 b3) = y3
  generalize f3Mul (f3Mul a2 a3) (f3Mul b1 b4) = y4
  revert x1 x2 y1 y2 y3 y4
  decide

private lemma f3MatDet_inv_eq (A : M2F3) (hA : IsGL2F3 A) :
    f3MatDet (f3MatInv A) = f3MatDet A := by
  have h : ∀ a b c d : Fin 3, f3MatDet (a, b, c, d) ≠ 0 →
      f3MatDet (f3MatInv (a, b, c, d)) = f3MatDet (a, b, c, d) := by decide
  exact h A.1 A.2.1 A.2.2.1 A.2.2.2 hA

private lemma f3Comm_isSL2 (x y : M2F3) (hx : IsGL2F3 x) (hy : IsGL2F3 y) :
    IsSL2F3 (f3Comm x y) := by
  dsimp only [IsSL2F3, f3Comm]
  rw [f3MatDet_mul_eq, f3MatDet_mul_eq, f3MatDet_mul_eq,
    f3MatDet_inv_eq x hx, f3MatDet_inv_eq y hy]
  have h : ∀ dx dy : Fin 3, dx ≠ 0 → dy ≠ 0 → f3Mul (f3Mul (f3Mul dx dy) dx) dy = 1 := by decide
  exact h (f3MatDet x) (f3MatDet y) hx hy

private def sl2CommPair : M2F3 → M2F3 × M2F3
  | (0, 1, 2, 0) => ((0, 1, 1, 0), (1, 2, 1, 1))
  | (0, 1, 2, 1) => ((0, 1, 1, 0), (0, 1, 1, 1))
  | (0, 1, 2, 2) => ((0, 1, 1, 0), (0, 1, 2, 2))
  | (0, 2, 1, 0) => ((0, 1, 1, 0), (1, 1, 1, 2))
  | (0, 2, 1, 1) => ((0, 1, 1, 0), (0, 1, 1, 2))
  | (0, 2, 1, 2) => ((0, 1, 1, 0), (0, 1, 2, 1))
  | (1, 0, 0, 1) => ((0, 1, 1, 0), (0, 1, 1, 0))
  | (1, 0, 1, 1) => ((1, 0, 0, 2), (1, 0, 1, 1))
  | (1, 0, 2, 1) => ((1, 0, 0, 2), (1, 0, 2, 1))
  | (1, 1, 0, 1) => ((1, 0, 0, 2), (1, 1, 0, 1))
  | (1, 1, 1, 2) => ((0, 1, 2, 0), (0, 1, 1, 1))
  | (1, 1, 2, 0) => ((0, 1, 1, 0), (1, 2, 0, 1))
  | (1, 2, 0, 1) => ((1, 0, 0, 2), (1, 1, 0, 2))
  | (1, 2, 1, 0) => ((0, 1, 1, 0), (1, 1, 0, 1))
  | (1, 2, 2, 2) => ((0, 1, 2, 0), (0, 1, 1, 2))
  | (2, 0, 0, 2) => ((0, 1, 1, 0), (0, 1, 2, 0))
  | (2, 0, 1, 2) => ((0, 1, 1, 1), (0, 1, 2, 2))
  | (2, 0, 2, 2) => ((0, 1, 1, 2), (0, 1, 2, 1))
  | (2, 1, 0, 2) => ((0, 1, 1, 1), (0, 1, 1, 2))
  | (2, 1, 1, 1) => ((0, 1, 1, 2), (0, 1, 2, 0))
  | (2, 1, 2, 0) => ((0, 1, 1, 0), (1, 2, 0, 2))
  | (2, 2, 0, 2) => ((0, 1, 1, 2), (0, 1, 1, 1))
  | (2, 2, 1, 0) => ((0, 1, 1, 0), (1, 1, 0, 2))
  | (2, 2, 2, 1) => ((0, 1, 1, 1), (0, 1, 2, 0))
  | _ => ((1, 0, 0, 1), (1, 0, 0, 1))

private lemma sl2CommPair_ok (g : M2F3) (hg : IsSL2F3 g) :
    IsGL2F3 (sl2CommPair g).1 ∧ IsGL2F3 (sl2CommPair g).2 ∧
    f3MatProd [f3Comm (sl2CommPair g).1 (sl2CommPair g).2] = g := by
  have h : ∀ a b c d : Fin 3, f3MatDet (a, b, c, d) = 1 →
      f3MatDet (sl2CommPair (a, b, c, d)).1 ≠ 0 ∧ f3MatDet (sl2CommPair (a, b, c, d)).2 ≠ 0 ∧
      f3MatProd [f3Comm (sl2CommPair (a, b, c, d)).1 (sl2CommPair (a, b, c, d)).2] = (a, b, c, d) := by
    decide
  exact h g.1 g.2.1 g.2.2.1 g.2.2.2 hg

private theorem part3a :
    (∀ x y, IsGL2F3 x → IsGL2F3 y → IsSL2F3 (f3Comm x y)) ∧
    (∀ g, IsSL2F3 g → ∃ cs : List (M2F3 × M2F3),
      (∀ p ∈ cs, IsGL2F3 p.1 ∧ IsGL2F3 p.2) ∧
      f3MatProd (cs.map (fun p => f3Comm p.1 p.2)) = g) := by
  refine ⟨f3Comm_isSL2, fun g hg => ?_⟩
  have h := sl2CommPair_ok g hg
  refine ⟨[sl2CommPair g], ?_, h.2.2⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  rw [hp]
  exact ⟨h.1, h.2.1⟩

/-! ### Part 3b: Explicit witness on `GL₂(𝔽₃) × ℤ` -/

private def g0 : M2F3 := (1, 0, 0, 1)
private def g1 : M2F3 := (0, 2, 1, 0)
private def g2 : M2F3 := (0, 2, 1, 1)
private def g3 : M2F3 := (0, 2, 1, 2)
private def uMat : M2F3 := (1, 1, 0, 1)
private def wMat : M2F3 := (0, 2, 1, 0)
private def tMat : M2F3 := (1, 0, 0, 2)

private def cosetRep : Fin 4 → M2F3
  | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3

private def cosetDecomp (A : M2F3) : Fin 3 × Fin 3 × Fin 3 × Fin 4 :=
  if A.2.2.1 = 0 then (A.1, A.2.1, A.2.2.2, 0)
  else (f3Mul (f3MatDet A) A.2.2.1, A.1, A.2.2.1, ⟨(f3Mul A.2.2.2 A.2.2.1).val + 1, by omega⟩)

private lemma cosetDecomp_ok (A : M2F3) (hA : IsGL2F3 A) :
    (cosetDecomp A).1 ≠ 0 ∧ (cosetDecomp A).2.2.1 ≠ 0 ∧
    A = f3MatMul ((cosetDecomp A).1, (cosetDecomp A).2.1, 0, (cosetDecomp A).2.2.1)
      (cosetRep (cosetDecomp A).2.2.2) := by
  have h : ∀ a1 a2 a3 a4 : Fin 3, f3MatDet (a1, a2, a3, a4) ≠ 0 →
      (cosetDecomp (a1, a2, a3, a4)).1 ≠ 0 ∧ (cosetDecomp (a1, a2, a3, a4)).2.2.1 ≠ 0 ∧
      (a1, a2, a3, a4) = f3MatMul ((cosetDecomp (a1, a2, a3, a4)).1, (cosetDecomp (a1, a2, a3, a4)).2.1, 0,
        (cosetDecomp (a1, a2, a3, a4)).2.2.1) (cosetRep (cosetDecomp (a1, a2, a3, a4)).2.2.2) := by
    decide
  exact h A.1 A.2.1 A.2.2.1 A.2.2.2 hA

private lemma cosetRep_gl (i : Fin 4) : IsGL2F3 (cosetRep i) := by
  have h : ∀ j : Fin 4, f3MatDet (cosetRep j) ≠ 0 := by decide
  exact h i

private lemma witnessInd_ext {K : Type*} [Field K] {f₁ f₂ : M2F3 × ℤ → K}
    (hf₁ : IsWitnessInd K f₁) (hf₂ : IsWitnessInd K f₂)
    (h0 : f₁ (g0, 0) = f₂ (g0, 0))
    (h1 : f₁ (g1, 0) = f₂ (g1, 0))
    (h2 : f₁ (g2, 0) = f₂ (g2, 0))
    (h3 : f₁ (g3, 0) = f₂ (g3, 0)) : f₁ = f₂ := by
  ext ⟨A, k⟩
  by_cases hA : IsGL2F3 A
  · rcases cosetDecomp_ok A hA with ⟨ha, hd, hAeq⟩
    let i := (cosetDecomp A).2.2.2
    have hgi : IsGL2F3 (cosetRep i) := cosetRep_gl i
    have hk : k = k + 0 := (Int.add_zero k).symm
    rw [hAeq, hk, hf₁.2 _ _ _ k ha hd (cosetRep i, 0) hgi,
      hf₂.2 _ _ _ k ha hd (cosetRep i, 0) hgi]
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rw [show cosetRep ⟨0, _⟩ = g0 from rfl, h0]
    | 1, _ => rw [show cosetRep ⟨1, _⟩ = g1 from rfl, h1]
    | 2, _ => rw [show cosetRep ⟨2, _⟩ = g2 from rfl, h2]
    | 3, _ => rw [show cosetRep ⟨3, _⟩ = g3 from rfl, h3]
  · rw [hf₁.1 (A, k) hA, hf₂.1 (A, k) hA]

private lemma witnessInd_zero_iff {K : Type*} [Field K] {f : M2F3 × ℤ → K}
    (hf : IsWitnessInd K f) :
    f = 0 ↔ f (g0, 0) = 0 ∧ f (g1, 0) = 0 ∧ f (g2, 0) = 0 ∧ f (g3, 0) = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    have hzero : IsWitnessInd K (0 : M2F3 × ℤ → K) :=
      ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp⟩
    exact witnessInd_ext hf hzero h0 h1 h2 h3

private lemma f3Mul_ne_zero_iff : ∀ a b : Fin 3, f3Mul a b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by decide
private lemma f3Mul_zero_right : ∀ a : Fin 3, f3Mul a 0 = 0 := by decide
private lemma f3Mul_cancel_sq : ∀ d x y : Fin 3, d ≠ 0 → f3Mul (f3Mul d x) (f3Mul d y) = f3Mul x y := by decide

private lemma witnessInd_subrep (K : Type*) [Field K] :
    IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) := by
  refine ⟨⟨⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp⟩, ?_, ?_⟩, ?_⟩
  · intro f₁ f₂ hf₁ hf₂
    refine ⟨fun g hg => by simp [hf₁.1 g hg, hf₂.1 g hg], fun a b d k ha hd g hg => ?_⟩
    show f₁ _ + f₂ _ = _ * (f₁ g + f₂ g)
    rw [hf₁.2 a b d k ha hd g hg, hf₂.2 a b d k ha hd g hg, mul_add]
  · intro c f hf
    refine ⟨fun g hg => by simp [hf.1 g hg], fun a b d k ha hd g hg => ?_⟩
    dsimp only
    rw [hf.2 a b d k ha hd g hg]
    ac_rfl
  · intro g f hg hf
    refine ⟨fun x hx => ?_, fun a b d k ha hd x hx => ?_⟩
    · dsimp only [witnessAct]
      apply hf.1
      intro hmul
      apply hx
      rw [IsGL2F3, f3MatDet_mul_eq] at hmul
      exact ((f3Mul_ne_zero_iff _ _).mp hmul).1
    · dsimp only [witnessAct]
      have hmul_gl : IsGL2F3 (f3MatMul x.1 g.1) := by
        rw [IsGL2F3, f3MatDet_mul_eq]
        exact (f3Mul_ne_zero_iff _ _).mpr ⟨hx, hg⟩
      rw [f3MatMul_assoc, Int.add_assoc]
      exact hf.2 a b d k ha hd (f3MatMul x.1 g.1, x.2 + g.2) hmul_gl

private def mkInd {K : Type*} [Field K] (v0 v1 v2 v3 : K) : M2F3 × ℤ → K :=
  fun ⟨A, k⟩ =>
    if f3MatDet A = 0 then 0
    else if A.2.2.1 = 0 then f3Eta A.2.2.2 * zpow2 k * v0
    else
      let d := f3Mul A.2.2.2 A.2.2.1
      f3Eta A.2.2.1 * zpow2 k * (if d = 0 then v1 else if d = 1 then v2 else v3)

private lemma mkInd_vals {K : Type*} [Field K] (v0 v1 v2 v3 : K) :
    mkInd v0 v1 v2 v3 (g0, 0) = v0 ∧
    mkInd v0 v1 v2 v3 (g1, 0) = v1 ∧
    mkInd v0 v1 v2 v3 (g2, 0) = v2 ∧
    mkInd v0 v1 v2 v3 (g3, 0) = v3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mkInd, g0, g1, g2, g3, f3MatDet, f3Mul, f3Sub, f3Eta, zpow2]

private lemma zpow2_add {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k₁ k₂ : ℤ) :
    zpow2 (K := K) (k₁ + k₂) = zpow2 k₁ * zpow2 k₂ := by
  have hpow : ∀ n : ℕ, (2 : K) ^ n ≠ 0 := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ m ih => rw [pow_succ]; exact mul_ne_zero ih h2
  have hsucc : ∀ k : ℤ, zpow2 (K := K) (k + 1) = zpow2 k * 2 := by
    intro k
    cases k with
    | ofNat n =>
      change (2 : K) ^ (n + 1) = (2 : K) ^ n * 2
      rw [pow_succ]
    | negSucc n =>
      cases n with
      | zero =>
        change (2 : K) ^ 0 = ((2 : K) ^ 1)⁻¹ * 2
        rw [pow_zero, pow_one, inv_mul_cancel₀ h2]
      | succ m =>
        change ((2 : K) ^ (m + 1))⁻¹ = ((2 : K) ^ (m + 2))⁻¹ * 2
        have h1 : ((2 : K) ^ (m + 2)) * (((2 : K) ^ (m + 2))⁻¹ * 2) = 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ (hpow (m + 2)), one_mul]
        have h2' : ((2 : K) ^ (m + 2)) * ((2 : K) ^ (m + 1))⁻¹ = 2 := by
          rw [pow_succ, mul_comm ((2 : K) ^ (m + 1)) 2, mul_assoc,
            mul_inv_cancel₀ (hpow (m + 1)), mul_one]
        have := congrArg (((2 : K) ^ (m + 2))⁻¹ * ·) (h2'.trans h1.symm)
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hpow (m + 2)), one_mul, one_mul] at this
        exact this
  have hpred : ∀ k : ℤ, zpow2 (K := K) (k - 1) = zpow2 k * 2⁻¹ := by
    intro k
    have h := hsucc (k - 1)
    rw [Int.sub_add_cancel] at h
    rw [h, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  cases k₁ with
  | ofNat n =>
    induction n with
    | zero => simp [zpow2]
    | succ m ih =>
      have : (Int.ofNat (m + 1) : ℤ) + k₂ = (Int.ofNat m + k₂) + 1 := by
        change (↑(m + 1) : ℤ) + k₂ = (↑m + k₂) + 1; omega
      rw [this, hsucc, ih, show (Int.ofNat (m + 1) : ℤ) = Int.ofNat m + 1 from rfl, hsucc]
      ac_rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + k₂ = k₂ - 1 := by omega
      rw [h1, hpred]
      change zpow2 k₂ * 2⁻¹ = ((2 : K) ^ 1)⁻¹ * zpow2 k₂
      rw [pow_one, mul_comm]
    | succ m ih =>
      have h1 : (Int.negSucc (m + 1) : ℤ) + k₂ = (Int.negSucc m + k₂) - 1 := by omega
      have h2' : (Int.negSucc (m + 1) : ℤ) = Int.negSucc m - 1 := by omega
      rw [h1, hpred, ih, h2', hpred]
      ac_rfl

private lemma f3Eta_mul {K : Type*} [Field K] (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    f3Eta (K := K) (f3Mul a b) = f3Eta a * f3Eta b := by
  rcases fin3_exhaust a with rfl | rfl | rfl
  · exact absurd rfl ha
  · rcases fin3_exhaust b with rfl | rfl | rfl
    · exact absurd rfl hb
    · simp [f3Eta, f3Mul]
    · simp [f3Eta, f3Mul]
  · rcases fin3_exhaust b with rfl | rfl | rfl
    · exact absurd rfl hb
    · simp [f3Eta, f3Mul]
    · simp [f3Eta, f3Mul]

private lemma f3Mat_upper_c (a b d : Fin 3) (A : M2F3) :
    (f3MatMul (a, b, 0, d) A).2.2.1 = f3Mul d A.2.2.1 := by
  have h : ∀ a b d x1 x2 x3 x4 : Fin 3,
      (f3MatMul (a, b, 0, d) (x1, x2, x3, x4)).2.2.1 = f3Mul d x3 := by decide
  exact h a b d A.1 A.2.1 A.2.2.1 A.2.2.2

private lemma f3Mat_upper_d (a b d : Fin 3) (A : M2F3) :
    (f3MatMul (a, b, 0, d) A).2.2.2 = f3Mul d A.2.2.2 := by
  have h : ∀ a b d x1 x2 x3 x4 : Fin 3,
      (f3MatMul (a, b, 0, d) (x1, x2, x3, x4)).2.2.2 = f3Mul d x4 := by decide
  exact h a b d A.1 A.2.1 A.2.2.1 A.2.2.2

private lemma mkInd_isWitnessInd {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (v0 v1 v2 v3 : K) :
    IsWitnessInd K (mkInd v0 v1 v2 v3) := by
  refine ⟨fun ⟨A, k⟩ hA => ?_, fun a b d k ha hd ⟨A, l⟩ hA => ?_⟩
  · have hdet : f3MatDet A = 0 := Classical.not_not.mp hA
    simp [mkInd, hdet]
  · have hmul_det : f3MatDet (f3MatMul (a, b, 0, d) A) ≠ 0 := by
      rw [f3MatDet_mul_eq]
      have hB : f3MatDet (a, b, 0, d) ≠ 0 := by
        have h : ∀ x y z : Fin 3, x ≠ 0 → z ≠ 0 → f3MatDet (x, y, 0, z) ≠ 0 := by decide
        exact h a b d ha hd
      exact (f3Mul_ne_zero_iff _ _).mpr ⟨hB, hA⟩
    dsimp only [mkInd]
    rw [if_neg hmul_det, if_neg hA, f3Mat_upper_c, f3Mat_upper_d, zpow2_add h2]
    by_cases hc : A.2.2.1 = 0
    · have hmc : f3Mul d A.2.2.1 = 0 := by rw [hc, f3Mul_zero_right]
      rw [if_pos hmc, if_pos hc]
      have ha4 : A.2.2.2 ≠ 0 := by
        have h : ∀ x1 x2 x3 x4 : Fin 3, f3MatDet (x1, x2, x3, x4) ≠ 0 → x3 = 0 → x4 ≠ 0 := by decide
        exact h A.1 A.2.1 A.2.2.1 A.2.2.2 hA hc
      rw [f3Eta_mul d A.2.2.2 hd ha4]
      ac_rfl
    · have hmc : f3Mul d A.2.2.1 ≠ 0 := (f3Mul_ne_zero_iff _ _).mpr ⟨hd, hc⟩
      rw [if_neg hmc, if_neg hc]
      rw [f3Mul_cancel_sq d A.2.2.2 A.2.2.1 hd, f3Eta_mul d A.2.2.1 hd hc]
      ac_rfl

private lemma g0_gl : IsGL2F3 g0 := by unfold IsGL2F3; decide
private lemma g1_gl : IsGL2F3 g1 := by unfold IsGL2F3; decide
private lemma g2_gl : IsGL2F3 g2 := by unfold IsGL2F3; decide
private lemma g3_gl : IsGL2F3 g3 := by unfold IsGL2F3; decide

private lemma act_u_vals {K : Type*} [Field K] {f : M2F3 × ℤ → K} (hf : IsWitnessInd K f) :
    witnessAct (uMat, 0) f (g0, 0) = f (g0, 0) ∧
    witnessAct (uMat, 0) f (g1, 0) = f (g2, 0) ∧
    witnessAct (uMat, 0) f (g2, 0) = f (g3, 0) ∧
    witnessAct (uMat, 0) f (g3, 0) = f (g1, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [witnessAct]
    have h : f3MatMul g0 uMat = f3MatMul (1, 1, 0, 1) g0 := by decide
    rw [h, Int.add_zero]
    have := hf.2 1 1 1 0 (by decide) (by decide) (g0, 0) g0_gl
    simpa [f3Eta, zpow2] using this
  · dsimp only [witnessAct]
    have h : f3MatMul g1 uMat = g2 := by decide
    rw [h, Int.add_zero]
  · dsimp only [witnessAct]
    have h : f3MatMul g2 uMat = g3 := by decide
    rw [h, Int.add_zero]
  · dsimp only [witnessAct]
    have h : f3MatMul g3 uMat = g1 := by decide
    rw [h, Int.add_zero]

private lemma act_w_vals {K : Type*} [Field K] {f : M2F3 × ℤ → K} (hf : IsWitnessInd K f) :
    witnessAct (wMat, 0) f (g0, 0) = f (g1, 0) ∧
    witnessAct (wMat, 0) f (g1, 0) = -f (g0, 0) ∧
    witnessAct (wMat, 0) f (g2, 0) = f (g3, 0) ∧
    witnessAct (wMat, 0) f (g3, 0) = -f (g2, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [witnessAct]
    have h : f3MatMul g0 wMat = g1 := by decide
    rw [h, Int.add_zero]
  · dsimp only [witnessAct]
    have h : f3MatMul g1 wMat = f3MatMul (2, 0, 0, 2) g0 := by decide
    rw [h, Int.add_zero]
    have := hf.2 2 0 2 0 (by decide) (by decide) (g0, 0) g0_gl
    simpa [f3Eta, zpow2] using this
  · dsimp only [witnessAct]
    have h : f3MatMul g2 wMat = f3MatMul (1, 2, 0, 1) g3 := by decide
    rw [h, Int.add_zero]
    have := hf.2 1 2 1 0 (by decide) (by decide) (g3, 0) g3_gl
    simpa [f3Eta, zpow2] using this
  · dsimp only [witnessAct]
    have h : f3MatMul g3 wMat = f3MatMul (2, 2, 0, 2) g2 := by decide
    rw [h, Int.add_zero]
    have := hf.2 2 2 2 0 (by decide) (by decide) (g2, 0) g2_gl
    simpa [f3Eta, zpow2] using this

private lemma act_t_vals {K : Type*} [Field K] {f : M2F3 × ℤ → K} (hf : IsWitnessInd K f) :
    witnessAct (tMat, 0) f (g0, 0) = -f (g0, 0) ∧
    witnessAct (tMat, 0) f (g1, 0) = f (g1, 0) ∧
    witnessAct (tMat, 0) f (g2, 0) = f (g3, 0) ∧
    witnessAct (tMat, 0) f (g3, 0) = f (g2, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [witnessAct]
    have h : f3MatMul g0 tMat = f3MatMul (1, 0, 0, 2) g0 := by decide
    rw [h, Int.add_zero]
    have := hf.2 1 0 2 0 (by decide) (by decide) (g0, 0) g0_gl
    simpa [f3Eta, zpow2] using this
  · dsimp only [witnessAct]
    have h : f3MatMul g1 tMat = f3MatMul (2, 0, 0, 1) g1 := by decide
    rw [h, Int.add_zero]
    have := hf.2 2 0 1 0 (by decide) (by decide) (g1, 0) g1_gl
    simpa [f3Eta, zpow2] using this
  · dsimp only [witnessAct]
    have h : f3MatMul g2 tMat = f3MatMul (2, 0, 0, 1) g3 := by decide
    rw [h, Int.add_zero]
    have := hf.2 2 0 1 0 (by decide) (by decide) (g3, 0) g3_gl
    simpa [f3Eta, zpow2] using this
  · dsimp only [witnessAct]
    have h : f3MatMul g3 tMat = f3MatMul (2, 0, 0, 1) g2 := by decide
    rw [h, Int.add_zero]
    have := hf.2 2 0 1 0 (by decide) (by decide) (g2, 0) g2_gl
    simpa [f3Eta, zpow2] using this

private def sl2Word : M2F3 → List Bool
  | (0, 1, 2, 0) => [false, false, false]
  | (0, 1, 2, 1) => [false, true, true, false, false]
  | (0, 1, 2, 2) => [false, true, false, false]
  | (0, 2, 1, 0) => [false]
  | (0, 2, 1, 1) => [false, true]
  | (0, 2, 1, 2) => [false, true, true]
  | (1, 0, 0, 1) => []
  | (1, 0, 1, 1) => [true, false, true]
  | (1, 0, 2, 1) => [false, true, false, false, false]
  | (1, 1, 0, 1) => [true]
  | (1, 1, 1, 2) => [true, false, true, true]
  | (1, 1, 2, 0) => [true, true, false, false, false]
  | (1, 2, 0, 1) => [true, true]
  | (1, 2, 1, 0) => [true, false]
  | (1, 2, 2, 2) => [true, false, true, true, false]
  | (2, 0, 0, 2) => [false, false]
  | (2, 0, 1, 2) => [false, true, false]
  | (2, 0, 2, 2) => [false, true, true, false]
  | (2, 1, 0, 2) => [true, true, false, false]
  | (2, 1, 1, 1) => [true, true, false, true]
  | (2, 1, 2, 0) => [true, false, false, false]
  | (2, 2, 0, 2) => [true, false, false]
  | (2, 2, 1, 0) => [true, true, false]
  | (2, 2, 2, 1) => [false, true, true, false, true]
  | _ => []

private lemma sl2Word_ok (g : M2F3) (hg : IsSL2F3 g) :
    (sl2Word g).foldl (fun acc b => f3MatMul acc (if b then uMat else wMat)) g0 = g := by
  have h : ∀ a b c d : Fin 3, f3MatDet (a, b, c, d) = 1 →
      (sl2Word (a, b, c, d)).foldl (fun acc b => f3MatMul acc (if b then uMat else wMat)) g0 =
        (a, b, c, d) := by decide
  exact h g.1 g.2.1 g.2.2.1 g.2.2.2 hg

private lemma sl2_generated_by_uw (P : M2F3 → Prop)
    (h1 : P g0)
    (hu : ∀ x, IsSL2F3 x → P x → P (f3MatMul x uMat))
    (hw : ∀ x, IsSL2F3 x → P x → P (f3MatMul x wMat)) :
    ∀ g, IsSL2F3 g → P g := by
  have hstep : ∀ (L : List Bool) (acc : M2F3), IsSL2F3 acc → P acc →
      P (L.foldl (fun a b => f3MatMul a (if b then uMat else wMat)) acc) := by
    intro L
    induction L with
    | nil => intro acc _ hacc; exact hacc
    | cons b bs ih =>
      intro acc hacc hP
      simp only [List.foldl_cons]
      cases b
      · apply ih _ _ (hw acc hacc hP)
        rw [IsSL2F3, f3MatDet_mul_eq, hacc]; decide
      · apply ih _ _ (hu acc hacc hP)
        rw [IsSL2F3, f3MatDet_mul_eq, hacc]; decide
  intro g hg
  rw [← sl2Word_ok g hg]
  exact hstep (sl2Word g) g0 (by unfold IsSL2F3; decide) h1

/-! ### Intertwiner `interM` and its properties -/

private def interM {K : Type*} [Field K] (f : M2F3 × ℤ → K) : M2F3 × ℤ → K :=
  let v0 := f (g0, 0)
  let v1 := f (g1, 0)
  let v2 := f (g2, 0)
  let v3 := f (g3, 0)
  mkInd (v1 + v2 + v3) (-v0 - v2 + v3) (-v0 + v1 - v3) (-v0 - v1 + v2)

private lemma interM_isWitnessInd {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (f : M2F3 × ℤ → K) : IsWitnessInd K (interM f) :=
  mkInd_isWitnessInd h2 _ _ _ _

private lemma interM_vals {K : Type*} [Field K] (f : M2F3 × ℤ → K) :
    interM f (g0, 0) = f (g1, 0) + f (g2, 0) + f (g3, 0) ∧
    interM f (g1, 0) = -f (g0, 0) - f (g2, 0) + f (g3, 0) ∧
    interM f (g2, 0) = -f (g0, 0) + f (g1, 0) - f (g3, 0) ∧
    interM f (g3, 0) = -f (g0, 0) - f (g1, 0) + f (g2, 0) :=
  mkInd_vals _ _ _ _

private lemma add_cancel_three {G : Type*} [AddCommGroup G] (a b c d : G) :
    (-a + -c + d) + (-a + b + -d) + (-a + -b + c) = -a + -a + -a := by
  calc (-a + -c + d) + (-a + b + -d) + (-a + -b + c)
      = (-a + -a + -a) + (b + -b) + (c + -c) + (d + -d) := by ac_rfl
    _ = -a + -a + -a := by rw [add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]

private lemma interM_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {f : M2F3 × ℤ → K} (hf : IsWitnessInd K f) :
    interM (interM f) = fun x => (-3 : K) * f x := by
  have h3f : IsWitnessInd K (fun x => (-3 : K) * f x) :=
    (witnessInd_subrep K).1.2.2 (-3) f hf
  have h3mul : ∀ x : K, (-3 : K) * x = -x + -x + -x := fun x => by
    have : (-3 : K) = -1 + -1 + -1 := by
      rw [three_eq_111, neg_add, neg_add]
    rw [this, add_mul, add_mul, neg_one_mul]
  apply witnessInd_ext (interM_isWitnessInd h2 _) h3f
  all_goals
    rcases interM_vals (interM f) with ⟨a0, a1, a2, a3⟩
    rcases interM_vals f with ⟨b0, b1, b2, b3⟩
  · rw [a0, b1, b2, b3, h3mul]
    simp only [sub_eq_add_neg]
    exact add_cancel_three (f (g0, 0)) (f (g1, 0)) (f (g2, 0)) (f (g3, 0))
  · rw [a1, b0, b2, b3, h3mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc -(f (g1, 0)) + -(f (g2, 0)) + -(f (g3, 0)) + (f (g0, 0) + -(f (g1, 0)) + f (g3, 0)) +
          (-(f (g0, 0)) + -(f (g1, 0)) + f (g2, 0))
        = (-(f (g1, 0)) + -(f (g1, 0)) + -(f (g1, 0))) +
          (f (g0, 0) + -(f (g0, 0))) + (f (g2, 0) + -(f (g2, 0))) + (f (g3, 0) + -(f (g3, 0))) := by ac_rfl
      _ = -(f (g1, 0)) + -(f (g1, 0)) + -(f (g1, 0)) := by
          rw [add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]
  · rw [a2, b0, b1, b3, h3mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc -(f (g1, 0)) + -(f (g2, 0)) + -(f (g3, 0)) + (-(f (g0, 0)) + -(f (g2, 0)) + f (g3, 0)) +
          (f (g0, 0) + f (g1, 0) + -(f (g2, 0)))
        = (-(f (g2, 0)) + -(f (g2, 0)) + -(f (g2, 0))) +
          (f (g0, 0) + -(f (g0, 0))) + (f (g1, 0) + -(f (g1, 0))) + (f (g3, 0) + -(f (g3, 0))) := by ac_rfl
      _ = -(f (g2, 0)) + -(f (g2, 0)) + -(f (g2, 0)) := by
          rw [add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]
  · rw [a3, b0, b1, b2, h3mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc -(f (g1, 0)) + -(f (g2, 0)) + -(f (g3, 0)) + (f (g0, 0) + f (g2, 0) + -(f (g3, 0))) +
          (-(f (g0, 0)) + f (g1, 0) + -(f (g3, 0)))
        = (-(f (g3, 0)) + -(f (g3, 0)) + -(f (g3, 0))) +
          (f (g0, 0) + -(f (g0, 0))) + (f (g1, 0) + -(f (g1, 0))) + (f (g2, 0) + -(f (g2, 0))) := by ac_rfl
      _ = -(f (g3, 0)) + -(f (g3, 0)) + -(f (g3, 0)) := by
          rw [add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]

private lemma interM_comm_u {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {f : M2F3 × ℤ → K} (hf : IsWitnessInd K f) :
    interM (witnessAct (uMat, 0) f) = witnessAct (uMat, 0) (interM f) := by
  have hu_gl : IsGL2F3 uMat := by unfold IsGL2F3; decide
  apply witnessInd_ext (interM_isWitnessInd h2 _)
    ((witnessInd_subrep K).2 (uMat, 0) _ hu_gl (interM_isWitnessInd h2 f))
  all_goals
    rcases interM_vals (witnessAct (uMat, 0) f) with ⟨a0, a1, a2, a3⟩
    rcases act_u_vals (interM_isWitnessInd h2 f) with ⟨c0, c1, c2, c3⟩
    rcases interM_vals f with ⟨b0, b1, b2, b3⟩
    rcases act_u_vals hf with ⟨d0, d1, d2, d3⟩
  · rw [a0, c0, b0, d1, d2, d3]; ac_rfl
  · rw [a1, c1, b2, d0, d2, d3]; simp only [sub_eq_add_neg]; ac_rfl
  · rw [a2, c2, b3, d0, d1, d3]; simp only [sub_eq_add_neg]; ac_rfl
  · rw [a3, c3, b1, d0, d1, d2]

private lemma interM_comm_w {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {f : M2F3 × ℤ → K} (hf : IsWitnessInd K f) :
    interM (witnessAct (wMat, 0) f) = witnessAct (wMat, 0) (interM f) := by
  have hw_gl : IsGL2F3 wMat := by unfold IsGL2F3; decide
  apply witnessInd_ext (interM_isWitnessInd h2 _)
    ((witnessInd_subrep K).2 (wMat, 0) _ hw_gl (interM_isWitnessInd h2 f))
  all_goals
    rcases interM_vals (witnessAct (wMat, 0) f) with ⟨a0, a1, a2, a3⟩
    rcases act_w_vals (interM_isWitnessInd h2 f) with ⟨c0, c1, c2, c3⟩
    rcases interM_vals f with ⟨b0, b1, b2, b3⟩
    rcases act_w_vals hf with ⟨d0, d1, d2, d3⟩
  · rw [a0, c0, b1, d1, d2, d3]; simp only [sub_eq_add_neg]; ac_rfl
  · rw [a1, c1, b0, d0, d2, d3]; simp only [sub_eq_add_neg, neg_add]; ac_rfl
  · rw [a2, c2, b3, d0, d1, d3]; simp only [sub_eq_add_neg, neg_neg]; ac_rfl
  · rw [a3, c3, b2, d0, d1, d2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl

private lemma interM_comm_sl2 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ g, IsSL2F3 g → ∀ f, IsWitnessInd K f →
      interM (witnessAct (g, 0) f) = witnessAct (g, 0) (interM f) := by
  refine sl2_generated_by_uw
    (fun g => ∀ f, IsWitnessInd K f → interM (witnessAct (g, 0) f) = witnessAct (g, 0) (interM f))
    ?_ ?_ ?_
  · intro f _
    have hid : ∀ h : M2F3 × ℤ → K, witnessAct (g0, 0) h = h := by
      intro h; ext ⟨A, k⟩
      dsimp only [witnessAct]
      have hmul : ∀ a b c d : Fin 3, f3MatMul (a, b, c, d) g0 = (a, b, c, d) := by decide
      rw [hmul A.1 A.2.1 A.2.2.1 A.2.2.2, Int.add_zero]
    rw [hid, hid]
  · intro x hx ih f hf
    have hcomp : ∀ h : M2F3 × ℤ → K,
        witnessAct (f3MatMul x uMat, 0) h = witnessAct (x, 0) (witnessAct (uMat, 0) h) := by
      intro h; ext ⟨A, k⟩
      dsimp only [witnessAct]
      rw [f3MatMul_assoc, Int.add_zero, Int.add_zero]
    rw [hcomp, hcomp, ih _ ((witnessInd_subrep K).2 (uMat, 0) f (show IsGL2F3 uMat by unfold IsGL2F3; decide) hf),
      interM_comm_u h2 hf]
  · intro x hx ih f hf
    have hcomp : ∀ h : M2F3 × ℤ → K,
        witnessAct (f3MatMul x wMat, 0) h = witnessAct (x, 0) (witnessAct (wMat, 0) h) := by
      intro h; ext ⟨A, k⟩
      dsimp only [witnessAct]
      rw [f3MatMul_assoc, Int.add_zero, Int.add_zero]
    rw [hcomp, hcomp, ih _ ((witnessInd_subrep K).2 (wMat, 0) f (show IsGL2F3 wMat by unfold IsGL2F3; decide) hf),
      interM_comm_w h2 hf]

private lemma interM_add {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f₁ f₂ : M2F3 × ℤ → K) :
    interM (f₁ + f₂) = interM f₁ + interM f₂ := by
  have h3add : ∀ a b c d e f : K, (a + d) + (b + e) + (c + f) = (a + b + c) + (d + e + f) :=
    fun _ _ _ _ _ _ => by ac_rfl
  apply witnessInd_ext (interM_isWitnessInd h2 _)
    ((witnessInd_subrep K).1.2.1 _ _ (interM_isWitnessInd h2 f₁) (interM_isWitnessInd h2 f₂))
  all_goals
    rcases interM_vals (f₁ + f₂) with ⟨a0, a1, a2, a3⟩
    rcases interM_vals f₁ with ⟨b0, b1, b2, b3⟩
    rcases interM_vals f₂ with ⟨c0, c1, c2, c3⟩
    simp only [Pi.add_apply]
  · rw [a0, b0, c0]; simp only [Pi.add_apply]; exact h3add _ _ _ _ _ _
  · rw [a1, b1, c1]; simp only [Pi.add_apply, sub_eq_add_neg, neg_add]; exact h3add _ _ _ _ _ _
  · rw [a2, b2, c2]; simp only [Pi.add_apply, sub_eq_add_neg, neg_add]; exact h3add _ _ _ _ _ _
  · rw [a3, b3, c3]; simp only [Pi.add_apply, sub_eq_add_neg, neg_add]; exact h3add _ _ _ _ _ _

private lemma interM_smul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (c : K) (f : M2F3 × ℤ → K) :
    interM (fun x => c * f x) = fun x => c * interM f x := by
  apply witnessInd_ext (interM_isWitnessInd h2 _)
    ((witnessInd_subrep K).1.2.2 c _ (interM_isWitnessInd h2 f))
  all_goals
    rcases interM_vals (fun x => c * f x) with ⟨a0, a1, a2, a3⟩
    rcases interM_vals f with ⟨b0, b1, b2, b3⟩
    dsimp only
  · rw [a0, b0]; simp only [mul_add]
  · rw [a1, b1]; simp only [mul_add, mul_sub, mul_neg]
  · rw [a2, b2]; simp only [mul_add, mul_sub, mul_neg]
  · rw [a3, b3]; simp only [mul_add, mul_sub, mul_neg]

private lemma interM_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    interM (0 : M2F3 × ℤ → K) = 0 := by
  rw [witnessInd_zero_iff (interM_isWitnessInd h2 0)]
  rcases interM_vals (0 : M2F3 × ℤ → K) with ⟨a0, a1, a2, a3⟩
  simp [a0, a1, a2, a3]

private lemma zpow2_nonunitary {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) :
    zpow2 (K := K) 1 = 2 ∧ ∀ n : ℕ, n ≠ 0 → zpow2 (K := K) n ≠ 1 ∧ zpow2 (K := K) n ≠ -1 := by
  refine ⟨by simp [zpow2], fun n hn => ?_⟩
  have hcast : ∀ k : ℕ, (2 : K) ^ k = ((2 ^ k : ℕ) : K) := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      have hnat : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
      rw [pow_succ, hnat, Nat.cast_add, ← ih, mul_comm, two_mul]
  have hge2 : 2 ≤ 2 ^ n := by
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  refine ⟨fun h1 => ?_, fun hm1 => ?_⟩
  · change (2 : K) ^ n = 1 at h1
    rw [hcast] at h1
    have hsub : (((2 ^ n - 1 : ℕ) : K)) = 0 := by
      have : (2 ^ n : ℕ) = (2 ^ n - 1) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one] at h1
      exact add_right_cancel (h1.trans (zero_add (1 : K)).symm)
    have hpos : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
    rw [hpos] at hsub
    exact hchar0 (2 ^ n - 2) hsub
  · change (2 : K) ^ n = -1 at hm1
    rw [hcast] at hm1
    have hadd : (((2 ^ n + 1 : ℕ) : K)) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hm1, neg_add_cancel]
    exact hchar0 (2 ^ n) hadd

private lemma part3b_core {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
    {s : K} (hs : s * s = -3) :
    let Vp : (M2F3 × ℤ → K) → Prop := fun f => IsWitnessInd K f ∧ interM f = fun x => s * f x
    let Vm : (M2F3 × ℤ → K) → Prop := fun f => IsWitnessInd K f ∧ interM f = fun x => (-s) * f x
    IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) ∧
    IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vp ∧
    IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vm ∧
    (∀ f, Vp f → IsWitnessInd K f) ∧
    (∀ f, Vm f → IsWitnessInd K f) ∧
    (∀ f, IsWitnessInd K f → ∃ fp fm, Vp fp ∧ Vm fm ∧ f = fp + fm ∧
      ∀ gp gm, Vp gp → Vm gm → f = gp + gm → gp = fp ∧ gm = fm) ∧
    (¬ ∃ Φ : (M2F3 × ℤ → K) → (M2F3 × ℤ → K),
      (∀ f₁ f₂, Vp f₁ → Vp f₂ → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
      (∀ c f, Vp f → Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
      (∀ f, Vp f → Vm (Φ f)) ∧
      (∀ f, Vp f → Φ f = 0 → f = 0) ∧
      (∀ g f, IsSL2F3 g.1 → g.2 = 0 → Vp f →
        Φ (witnessAct g f) = witnessAct g (Φ f))) := by
  dsimp only
  have h2 : (2 : K) ≠ 0 := by simpa using hchar0 1
  have h3 : (3 : K) ≠ 0 := by simpa using hchar0 2
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_mul] at hs
    exact h3 (neg_eq_zero_of hs.symm)
  let ω : K := (-1 + s) * (2 : K)⁻¹
  let ω2 : K := (-1 - s) * (2 : K)⁻¹
  have hω_sum : (1 : K) + ω + ω2 = 0 := by
    dsimp only [ω, ω2]
    have h1 : (-1 + s) * (2 : K)⁻¹ + (-1 - s) * (2 : K)⁻¹ = -1 := by
      rw [← add_mul]
      have : (-1 + s) + (-1 - s) = -(2 : K) := by
        rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
        simp only [sub_eq_add_neg, neg_add]
        calc -1 + s + (-1 + -s) = (-1 + -1) + (s + -s) := by ac_rfl
          _ = -1 + -1 := by rw [add_neg_cancel, add_zero]
      rw [this, neg_mul, mul_inv_cancel₀ h2]
    rw [add_assoc, h1, add_neg_cancel]
  have hω_diff : ω - ω2 = s := by
    dsimp only [ω, ω2]
    rw [← sub_mul]
    have : (-1 + s) - (-1 - s) = (2 : K) * s := by
      rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm, add_mul, one_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      calc -1 + s + (1 + s) = (-1 + 1) + (s + s) := by ac_rfl
        _ = s + s := by rw [neg_add_cancel, zero_add]
    rw [this, mul_comm (2 : K) s, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have hω_mul : ω * ω2 = 1 := by
    dsimp only [ω, ω2]
    have h1 : (-1 + s) * (-1 - s) = 1 - s * s := by
      simp only [sub_eq_add_neg, add_mul, mul_add, neg_one_mul, mul_neg, mul_one, neg_add, neg_neg]
      calc 1 + -s + (s + -(s * s)) = 1 + (s + -s) + -(s * s) := by ac_rfl
        _ = 1 + -(s * s) := by rw [add_neg_cancel, add_zero]
    have h4 : (1 : K) - (-3) = 2 * 2 := by
      rw [sub_eq_add_neg, neg_neg, three_eq_111,
        show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
      simp only [add_mul, mul_add, one_mul]; ac_rfl
    calc (-1 + s) * (2 : K)⁻¹ * ((-1 - s) * (2 : K)⁻¹)
        = ((-1 + s) * (-1 - s)) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ac_rfl
      _ = (2 * 2) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by rw [h1, hs, h4]
      _ = (2 * (2 : K)⁻¹) * (2 * (2 : K)⁻¹) := by ac_rfl
      _ = 1 := by rw [mul_inv_cancel₀ h2, one_mul]
  have hω_sq : ω * ω = ω2 := by
    dsimp only [ω, ω2]
    have h1 : (-1 + s) * (-1 + s) = 2 * (-1 - s) := by
      calc (-1 + s) * (-1 + s) = 1 + (-s + -s) + s * s := by
            simp only [add_mul, mul_add, neg_one_mul, mul_neg_one, neg_add, neg_neg]; ac_rfl
        _ = 1 + (-s + -s) + -3 := by rw [hs]
        _ = 2 * (-1 - s) := by
            rw [three_eq_111,
              show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
            simp only [add_mul, one_mul, sub_eq_add_neg, neg_add]
            calc 1 + (-s + -s) + (-1 + -1 + -1)
                = (1 + -1) + (-1 + -s + (-1 + -s)) := by ac_rfl
              _ = -1 + -s + (-1 + -s) := by rw [add_neg_cancel, zero_add]
    calc (-1 + s) * (2 : K)⁻¹ * ((-1 + s) * (2 : K)⁻¹)
        = ((-1 + s) * (-1 + s)) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ac_rfl
      _ = (2 * (-1 - s)) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by rw [h1]
      _ = (-1 - s) * (2 : K)⁻¹ * (2 * (2 : K)⁻¹) := by ac_rfl
      _ = (-1 - s) * (2 : K)⁻¹ := by rw [mul_inv_cancel₀ h2, mul_one]
  have hω2_sq : ω2 * ω2 = ω := by
    dsimp only [ω, ω2]
    have h1 : (-1 - s) * (-1 - s) = 2 * (-1 + s) := by
      calc (-1 - s) * (-1 - s) = 1 + (s + s) + s * s := by
            simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg_one, neg_mul_neg,
              neg_add, neg_neg]
            rw [one_mul]; ac_rfl
        _ = 1 + (s + s) + -3 := by rw [hs]
        _ = 2 * (-1 + s) := by
            rw [three_eq_111,
              show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
            simp only [add_mul, one_mul, neg_add]
            calc 1 + (s + s) + (-1 + -1 + -1)
                = (1 + -1) + (-1 + s + (-1 + s)) := by ac_rfl
              _ = -1 + s + (-1 + s) := by rw [add_neg_cancel, zero_add]
    calc (-1 - s) * (2 : K)⁻¹ * ((-1 - s) * (2 : K)⁻¹)
        = ((-1 - s) * (-1 - s)) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ac_rfl
      _ = (2 * (-1 + s)) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by rw [h1]
      _ = (-1 + s) * (2 : K)⁻¹ * (2 * (2 : K)⁻¹) := by ac_rfl
      _ = (-1 + s) * (2 : K)⁻¹ := by rw [mul_inv_cancel₀ h2, mul_one]
  have hω_ne_1 : ω ≠ 1 := by
    intro h
    have h2' : ω2 = 1 := by rw [← hω_sq, h, one_mul]
    have := hω_diff
    rw [h, h2', sub_self] at this
    exact hs0 this.symm
  have hω2_ne_1 : ω2 ≠ 1 := by
    intro h
    have : ω = 1 := by rw [← hω2_sq, h, one_mul]
    exact hω_ne_1 this
  have hω_ne_ω2 : ω ≠ ω2 := fun h => hs0 (by rw [← hω_diff, h, sub_self])
  have hVp_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct
      (fun g => IsSL2F3 g.1 ∧ g.2 = 0) (fun f => IsWitnessInd K f ∧ interM f = fun x => s * f x) := by
    refine ⟨⟨⟨(witnessInd_subrep K).1.1, by rw [interM_zero h2]; ext x; simp⟩, ?_, ?_⟩, ?_⟩
    · rintro f₁ f₂ ⟨hf₁, hM₁⟩ ⟨hf₂, hM₂⟩
      refine ⟨(witnessInd_subrep K).1.2.1 f₁ f₂ hf₁ hf₂, ?_⟩
      rw [interM_add h2, hM₁, hM₂]; ext x; simp [mul_add]
    · rintro c f ⟨hf, hM⟩
      refine ⟨(witnessInd_subrep K).1.2.2 c f hf, ?_⟩
      rw [interM_smul h2, hM]; ext x; dsimp only; ac_rfl
    · rintro ⟨g, k⟩ f ⟨hg, hk⟩ ⟨hf, hM⟩
      subst hk
      have hgl : IsGL2F3 g := by rw [IsGL2F3, hg]; decide
      refine ⟨(witnessInd_subrep K).2 (g, 0) f hgl hf, ?_⟩
      rw [interM_comm_sl2 h2 g hg f hf, hM]
      ext x; rfl
  have hVm_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct
      (fun g => IsSL2F3 g.1 ∧ g.2 = 0) (fun f => IsWitnessInd K f ∧ interM f = fun x => (-s) * f x) := by
    refine ⟨⟨⟨(witnessInd_subrep K).1.1, by rw [interM_zero h2]; ext x; simp⟩, ?_, ?_⟩, ?_⟩
    · rintro f₁ f₂ ⟨hf₁, hM₁⟩ ⟨hf₂, hM₂⟩
      refine ⟨(witnessInd_subrep K).1.2.1 f₁ f₂ hf₁ hf₂, ?_⟩
      rw [interM_add h2, hM₁, hM₂]; ext x; simp [mul_add]
    · rintro c f ⟨hf, hM⟩
      refine ⟨(witnessInd_subrep K).1.2.2 c f hf, ?_⟩
      rw [interM_smul h2, hM]; ext x; dsimp only; ac_rfl
    · rintro ⟨g, k⟩ f ⟨hg, hk⟩ ⟨hf, hM⟩
      subst hk
      have hgl : IsGL2F3 g := by rw [IsGL2F3, hg]; decide
      refine ⟨(witnessInd_subrep K).2 (g, 0) f hgl hf, ?_⟩
      rw [interM_comm_sl2 h2 g hg f hf, hM]
      ext x; rfl
  have hdecomp : ∀ f, IsWitnessInd K f →
      ∃ fp fm, (IsWitnessInd K fp ∧ interM fp = fun x => s * fp x) ∧
        (IsWitnessInd K fm ∧ interM fm = fun x => (-s) * fm x) ∧
        f = fp + fm ∧
        ∀ gp gm, (IsWitnessInd K gp ∧ interM gp = fun x => s * gp x) →
          (IsWitnessInd K gm ∧ interM gm = fun x => (-s) * gm x) →
          f = gp + gm → gp = fp ∧ gm = fm := by
    intro f hf
    let fp : M2F3 × ℤ → K := fun x => (2 : K)⁻¹ * (f x + s⁻¹ * interM f x)
    let fm : M2F3 × ℤ → K := fun x => (2 : K)⁻¹ * (f x - s⁻¹ * interM f x)
    have hfp_ind : IsWitnessInd K fp :=
      (witnessInd_subrep K).1.2.2 (2 : K)⁻¹ _
        ((witnessInd_subrep K).1.2.1 f _ hf
          ((witnessInd_subrep K).1.2.2 s⁻¹ _ (interM_isWitnessInd h2 f)))
    have hfm_ind : IsWitnessInd K fm := by
      have hsub : fm = fun x => (2 : K)⁻¹ * (f x + (-s⁻¹) * interM f x) := by
        ext x; dsimp only [fm]; simp [sub_eq_add_neg]
      rw [hsub]
      exact (witnessInd_subrep K).1.2.2 (2 : K)⁻¹ _
        ((witnessInd_subrep K).1.2.1 f _ hf
          ((witnessInd_subrep K).1.2.2 (-s⁻¹) _ (interM_isWitnessInd h2 f)))
    have hfp_M : interM fp = fun x => s * fp x := by
      dsimp only [fp]
      rw [interM_smul h2, show (fun x => f x + s⁻¹ * interM f x) = f + (fun x => s⁻¹ * interM f x) from rfl,
        interM_add h2, interM_smul h2, interM_sq h2 hf]
      ext x
      simp only [Pi.add_apply]
      have h1 : s⁻¹ * (-3 * f x) = s * f x := by
        rw [← hs, ← mul_assoc, inv_mul_cancel_left₀ hs0]
      rw [h1]
      calc (2 : K)⁻¹ * (interM f x + s * f x)
          = (2 : K)⁻¹ * (s * f x + s * (s⁻¹ * interM f x)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul, add_comm]
        _ = s * ((2 : K)⁻¹ * (f x + s⁻¹ * interM f x)) := by
              rw [← mul_add]; ac_rfl
    have hfm_M : interM fm = fun x => (-s) * fm x := by
      dsimp only [fm]
      rw [interM_smul h2,
        show (fun x => f x - s⁻¹ * interM f x) = f + (fun x => (-s⁻¹) * interM f x) from by
          ext x; simp [sub_eq_add_neg],
        interM_add h2, interM_smul h2, interM_sq h2 hf]
      ext x
      simp only [Pi.add_apply]
      have h1 : (-s⁻¹) * (-3 * f x) = -s * f x := by
        rw [← hs, neg_mul, ← mul_assoc, inv_mul_cancel_left₀ hs0, neg_mul]
      rw [h1]
      calc (2 : K)⁻¹ * (interM f x + -s * f x)
          = (2 : K)⁻¹ * (-s * f x + (-s) * (-s⁻¹ * interM f x)) := by
              rw [← mul_assoc (-s) (-s⁻¹), neg_mul_neg, mul_inv_cancel₀ hs0, one_mul, add_comm]
        _ = (-s) * ((2 : K)⁻¹ * (f x - s⁻¹ * interM f x)) := by
              rw [← mul_add, sub_eq_add_neg, neg_mul s⁻¹]; ac_rfl
    have hsum : f = fp + fm := by
      ext x
      simp only [Pi.add_apply, fp, fm]
      rw [← mul_add, add_add_sub_cancel, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    refine ⟨fp, fm, ⟨hfp_ind, hfp_M⟩, ⟨hfm_ind, hfm_M⟩, hsum, ?_⟩
    rintro gp gm ⟨_, hgpM⟩ ⟨_, hgmM⟩ heq
    have hMf : interM f = fun x => s * gp x - s * gm x := by
      rw [heq, interM_add h2, hgpM, hgmM]
      ext x; simp [sub_eq_add_neg]
    have hgp : gp = fp := by
      ext x
      dsimp only [fp]
      rw [hMf, heq]
      simp only [Pi.add_apply]
      have : s⁻¹ * (s * gp x - s * gm x) = gp x - gm x := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul, one_mul]
      rw [this, add_add_sub_cancel, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    have hgm : gm = fm := by
      ext x
      have hx := congrFun (hsum.symm.trans heq) x
      simp only [Pi.add_apply, hgp] at hx
      exact (add_left_cancel hx).symm
    exact ⟨hgp, hgm⟩
  let eP1 : M2F3 × ℤ → K := mkInd (-s) 1 1 1
  let eP2 : M2F3 × ℤ → K := mkInd 0 1 ω2 ω
  let eM1 : M2F3 × ℤ → K := mkInd s 1 1 1
  let eM2 : M2F3 × ℤ → K := mkInd 0 1 ω ω2
  have heP1_v : eP1 (g0, 0) = -s ∧ eP1 (g1, 0) = 1 ∧ eP1 (g2, 0) = 1 ∧ eP1 (g3, 0) = 1 :=
    mkInd_vals _ _ _ _
  have heP2_v : eP2 (g0, 0) = 0 ∧ eP2 (g1, 0) = 1 ∧ eP2 (g2, 0) = ω2 ∧ eP2 (g3, 0) = ω :=
    mkInd_vals _ _ _ _
  have heM1_v : eM1 (g0, 0) = s ∧ eM1 (g1, 0) = 1 ∧ eM1 (g2, 0) = 1 ∧ eM1 (g3, 0) = 1 :=
    mkInd_vals _ _ _ _
  have heM2_v : eM2 (g0, 0) = 0 ∧ eM2 (g1, 0) = 1 ∧ eM2 (g2, 0) = ω ∧ eM2 (g3, 0) = ω2 :=
    mkInd_vals _ _ _ _
  have heP1 : IsWitnessInd K eP1 ∧ interM eP1 = fun x => s * eP1 x := by
    have hI : IsWitnessInd K eP1 := mkInd_isWitnessInd h2 _ _ _ _
    refine ⟨hI, ?_⟩
    apply witnessInd_ext (interM_isWitnessInd h2 _) ((witnessInd_subrep K).1.2.2 s eP1 hI)
    all_goals
      rcases interM_vals eP1 with ⟨a0, a1, a2, a3⟩
      rcases heP1_v with ⟨b0, b1, b2, b3⟩
      dsimp only
    · rw [a0, b0, b1, b2, b3, mul_neg, hs, neg_neg, three_eq_111]
    · rw [a1, b0, b1, b2, b3]; simp
    · rw [a2, b0, b1, b2, b3]; simp
    · rw [a3, b0, b1, b2, b3]; simp
  have heP2 : IsWitnessInd K eP2 ∧ interM eP2 = fun x => s * eP2 x := by
    have hI : IsWitnessInd K eP2 := mkInd_isWitnessInd h2 _ _ _ _
    refine ⟨hI, ?_⟩
    apply witnessInd_ext (interM_isWitnessInd h2 _) ((witnessInd_subrep K).1.2.2 s eP2 hI)
    all_goals
      rcases interM_vals eP2 with ⟨a0, a1, a2, a3⟩
      rcases heP2_v with ⟨b0, b1, b2, b3⟩
      dsimp only
    · rw [a0, b0, b1, b2, b3, mul_zero, ← hω_sum]; ac_rfl
    · rw [a1, b0, b1, b2, b3, mul_one, neg_zero, zero_sub, ← hω_diff, sub_eq_add_neg, add_comm]
    · rw [a2, b0, b1, b2, b3, neg_zero, zero_add]
      have : s * ω2 = 1 - ω := by
        rw [← hω_diff, sub_mul, hω_mul, hω2_sq]
      exact this.symm
    · rw [a3, b0, b1, b2, b3, neg_zero, zero_sub]
      have : s * ω = -1 + ω2 := by
        rw [← hω_diff, sub_mul, hω_sq, mul_comm ω2 ω, hω_mul, sub_eq_add_neg, add_comm]
      exact this.symm
  have heM1 : IsWitnessInd K eM1 ∧ interM eM1 = fun x => (-s) * eM1 x := by
    have hI : IsWitnessInd K eM1 := mkInd_isWitnessInd h2 _ _ _ _
    refine ⟨hI, ?_⟩
    apply witnessInd_ext (interM_isWitnessInd h2 _) ((witnessInd_subrep K).1.2.2 (-s) eM1 hI)
    all_goals
      rcases interM_vals eM1 with ⟨a0, a1, a2, a3⟩
      rcases heM1_v with ⟨b0, b1, b2, b3⟩
      dsimp only
    · rw [a0, b0, b1, b2, b3, neg_mul, hs, neg_neg, three_eq_111]
    · rw [a1, b0, b1, b2, b3]; simp
    · rw [a2, b0, b1, b2, b3]; simp
    · rw [a3, b0, b1, b2, b3]; simp
  have heM2 : IsWitnessInd K eM2 ∧ interM eM2 = fun x => (-s) * eM2 x := by
    have hI : IsWitnessInd K eM2 := mkInd_isWitnessInd h2 _ _ _ _
    refine ⟨hI, ?_⟩
    apply witnessInd_ext (interM_isWitnessInd h2 _) ((witnessInd_subrep K).1.2.2 (-s) eM2 hI)
    all_goals
      rcases interM_vals eM2 with ⟨a0, a1, a2, a3⟩
      rcases heM2_v with ⟨b0, b1, b2, b3⟩
      dsimp only
    · rw [a0, b0, b1, b2, b3, mul_zero]; exact hω_sum
    · rw [a1, b0, b1, b2, b3, mul_one, neg_zero, zero_sub, ← hω_diff, neg_sub, sub_eq_add_neg, add_comm]
    · rw [a2, b0, b1, b2, b3, neg_zero, zero_add]
      have : (-s) * ω = 1 - ω2 := by
        rw [← hω_diff, neg_sub, sub_mul, mul_comm ω2 ω, hω_mul, hω_sq]
      exact this.symm
    · rw [a3, b0, b1, b2, b3, neg_zero, zero_sub]
      have : (-s) * ω2 = -1 + ω := by
        rw [← hω_diff, neg_sub, sub_mul, hω2_sq, hω_mul, sub_eq_add_neg, add_comm]
      exact this.symm
  have hu_gl : IsGL2F3 uMat := by unfold IsGL2F3; decide
  have hw_gl : IsGL2F3 wMat := by unfold IsGL2F3; decide
  have ht_gl : IsGL2F3 tMat := by unfold IsGL2F3; decide
  have hu_sl : IsSL2F3 uMat := by unfold IsSL2F3; decide
  have hw_sl : IsSL2F3 wMat := by unfold IsSL2F3; decide
  have hu_eP1 : witnessAct (uMat, 0) eP1 = eP1 := by
    apply witnessInd_ext ((witnessInd_subrep K).2 (uMat, 0) eP1 hu_gl heP1.1) heP1.1
    all_goals
      rcases act_u_vals heP1.1 with ⟨a0, a1, a2, a3⟩
      rcases heP1_v with ⟨b0, b1, b2, b3⟩
    · rw [a0]
    · rw [a1, b1, b2]
    · rw [a2, b2, b3]
    · rw [a3, b3, b1]
  have hu_eP2 : witnessAct (uMat, 0) eP2 = fun x => ω2 * eP2 x := by
    apply witnessInd_ext ((witnessInd_subrep K).2 (uMat, 0) eP2 hu_gl heP2.1)
      ((witnessInd_subrep K).1.2.2 ω2 _ heP2.1)
    all_goals
      rcases act_u_vals heP2.1 with ⟨a0, a1, a2, a3⟩
      rcases heP2_v with ⟨b0, b1, b2, b3⟩
      dsimp only
    · rw [a0, b0, mul_zero]
    · rw [a1, b1, b2, mul_one]
    · rw [a2, b2, b3, hω2_sq]
    · rw [a3, b3, b1, mul_comm ω2 ω, hω_mul]
  have hu_eM1 : witnessAct (uMat, 0) eM1 = eM1 := by
    apply witnessInd_ext ((witnessInd_subrep K).2 (uMat, 0) eM1 hu_gl heM1.1) heM1.1
    all_goals
      rcases act_u_vals heM1.1 with ⟨a0, a1, a2, a3⟩
      rcases heM1_v with ⟨b0, b1, b2, b3⟩
    · rw [a0]
    · rw [a1, b1, b2]
    · rw [a2, b2, b3]
    · rw [a3, b3, b1]
  have hu_eM2 : witnessAct (uMat, 0) eM2 = fun x => ω * eM2 x := by
    apply witnessInd_ext ((witnessInd_subrep K).2 (uMat, 0) eM2 hu_gl heM2.1)
      ((witnessInd_subrep K).1.2.2 ω _ heM2.1)
    all_goals
      rcases act_u_vals heM2.1 with ⟨a0, a1, a2, a3⟩
      rcases heM2_v with ⟨b0, b1, b2, b3⟩
      dsimp only
    · rw [a0, b0, mul_zero]
    · rw [a1, b1, b2, mul_one]
    · rw [a2, b2, b3, hω_sq]
    · rw [a3, b3, b1, hω_mul]
  -- Span of Vp and Vm
  have hVp_span : ∀ f, IsWitnessInd K f → interM f = (fun x => s * f x) →
      ∃ c₁ c₂ : K, f = (fun x => c₁ * eP1 x) + (fun x => c₂ * eP2 x) := by
    intro f hf hM
    let c₁ : K := (-s)⁻¹ * f (g0, 0)
    let c₂ : K := f (g1, 0) - c₁
    refine ⟨c₁, c₂, ?_⟩
    -- Let d = f - (c1 * eP1 + c2 * eP2) ∈ Vp; d(g0) = 0 and d(g1) = 0, so from interM d = s * d, d = 0!
    let g : M2F3 × ℤ → K := (fun x => c₁ * eP1 x) + (fun x => c₂ * eP2 x)
    have hgVp : IsWitnessInd K g ∧ interM g = fun x => s * g x :=
      hVp_sub.1.2.1 _ _ (hVp_sub.1.2.2 c₁ eP1 heP1) (hVp_sub.1.2.2 c₂ eP2 heP2)
    let d : M2F3 × ℤ → K := f + (fun x => (-1 : K) * g x)
    have hdVp : IsWitnessInd K d ∧ interM d = fun x => s * d x :=
      hVp_sub.1.2.1 f _ ⟨hf, hM⟩ (hVp_sub.1.2.2 (-1) g hgVp)
    have hd0 : d (g0, 0) = 0 := by
      dsimp only [d, g]; simp only [Pi.add_apply, neg_one_mul,
        heP1_v.1, heP2_v.1, mul_zero, add_zero]
      dsimp only [c₁]
      rw [mul_comm, mul_inv_cancel_left₀ (neg_ne_zero_of hs0), add_neg_cancel]
    have hd1 : d (g1, 0) = 0 := by
      dsimp only [d, g]; simp only [Pi.add_apply, neg_one_mul,
        heP1_v.2.1, heP2_v.2.1, mul_one]
      dsimp only [c₂]
      rw [add_sub_cancel, add_neg_cancel]
    rcases interM_vals d with ⟨m0, m1, _, _⟩
    have hm0 : d (g2, 0) + d (g3, 0) = 0 := by
      have h := congrFun hdVp.2 (g0, 0)
      rw [m0, hd0, hd1, zero_add, mul_zero] at h
      exact h
    have hm1 : -d (g2, 0) + d (g3, 0) = 0 := by
      have h := congrFun hdVp.2 (g1, 0)
      rw [m1, hd0, hd1, neg_zero, zero_sub, mul_zero] at h
      exact h
    have hd3 : d (g3, 0) = 0 := by
      have h : (d (g2, 0) + d (g3, 0)) + (-d (g2, 0) + d (g3, 0)) = 0 := by
        rw [hm0, hm1, add_zero]
      have h2d : 2 * d (g3, 0) = 0 := by
        rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm, add_mul, one_mul]
        calc d (g3, 0) + d (g3, 0)
            = (d (g2, 0) + -d (g2, 0)) + (d (g3, 0) + d (g3, 0)) := by rw [add_neg_cancel, zero_add]
          _ = (d (g2, 0) + d (g3, 0)) + (-d (g2, 0) + d (g3, 0)) := by ac_rfl
          _ = 0 := h
      exact (mul_eq_zero_or h2d).resolve_left h2
    have hd2 : d (g2, 0) = 0 := by rw [hd3, add_zero] at hm0; exact hm0
    have hd_zero : d = 0 := (witnessInd_zero_iff hdVp.1).2 ⟨hd0, hd1, hd2, hd3⟩
    ext x
    have hx := congrFun hd_zero x
    dsimp only [d] at hx
    simp only [Pi.add_apply, Pi.zero_apply, neg_one_mul] at hx
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hx)
  have hVm_span : ∀ f, IsWitnessInd K f → interM f = (fun x => (-s) * f x) →
      ∃ c₁ c₂ : K, f = (fun x => c₁ * eM1 x) + (fun x => c₂ * eM2 x) := by
    intro f hf hM
    let c₁ : K := s⁻¹ * f (g0, 0)
    let c₂ : K := f (g1, 0) - c₁
    refine ⟨c₁, c₂, ?_⟩
    let g : M2F3 × ℤ → K := (fun x => c₁ * eM1 x) + (fun x => c₂ * eM2 x)
    have hgVm : IsWitnessInd K g ∧ interM g = fun x => (-s) * g x :=
      hVm_sub.1.2.1 _ _ (hVm_sub.1.2.2 c₁ eM1 heM1) (hVm_sub.1.2.2 c₂ eM2 heM2)
    let d : M2F3 × ℤ → K := f + (fun x => (-1 : K) * g x)
    have hdVm : IsWitnessInd K d ∧ interM d = fun x => (-s) * d x :=
      hVm_sub.1.2.1 f _ ⟨hf, hM⟩ (hVm_sub.1.2.2 (-1) g hgVm)
    have hd0 : d (g0, 0) = 0 := by
      dsimp only [d, g]; simp only [Pi.add_apply, neg_one_mul,
        heM1_v.1, heM2_v.1, mul_zero, add_zero]
      dsimp only [c₁]
      rw [mul_comm, mul_inv_cancel_left₀ hs0, add_neg_cancel]
    have hd1 : d (g1, 0) = 0 := by
      dsimp only [d, g]; simp only [Pi.add_apply, neg_one_mul,
        heM1_v.2.1, heM2_v.2.1, mul_one]
      dsimp only [c₂]
      rw [add_sub_cancel, add_neg_cancel]
    rcases interM_vals d with ⟨m0, m1, _, _⟩
    have hm0 : d (g2, 0) + d (g3, 0) = 0 := by
      have h := congrFun hdVm.2 (g0, 0)
      rw [m0, hd0, hd1, zero_add, mul_zero] at h
      exact h
    have hm1 : -d (g2, 0) + d (g3, 0) = 0 := by
      have h := congrFun hdVm.2 (g1, 0)
      rw [m1, hd0, hd1, neg_zero, zero_sub, mul_zero] at h
      exact h
    have hd3 : d (g3, 0) = 0 := by
      have h : (d (g2, 0) + d (g3, 0)) + (-d (g2, 0) + d (g3, 0)) = 0 := by
        rw [hm0, hm1, add_zero]
      have h2d : 2 * d (g3, 0) = 0 := by
        rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm, add_mul, one_mul]
        calc d (g3, 0) + d (g3, 0)
            = (d (g2, 0) + -d (g2, 0)) + (d (g3, 0) + d (g3, 0)) := by rw [add_neg_cancel, zero_add]
          _ = (d (g2, 0) + d (g3, 0)) + (-d (g2, 0) + d (g3, 0)) := by ac_rfl
          _ = 0 := h
      exact (mul_eq_zero_or h2d).resolve_left h2
    have hd2 : d (g2, 0) = 0 := by rw [hd3, add_zero] at hm0; exact hm0
    have hd_zero : d = 0 := (witnessInd_zero_iff hdVm.1).2 ⟨hd0, hd1, hd2, hd3⟩
    ext x
    have hx := congrFun hd_zero x
    dsimp only [d] at hx
    simp only [Pi.add_apply, Pi.zero_apply, neg_one_mul] at hx
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hx)
  -- Irreducibility of Vp under SL₂(𝔽₃) × {0}
  have hVp_irred : IsIrredOn (fun (c : K) f x => c * f x) witnessAct
      (fun g => IsSL2F3 g.1 ∧ g.2 = 0) (fun f => IsWitnessInd K f ∧ interM f = fun x => s * f x) := by
    refine ⟨hVp_sub, ⟨eP1, heP1, fun h0 => ?_⟩, fun W hW hWsub => ?_⟩
    · have := congrFun h0 (g1, 0)
      rw [heP1_v.2.1] at this
      exact one_ne_zero this
    by_cases hW0 : ∀ f, W f → f = 0
    · exact Or.inl hW0
    · right
      have hex : ∃ f, W f ∧ f ≠ 0 :=
        Classical.byContradiction fun h => hW0 fun f hf =>
          Classical.byContradiction fun hf0 => h ⟨f, hf, hf0⟩
      rcases hex with ⟨f, hfW, hf0⟩
      rcases hVp_span f (hWsub f hfW).1 (hWsub f hfW).2 with ⟨c₁, c₂, hfeq⟩
      have hW_both : W eP1 ∧ W eP2 := by
        have h_of_eP1 : W eP1 → W eP2 := by
          intro h1
          have hw1 : W (witnessAct (wMat, 0) eP1) := hW.2 (wMat, 0) eP1 ⟨hw_sl, rfl⟩ h1
          rcases hVp_span _ (hWsub _ hw1).1 (hWsub _ hw1).2 with ⟨d₁, d₂, hd⟩
          have hd2 : d₂ ≠ 0 := by
            intro h0
            rw [h0] at hd
            have hv0 := congrFun hd (g0, 0)
            have hv1 := congrFun hd (g1, 0)
            rw [(act_w_vals heP1.1).1, heP1_v.2.1] at hv0
            rw [(act_w_vals heP1.1).2.1, heP1_v.1, neg_neg] at hv1
            simp only [Pi.add_apply, zero_mul, add_zero, heP1_v.1,
              heP1_v.2.1, mul_one] at hv0 hv1
            rw [← hv1] at hv0
            have : -(s * s) = 1 := by rw [← neg_mul, mul_comm (-s) s]; exact hv0.symm
            rw [hs, neg_neg] at this
            have : (2 : K) = 0 := by
              rw [three_eq_add_one] at this
              exact add_right_cancel (this.trans (zero_add (1 : K)).symm)
            exact h2 this
          have hsubW : W (fun x => d₂ * eP2 x) := by
            have heq' : (fun x => d₂ * eP2 x) =
                witnessAct (wMat, 0) eP1 + (fun x => (-d₁) * eP1 x) := by
              ext x; rw [hd]; simp only [Pi.add_apply, neg_mul]
              rw [add_comm (d₁ * eP1 x), add_assoc, add_neg_cancel, add_zero]
            rw [heq']
            exact hW.1.2.1 _ _ hw1 (hW.1.2.2 (-d₁) eP1 h1)
          have hinv := hW.1.2.2 d₂⁻¹ _ hsubW
          dsimp only at hinv
          have heq_id : (fun x => d₂⁻¹ * (d₂ * eP2 x)) = eP2 := by
            ext x; rw [← mul_assoc, inv_mul_cancel₀ hd2, one_mul]
          rw [heq_id] at hinv
          exact hinv
        have h_of_eP2 : W eP2 → W eP1 := by
          intro h2W
          have hw2 : W (witnessAct (wMat, 0) eP2) := hW.2 (wMat, 0) eP2 ⟨hw_sl, rfl⟩ h2W
          rcases hVp_span _ (hWsub _ hw2).1 (hWsub _ hw2).2 with ⟨d₁, d₂, hd⟩
          have hd1 : d₁ ≠ 0 := by
            intro h0
            rw [h0] at hd
            have hv0 := congrFun hd (g0, 0)
            rw [(act_w_vals heP2.1).1, heP2_v.2.1] at hv0
            simp only [Pi.add_apply, zero_mul, zero_add, heP2_v.1,
              mul_zero] at hv0
            exact one_ne_zero hv0
          have hsubW : W (fun x => d₁ * eP1 x) := by
            have heq' : (fun x => d₁ * eP1 x) =
                witnessAct (wMat, 0) eP2 + (fun x => (-d₂) * eP2 x) := by
              ext x; rw [hd]; simp only [Pi.add_apply, neg_mul]
              rw [add_assoc, add_neg_cancel, add_zero]
            rw [heq']
            exact hW.1.2.1 _ _ hw2 (hW.1.2.2 (-d₂) eP2 h2W)
          have hinv := hW.1.2.2 d₁⁻¹ _ hsubW
          dsimp only at hinv
          have heq_id : (fun x => d₁⁻¹ * (d₁ * eP1 x)) = eP1 := by
            ext x; rw [← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
          rw [heq_id] at hinv
          exact hinv
        have huW : W (witnessAct (uMat, 0) f) := hW.2 (uMat, 0) f ⟨hu_sl, rfl⟩ hfW
        have huf : witnessAct (uMat, 0) f =
            (fun x => c₁ * eP1 x) + (fun x => (c₂ * ω2) * eP2 x) := by
          ext x
          dsimp only [witnessAct]
          rw [hfeq]
          simp only [Pi.add_apply]
          have ha := congrFun hu_eP1 x
          have hb := congrFun hu_eP2 x
          dsimp only [witnessAct] at ha hb
          rw [ha, hb, ← mul_assoc]
        by_cases hc1 : c₁ = 0
        · have hc2 : c₂ ≠ 0 := fun h0 => hf0 (by rw [hfeq, hc1, h0]; ext x; simp)
          have he2 : W eP2 := by
            have hinv := hW.1.2.2 c₂⁻¹ f hfW
            dsimp only at hinv
            have heq_id : (fun x => c₂⁻¹ * f x) = eP2 := by
              ext x; rw [hfeq, hc1]; simp [← mul_assoc, inv_mul_cancel₀ hc2]
            rw [heq_id] at hinv
            exact hinv
          exact ⟨h_of_eP2 he2, he2⟩
        · have he1 : W eP1 := by
            have hcomb : W (witnessAct (uMat, 0) f + (fun x => (-ω2) * f x)) :=
              hW.1.2.1 _ _ huW (hW.1.2.2 (-ω2) f hfW)
            have hval : witnessAct (uMat, 0) f + (fun x => (-ω2) * f x) =
                fun x => ((1 - ω2) * c₁) * eP1 x := by
              ext x; rw [huf, hfeq]
              simp only [Pi.add_apply, sub_mul, one_mul, neg_mul, mul_add]
              have hc : -(ω2 * (c₂ * eP2 x)) = -(c₂ * ω2 * eP2 x) := by ac_rfl
              have hc' : -(ω2 * (c₁ * eP1 x)) = -(ω2 * c₁ * eP1 x) := by ac_rfl
              rw [hc, hc']
              calc c₁ * eP1 x + c₂ * ω2 * eP2 x + (-(ω2 * c₁ * eP1 x) + -(c₂ * ω2 * eP2 x))
                  = (c₁ * eP1 x + -(ω2 * c₁ * eP1 x)) + (c₂ * ω2 * eP2 x + -(c₂ * ω2 * eP2 x)) := by ac_rfl
                _ = c₁ * eP1 x - ω2 * c₁ * eP1 x := by rw [add_neg_cancel, add_zero, sub_eq_add_neg]
            rw [hval] at hcomb
            have hcoeff : (1 - ω2) * c₁ ≠ 0 :=
              mul_ne_zero (sub_ne_zero_of hω2_ne_1.symm) hc1
            have hinv := hW.1.2.2 ((1 - ω2) * c₁)⁻¹ _ hcomb
            dsimp only at hinv
            have heq_id : (fun x => ((1 - ω2) * c₁)⁻¹ * (((1 - ω2) * c₁) * eP1 x)) = eP1 := by
              ext x; rw [← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
            rw [heq_id] at hinv
            exact hinv
          exact ⟨he1, h_of_eP1 he1⟩
      intro g hg
      rcases hVp_span g hg.1 hg.2 with ⟨d₁, d₂, rfl⟩
      exact hW.1.2.1 _ _ (hW.1.2.2 d₁ eP1 hW_both.1) (hW.1.2.2 d₂ eP2 hW_both.2)
  -- Irreducibility of Vm under SL₂(𝔽₃) × {0}
  have hVm_irred : IsIrredOn (fun (c : K) f x => c * f x) witnessAct
      (fun g => IsSL2F3 g.1 ∧ g.2 = 0) (fun f => IsWitnessInd K f ∧ interM f = fun x => (-s) * f x) := by
    refine ⟨hVm_sub, ⟨eM1, heM1, fun h0 => ?_⟩, fun W hW hWsub => ?_⟩
    · have := congrFun h0 (g1, 0)
      rw [heM1_v.2.1] at this
      exact one_ne_zero this
    by_cases hW0 : ∀ f, W f → f = 0
    · exact Or.inl hW0
    · right
      have hex : ∃ f, W f ∧ f ≠ 0 :=
        Classical.byContradiction fun h => hW0 fun f hf =>
          Classical.byContradiction fun hf0 => h ⟨f, hf, hf0⟩
      rcases hex with ⟨f, hfW, hf0⟩
      rcases hVm_span f (hWsub f hfW).1 (hWsub f hfW).2 with ⟨c₁, c₂, hfeq⟩
      have hW_both : W eM1 ∧ W eM2 := by
        have h_of_eM1 : W eM1 → W eM2 := by
          intro h1
          have hw1 : W (witnessAct (wMat, 0) eM1) := hW.2 (wMat, 0) eM1 ⟨hw_sl, rfl⟩ h1
          rcases hVm_span _ (hWsub _ hw1).1 (hWsub _ hw1).2 with ⟨d₁, d₂, hd⟩
          have hd2 : d₂ ≠ 0 := by
            intro h0
            rw [h0] at hd
            have hv0 := congrFun hd (g0, 0)
            have hv1 := congrFun hd (g1, 0)
            rw [(act_w_vals heM1.1).1, heM1_v.2.1] at hv0
            rw [(act_w_vals heM1.1).2.1, heM1_v.1] at hv1
            simp only [Pi.add_apply, zero_mul, add_zero, heM1_v.1,
              heM1_v.2.1, mul_one] at hv0 hv1
            rw [← hv1] at hv0
            have : -(s * s) = 1 := by rw [← neg_mul]; exact hv0.symm
            rw [hs, neg_neg] at this
            have : (2 : K) = 0 := by
              rw [three_eq_add_one] at this
              exact add_right_cancel (this.trans (zero_add (1 : K)).symm)
            exact h2 this
          have hsubW : W (fun x => d₂ * eM2 x) := by
            have heq' : (fun x => d₂ * eM2 x) =
                witnessAct (wMat, 0) eM1 + (fun x => (-d₁) * eM1 x) := by
              ext x; rw [hd]; simp only [Pi.add_apply, neg_mul]
              rw [add_comm (d₁ * eM1 x), add_assoc, add_neg_cancel, add_zero]
            rw [heq']
            exact hW.1.2.1 _ _ hw1 (hW.1.2.2 (-d₁) eM1 h1)
          have hinv := hW.1.2.2 d₂⁻¹ _ hsubW
          dsimp only at hinv
          have heq_id : (fun x => d₂⁻¹ * (d₂ * eM2 x)) = eM2 := by
            ext x; rw [← mul_assoc, inv_mul_cancel₀ hd2, one_mul]
          rw [heq_id] at hinv
          exact hinv
        have h_of_eM2 : W eM2 → W eM1 := by
          intro h2W
          have hw2 : W (witnessAct (wMat, 0) eM2) := hW.2 (wMat, 0) eM2 ⟨hw_sl, rfl⟩ h2W
          rcases hVm_span _ (hWsub _ hw2).1 (hWsub _ hw2).2 with ⟨d₁, d₂, hd⟩
          have hd1 : d₁ ≠ 0 := by
            intro h0
            rw [h0] at hd
            have hv0 := congrFun hd (g0, 0)
            rw [(act_w_vals heM2.1).1, heM2_v.2.1] at hv0
            simp only [Pi.add_apply, zero_mul, zero_add, heM2_v.1,
              mul_zero] at hv0
            exact one_ne_zero hv0
          have hsubW : W (fun x => d₁ * eM1 x) := by
            have heq' : (fun x => d₁ * eM1 x) =
                witnessAct (wMat, 0) eM2 + (fun x => (-d₂) * eM2 x) := by
              ext x; rw [hd]; simp only [Pi.add_apply, neg_mul]
              rw [add_assoc, add_neg_cancel, add_zero]
            rw [heq']
            exact hW.1.2.1 _ _ hw2 (hW.1.2.2 (-d₂) eM2 h2W)
          have hinv := hW.1.2.2 d₁⁻¹ _ hsubW
          dsimp only at hinv
          have heq_id : (fun x => d₁⁻¹ * (d₁ * eM1 x)) = eM1 := by
            ext x; rw [← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
          rw [heq_id] at hinv
          exact hinv
        have huW : W (witnessAct (uMat, 0) f) := hW.2 (uMat, 0) f ⟨hu_sl, rfl⟩ hfW
        have huf : witnessAct (uMat, 0) f =
            (fun x => c₁ * eM1 x) + (fun x => (c₂ * ω) * eM2 x) := by
          ext x
          dsimp only [witnessAct]
          rw [hfeq]
          simp only [Pi.add_apply]
          have ha := congrFun hu_eM1 x
          have hb := congrFun hu_eM2 x
          dsimp only [witnessAct] at ha hb
          rw [ha, hb, ← mul_assoc]
        by_cases hc1 : c₁ = 0
        · have hc2 : c₂ ≠ 0 := fun h0 => hf0 (by rw [hfeq, hc1, h0]; ext x; simp)
          have he2 : W eM2 := by
            have hinv := hW.1.2.2 c₂⁻¹ f hfW
            dsimp only at hinv
            have heq_id : (fun x => c₂⁻¹ * f x) = eM2 := by
              ext x; rw [hfeq, hc1]; simp [← mul_assoc, inv_mul_cancel₀ hc2]
            rw [heq_id] at hinv
            exact hinv
          exact ⟨h_of_eM2 he2, he2⟩
        · have he1 : W eM1 := by
            have hcomb : W (witnessAct (uMat, 0) f + (fun x => (-ω) * f x)) :=
              hW.1.2.1 _ _ huW (hW.1.2.2 (-ω) f hfW)
            have hval : witnessAct (uMat, 0) f + (fun x => (-ω) * f x) =
                fun x => ((1 - ω) * c₁) * eM1 x := by
              ext x; rw [huf, hfeq]
              simp only [Pi.add_apply, sub_mul, one_mul, neg_mul, mul_add]
              have hc : -(ω * (c₂ * eM2 x)) = -(c₂ * ω * eM2 x) := by ac_rfl
              have hc' : -(ω * (c₁ * eM1 x)) = -(ω * c₁ * eM1 x) := by ac_rfl
              rw [hc, hc']
              calc c₁ * eM1 x + c₂ * ω * eM2 x + (-(ω * c₁ * eM1 x) + -(c₂ * ω * eM2 x))
                  = (c₁ * eM1 x + -(ω * c₁ * eM1 x)) + (c₂ * ω * eM2 x + -(c₂ * ω * eM2 x)) := by ac_rfl
                _ = c₁ * eM1 x - ω * c₁ * eM1 x := by rw [add_neg_cancel, add_zero, sub_eq_add_neg]
            rw [hval] at hcomb
            have hcoeff : (1 - ω) * c₁ ≠ 0 :=
              mul_ne_zero (sub_ne_zero_of hω_ne_1.symm) hc1
            have hinv := hW.1.2.2 ((1 - ω) * c₁)⁻¹ _ hcomb
            dsimp only at hinv
            have heq_id : (fun x => ((1 - ω) * c₁)⁻¹ * (((1 - ω) * c₁) * eM1 x)) = eM1 := by
              ext x; rw [← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
            rw [heq_id] at hinv
            exact hinv
          exact ⟨he1, h_of_eM1 he1⟩
      intro g hg
      rcases hVm_span g hg.1 hg.2 with ⟨d₁, d₂, rfl⟩
      exact hW.1.2.1 _ _ (hW.1.2.2 d₁ eM1 hW_both.1) (hW.1.2.2 d₂ eM2 hW_both.2)
  -- Non-isomorphism of Vp and Vm
  have hnoniso : ¬ ∃ Φ : (M2F3 × ℤ → K) → (M2F3 × ℤ → K),
      (∀ f₁ f₂, (IsWitnessInd K f₁ ∧ interM f₁ = fun x => s * f₁ x) →
        (IsWitnessInd K f₂ ∧ interM f₂ = fun x => s * f₂ x) → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
      (∀ c f, (IsWitnessInd K f ∧ interM f = fun x => s * f x) →
        Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
      (∀ f, (IsWitnessInd K f ∧ interM f = fun x => s * f x) →
        IsWitnessInd K (Φ f) ∧ interM (Φ f) = fun x => (-s) * Φ f x) ∧
      (∀ f, (IsWitnessInd K f ∧ interM f = fun x => s * f x) → Φ f = 0 → f = 0) ∧
      (∀ g f, IsSL2F3 g.1 → g.2 = 0 → (IsWitnessInd K f ∧ interM f = fun x => s * f x) →
        Φ (witnessAct g f) = witnessAct g (Φ f)) := by
    rintro ⟨Φ, _, hΦsmul, hΦVm, hΦinj, hΦint⟩
    have hΦeP2_Vm := hΦVm eP2 heP2
    rcases hVm_span (Φ eP2) hΦeP2_Vm.1 hΦeP2_Vm.2 with ⟨c₁, c₂, hΦeq⟩
    have huΦ : witnessAct (uMat, 0) (Φ eP2) = fun x => ω2 * Φ eP2 x := by
      rw [← hΦint (uMat, 0) eP2 hu_sl rfl heP2, hu_eP2, hΦsmul ω2 eP2 heP2]
    have huΦ' : witnessAct (uMat, 0) (Φ eP2) =
        (fun x => c₁ * eM1 x) + (fun x => (c₂ * ω) * eM2 x) := by
      ext x
      dsimp only [witnessAct]
      rw [hΦeq]
      simp only [Pi.add_apply]
      have ha := congrFun hu_eM1 x
      have hb := congrFun hu_eM2 x
      dsimp only [witnessAct] at ha hb
      rw [ha, hb, ← mul_assoc]
    have h0 := congrFun (huΦ.symm.trans huΦ') (g0, 0)
    rw [hΦeq] at h0
    simp only [Pi.add_apply, heM1_v.1, heM2_v.1,
      mul_zero, add_zero] at h0
    have hc1 : c₁ = 0 := by
      have : (ω2 - 1) * (c₁ * s) = 0 := by
        rw [sub_mul, one_mul, h0, sub_self]
      rcases mul_eq_zero_or this with h | h
      · exact absurd (eq_of_sub_eq_zero h) hω2_ne_1
      · exact (mul_eq_zero_or h).resolve_right hs0
    have h1 := congrFun (huΦ.symm.trans huΦ') (g1, 0)
    rw [hΦeq, hc1] at h1
    simp only [Pi.add_apply, zero_mul, zero_add, heM2_v.2.1, mul_one] at h1
    have hc2 : c₂ = 0 := by
      have : (ω2 - ω) * c₂ = 0 := by
        rw [sub_mul, h1, mul_comm c₂ ω, sub_self]
      rcases mul_eq_zero_or this with h | h
      · exact absurd (eq_of_sub_eq_zero h).symm hω_ne_ω2
      · exact h
    have hΦ0 : Φ eP2 = 0 := by rw [hΦeq, hc1, hc2]; ext x; simp
    have heP2_0 := hΦinj eP2 heP2 hΦ0
    have := congrFun heP2_0 (g1, 0)
    rw [heP2_v.2.1] at this
    exact one_ne_zero this
  -- Irreducibility of IsWitnessInd K under GL₂(𝔽₃) × ℤ
  have hG_irred : IsIrredOn (fun (c : K) f x => c * f x) witnessAct
      (fun g => IsGL2F3 g.1) (IsWitnessInd K) := by
    refine ⟨witnessInd_subrep K, ⟨eP1, heP1.1, fun h0 => ?_⟩, fun W hW hWsub => ?_⟩
    · have := congrFun h0 (g1, 0)
      rw [heP1_v.2.1] at this
      exact one_ne_zero this
    by_cases hW0 : ∀ f, W f → f = 0
    · exact Or.inl hW0
    · right
      have hex : ∃ f, W f ∧ f ≠ 0 :=
        Classical.byContradiction fun h => hW0 fun f hf =>
          Classical.byContradiction fun hf0 => h ⟨f, hf, hf0⟩
      rcases hex with ⟨f, hfW, hf0⟩
      have ht_eP1 : witnessAct (tMat, 0) eP1 = eM1 := by
        apply witnessInd_ext ((witnessInd_subrep K).2 (tMat, 0) eP1 ht_gl heP1.1) heM1.1
        all_goals
          rcases act_t_vals heP1.1 with ⟨a0, a1, a2, a3⟩
          rcases heP1_v with ⟨b0, b1, b2, b3⟩
          rcases heM1_v with ⟨c0, c1, c2, c3⟩
        · rw [a0, b0, c0, neg_neg]
        · rw [a1, b1, c1]
        · rw [a2, b3, c2]
        · rw [a3, b2, c3]
      have ht_eM1 : witnessAct (tMat, 0) eM1 = eP1 := by
        apply witnessInd_ext ((witnessInd_subrep K).2 (tMat, 0) eM1 ht_gl heM1.1) heP1.1
        all_goals
          rcases act_t_vals heM1.1 with ⟨a0, a1, a2, a3⟩
          rcases heM1_v with ⟨b0, b1, b2, b3⟩
          rcases heP1_v with ⟨c0, c1, c2, c3⟩
        · rw [a0, b0, c0]
        · rw [a1, b1, c1]
        · rw [a2, b3, c2]
        · rw [a3, b2, c3]
      have hW_of_Vp : ∀ g, W g → IsWitnessInd K g → interM g = (fun x => s * g x) → g ≠ 0 →
          ∀ h, IsWitnessInd K h → W h := by
        intro g hgW hgI hgM hg0
        have hW_sl : IsSubrep (fun (c : K) f x => c * f x) witnessAct
            (fun x => IsSL2F3 x.1 ∧ x.2 = 0)
            (fun x => W x ∧ IsWitnessInd K x ∧ interM x = fun y => s * x y) := by
          refine ⟨⟨⟨hW.1.1, hVp_sub.1.1⟩, fun x y hx hy => ⟨hW.1.2.1 _ _ hx.1 hy.1, hVp_sub.1.2.1 _ _ hx.2 hy.2⟩,
            fun a x hx => ⟨hW.1.2.2 a _ hx.1, hVp_sub.1.2.2 a _ hx.2⟩⟩,
            fun k x hk hx => ⟨hW.2 k x (by dsimp only [IsGL2F3]; rw [hk.1]; decide) hx.1, hVp_sub.2 k x hk hx.2⟩⟩
        have hVp_in_W : ∀ x, (IsWitnessInd K x ∧ interM x = fun y => s * x y) → W x := by
          rcases hVp_irred.2.2 _ hW_sl (fun x hx => hx.2) with h0 | hall
          · exact absurd (h0 g ⟨hgW, hgI, hgM⟩) hg0
          · exact fun x hx => (hall x hx).1
        have heM1_W : W eM1 := by
          rw [← ht_eP1]
          exact hW.2 (tMat, 0) eP1 ht_gl (hVp_in_W eP1 heP1)
        have hW_sl_m : IsSubrep (fun (c : K) f x => c * f x) witnessAct
            (fun x => IsSL2F3 x.1 ∧ x.2 = 0)
            (fun x => W x ∧ IsWitnessInd K x ∧ interM x = fun y => (-s) * x y) := by
          refine ⟨⟨⟨hW.1.1, hVm_sub.1.1⟩, fun x y hx hy => ⟨hW.1.2.1 _ _ hx.1 hy.1, hVm_sub.1.2.1 _ _ hx.2 hy.2⟩,
            fun a x hx => ⟨hW.1.2.2 a _ hx.1, hVm_sub.1.2.2 a _ hx.2⟩⟩,
            fun k x hk hx => ⟨hW.2 k x (by dsimp only [IsGL2F3]; rw [hk.1]; decide) hx.1, hVm_sub.2 k x hk hx.2⟩⟩
        have hVm_in_W : ∀ x, (IsWitnessInd K x ∧ interM x = fun y => (-s) * x y) → W x := by
          rcases hVm_irred.2.2 _ hW_sl_m (fun x hx => hx.2) with h0 | hall
          · have := h0 eM1 ⟨heM1_W, heM1⟩
            have h1 := congrFun this (g1, 0)
            rw [heM1_v.2.1] at h1
            exact absurd h1 one_ne_zero
          · exact fun x hx => (hall x hx).1
        intro h hh
        rcases hdecomp h hh with ⟨hp, hm, hhp, hhm, rfl, _⟩
        exact hW.1.2.1 _ _ (hVp_in_W hp hhp) (hVm_in_W hm hhm)
      have hW_of_Vm : ∀ g, W g → IsWitnessInd K g → interM g = (fun x => (-s) * g x) → g ≠ 0 →
          ∀ h, IsWitnessInd K h → W h := by
        intro g hgW hgI hgM hg0
        have hW_sl_m : IsSubrep (fun (c : K) f x => c * f x) witnessAct
            (fun x => IsSL2F3 x.1 ∧ x.2 = 0)
            (fun x => W x ∧ IsWitnessInd K x ∧ interM x = fun y => (-s) * x y) := by
          refine ⟨⟨⟨hW.1.1, hVm_sub.1.1⟩, fun x y hx hy => ⟨hW.1.2.1 _ _ hx.1 hy.1, hVm_sub.1.2.1 _ _ hx.2 hy.2⟩,
            fun a x hx => ⟨hW.1.2.2 a _ hx.1, hVm_sub.1.2.2 a _ hx.2⟩⟩,
            fun k x hk hx => ⟨hW.2 k x (by dsimp only [IsGL2F3]; rw [hk.1]; decide) hx.1, hVm_sub.2 k x hk hx.2⟩⟩
        have hVm_in_W : ∀ x, (IsWitnessInd K x ∧ interM x = fun y => (-s) * x y) → W x := by
          rcases hVm_irred.2.2 _ hW_sl_m (fun x hx => hx.2) with h0 | hall
          · exact absurd (h0 g ⟨hgW, hgI, hgM⟩) hg0
          · exact fun x hx => (hall x hx).1
        have heP1_W : W eP1 := by
          rw [← ht_eM1]
          exact hW.2 (tMat, 0) eM1 ht_gl (hVm_in_W eM1 heM1)
        exact hW_of_Vp eP1 heP1_W heP1.1 heP1.2 (fun h0 => by
          have := congrFun h0 (g1, 0)
          rw [heP1_v.2.1] at this
          exact one_ne_zero this)
      have hproj : ∀ g, W g → g ≠ 0 →
          (∃ c ≠ 0, W (fun x => c * eP2 x)) ∨ (∃ c ≠ 0, W (fun x => c * eM2 x)) ∨
          (witnessAct (uMat, 0) g = g) := by
        intro g hgW _hg0
        rcases hdecomp g (hWsub g hgW) with ⟨gp, gm, hgp, hgm, hgeq, _⟩
        rcases hVp_span gp hgp.1 hgp.2 with ⟨a1, a2, hgpeq⟩
        rcases hVm_span gm hgm.1 hgm.2 with ⟨b1, b2, hgmeq⟩
        have hug : witnessAct (uMat, 0) g =
            (fun x => a1 * eP1 x) + (fun x => (a2 * ω2) * eP2 x) +
            ((fun x => b1 * eM1 x) + (fun x => (b2 * ω) * eM2 x)) := by
          ext x; dsimp only [witnessAct]
          rw [hgeq, hgpeq, hgmeq]; simp only [Pi.add_apply]
          have h1 := congrFun hu_eP1 x; have h2' := congrFun hu_eP2 x
          have h3' := congrFun hu_eM1 x; have h4 := congrFun hu_eM2 x
          dsimp only [witnessAct] at h1 h2' h3' h4
          rw [h1, h2', h3', h4]
          congr 1
          · congr 1; ac_rfl
          · congr 1; ac_rfl
        have hu2g : witnessAct (uMat, 0) (witnessAct (uMat, 0) g) =
            (fun x => a1 * eP1 x) + (fun x => (a2 * ω) * eP2 x) +
            ((fun x => b1 * eM1 x) + (fun x => (b2 * ω2) * eM2 x)) := by
          rw [hug]; ext x; dsimp only [witnessAct]; simp only [Pi.add_apply]
          have h1 := congrFun hu_eP1 x; have h2' := congrFun hu_eP2 x
          have h3' := congrFun hu_eM1 x; have h4 := congrFun hu_eM2 x
          dsimp only [witnessAct] at h1 h2' h3' h4
          rw [h1, h2', h3', h4,
            show a2 * ω2 * (ω2 * eP2 x) = a2 * (ω2 * ω2) * eP2 x by ac_rfl,
            show b2 * ω * (ω * eM2 x) = b2 * (ω * ω) * eM2 x by ac_rfl,
            hω2_sq, hω_sq]
        have hW_u : W (witnessAct (uMat, 0) g) := hW.2 (uMat, 0) g hu_gl hgW
        have hW_u2 : W (witnessAct (uMat, 0) (witnessAct (uMat, 0) g)) :=
          hW.2 (uMat, 0) _ hu_gl hW_u
        by_cases ha2 : a2 ≠ 0
        · left
          let comb := witnessAct (uMat, 0) (witnessAct (uMat, 0) g) +
            (fun x => (-(1 + ω)) * witnessAct (uMat, 0) g x) +
            (fun x => ω * g x)
          have hcombW : W comb :=
            hW.1.2.1 _ _ (hW.1.2.1 _ _ hW_u2 (hW.1.2.2 (-(1 + ω)) _ hW_u))
              (hW.1.2.2 ω _ hgW)
          have hcomb_eq : comb = fun x => (a2 * ((ω2 - 1) * (ω2 - ω))) * eP2 x := by
            ext x
            dsimp only [comb]
            rw [hu2g, hug, hgeq, hgpeq, hgmeq]
            simp only [Pi.add_apply]
            have h1 : ∀ y : K, y + -(1 + ω) * y + ω * y = 0 := fun y => by
              rw [neg_add, add_mul, neg_one_mul, neg_mul]
              calc y + (-y + -(ω * y)) + ω * y = (y + -y) + (ω * y + -(ω * y)) := by ac_rfl
                _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
            have h3' : b2 * ω2 * eM2 x + -(1 + ω) * (b2 * ω * eM2 x) + ω * (b2 * eM2 x) = 0 := by
              have : ω2 + -(1 + ω) * ω + ω = 0 := by
                rw [neg_mul, add_mul, one_mul, hω_sq, neg_add]
                calc ω2 + (-ω + -ω2) + ω = (ω2 + -ω2) + (ω + -ω) := by ac_rfl
                  _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
              calc b2 * ω2 * eM2 x + -(1 + ω) * (b2 * ω * eM2 x) + ω * (b2 * eM2 x)
                  = (ω2 + -(1 + ω) * ω + ω) * (b2 * eM2 x) := by
                      simp only [add_mul]; congr 1; congr 1 <;> ac_rfl
                _ = 0 := by rw [this, zero_mul]
            have h4 : a2 * ω * eP2 x + -(1 + ω) * (a2 * ω2 * eP2 x) + ω * (a2 * eP2 x) =
                a2 * ((ω2 - 1) * (ω2 - ω)) * eP2 x := by
              have : ω + -(1 + ω) * ω2 + ω = (ω2 - 1) * (ω2 - ω) := by
                rw [sub_mul, mul_sub, one_mul, hω2_sq, neg_mul, add_mul, one_mul,
                  neg_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
                  mul_comm ω ω2]
                ac_rfl
              calc a2 * ω * eP2 x + -(1 + ω) * (a2 * ω2 * eP2 x) + ω * (a2 * eP2 x)
                  = (ω + -(1 + ω) * ω2 + ω) * (a2 * eP2 x) := by
                      simp only [add_mul]; congr 1; congr 1 <;> ac_rfl
                _ = a2 * ((ω2 - 1) * (ω2 - ω)) * eP2 x := by rw [this]; ac_rfl
            calc (a1 * eP1 x + a2 * ω * eP2 x + (b1 * eM1 x + b2 * ω2 * eM2 x)) +
                  -(1 + ω) * (a1 * eP1 x + a2 * ω2 * eP2 x + (b1 * eM1 x + b2 * ω * eM2 x)) +
                  ω * (a1 * eP1 x + a2 * eP2 x + (b1 * eM1 x + b2 * eM2 x))
                = (a1 * eP1 x + -(1 + ω) * (a1 * eP1 x) + ω * (a1 * eP1 x)) +
                  (b1 * eM1 x + -(1 + ω) * (b1 * eM1 x) + ω * (b1 * eM1 x)) +
                  (b2 * ω2 * eM2 x + -(1 + ω) * (b2 * ω * eM2 x) + ω * (b2 * eM2 x)) +
                  (a2 * ω * eP2 x + -(1 + ω) * (a2 * ω2 * eP2 x) + ω * (a2 * eP2 x)) := by
                    simp only [mul_add]; ac_rfl
              _ = a2 * ((ω2 - 1) * (ω2 - ω)) * eP2 x := by
                  rw [h1, h1, h3', h4, zero_add, zero_add, zero_add]
          rw [hcomb_eq] at hcombW
          exact ⟨a2 * ((ω2 - 1) * (ω2 - ω)),
            mul_ne_zero ha2 (mul_ne_zero (sub_ne_zero_of hω2_ne_1) (sub_ne_zero_of hω_ne_ω2.symm)),
            hcombW⟩
        · have ha2' : a2 = 0 := Classical.not_not.mp ha2
          by_cases hb2 : b2 ≠ 0
          · right; left
            let comb := witnessAct (uMat, 0) (witnessAct (uMat, 0) g) +
              (fun x => (-(1 + ω2)) * witnessAct (uMat, 0) g x) +
              (fun x => ω2 * g x)
            have hcombW : W comb :=
              hW.1.2.1 _ _ (hW.1.2.1 _ _ hW_u2 (hW.1.2.2 (-(1 + ω2)) _ hW_u))
                (hW.1.2.2 ω2 _ hgW)
            have hcomb_eq : comb = fun x => (b2 * ((ω - 1) * (ω - ω2))) * eM2 x := by
              ext x
              dsimp only [comb]
              rw [hu2g, hug, hgeq, hgpeq, hgmeq, ha2']
              simp only [Pi.add_apply, zero_mul, add_zero]
              have h1 : ∀ y : K, y + -(1 + ω2) * y + ω2 * y = 0 := fun y => by
                rw [neg_add, add_mul, neg_one_mul, neg_mul]
                calc y + (-y + -(ω2 * y)) + ω2 * y = (y + -y) + (ω2 * y + -(ω2 * y)) := by ac_rfl
                  _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
              have h4 : b2 * ω2 * eM2 x + -(1 + ω2) * (b2 * ω * eM2 x) + ω2 * (b2 * eM2 x) =
                  b2 * ((ω - 1) * (ω - ω2)) * eM2 x := by
                have : ω2 + -(1 + ω2) * ω + ω2 = (ω - 1) * (ω - ω2) := by
                  rw [sub_mul, mul_sub, one_mul, hω_sq, neg_mul, add_mul, one_mul,
                    neg_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
                    mul_comm ω2 ω]
                  ac_rfl
                calc b2 * ω2 * eM2 x + -(1 + ω2) * (b2 * ω * eM2 x) + ω2 * (b2 * eM2 x)
                    = (ω2 + -(1 + ω2) * ω + ω2) * (b2 * eM2 x) := by
                        simp only [add_mul]; congr 1; congr 1 <;> ac_rfl
                  _ = b2 * ((ω - 1) * (ω - ω2)) * eM2 x := by rw [this]; ac_rfl
              calc (a1 * eP1 x + (b1 * eM1 x + b2 * ω2 * eM2 x)) +
                    -(1 + ω2) * (a1 * eP1 x + (b1 * eM1 x + b2 * ω * eM2 x)) +
                    ω2 * (a1 * eP1 x + (b1 * eM1 x + b2 * eM2 x))
                  = (a1 * eP1 x + -(1 + ω2) * (a1 * eP1 x) + ω2 * (a1 * eP1 x)) +
                    (b1 * eM1 x + -(1 + ω2) * (b1 * eM1 x) + ω2 * (b1 * eM1 x)) +
                    (b2 * ω2 * eM2 x + -(1 + ω2) * (b2 * ω * eM2 x) + ω2 * (b2 * eM2 x)) := by
                      simp only [mul_add]; ac_rfl
                _ = b2 * ((ω - 1) * (ω - ω2)) * eM2 x := by rw [h1, h1, h4, zero_add, zero_add]
            rw [hcomb_eq] at hcombW
            exact ⟨b2 * ((ω - 1) * (ω - ω2)),
              mul_ne_zero hb2 (mul_ne_zero (sub_ne_zero_of hω_ne_1) (sub_ne_zero_of hω_ne_ω2)),
              hcombW⟩
          · have hb2' : b2 = 0 := Classical.not_not.mp hb2
            right; right
            rw [hug, hgeq, hgpeq, hgmeq, ha2', hb2']
            ext x; simp
      have hfinish : ∀ g, W g → g ≠ 0 →
          (∃ c ≠ 0, W (fun x => c * eP2 x)) ∨ (∃ c ≠ 0, W (fun x => c * eM2 x)) →
          ∀ h, IsWitnessInd K h → W h := by
        rintro _ _ _ (⟨c, hc, hWce⟩ | ⟨c, hc, hWce⟩)
        · have heP2W : W eP2 := by
            have hinv := hW.1.2.2 c⁻¹ _ hWce
            dsimp only at hinv
            have heq_id : (fun x => c⁻¹ * (c * eP2 x)) = eP2 := by
              ext x; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            rw [heq_id] at hinv; exact hinv
          exact hW_of_Vp eP2 heP2W heP2.1 heP2.2 (fun h0 => by
            have := congrFun h0 (g1, 0); rw [heP2_v.2.1] at this
            exact one_ne_zero this)
        · have heM2W : W eM2 := by
            have hinv := hW.1.2.2 c⁻¹ _ hWce
            dsimp only at hinv
            have heq_id : (fun x => c⁻¹ * (c * eM2 x)) = eM2 := by
              ext x; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            rw [heq_id] at hinv; exact hinv
          exact hW_of_Vm eM2 heM2W heM2.1 heM2.2 (fun h0 => by
            have := congrFun h0 (g1, 0); rw [heM2_v.2.1] at this
            exact one_ne_zero this)
      rcases hproj f hfW hf0 with h | h | huf
      · exact hfinish f hfW hf0 (Or.inl h)
      · exact hfinish f hfW hf0 (Or.inr h)
      · have hwfW : W (witnessAct (wMat, 0) f) := hW.2 (wMat, 0) f hw_gl hfW
        have hwf0 : witnessAct (wMat, 0) f ≠ 0 := by
          intro h0
          apply hf0
          rw [witnessInd_zero_iff (hWsub f hfW)]
          have h1 := congrFun h0 (g0, 0); rw [(act_w_vals (hWsub f hfW)).1] at h1
          have h2' := congrFun h0 (g1, 0); rw [(act_w_vals (hWsub f hfW)).2.1] at h2'
          have h3' := congrFun h0 (g2, 0); rw [(act_w_vals (hWsub f hfW)).2.2.1] at h3'
          have h4 := congrFun h0 (g3, 0); rw [(act_w_vals (hWsub f hfW)).2.2.2] at h4
          exact ⟨neg_eq_zero_of h2', h1, neg_eq_zero_of h4, h3'⟩
        rcases hproj _ hwfW hwf0 with h | h | huwf
        · exact hfinish _ hwfW hwf0 (Or.inl h)
        · exact hfinish _ hwfW hwf0 (Or.inr h)
        · exfalso
          have hf12 : f (g2, 0) = f (g1, 0) := by
            have := congrFun huf (g1, 0); rw [(act_u_vals (hWsub f hfW)).2.1] at this; exact this
          have hf23 : f (g3, 0) = f (g2, 0) := by
            have := congrFun huf (g2, 0); rw [(act_u_vals (hWsub f hfW)).2.2.1] at this; exact this
          have hwf12 : witnessAct (wMat, 0) f (g2, 0) = witnessAct (wMat, 0) f (g1, 0) := by
            have := congrFun huwf (g1, 0)
            rw [(act_u_vals (hWsub _ hwfW)).2.1] at this; exact this
          have hwf23 : witnessAct (wMat, 0) f (g3, 0) = witnessAct (wMat, 0) f (g2, 0) := by
            have := congrFun huwf (g2, 0)
            rw [(act_u_vals (hWsub _ hwfW)).2.2.1] at this; exact this
          rw [(act_w_vals (hWsub f hfW)).2.2.1, (act_w_vals (hWsub f hfW)).2.1] at hwf12
          rw [(act_w_vals (hWsub f hfW)).2.2.2, (act_w_vals (hWsub f hfW)).2.2.1] at hwf23
          rw [hf23] at hwf23
          have hf2_0 : f (g2, 0) = 0 := by
            have : 2 * f (g2, 0) = 0 := by
              rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm, add_mul, one_mul]
              exact add_eq_zero_of_eq_neg hwf23.symm
            exact (mul_eq_zero_or this).resolve_left h2
          have hf1_0 : f (g1, 0) = 0 := by rw [← hf12, hf2_0]
          have hf3_0 : f (g3, 0) = 0 := by rw [hf23, hf2_0]
          have hf0_0 : f (g0, 0) = 0 := by
            rw [hf3_0] at hwf12; exact neg_eq_zero_of hwf12.symm
          exact hf0 ((witnessInd_zero_iff (hWsub f hfW)).2 ⟨hf0_0, hf1_0, hf2_0, hf3_0⟩)
  exact ⟨hG_irred, hVp_irred, hVm_irred, fun _ h => h.1, fun _ h => h.1, hdecomp, hnoniso⟩

end OMA_mo_294202_Proof

theorem OMA.solution : type_of% @OMA.S_mo_294202.main :=
  ⟨@OMA_mo_294202_Proof.part1a,
   @OMA_mo_294202_Proof.part1b,
   @OMA_mo_294202_Proof.part1c,
   @OMA_mo_294202_Proof.part2a,
   @OMA_mo_294202_Proof.part2b,
   @OMA_mo_294202_Proof.part2c,
   OMA_mo_294202_Proof.part3a,
   fun {_K} _ hchar0 {_s} hs =>
    let core := OMA_mo_294202_Proof.part3b_core hchar0 hs
    ⟨OMA_mo_294202_Proof.zpow2_nonunitary hchar0, core.1, _, _,
      core.2.1, core.2.2.1, core.2.2.2.1, core.2.2.2.2.1, core.2.2.2.2.2.1, core.2.2.2.2.2.2⟩⟩
