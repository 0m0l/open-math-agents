import OMAStatements.S_arxiv_1908_03801

-- Reduction R1 of arxiv-1908.03801: Word measures and automorphism orbits in free groups
-- (Hanany-Meiri-Puder Conjecture 1.2 / Shalev Conjecture 4.2).
-- Unconditionally proves:
--   1. gcd_exponent_eq: for all r >= 1, equal word measures on all finite groups force equal
--      abelianization exponent-vector gcds (by evaluating in finite cyclic groups ZMod k).
--   2. case_rank_one: complete resolution of the conjecture in rank r = 1.
--   3. eq_one_of_word_measure_eq: assuming residual finiteness of free groups (H1), a word
--      with the same word measures as the trivial word must be trivial.
-- Splits the remaining r >= 2 case into:
--   H1: residual finiteness of finitely generated free groups (Levi 1933 / Hall 1949),
--   H2: the open core for r >= 2 and nontrivial words with equal abelianization exponent-vector gcd.
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_1908_03801_R1

private lemma toAdd_lift_ofAdd {r : ℕ} {A : Type*} [AddCommGroup A]
    (x : Fin r → A) (w : FreeGroup (Fin r)) :
    Multiplicative.toAdd (FreeGroup.lift (fun j : Fin r => Multiplicative.ofAdd (x j)) w) =
      ∑ i : Fin r,
        Multiplicative.toAdd
          (FreeGroup.lift
            (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) w) •
          x i := by
  induction w with
  | C1 =>
    simp
  | of a =>
    simp only [FreeGroup.lift_apply_of, toAdd_ofAdd]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      have hne : a ≠ i := Ne.symm hia
      simp [hne]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  | inv_of a _ =>
    simp only [map_inv, FreeGroup.lift_apply_of, toAdd_inv, toAdd_ofAdd]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      have hne : a ≠ i := Ne.symm hia
      simp [hne]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  | mul u v hu hv =>
    simp only [map_mul, toAdd_mul, hu, hv, add_zsmul, Finset.sum_add_distrib]

private lemma exists_linear_comb_eq_finset_gcd {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) :
    ∃ c : α → ℤ, ∑ i ∈ s, c i * f i = ((s.gcd (fun i => (f i).natAbs) : ℕ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert a s has ih =>
    rcases ih with ⟨c₀, hc₀⟩
    let g₀ : ℕ := s.gcd (fun i => (f i).natAbs)
    let u : ℤ := Int.gcdA (f a) (g₀ : ℤ)
    let v : ℤ := Int.gcdB (f a) (g₀ : ℤ)
    refine ⟨fun i => if i = a then u else v * c₀ i, ?_⟩
    rw [Finset.sum_insert has]
    dsimp only
    rw [if_pos rfl]
    have hsum :
        ∑ i ∈ s, (if i = a then u else v * c₀ i) * f i = v * ∑ i ∈ s, c₀ i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => has (h ▸ hi)
      rw [if_neg hia, mul_assoc]
    rw [hsum, hc₀]
    have hbez : (Int.gcd (f a) (g₀ : ℤ) : ℤ) = f a * u + (g₀ : ℤ) * v :=
      Int.gcd_eq_gcd_ab (f a) (g₀ : ℤ)
    have hgcd_eq : Int.gcd (f a) (g₀ : ℤ) = Nat.gcd (f a).natAbs g₀ := by
      simp [Int.gcd]
    rw [Finset.gcd_insert]
    change u * f a + v * (g₀ : ℤ) = ((Nat.gcd (f a).natAbs g₀ : ℕ) : ℤ)
    rw [← hgcd_eq]
    linarith

private lemma card_ker_linear_zmod {r : ℕ} (hr : 1 ≤ r) {k : ℕ} [NeZero k] (f : Fin r → ℤ) :
    Nat.card {y : Fin r → ZMod k // ∑ i : Fin r, f i • y i = 0} =
      k ^ (r - 1) * Nat.gcd (Finset.univ.gcd (fun i : Fin r => (f i).natAbs)) k := by
  let d : ℕ := Finset.univ.gcd (fun i : Fin r => (f i).natAbs)
  let φ : (Fin r → ZMod k) →+ ZMod k :=
    { toFun := fun y => ∑ i : Fin r, f i • y i
      map_zero' := by simp
      map_add' := fun y₁ y₂ => by simp [smul_add, Finset.sum_add_distrib] }
  have hrange : φ.range = AddSubgroup.zmultiples (d : ZMod k) := by
    apply le_antisymm
    · rintro z ⟨y, rfl⟩
      change (∑ i : Fin r, f i • y i) ∈ AddSubgroup.zmultiples (d : ZMod k)
      refine AddSubgroup.sum_mem (AddSubgroup.zmultiples (d : ZMod k)) fun i _ => ?_
      have hdvd_nat : d ∣ (f i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      have hdvd : (d : ℤ) ∣ f i := Int.natCast_dvd.mpr hdvd_nat
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q * ((y i).val : ℤ), ?_⟩
      change (q * ((y i).val : ℤ)) • (d : ZMod k) = f i • y i
      rw [zsmul_eq_mul, zsmul_eq_mul, hq]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · rw [AddSubgroup.zmultiples_le]
      rcases exists_linear_comb_eq_finset_gcd (Finset.univ : Finset (Fin r)) f with ⟨c, hc⟩
      refine ⟨fun i => (c i : ZMod k), ?_⟩
      change ∑ i : Fin r, f i • (c i : ZMod k) = (d : ZMod k)
      have hcast : ∀ i : Fin r, f i • (c i : ZMod k) = ((c i * f i : ℤ) : ZMod k) := by
        intro i
        rw [zsmul_eq_mul, Int.cast_mul, mul_comm]
      simp_rw [hcast]
      rw [← Int.cast_sum, hc, Int.cast_natCast]
  have hcard_range : Nat.card φ.range = k / Nat.gcd d k := by
    rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe d (NeZero.ne k), Nat.gcd_comm]
  have hlagrange : Nat.card φ.ker * Nat.card φ.range = Nat.card (Fin r → ZMod k) := by
    have h1 : Nat.card φ.ker * φ.ker.index = Nat.card (Fin r → ZMod k) :=
      φ.ker.card_mul_index
    have h2 : φ.ker.index = Nat.card φ.range := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    rw [← h2]
    exact h1
  have hcard_dom : Nat.card (Fin r → ZMod k) = k ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hker_eq : Nat.card {y : Fin r → ZMod k // ∑ i : Fin r, f i • y i = 0} = Nat.card φ.ker :=
    rfl
  rw [hker_eq]
  have hpos_k : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hdiv_pos : 0 < k / Nat.gcd d k :=
    Nat.div_pos (Nat.le_of_dvd hpos_k (Nat.gcd_dvd_right d k)) (Nat.gcd_pos_of_pos_right d hpos_k)
  have hmul_div : Nat.gcd d k * (k / Nat.gcd d k) = k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)
  have hpow : k ^ r = k ^ (r - 1) * k := by
    conv_lhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ]
  have hprod :
      Nat.card φ.ker * (k / Nat.gcd d k) = (k ^ (r - 1) * Nat.gcd d k) * (k / Nat.gcd d k) := by
    calc Nat.card φ.ker * (k / Nat.gcd d k)
        = Nat.card φ.ker * Nat.card φ.range := by rw [hcard_range]
      _ = k ^ r := by rw [hlagrange, hcard_dom]
      _ = k ^ (r - 1) * k := hpow
      _ = k ^ (r - 1) * (Nat.gcd d k * (k / Nat.gcd d k)) := by rw [hmul_div]
      _ = (k ^ (r - 1) * Nat.gcd d k) * (k / Nat.gcd d k) := by rw [mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hdiv_pos hprod

private lemma card_word_fiber_zmod {r : ℕ} (hr : 1 ≤ r) {k : ℕ} [NeZero k]
    (w : FreeGroup (Fin r)) :
    Nat.card {x : Fin r → Multiplicative (ZMod k) // FreeGroup.lift x w = 1} =
      k ^ (r - 1) *
        Nat.gcd
          (Finset.univ.gcd (fun i : Fin r =>
            (Multiplicative.toAdd
              (FreeGroup.lift
                (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
                w)).natAbs)) k := by
  let e : {x : Fin r → Multiplicative (ZMod k) // FreeGroup.lift x w = 1} ≃
      {y : Fin r → ZMod k //
        ∑ i : Fin r,
          Multiplicative.toAdd
            (FreeGroup.lift
              (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) w) •
            y i = 0} :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨fun j => Multiplicative.toAdd (x j), by
          have h := toAdd_lift_ofAdd (fun j => Multiplicative.toAdd (x j)) w
          have hlift : (fun j : Fin r => Multiplicative.ofAdd (Multiplicative.toAdd (x j))) = x :=
            funext fun j => ofAdd_toAdd (x j)
          rw [hlift, hx, toAdd_one] at h
          exact h.symm⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨fun j => Multiplicative.ofAdd (y j), by
          apply Multiplicative.toAdd.injective
          rw [toAdd_lift_ofAdd, hy, toAdd_one]⟩
      left_inv := fun ⟨x, _⟩ => by
        ext j
        exact ofAdd_toAdd (x j)
      right_inv := fun ⟨y, _⟩ => by
        ext j
        exact toAdd_ofAdd (y j) }
  rw [Nat.card_congr e]
  exact card_ker_linear_zmod hr (fun i : Fin r =>
    Multiplicative.toAdd
      (FreeGroup.lift
        (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) w))

private lemma eq_of_forall_gcd_eq {d₁ d₂ : ℕ} (h : ∀ k : ℕ, 1 ≤ k → Nat.gcd d₁ k = Nat.gcd d₂ k) :
    d₁ = d₂ := by
  by_cases h1 : d₁ = 0
  · subst h1
    have hk := h (d₂ + 1) (by omega)
    rw [Nat.gcd_zero_left] at hk
    have hdvd : d₂ + 1 ∣ d₂ := hk ▸ Nat.gcd_dvd_left d₂ (d₂ + 1)
    rcases Nat.eq_zero_or_pos d₂ with rfl | hpos
    · rfl
    · have hle : d₂ + 1 ≤ d₂ := Nat.le_of_dvd hpos hdvd
      omega
  · by_cases h2 : d₂ = 0
    · subst h2
      have hk := h (d₁ + 1) (by omega)
      rw [Nat.gcd_zero_left] at hk
      have hdvd : d₁ + 1 ∣ d₁ := hk.symm ▸ Nat.gcd_dvd_left d₁ (d₁ + 1)
      have hle : d₁ + 1 ≤ d₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero h1) hdvd
      omega
    · have hd1 : d₁ ∣ d₂ := by
        have hk := h d₁ (Nat.pos_of_ne_zero h1)
        rw [Nat.gcd_self] at hk
        exact hk ▸ Nat.gcd_dvd_left d₂ d₁
      have hd2 : d₂ ∣ d₁ := by
        have hk := h d₂ (Nat.pos_of_ne_zero h2)
        rw [Nat.gcd_self] at hk
        exact hk.symm ▸ Nat.gcd_dvd_left d₁ d₂
      exact Nat.dvd_antisymm hd1 hd2

/-- Equal word measures on all finite groups imply equal abelianization exponent-vector gcds. -/
theorem gcd_exponent_eq (r : ℕ) (hr : 1 ≤ r) (w₁ w₂ : FreeGroup (Fin r))
    (hmeas : ∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) :
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₁)).natAbs) =
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₂)).natAbs) := by
  apply eq_of_forall_gcd_eq
  intro k hk
  have : NeZero k := ⟨by omega⟩
  have hm := hmeas (Multiplicative (ZMod k)) 1
  rw [card_word_fiber_zmod hr w₁, card_word_fiber_zmod hr w₂] at hm
  have hpow_pos : 0 < k ^ (r - 1) := pow_pos (by omega) (r - 1)
  exact Nat.eq_of_mul_eq_mul_left hpow_pos hm

private lemma rank_one_eq_zpow (w : FreeGroup (Fin 1)) :
    w = FreeGroup.of (0 : Fin 1) ^
      Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin 1 => Multiplicative.ofAdd (if j = (0 : Fin 1) then (1 : ℤ) else 0)) w) := by
  induction w with
  | C1 =>
    simp
  | of a =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp
  | inv_of a _ =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp
  | mul u v hu hv =>
    simp only [map_mul, toAdd_mul, zpow_add]
    conv_lhs => rw [hu, hv]

/-- Complete unconditional resolution of the conjecture in rank 1. -/
theorem case_rank_one (w₁ w₂ : FreeGroup (Fin 1))
    (hmeas : ∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin 1 → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin 1 → G // FreeGroup.lift x w₂ = g}) :
    ∃ φ : FreeGroup (Fin 1) ≃* FreeGroup (Fin 1), φ w₁ = w₂ := by
  have hgcd := gcd_exponent_eq 1 le_rfl w₁ w₂ hmeas
  let m₁ : ℤ :=
    Multiplicative.toAdd
      (FreeGroup.lift
        (fun j : Fin 1 => Multiplicative.ofAdd (if j = (0 : Fin 1) then (1 : ℤ) else 0)) w₁)
  let m₂ : ℤ :=
    Multiplicative.toAdd
      (FreeGroup.lift
        (fun j : Fin 1 => Multiplicative.ofAdd (if j = (0 : Fin 1) then (1 : ℤ) else 0)) w₂)
  have hnat : m₁.natAbs = m₂.natAbs := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i
      simp [Subsingleton.elim i 0]
    simpa only [huniv, Finset.gcd_singleton, normalize_eq] using hgcd
  have hw₁ : w₁ = FreeGroup.of (0 : Fin 1) ^ m₁ := rank_one_eq_zpow w₁
  have hw₂ : w₂ = FreeGroup.of (0 : Fin 1) ^ m₂ := rank_one_eq_zpow w₂
  rcases Int.natAbs_eq_natAbs_iff.mp hnat with hEq | hNeg
  · refine ⟨MulEquiv.refl _, ?_⟩
    rw [MulEquiv.refl_apply, hw₁, hw₂, hEq]
  · let invHom : FreeGroup (Fin 1) →* FreeGroup (Fin 1) :=
      FreeGroup.lift (fun _ : Fin 1 => (FreeGroup.of (0 : Fin 1))⁻¹)
    have hinv_inv : ∀ x : FreeGroup (Fin 1), invHom (invHom x) = x := by
      have hcomp : invHom.comp invHom = MonoidHom.id (FreeGroup (Fin 1)) := by
        apply FreeGroup.ext_hom
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [invHom]
      intro x
      exact DFunLike.congr_fun hcomp x
    let φ : FreeGroup (Fin 1) ≃* FreeGroup (Fin 1) :=
      { toFun := invHom
        invFun := invHom
        left_inv := hinv_inv
        right_inv := hinv_inv
        map_mul' := invHom.map_mul }
    refine ⟨φ, ?_⟩
    rw [hw₁, hw₂]
    change invHom (FreeGroup.of (0 : Fin 1) ^ m₁) = FreeGroup.of (0 : Fin 1) ^ m₂
    rw [map_zpow]
    simp only [invHom, FreeGroup.lift_apply_of, inv_zpow, ← zpow_neg, hNeg, neg_neg]

/-- Residual finiteness of finitely generated free groups (Levi 1933 / Hall 1949). -/
def H1 : Prop :=
  ∀ (r : ℕ) (w : FreeGroup (Fin r)), w ≠ 1 →
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : Fin r → G),
      FreeGroup.lift x w ≠ 1

/-- Under residual finiteness, any word with the same word measures as 1 must equal 1. -/
theorem eq_one_of_word_measure_eq (hRF : H1) {r : ℕ} (w₁ w₂ : FreeGroup (Fin r))
    (hmeas : ∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g})
    (hw₁ : w₁ = 1) : w₂ = 1 := by
  by_contra hw₂
  rcases hRF r w₂ hw₂ with ⟨G, hG, hFin, x₀, hx₀⟩
  let : Group G := hG
  let : Finite G := hFin
  let : Fintype G := Fintype.ofFinite G
  classical
  have hm := hmeas G 1
  rw [hw₁] at hm
  have hlhs : Nat.card {x : Fin r → G // FreeGroup.lift x 1 = 1} = Fintype.card (Fin r → G) := by
    have e : {x : Fin r → G // FreeGroup.lift x (1 : FreeGroup (Fin r)) = 1} ≃ (Fin r → G) :=
      Equiv.subtypeUnivEquiv (fun x => map_one (FreeGroup.lift x))
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hrhs :
      Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = 1} =
        (Finset.univ.filter (fun x : Fin r → G => FreeGroup.lift x w₂ = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hlt :
      (Finset.univ.filter (fun x : Fin r → G => FreeGroup.lift x w₂ = 1)).card <
        (Finset.univ : Finset (Fin r → G)).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
    simp [hx₀]
  rw [hlhs, hrhs] at hm
  rw [Finset.card_univ] at hlt
  omega

/-- Open core of Hanany-Meiri-Puder Conjecture 1.2 for rank at least 2 and nontrivial words
sharing the same abelianization exponent-vector gcd. -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
    w₁ ≠ 1 → w₂ ≠ 1 →
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₁)).natAbs) =
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₂)).natAbs) →
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_03801.main := by
  intro h1 h2 r hr w₁ w₂ hmeas
  by_cases hr1 : r = 1
  · subst hr1
    exact case_rank_one w₁ w₂ hmeas
  · have hr2 : 2 ≤ r := by omega
    by_cases hw₁ : w₁ = 1
    · have hw₂ : w₂ = 1 := eq_one_of_word_measure_eq h1 w₁ w₂ hmeas hw₁
      exact ⟨MulEquiv.refl _, hw₁.trans hw₂.symm⟩
    · by_cases hw₂ : w₂ = 1
      · have hw₁' : w₁ = 1 :=
          eq_one_of_word_measure_eq h1 w₂ w₁ (fun G _ _ g => (hmeas G g).symm) hw₂
        exact ⟨MulEquiv.refl _, hw₁'.trans hw₂.symm⟩
      · exact h2 r hr2 w₁ w₂ hw₁ hw₂ (gcd_exponent_eq r hr w₁ w₂ hmeas) hmeas

end OMA.R_arxiv_1908_03801_R1
