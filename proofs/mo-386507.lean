import OMAStatements.S_mo_386507

namespace MO386507

open OMA.S_mo_386507

/-! ### Section 1: Amenability transfer and non-amenability of `FreeGroup Bool` -/

def IsLeftAmenableGroup (Γ : Type) [Group Γ] : Prop :=
  ∃ ν : (Γ → ℝ) → ℝ, IsMean ν ∧
    ∀ (g : Γ) (f : Γ → ℝ), IsBounded f → ν (fun x => f (g * x)) = ν f

lemma isBounded_comp {A B : Type} (φ : A → B) {f : B → ℝ} (hf : IsBounded f) :
    IsBounded (fun a => f (φ a)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun a => hC (φ a)⟩

lemma isMean_comap {A B : Type} (φ : A → B) {μ : (A → ℝ) → ℝ} (hμ : IsMean μ) :
    IsMean (fun f : B → ℝ => μ (fun a => f (φ a))) := by
  rcases hμ with ⟨hlin, hpos, hone⟩
  refine ⟨?_, ?_, hone⟩
  · intro f g hf hg a b
    exact hlin _ _ (isBounded_comp φ hf) (isBounded_comp φ hg) a b
  · intro f hf hnn
    exact hpos _ (isBounded_comp φ hf) (fun a => hnn (φ a))

lemma leftAmenable_closure_of_amenableNonzeroMul
    {R : Type} [Ring R] (hnd : ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (ham : IsAmenableNonzeroMul R hnd)
    {Γ : Type} [Group Γ] (φ : {x : R // x ≠ 0} → Γ)
    (hφ : ∀ a b : {x : R // x ≠ 0},
      φ ⟨a.1 * b.1, hnd a.1 b.1 a.2 b.2⟩ = φ a * φ b) :
    IsLeftAmenableGroup (Subgroup.closure (Set.range φ)) := by
  classical
  let H := Subgroup.closure (Set.range φ)
  let φ' : {x : R // x ≠ 0} → H := fun m => ⟨φ m, Subgroup.subset_closure ⟨m, rfl⟩⟩
  have hφ' : ∀ a b : {x : R // x ≠ 0},
      φ' ⟨a.1 * b.1, hnd a.1 b.1 a.2 b.2⟩ = φ' a * φ' b := fun a b => Subtype.ext (hφ a b)
  obtain ⟨μ, hμ, hinv⟩ := ham
  let ν : (H → ℝ) → ℝ := fun f => μ (fun m => f (φ' m))
  have hν_mean : IsMean ν := isMean_comap φ' hμ
  rcases hinv with hleft | hright
  · refine ⟨ν, hν_mean, ?_⟩
    intro g
    refine Subgroup.closure_induction (p := fun z hz => ∀ (f : H → ℝ), IsBounded f →
      ν (fun y => f (⟨z, hz⟩ * y)) = ν f) ?_ ?_ ?_ ?_ g.2
    · rintro _ ⟨m, rfl⟩ f hf
      change μ (fun y => f (φ' m * φ' y)) = μ (fun y => f (φ' y))
      have hcomp : (fun y : {x : R // x ≠ 0} => f (φ' m * φ' y)) =
          (fun y => f (φ' ⟨m.1 * y.1, hnd m.1 y.1 m.2 y.2⟩)) := by
        funext y; rw [hφ']
      rw [hcomp]
      exact hleft m (fun y => f (φ' y)) (isBounded_comp φ' hf)
    · intro f _
      have h1 : (fun y : H => f (⟨1, H.one_mem⟩ * y)) = f := by
        funext y; change f (1 * y) = f y; rw [one_mul]
      rw [h1]
    · intro x y hx hy ihx ihy f hf
      have h1 : (fun w : H => f (⟨x * y, H.mul_mem hx hy⟩ * w)) =
          (fun w : H => f (⟨x, hx⟩ * (⟨y, hy⟩ * w))) := by
        funext w; change f ((⟨x, hx⟩ * ⟨y, hy⟩) * w) = _; rw [mul_assoc]
      rw [h1, ihy (fun w => f (⟨x, hx⟩ * w)) (isBounded_comp _ hf), ihx f hf]
    · intro x hx ihx f hf
      have h1 := ihx (fun w => f (⟨x⁻¹, H.inv_mem hx⟩ * w)) (isBounded_comp _ hf)
      have h2 : (fun w : H => f (⟨x⁻¹, H.inv_mem hx⟩ * (⟨x, hx⟩ * w))) = f := by
        funext w; change f (⟨x, hx⟩⁻¹ * (⟨x, hx⟩ * w)) = f w; simp
      rw [h2] at h1
      exact h1.symm
  · have hR : ∀ x : H, ∀ (f : H → ℝ), IsBounded f → ν (fun y => f (y * x)) = ν f := by
      intro x
      refine Subgroup.closure_induction (p := fun z hz => ∀ (f : H → ℝ), IsBounded f →
        ν (fun y => f (y * ⟨z, hz⟩)) = ν f) ?_ ?_ ?_ ?_ x.2
      · rintro _ ⟨m, rfl⟩ f hf
        change μ (fun y => f (φ' y * φ' m)) = μ (fun y => f (φ' y))
        have hcomp : (fun y : {x : R // x ≠ 0} => f (φ' y * φ' m)) =
            (fun y => f (φ' ⟨y.1 * m.1, hnd y.1 m.1 y.2 m.2⟩)) := by
          funext y; rw [hφ']
        rw [hcomp]
        exact hright m (fun y => f (φ' y)) (isBounded_comp φ' hf)
      · intro f _
        have h1 : (fun y : H => f (y * ⟨1, H.one_mem⟩)) = f := by
          funext y; change f (y * 1) = f y; rw [mul_one]
        rw [h1]
      · intro x y hx hy ihx ihy f hf
        have h1 : (fun w : H => f (w * ⟨x * y, H.mul_mem hx hy⟩)) =
            (fun w : H => f ((w * ⟨x, hx⟩) * ⟨y, hy⟩)) := by
          funext w; change f (w * (⟨x, hx⟩ * ⟨y, hy⟩)) = _; rw [mul_assoc]
        rw [h1, ihx (fun w => f (w * ⟨y, hy⟩)) (isBounded_comp _ hf), ihy f hf]
      · intro x hx ihx f hf
        have h1 := ihx (fun w => f (w * ⟨x⁻¹, H.inv_mem hx⟩)) (isBounded_comp _ hf)
        have h2 : (fun w : H => f ((w * ⟨x, hx⟩) * ⟨x⁻¹, H.inv_mem hx⟩)) = f := by
          funext w; change f ((w * ⟨x, hx⟩) * ⟨x, hx⟩⁻¹) = f w; simp
        rw [h2] at h1
        exact h1.symm
    refine ⟨fun f => ν (fun y => f y⁻¹), isMean_comap Inv.inv hν_mean, ?_⟩
    intro g f hf
    dsimp only
    have h1 : (fun y : H => f (g * y⁻¹)) = (fun y : H => f ((y * g⁻¹)⁻¹)) := by
      funext y; simp [mul_inv_rev]
    rw [h1]
    exact hR g⁻¹ (fun y => f y⁻¹) (isBounded_comp Inv.inv hf)

lemma leftAmenable_of_inj_hom {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
    (h₂ : IsLeftAmenableGroup Γ₂) (ι : Γ₁ →* Γ₂) (hinj : Function.Injective ι) :
    IsLeftAmenableGroup Γ₁ := by
  classical
  obtain ⟨ν, hmean, hinv⟩ := h₂
  let r : Setoid Γ₂ := {
    r := fun x y => ∃ w : Γ₁, y = ι w * x
    iseqv := {
      refl := fun x => ⟨1, by simp⟩
      symm := fun ⟨w, hw⟩ => ⟨w⁻¹, by rw [hw, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
      trans := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₂ * w₁, by rw [h₂, h₁, ← mul_assoc, map_mul]⟩
    }
  }
  let rep : Γ₂ → Γ₂ := fun x => Quotient.out (Quotient.mk r x)
  have hrep_rel : ∀ x : Γ₂, ∃ w : Γ₁, x = ι w * rep x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk r x))
  have hrep_inv : ∀ (g : Γ₁) (x : Γ₂), rep (ι g * x) = rep x := by
    intro g x
    change Quotient.out (Quotient.mk r (ι g * x)) = Quotient.out (Quotient.mk r x)
    congr 1
    apply Quotient.sound
    exact ⟨g⁻¹, by simp [← mul_assoc]⟩
  let π : Γ₂ → Γ₁ := fun x => Classical.choose (hrep_rel x)
  have hπ_spec : ∀ x : Γ₂, x = ι (π x) * rep x := fun x => Classical.choose_spec (hrep_rel x)
  have hπ_mul : ∀ (g : Γ₁) (x : Γ₂), π (ι g * x) = g * π x := by
    intro g x
    apply hinj
    have h1 := hπ_spec (ι g * x)
    have h2 := hπ_spec x
    rw [hrep_inv g x] at h1
    have h3 : ι (π (ι g * x)) * rep x = ι (g * π x) * rep x := by
      rw [← h1, map_mul, mul_assoc, ← h2]
    exact mul_right_cancel h3
  refine ⟨fun f => ν (fun x => f (π x)), isMean_comap π hmean, ?_⟩
  intro g f hf
  dsimp only
  have hcomp : (fun x : Γ₂ => f (g * π x)) = (fun x : Γ₂ => f (π (ι g * x))) := by
    funext x; rw [hπ_mul]
  rw [hcomp]
  exact hinv (ι g) (fun x => f (π x)) (isBounded_comp π hf)

lemma not_leftAmenable_freeGroup_bool : ¬ IsLeftAmenableGroup (FreeGroup Bool) := by
  classical
  rintro ⟨ν, ⟨hlin, hpos, hone⟩, hinv⟩
  let ind (b s : Bool) : FreeGroup Bool → ℝ :=
    fun w => if w.toWord.head? = some (b, s) then 1 else 0
  have hind_bdd : ∀ b s, IsBounded (ind b s) := fun b s =>
    ⟨1, fun w => by dsimp only [ind]; split_ifs <;> norm_num⟩
  have hle : ∀ f g : FreeGroup Bool → ℝ, IsBounded f → IsBounded g →
      (∀ w, f w ≤ g w) → ν f ≤ ν g := by
    intro f g hf hg hfg
    have h0 : 0 ≤ ν (fun w => 1 * g w + (-1) * f w) :=
      hpos _ (by
        obtain ⟨C₁, hC₁⟩ := hg; obtain ⟨C₂, hC₂⟩ := hf
        refine ⟨C₁ + C₂, fun w => ?_⟩
        have := abs_add_le (1 * g w) ((-1) * f w)
        simp only [one_mul, neg_mul, abs_neg] at this ⊢
        linarith [hC₁ w, hC₂ w]) (fun w => by linarith [hfg w])
    rw [hlin g f hg hf 1 (-1)] at h0
    linarith
  have hadd : ∀ f g : FreeGroup Bool → ℝ, IsBounded f → IsBounded g →
      ν (fun w => f w + g w) = ν f + ν g := by
    intro f g hf hg
    have := hlin f g hf hg 1 1
    simpa only [one_mul] using this
  have hbdd_add : ∀ f g : FreeGroup Bool → ℝ, IsBounded f → IsBounded g →
      IsBounded (fun w => f w + g w) := by
    intro f g ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun w => (abs_add_le (f w) (g w)).trans (add_le_add (h₁ w) (h₂ w))⟩
  have hpair (b : Bool) : 1 ≤ ν (ind b true) + ν (ind b false) := by
    have h1 : ∀ w : FreeGroup Bool, (1 : ℝ) ≤ ind b true (FreeGroup.of b * w) + ind b false w := by
      intro w
      by_cases hw : w.toWord.head? = some (b, false)
      · dsimp only [ind]
        rw [if_pos hw]
        split_ifs <;> norm_num
      · have hhead : (FreeGroup.of b * w).toWord.head? = some (b, true) := by
          have heq : FreeGroup.of b * w = FreeGroup.mk ((b, true) :: w.toWord) := by
            conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
            rfl
          rw [heq, FreeGroup.toWord_mk]
          cases htw : w.toWord with
          | nil => simp [FreeGroup.reduce]
          | cons hd tl =>
            have hred : FreeGroup.IsReduced (hd :: tl) := htw ▸ FreeGroup.isReduced_toWord
            have hne : hd ≠ (b, false) := by
              intro h; apply hw; rw [htw, h]; rfl
            have hred' : FreeGroup.IsReduced ((b, true) :: hd :: tl) := by
              rw [FreeGroup.IsReduced] at hred ⊢
              rw [List.isChain_cons_cons]
              refine ⟨?_, hred⟩
              rintro h1
              cases hd with | mk b' s' =>
                dsimp only at h1 ⊢
                subst h1
                cases s'
                · exact (hne rfl).elim
                · rfl
            rw [hred'.reduce_eq]
            rfl
        dsimp only [ind]
        rw [if_pos hhead]
        split_ifs <;> norm_num
    have h2 : ν (fun _ => (1 : ℝ)) ≤
        ν (fun w => ind b true (FreeGroup.of b * w) + ind b false w) :=
      hle _ _ ⟨1, fun _ => by norm_num⟩
        (hbdd_add _ _ (isBounded_comp _ (hind_bdd b true)) (hind_bdd b false)) h1
    rw [hone, hadd _ _ (isBounded_comp _ (hind_bdd b true)) (hind_bdd b false),
      hinv (FreeGroup.of b) (ind b true) (hind_bdd b true)] at h2
    exact h2
  have hsum_le : ν (fun w => (ind true true w + ind true false w) +
      (ind false true w + ind false false w)) ≤ 1 := by
    rw [← hone]
    apply hle _ _ (hbdd_add _ _ (hbdd_add _ _ (hind_bdd true true) (hind_bdd true false))
      (hbdd_add _ _ (hind_bdd false true) (hind_bdd false false))) ⟨1, fun _ => by norm_num⟩
    intro w
    dsimp only [ind]
    cases h : w.toWord.head? with
    | none => simp
    | some p =>
      rcases p with ⟨b, s⟩
      cases b <;> cases s <;> norm_num
  rw [hadd _ _ (hbdd_add _ _ (hind_bdd true true) (hind_bdd true false))
    (hbdd_add _ _ (hind_bdd false true) (hind_bdd false false)),
    hadd _ _ (hind_bdd true true) (hind_bdd true false),
    hadd _ _ (hind_bdd false true) (hind_bdd false false)] at hsum_le
  linarith [hpair true, hpair false]

/-! ### Section 2: Group-theoretic extraction (transfer + prime-order automorphism) -/

lemma not_le_center_of_torsionFree {G : Type} [Group G]
    (htf : IsTorsionFree G) (hnc : ¬ ∀ x y : G, x * y = y * x)
    {N : Subgroup G} (hN_fi : N.FiniteIndex) :
    ¬ (N ≤ Subgroup.center G) := by
  classical
  intro hN_le
  have hZ_fi : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_le hN_le
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite (G ⧸ Subgroup.center G)
  letI : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp a.2 b.1).symm }
  let m := Fintype.card (G ⧸ Subgroup.center G)
  have hm_pos : 0 < m := Fintype.card_pos
  let t : (G ⧸ Subgroup.center G) → G := Quotient.out
  have ht_mk : ∀ q : G ⧸ Subgroup.center G, (t q : G ⧸ Subgroup.center G) = q :=
    fun q => Quotient.out_eq q
  have hz_mem (x : G) (q : G ⧸ Subgroup.center G) :
      (t (x • q))⁻¹ * (x * t q) ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq]
    change (t (x • q) : G ⧸ Subgroup.center G) = (x * t q : G ⧸ Subgroup.center G)
    rw [ht_mk]
    have hsmul : x • q = x • (t q : G ⧸ Subgroup.center G) := by rw [ht_mk]
    rw [hsmul]
    rfl
  let z (x : G) (q : G ⧸ Subgroup.center G) : Subgroup.center G :=
    ⟨(t (x • q))⁻¹ * (x * t q), hz_mem x q⟩
  have hxt (x : G) (q : G ⧸ Subgroup.center G) : x * t q = t (x • q) * (z x q : G) := by
    dsimp only [z]; group
  let V (x : G) : Subgroup.center G := ∏ q : G ⧸ Subgroup.center G, z x q
  have hV_mul (x y : G) : V (x * y) = V x * V y := by
    have hz_mul (q : G ⧸ Subgroup.center G) : z (x * y) q = z x (y • q) * z y q := by
      apply Subtype.ext
      apply mul_left_cancel (a := t ((x * y) • q))
      calc t ((x * y) • q) * (z (x * y) q : G)
          = (x * y) * t q := (hxt (x * y) q).symm
        _ = x * (y * t q) := mul_assoc x y (t q)
        _ = x * (t (y • q) * (z y q : G)) := by rw [hxt y q]
        _ = (x * t (y • q)) * (z y q : G) := (mul_assoc _ _ _).symm
        _ = (t (x • (y • q)) * (z x (y • q) : G)) * (z y q : G) := by rw [hxt x (y • q)]
        _ = t ((x * y) • q) * ((z x (y • q) : G) * (z y q : G)) := by rw [mul_smul, mul_assoc]
        _ = t ((x * y) • q) * ((z x (y • q) * z y q : Subgroup.center G) : G) := rfl
    simp only [V, hz_mul, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (MulAction.toPerm y) (fun q => z x q)
  have hV_pow (x : G) : (V x : G) = x ^ m := by
    let π : Equiv.Perm (G ⧸ Subgroup.center G) := MulAction.toPerm x
    have hinv_prod : ∀ n : ℕ, ∀ S : Finset (G ⧸ Subgroup.center G), S.card = n →
        (∀ q ∈ S, π q ∈ S) → ((∏ q ∈ S, z x q : Subgroup.center G) : G) = x ^ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro S hcard hS
        rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
        · simp at hcard; subst hcard; simp
        · have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) q₀ = q₀ := by
            obtain ⟨k, hk_pos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite π)
            exact ⟨k, hk_pos, by rw [hk]; rfl⟩
          let k := Nat.find hex
          have hk_pos : 0 < k := (Nat.find_spec hex).1
          have hk_eq : (π ^ k) q₀ = q₀ := (Nat.find_spec hex).2
          have hk_min : ∀ j, 0 < j → j < k → (π ^ j) q₀ ≠ q₀ := fun j hj1 hj2 =>
            fun h => Nat.find_min hex hj2 ⟨hj1, h⟩
          have hinj_orb : Set.InjOn (fun j : ℕ => (π ^ j) q₀) (Finset.range k : Set ℕ) := by
            intro i hi j hj hij
            rw [Finset.coe_range, Set.mem_Iio] at hi hj
            wlog hle : i ≤ j generalizing i j
            · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
            by_contra hne
            have hdiff : (π ^ (j - i)) q₀ = q₀ := by
              apply (π ^ i).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
              exact hij.symm
            exact hk_min (j - i) (by omega) (by omega) hdiff
          let O : Finset (G ⧸ Subgroup.center G) := (Finset.range k).image (fun j => (π ^ j) q₀)
          have hO_sub : O ⊆ S := by
            intro q hq
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
            have hpow_mem : ∀ j : ℕ, (π ^ j) q₀ ∈ S := by
              intro j
              induction j with
              | zero => simpa using hq₀
              | succ j ihj =>
                rw [pow_succ']
                exact hS _ ihj
            exact hpow_mem j
          have hO_card : O.card = k := by
            rw [Finset.card_image_of_injOn hinj_orb, Finset.card_range]
          have hO_prod : ((∏ q ∈ O, z x q : Subgroup.center G) : G) = x ^ k := by
            have hwalk : ∀ j : ℕ, x ^ j * t q₀ =
                t ((π ^ j) q₀) * ((∏ i ∈ Finset.range j, z x ((π ^ i) q₀) : Subgroup.center G) : G) := by
              intro j
              induction j with
              | zero => simp
              | succ j ihj =>
                have hstep : x * t ((π ^ j) q₀) =
                    t ((π ^ (j + 1)) q₀) * (z x ((π ^ j) q₀) : G) := by
                  rw [pow_succ']
                  exact hxt x ((π ^ j) q₀)
                calc x ^ (j + 1) * t q₀
                    = x * (x ^ j * t q₀) := by rw [pow_succ', mul_assoc]
                  _ = x * (t ((π ^ j) q₀) *
                        ((∏ i ∈ Finset.range j, z x ((π ^ i) q₀) : Subgroup.center G) : G)) := by
                      rw [ihj]
                  _ = (x * t ((π ^ j) q₀)) *
                        ((∏ i ∈ Finset.range j, z x ((π ^ i) q₀) : Subgroup.center G) : G) :=
                      (mul_assoc _ _ _).symm
                  _ = t ((π ^ (j + 1)) q₀) * ((z x ((π ^ j) q₀) : G) *
                        ((∏ i ∈ Finset.range j, z x ((π ^ i) q₀) : Subgroup.center G) : G)) := by
                      rw [hstep, mul_assoc]
                  _ = t ((π ^ (j + 1)) q₀) *
                        (((∏ i ∈ Finset.range j, z x ((π ^ i) q₀) : Subgroup.center G) : G) *
                          (z x ((π ^ j) q₀) : G)) := by
                      congr 1
                      exact (Subgroup.mem_center_iff.mp (z x ((π ^ j) q₀)).2 _).symm
                  _ = t ((π ^ (j + 1)) q₀) *
                        ((∏ i ∈ Finset.range (j + 1), z x ((π ^ i) q₀) : Subgroup.center G) : G) := by
                      rw [Finset.prod_range_succ, Subgroup.coe_mul]
            have hk_walk := hwalk k
            rw [hk_eq] at hk_walk
            have hcomm : t q₀ * ((∏ i ∈ Finset.range k, z x ((π ^ i) q₀) : Subgroup.center G) : G) =
                ((∏ i ∈ Finset.range k, z x ((π ^ i) q₀) : Subgroup.center G) : G) * t q₀ :=
              Subgroup.mem_center_iff.mp (∏ i ∈ Finset.range k, z x ((π ^ i) q₀)).2 (t q₀)
            rw [hcomm] at hk_walk
            have hxeq : x ^ k = ((∏ i ∈ Finset.range k, z x ((π ^ i) q₀) : Subgroup.center G) : G) :=
              mul_right_cancel hk_walk
            rw [hxeq]
            congr 1
            exact Finset.prod_image (fun i hi j hj hij => hinj_orb hi hj hij)
          have hSO_inv : ∀ q ∈ S \ O, π q ∈ S \ O := by
            intro q hq
            rw [Finset.mem_sdiff] at hq ⊢
            refine ⟨hS q hq.1, fun hmem => hq.2 ?_⟩
            obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_range] at hj
            by_cases hj0 : j = 0
            · subst hj0
              have hqeq : q = (π ^ (k - 1)) q₀ := by
                apply π.injective
                rw [← Equiv.Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, hk_eq]
                simpa using hjeq.symm
              rw [hqeq]
              exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
            · have hqeq : q = (π ^ (j - 1)) q₀ := by
                apply π.injective
                rw [← Equiv.Perm.mul_apply, ← pow_succ', show j - 1 + 1 = j by omega]
                exact hjeq.symm
              rw [hqeq]
              exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
          have hcard_split : (S \ O).card + O.card = n := by
            rw [Finset.card_sdiff_add_card_eq_card hO_sub, hcard]
          have hlt : (S \ O).card < n := by omega
          have hih := ih (S \ O).card hlt (S \ O) rfl hSO_inv
          have hsplit : ∏ q ∈ S, z x q = (∏ q ∈ S \ O, z x q) * (∏ q ∈ O, z x q) :=
            (Finset.prod_sdiff hO_sub).symm
          rw [hsplit, Subgroup.coe_mul, hih, hO_prod, ← pow_add,
            show (S \ O).card + k = n by omega]
    exact hinv_prod m Finset.univ rfl (fun _ _ => Finset.mem_univ _)
  apply hnc
  intro x y
  have hV_inv (g : G) : V g⁻¹ = (V g)⁻¹ := by
    have h1 : V g * V g⁻¹ = 1 := by
      rw [← hV_mul, mul_inv_cancel]
      apply Subtype.ext
      rw [hV_pow 1, one_pow, Subgroup.coe_one]
    exact eq_inv_of_mul_eq_one_right h1
  have hcomm_pow : (x * y * x⁻¹ * y⁻¹) ^ m = 1 := by
    rw [← hV_pow]
    have h1 : V (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [hV_mul, hV_mul, hV_mul, hV_inv x, hV_inv y]
      rw [mul_assoc (V x), mul_comm (V y), ← mul_assoc (V x), mul_inv_cancel, one_mul,
        mul_inv_cancel]
    rw [h1, Subgroup.coe_one]
  have h1 : x * y * x⁻¹ * y⁻¹ = 1 := by
    by_contra hne
    exact htf _ hne m hm_pos hcomm_pow
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = 1 * (y * x) := by rw [h1]
    _ = y * x := one_mul _

/-! ### Section 3: Matrix representation `Φ : MonoidAlgebra (ZMod 2) G →+* Matrix (G ⧸ N) (G ⧸ N) K` -/

lemma exists_leftAmenable_matrix_rep {G : Type} [Group G]
    {N : Subgroup G} (hN_fi : N.FiniteIndex) (hN_ab : ∀ x y : N, x * y = y * x)
    (hnd : ∀ a b : MonoidAlgebra (ZMod 2) G, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (ham : IsAmenableNonzeroMul (MonoidAlgebra (ZMod 2) G) hnd) :
    ∃ (Γ : Type) (_ : Group Γ) (Φ : MonoidAlgebra (ZMod 2) G → Γ → Prop),
      IsLeftAmenableGroup Γ ∧
      ∃ φ : {x : MonoidAlgebra (ZMod 2) G // x ≠ 0} → Γ,
        (∀ a b : {x : MonoidAlgebra (ZMod 2) G // x ≠ 0},
          φ ⟨a.1 * b.1, hnd a.1 b.1 a.2 b.2⟩ = φ a * φ b) ∧
        Function.Injective φ := by
  classical
  letI : CommGroup N := { (inferInstance : Group N) with mul_comm := hN_ab }
  let R := MonoidAlgebra (ZMod 2) G
  let R₀ := MonoidAlgebra (ZMod 2) N
  let jN : R₀ →+* R := MonoidAlgebra.mapDomainRingHom (ZMod 2) N.subtype
  have hjN_inj : Function.Injective jN := MonoidAlgebra.mapDomain_injective Subtype.val_injective
  have : NoZeroDivisors R₀ := {
    eq_zero_or_eq_zero_of_mul_eq_zero := by
      intro a b hab
      by_contra h
      push Not at h
      have ha : jN a ≠ 0 := fun ha0 => h.1 (hjN_inj (ha0.trans (map_zero jN).symm))
      have hb : jN b ≠ 0 := fun hb0 => h.2 (hjN_inj (hb0.trans (map_zero jN).symm))
      have hmul : jN a * jN b = 0 := by rw [← map_mul, hab, map_zero]
      exact hnd (jN a) (jN b) ha hb hmul
  }
  have : Nontrivial R₀ := ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun f : R₀ => f.coeff 1) h
    simp [MonoidAlgebra.coeff_one_one] at h1⟩⟩
  have : IsDomain R₀ := NoZeroDivisors.to_isDomain R₀
  let K := FractionRing R₀
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let rep : (G ⧸ N) → G := Quotient.out
  have hrep_mk : ∀ q : G ⧸ N, (rep q : G ⧸ N) = q := fun q => Quotient.out_eq q
  have hinj_coset (i : G ⧸ N) : Function.Injective (fun m : N => rep i * m.1) :=
    fun m₁ m₂ hm => Subtype.ext (mul_left_cancel hm)
  let coord (x : R) (i : G ⧸ N) : R₀ :=
    MonoidAlgebra.comapDomain (fun m : N => rep i * m.1) (hinj_coset i) x
  have hcoord_apply (x : R) (i : G ⧸ N) (m : N) : (coord x i).coeff m = x.coeff (rep i * m.1) := by
    simp [coord]
  have hcoord_add (x y : R) (i : G ⧸ N) : coord (x + y) i = coord x i + coord y i :=
    MonoidAlgebra.comapDomain_add _ _ x y
  have hcoord_zero (i : G ⧸ N) : coord 0 i = 0 :=
    MonoidAlgebra.comapDomain_zero _ _
  have hcoord_single (i : G ⧸ N) (c : R₀) (j : G ⧸ N) :
      coord (MonoidAlgebra.single (rep i) (1 : ZMod 2) * jN c) j = if j = i then c else 0 := by
    ext m
    rw [hcoord_apply]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := m.1) (by
        intro m' _
        exact ⟨fun h => mul_left_cancel h, fun h => h ▸ rfl⟩)]
      rw [one_mul]
      change (Finsupp.mapDomain N.subtype c.coeff) (N.subtype m) = c.coeff m
      exact Finsupp.mapDomain_apply Subtype.val_injective c.coeff m
    · rw [if_neg hji, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := (rep i)⁻¹ * (rep j * m.1)) (by
        intro m' _
        exact ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩)]
      rw [one_mul]
      change (Finsupp.mapDomain N.subtype c.coeff) ((rep i)⁻¹ * (rep j * m.1)) = 0
      by_contra hne
      have hmem : (rep i)⁻¹ * (rep j * m.1) ∈ (Finsupp.mapDomain N.subtype c.coeff).support :=
        Finsupp.mem_support_iff.mpr hne
      obtain ⟨n, _, hn⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      apply hji
      have hq : (rep i : G ⧸ N) = (rep j : G ⧸ N) := by
        rw [QuotientGroup.eq]
        have hinv : (rep i)⁻¹ * rep j = n.1 * m.1⁻¹ := by
          calc (rep i)⁻¹ * rep j = ((rep i)⁻¹ * (rep j * m.1)) * m.1⁻¹ := by group
            _ = n.1 * m.1⁻¹ := by rw [← hn]; rfl
        rw [hinv]
        exact N.mul_mem n.2 (N.inv_mem m.2)
      rw [hrep_mk, hrep_mk] at hq
      exact hq.symm
  have hreconst (x : R) :
      x = ∑ i : G ⧸ N, MonoidAlgebra.single (rep i) (1 : ZMod 2) * jN (coord x i) := by
    ext g
    let q : G ⧸ N := g
    have hm_mem : (rep q)⁻¹ * g ∈ N := by
      rw [← QuotientGroup.eq]
      exact hrep_mk q
    let m : N := ⟨(rep q)⁻¹ * g, hm_mem⟩
    have hg : g = rep q * m.1 := by dsimp only [m]; group
    rw [hg, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i : G ⧸ N,
        (MonoidAlgebra.single (rep i) (1 : ZMod 2) * jN (coord x i)).coeff (rep q * m.1) =
        (coord (MonoidAlgebra.single (rep i) (1 : ZMod 2) * jN (coord x i)) q).coeff m :=
      fun _ => (hcoord_apply _ q m).symm
    simp_rw [hterm, hcoord_single]
    rw [Finset.sum_eq_single q]
    · simp [hcoord_apply]
    · intro i _ hiq
      rw [if_neg (Ne.symm hiq), MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro hq_not; exact (hq_not (Finset.mem_univ q)).elim
  have hcoord_mul_right (x : R) (c : R₀) (i : G ⧸ N) :
      coord (x * jN c) i = coord x i * c := by
    have hx := hreconst x
    conv_lhs => rw [hx, Finset.sum_mul]
    have hsum : ∀ (S : Finset (G ⧸ N)) (f : (G ⧸ N) → R),
        coord (∑ j ∈ S, f j) i = ∑ j ∈ S, coord (f j) i := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => simp [hcoord_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hcoord_add, ih]
    rw [hsum]
    simp_rw [mul_assoc, ← map_mul jN, hcoord_single]
    simp
  let Φ₀ (r : R) : Matrix (G ⧸ N) (G ⧸ N) R₀ :=
    fun i j => coord (r * MonoidAlgebra.single (rep j) (1 : ZMod 2)) i
  have hΦ₀_action (r x : R) (i : G ⧸ N) :
      coord (r * x) i = ∑ j : G ⧸ N, Φ₀ r i j * coord x j := by
    conv_lhs => rw [hreconst x, Finset.mul_sum]
    have hsum : ∀ (S : Finset (G ⧸ N)) (f : (G ⧸ N) → R),
        coord (∑ j ∈ S, f j) i = ∑ j ∈ S, coord (f j) i := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => simp [hcoord_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hcoord_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hcoord_mul_right]
  have hΦ₀_mul (r₁ r₂ : R) : Φ₀ (r₁ * r₂) = Φ₀ r₁ * Φ₀ r₂ := by
    funext i j
    change coord ((r₁ * r₂) * MonoidAlgebra.single (rep j) (1 : ZMod 2)) i = _
    rw [mul_assoc, hΦ₀_action]
    rfl
  have hΦ₀_inj : Function.Injective Φ₀ := by
    intro r₁ r₂ h
    have hc : ∀ i : G ⧸ N, coord r₁ i = coord r₂ i := by
      intro i
      have h1 := hΦ₀_action r₁ 1 i
      have h2 := hΦ₀_action r₂ 1 i
      rw [mul_one] at h1 h2
      rw [h1, h2, h]
    rw [hreconst r₁, hreconst r₂]
    simp_rw [hc]
  let Φ (r : R) : Matrix (G ⧸ N) (G ⧸ N) K := (Φ₀ r).map (algebraMap R₀ K)
  have hΦ_mul (r₁ r₂ : R) : Φ (r₁ * r₂) = Φ r₁ * Φ r₂ := by
    dsimp only [Φ]
    rw [hΦ₀_mul, Matrix.map_mul]
  have hΦ_inj : Function.Injective Φ := by
    intro r₁ r₂ h
    apply hΦ₀_inj
    funext i j
    exact IsFractionRing.injective R₀ K (congrFun (congrFun h i) j)
  have hΦ_unit (r : R) (hr : r ≠ 0) : IsUnit (Φ r) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hveq
    by_contra hvne
    let v : (G ⧸ N) → K := v₁ - v₂
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hvne
    have hv_ker : (Φ r).mulVec v = 0 := by
      dsimp only [v]
      rw [Matrix.mulVec_sub, hveq, sub_self]
    -- Clear denominators of v
    have hclear : ∃ (c : R₀), c ≠ 0 ∧ ∃ w : (G ⧸ N) → R₀,
        ∀ j, algebraMap R₀ K (w j) = algebraMap R₀ K c * v j := by
      have hex : ∀ j : G ⧸ N, ∃ a : R₀, ∃ b : nonZeroDivisors R₀,
          algebraMap R₀ K a = algebraMap R₀ K b.1 * v j := by
        intro j
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R₀) (v j)
        exact ⟨a, b, by rw [mul_comm]; exact hab.symm⟩
      choose a b hab using hex
      let C : nonZeroDivisors R₀ := ∏ j : G ⧸ N, b j
      refine ⟨C.1, nonZeroDivisors.ne_zero C.2, fun j =>
        (∏ k ∈ Finset.univ.erase j, (b k).1) * a j, fun j => ?_⟩
      rw [map_mul, hab j, ← mul_assoc, ← map_mul]
      congr 2
      have hprod : (∏ k ∈ Finset.univ.erase j, (b k).1) * (b j).1 = C.1 := by
        change _ = (∏ k : G ⧸ N, b k).1
        rw [Submonoid.coe_finsetProd, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      exact hprod
    obtain ⟨c, hc_ne, w, hw⟩ := hclear
    have hw_ker : (Φ₀ r).mulVec w = 0 := by
      funext i
      apply IsFractionRing.injective R₀ K
      rw [Pi.zero_apply, map_zero]
      have h1 : algebraMap R₀ K ((Φ₀ r).mulVec w i) =
          algebraMap R₀ K c * ((Φ r).mulVec v i) := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Φ, Matrix.map_apply]
        ring
      rw [h1, hv_ker, Pi.zero_apply, mul_zero]
    let x : R := ∑ j : G ⧸ N, MonoidAlgebra.single (rep j) (1 : ZMod 2) * jN (w j)
    have hcoord_x : ∀ i : G ⧸ N, coord x i = w i := by
      intro i
      have hsum : ∀ (S : Finset (G ⧸ N)) (f : (G ⧸ N) → R),
          coord (∑ j ∈ S, f j) i = ∑ j ∈ S, coord (f j) i := by
        intro S f
        induction S using Finset.cons_induction with
        | empty => simp [hcoord_zero]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hcoord_add, ih]
      rw [hsum]
      simp_rw [hcoord_single]
      simp
    have hrx : r * x = 0 := by
      rw [hreconst (r * x)]
      apply Finset.sum_eq_zero
      intro i _
      have hci : coord (r * x) i = 0 := by
        rw [hΦ₀_action]
        simp_rw [hcoord_x]
        exact congrFun hw_ker i
      rw [hci, map_zero, mul_zero]
    have hx0 : x = 0 := by
      by_contra hxne
      exact hnd r x hr hxne hrx
    have hw0 : w = 0 := by
      ext i; rw [← hcoord_x i, hx0, hcoord_zero]; rfl
    apply hv_ne
    ext j
    have hcj : algebraMap R₀ K c * v j = 0 := by
      rw [← hw j, hw0, Pi.zero_apply, map_zero]
    have hcK : algebraMap R₀ K c ≠ 0 :=
      fun h => hc_ne (IsFractionRing.injective R₀ K (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hcj).resolve_left hcK
  let φ_raw : {x : R // x ≠ 0} → (Matrix (G ⧸ N) (G ⧸ N) K)ˣ :=
    fun r => (hΦ_unit r.1 r.2).unit
  have hφ_mul : ∀ a b : {x : R // x ≠ 0},
      φ_raw ⟨a.1 * b.1, hnd a.1 b.1 a.2 b.2⟩ = φ_raw a * φ_raw b := by
    intro a b
    apply Units.ext
    dsimp only [φ_raw]
    simpa only [Units.val_mul, IsUnit.unit_spec] using hΦ_mul a.1 b.1
  let Γ := Subgroup.closure (Set.range φ_raw)
  have hΓ_am : IsLeftAmenableGroup Γ :=
    leftAmenable_closure_of_amenableNonzeroMul hnd ham φ_raw hφ_mul
  refine ⟨Γ, inferInstance, fun _ _ => True, hΓ_am,
    fun r => ⟨φ_raw r, Subgroup.subset_closure ⟨r, rfl⟩⟩, ?_, ?_⟩
  · intro a b
    exact Subtype.ext (hφ_mul a b)
  · intro a b hab
    apply Subtype.ext
    apply hΦ_inj
    have h1 : (φ_raw a : Matrix (G ⧸ N) (G ⧸ N) K) = (φ_raw b : Matrix (G ⧸ N) (G ⧸ N) K) :=
      congrArg (fun u : Γ => (u.1 : Matrix (G ⧸ N) (G ⧸ N) K)) hab
    dsimp only [φ_raw] at h1
    simpa only [IsUnit.unit_spec] using h1

/-! ### Section 4: Prime-order action, integer functional `μ`, and valuation `valK` -/

lemma exists_prime_action {G : Type} [Group G]
    (hfg : Group.FG G) (htf : IsTorsionFree G)
    {N : Subgroup G} [N.Normal] (hN_fi : N.FiniteIndex) (hN_ab : ∀ x y : N, x * y = y * x)
    (hN_not_center : ¬ (N ≤ Subgroup.center G)) :
    ∃ (p : ℕ) (_ : p.Prime) (b : G) (M₀ : Subgroup G),
      M₀.FiniteIndex ∧ Group.FG M₀ ∧ (∀ x y : M₀, x * y = y * x) ∧
      (∀ m : M₀, b * m.1 * b⁻¹ ∈ M₀) ∧ (b ^ p ∈ M₀) ∧
      (∀ j : ℕ, 0 < j → j < p → b ^ j ∉ M₀) ∧
      (∃ a₀ : M₀, b * a₀.1 * b⁻¹ ≠ a₀.1) ∧ (b ^ p ≠ 1) := by
  classical
  have hex_nc : ∃ a₀ ∈ N, ∃ b₀ : G, b₀ * a₀ ≠ a₀ * b₀ := by
    by_contra h
    push Not at h
    apply hN_not_center
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro g
    exact h a ha g
  obtain ⟨a₀, ha₀N, b₀, hb₀_nc⟩ := hex_nc
  have hex_k : ∃ k : ℕ, 0 < k ∧ ∀ n ∈ N, b₀ ^ k * n = n * b₀ ^ k := by
    have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    refine ⟨Fintype.card (G ⧸ N), Fintype.card_pos, fun n hn => ?_⟩
    have hpow : b₀ ^ Fintype.card (G ⧸ N) ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change ((b₀ : G ⧸ N) ^ Fintype.card (G ⧸ N)) = 1
      exact pow_card_eq_one
    exact congrArg Subtype.val (hN_ab ⟨_, hpow⟩ ⟨n, hn⟩)
  let k := Nat.find hex_k
  have hk_pos : 0 < k := (Nat.find_spec hex_k).1
  have hk_comm : ∀ n ∈ N, b₀ ^ k * n = n * b₀ ^ k := (Nat.find_spec hex_k).2
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    have h1 := hk_comm a₀ ha₀N
    rw [hk1, pow_one] at h1
    exact hb₀_nc h1
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk_ne1
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  let q := k / p
  have hqp : q * p = k := Nat.div_mul_cancel hp_dvd
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0, zero_mul] at hqp; omega
    · exact hqpos
  have hq_lt : q < k := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  let b := b₀ ^ q
  have hbp : b ^ p = b₀ ^ k := by rw [← pow_mul, hqp]
  have hbp_comm : ∀ n ∈ N, b ^ p * n = n * b ^ p := by rw [hbp]; exact hk_comm
  have hb_nc : ∃ a₁ ∈ N, b * a₁ ≠ a₁ * b := by
    by_contra h
    push Not at h
    exact Nat.find_min hex_k hq_lt ⟨hq_pos, h⟩
  obtain ⟨a₁, ha₁N, hb_a₁⟩ := hb_nc
  let M₀ := Subgroup.closure ((N : Set G) ∪ {b ^ p})
  have hN_le_M₀ : N ≤ M₀ := fun n hn => Subgroup.subset_closure (Or.inl hn)
  have hbp_mem : b ^ p ∈ M₀ := Subgroup.subset_closure (Or.inr rfl)
  have hM₀_fi : M₀.FiniteIndex := Subgroup.finiteIndex_of_le hN_le_M₀
  have hM₀_fg : Group.FG M₀ := Subgroup.fg_of_index_ne_zero M₀
  have hM₀_ab : ∀ x y : M₀, x * y = y * x := by
    have hgen_comm : ∀ x ∈ (N : Set G) ∪ {b ^ p}, ∀ y ∈ (N : Set G) ∪ {b ^ p}, x * y = y * x := by
      rintro x (hx | rfl) y (hy | rfl)
      · exact congrArg Subtype.val (hN_ab ⟨x, hx⟩ ⟨y, hy⟩)
      · exact (hbp_comm x hx).symm
      · exact hbp_comm y hy
      · rfl
    have hcomm_all : ∀ x ∈ M₀, ∀ y ∈ M₀, x * y = y * x := by
      intro x hx
      refine Subgroup.closure_induction (p := fun x _ => ∀ y ∈ M₀, x * y = y * x) ?_ ?_ ?_ ?_ hx
      · intro x hxS y hy
        refine Subgroup.closure_induction (p := fun y _ => x * y = y * x) ?_ ?_ ?_ ?_ hy
        · intro y hyS; exact hgen_comm x hxS y hyS
        · simp
        · intro y₁ y₂ _ _ ih₁ ih₂
          rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
        · intro y _ ih
          calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
            _ = y⁻¹ * (x * y) * y⁻¹ := by rw [← ih]
            _ = y⁻¹ * x := by group
      · intro y _; simp
      · intro x₁ x₂ _ _ ih₁ ih₂ y hy
        rw [mul_assoc, ih₂ y hy, ← mul_assoc, ih₁ y hy, mul_assoc]
      · intro x _ ih y hy
        calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * y) * x⁻¹ := by rw [← ih y hy]
          _ = y * x⁻¹ := by group
    intro x y
    exact Subtype.ext (hcomm_all x.1 x.2 y.1 y.2)
  have hb_norm : ∀ m : M₀, b * m.1 * b⁻¹ ∈ M₀ := by
    intro m
    refine Subgroup.closure_induction (p := fun x _ => b * x * b⁻¹ ∈ M₀) ?_ ?_ ?_ ?_ m.2
    · rintro x (hx | rfl)
      · exact hN_le_M₀ (Subgroup.Normal.conj_mem ‹N.Normal› x hx b)
      · have : b * b ^ p * b⁻¹ = b ^ p := by
          rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        rw [this]; exact hbp_mem
    · simp
    · intro x y _ _ ihx ihy
      have : b * (x * y) * b⁻¹ = (b * x * b⁻¹) * (b * y * b⁻¹) := by group
      rw [this]; exact M₀.mul_mem ihx ihy
    · intro x _ ihx
      have : b * x⁻¹ * b⁻¹ = (b * x * b⁻¹)⁻¹ := by group
      rw [this]; exact M₀.inv_mem ihx
  have hbj_not : ∀ j : ℕ, 0 < j → j < p → b ^ j ∉ M₀ := by
    intro j hj1 hj2 hmem
    have hbj_comm : ∀ n ∈ N, b ^ j * n = n * b ^ j := fun n hn =>
      congrArg Subtype.val (hM₀_ab ⟨b ^ j, hmem⟩ ⟨n, hN_le_M₀ hn⟩)
    have hcop : Nat.Coprime j p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj1 hj2)).symm
    have hbez : (Nat.gcdA j p : ℤ) * (j : ℤ) + (Nat.gcdB j p : ℤ) * (p : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab j p
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      linarith
    have hb_comm_a1 : b * a₁ = a₁ * b := by
      have h1 : ∀ z : ℤ, (b ^ j) ^ z * a₁ = a₁ * (b ^ j) ^ z := by
        intro z
        induction z with
        | zero => simp
        | succ n ih =>
          rw [zpow_add_one, mul_assoc, hbj_comm a₁ ha₁N, ← mul_assoc, ih, mul_assoc]
        | pred n ih =>
          rw [zpow_sub_one]
          have hinv : (b ^ j)⁻¹ * a₁ = a₁ * (b ^ j)⁻¹ := by
            calc (b ^ j)⁻¹ * a₁ = (b ^ j)⁻¹ * (a₁ * b ^ j) * (b ^ j)⁻¹ := by group
              _ = (b ^ j)⁻¹ * (b ^ j * a₁) * (b ^ j)⁻¹ := by rw [← hbj_comm a₁ ha₁N]
              _ = a₁ * (b ^ j)⁻¹ := by group
          rw [mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
      have h2 : ∀ z : ℤ, (b ^ p) ^ z * a₁ = a₁ * (b ^ p) ^ z := by
        intro z
        induction z with
        | zero => simp
        | succ n ih =>
          rw [zpow_add_one, mul_assoc, hbp_comm a₁ ha₁N, ← mul_assoc, ih, mul_assoc]
        | pred n ih =>
          rw [zpow_sub_one]
          have hinv : (b ^ p)⁻¹ * a₁ = a₁ * (b ^ p)⁻¹ := by
            calc (b ^ p)⁻¹ * a₁ = (b ^ p)⁻¹ * (a₁ * b ^ p) * (b ^ p)⁻¹ := by group
              _ = (b ^ p)⁻¹ * (b ^ p * a₁) * (b ^ p)⁻¹ := by rw [← hbp_comm a₁ ha₁N]
              _ = a₁ * (b ^ p)⁻¹ := by group
          rw [mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
      have hbeq : b = (b ^ j) ^ (Nat.gcdA j p) * (b ^ p) ^ (Nat.gcdB j p) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
        rw [mul_comm (j : ℤ), mul_comm (p : ℤ), hbez, zpow_one]
      conv_lhs => rw [hbeq]
      conv_rhs => rw [hbeq]
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    exact hb_a₁ hb_comm_a1
  have hb_ne1 : b ≠ 1 := by
    intro hb1; rw [hb1, one_mul, mul_one] at hb_a₁; exact hb_a₁ rfl
  have hbp_ne1 : b ^ p ≠ 1 := htf b hb_ne1 p hp.pos
  refine ⟨p, hp, b, M₀, hM₀_fi, hM₀_fg, hM₀_ab, hb_norm, hbp_mem, hbj_not,
    ⟨⟨a₁, hN_le_M₀ ha₁N⟩, fun h => hb_a₁ (by
      calc b * a₁ = (b * a₁ * b⁻¹) * b := by group
        _ = a₁ * b := by rw [h])⟩, hbp_ne1⟩

lemma exists_valuation_hom {M₀ : Type} [CommGroup M₀]
    (hfg : Group.FG M₀) (htf : ∀ x : M₀, x ≠ 1 → ∀ n : ℕ, 0 < n → x ^ n ≠ 1)
    {p : ℕ} (hp : p.Prime) (θ : M₀ ≃* M₀)
    (hθ_ord : ∀ m : M₀, θ^[p] m = m) (hθ_nt : ∃ a₀ : M₀, θ a₀ ≠ a₀) :
    ∃ (a' : M₀) (k : Fin p) (μ : M₀ → ℤ),
      a' ≠ 1 ∧ k ≠ ⟨0, hp.pos⟩ ∧
      (∀ x y : M₀, μ (x * y) = μ x + μ y) ∧
      μ 1 = 0 ∧
      (∀ x : M₀, θ x = x → μ x = 0) ∧
      (∀ j : Fin p, j ≠ ⟨0, hp.pos⟩ → μ ((θ.symm)^[j.val] a') < μ a') ∧
      (∀ j : Fin p, j ≠ k → μ ((θ.symm)^[k.val] a') < μ ((θ.symm)^[j.val] a')) := by
  classical
  -- Step 1: Embed Additive M₀ injectively into Fin s → ℤ via PID free module theorem
  let A := Additive M₀
  have hA_fin : Module.Finite ℤ A := by
    obtain ⟨S, hS⟩ := hfg.out
    refine Module.Finite.of_fg_top ?_
    refine ⟨S.image Additive.ofMul, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure (S : Set M₀) := by rw [hS]; trivial
    refine Subgroup.closure_induction
      (p := fun m _ => Additive.ofMul m ∈ Submodule.span ℤ ((S.image Additive.ofMul : Finset A) : Set A))
      ?_ ?_ ?_ ?_ hx
    · intro m hm
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm))
    · exact Submodule.zero_mem _
    · intro m₁ m₂ _ _ ih₁ ih₂
      exact Submodule.add_mem _ ih₁ ih₂
    · intro m _ ih
      exact Submodule.neg_mem _ ih
  have hA_tf : Module.IsTorsionFree ℤ A := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m hm => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      by_contra hm0
      have hm1 : Additive.toMul m ≠ 1 := fun h => hm0 (by simpa using h)
      have hz : (Additive.toMul m) ^ r = 1 := by
        change Additive.toMul (r • m) = 1
        rw [hm]; rfl
      have hpos : 0 < r.natAbs := Int.natAbs_pos.mpr hr
      have hpow : (Additive.toMul m) ^ r.natAbs = 1 := by
        rcases Int.natAbs_eq r with h | h
        · rw [h, zpow_natCast] at hz; exact hz
        · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hz; exact hz
      exact htf _ hm1 r.natAbs hpos hpow
  obtain ⟨s, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := A)
  let emb : M₀ → (Fin s → ℤ) := fun m i => B.repr (Additive.ofMul m) i
  have hemb_mul : ∀ x y : M₀, ∀ i : Fin s, emb (x * y) i = emb x i + emb y i := by
    intro x y i
    dsimp only [emb]
    rw [ofMul_mul, map_add, Finsupp.add_apply]
  have hemb_one : ∀ i : Fin s, emb 1 i = 0 := by
    intro i; dsimp only [emb]; rw [ofMul_one, map_zero, Finsupp.zero_apply]
  have hemb_inv : ∀ x : M₀, ∀ i : Fin s, emb x⁻¹ i = -emb x i := by
    intro x i
    have h := hemb_mul x x⁻¹ i
    rw [mul_inv_cancel, hemb_one] at h
    linarith
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have hrepr : B.repr (Additive.ofMul x) = B.repr (Additive.ofMul y) := by
      ext i; exact congrFun hxy i
    exact Additive.ofMul.injective (B.repr.injective hrepr)
  -- Step 2: θ-invariant integer inner product ip
  have hθ_iter_mul (j : ℕ) (x y : M₀) : θ^[j] (x * y) = θ^[j] x * θ^[j] y := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, map_mul]
  let ip (x y : M₀) : ℤ :=
    ∑ j : Fin p, ∑ i : Fin s, emb (θ^[j.val] x) i * emb (θ^[j.val] y) i
  have hip_mul_left (x y z : M₀) : ip (x * y) z = ip x z + ip y z := by
    simp only [ip, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hθ_iter_mul, hemb_mul, add_mul]
  have hip_comm (x y : M₀) : ip x y = ip y x := by
    simp only [ip]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hip_one_left (y : M₀) : ip 1 y = 0 := by
    have h := hip_mul_left 1 1 y
    rw [one_mul] at h
    linarith
  have hip_inv_left (x y : M₀) : ip x⁻¹ y = -ip x y := by
    have h := hip_mul_left x x⁻¹ y
    rw [mul_inv_cancel, hip_one_left] at h
    linarith
  have hip_mul_right (x y z : M₀) : ip x (y * z) = ip x y + ip x z := by
    rw [hip_comm, hip_mul_left, hip_comm y, hip_comm z]
  have hip_inv_right (x y : M₀) : ip x y⁻¹ = -ip x y := by
    rw [hip_comm, hip_inv_left, hip_comm]
  have hip_pow_left (n : ℕ) (x y : M₀) : ip (x ^ n) y = n * ip x y := by
    induction n with
    | zero => simp [hip_one_left]
    | succ n ih => rw [pow_succ, hip_mul_left, ih]; push_cast; ring
  have hip_prod_left (S : Finset (Fin p)) (f : Fin p → M₀) (y : M₀) :
      ip (∏ j ∈ S, f j) y = ∑ j ∈ S, ip (f j) y := by
    induction S using Finset.cons_induction with
    | empty => simp [hip_one_left]
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, hip_mul_left, ih]
  let hshift : Equiv.Perm (Fin p) :=
    { toFun := fun j => ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩
      invFun := fun j => ⟨(j.val + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩
      left_inv := fun j => by
        ext; dsimp only
        have hj := j.isLt; have hp2 := hp.two_le
        rw [Nat.mod_add_mod, show j.val + 1 + (p - 1) = j.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      right_inv := fun j => by
        ext; dsimp only
        have hj := j.isLt; have hp2 := hp.two_le
        rw [Nat.mod_add_mod, show j.val + (p - 1) + 1 = j.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  have hip_θ (x y : M₀) : ip (θ x) (θ y) = ip x y := by
    dsimp only [ip]
    conv_rhs => rw [← Equiv.sum_comp hshift]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiter : ∀ z : M₀, θ^[j.val] (θ z) = θ^[(hshift j).val] z := by
      intro z
      rw [← Function.iterate_succ_apply]
      change θ^[j.val + 1] z = θ^[(j.val + 1) % p] z
      by_cases hj : j.val + 1 < p
      · rw [Nat.mod_eq_of_lt hj]
      · have hjp : j.val + 1 = p := by omega
        rw [hjp, Nat.mod_self, hθ_ord]; rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hiter x, hiter y]
  have hip_θ_symm (x y : M₀) : ip (θ.symm x) (θ.symm y) = ip x y := by
    have h := hip_θ (θ.symm x) (θ.symm y)
    rw [θ.apply_symm_apply, θ.apply_symm_apply] at h
    exact h.symm
  have hip_nonneg (x : M₀) : 0 ≤ ip x x := by
    apply Finset.sum_nonneg; intro j _
    apply Finset.sum_nonneg; intro i _
    exact mul_self_nonneg _
  have hip_pos_of_ne_one {x : M₀} (hx : x ≠ 1) : 0 < ip x x := by
    apply lt_of_le_of_ne (hip_nonneg x)
    intro h0
    apply hx
    apply hemb_inj
    funext i
    rw [hemb_one]
    have hsum0 : ∑ j : Fin p, ∑ r : Fin s, emb (θ^[j.val] x) r * emb (θ^[j.val] x) r = 0 := h0.symm
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun r _ => mul_self_nonneg _)).mp hsum0 ⟨0, hp.pos⟩ (Finset.mem_univ _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_self_nonneg _)).mp hj0 i
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp hi0
  have hip_lt_of_eq_norm {x y : M₀} (hne : x ≠ y) (hnorm : ip x x = ip y y) :
      ip x y < ip x x := by
    have hdiff : x * y⁻¹ ≠ 1 := fun h => hne (eq_of_mul_inv_eq_one h)
    have hpos := hip_pos_of_ne_one hdiff
    have hexp : ip (x * y⁻¹) (x * y⁻¹) = ip x x + ip y y - 2 * ip x y := by
      rw [hip_mul_left, hip_mul_right, hip_mul_right, hip_inv_right, hip_inv_left,
        hip_inv_left, hip_inv_right, hip_comm y x]
      ring
    linarith
  -- Step 3: Build a' with ∏ θ^j a' = 1 and a' ≠ 1
  obtain ⟨a₀, ha₀⟩ := hθ_nt
  let prod_a₀ : M₀ := ∏ j : Fin p, θ^[j.val] a₀
  have hθ_prod_a₀ : θ prod_a₀ = prod_a₀ := by
    dsimp only [prod_a₀]
    rw [map_prod]
    conv_rhs => rw [← Equiv.prod_comp hshift]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Function.iterate_succ_apply' (⇑θ) j.val a₀]
    change θ^[j.val + 1] a₀ = θ^[(j.val + 1) % p] a₀
    by_cases hj : j.val + 1 < p
    · rw [Nat.mod_eq_of_lt hj]
    · have hjp : j.val + 1 = p := by omega
      rw [hjp, Nat.mod_self, hθ_ord]; rfl
  let a' : M₀ := a₀ ^ p * prod_a₀⁻¹
  have ha'_ne1 : a' ≠ 1 := by
    intro h1
    have hpow_eq : a₀ ^ p = prod_a₀ := eq_of_mul_inv_eq_one h1
    have hθ_pow : (θ a₀) ^ p = a₀ ^ p := by
      rw [← map_pow, hpow_eq, hθ_prod_a₀]
    have hdiff_pow : (θ a₀ * a₀⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, hθ_pow, mul_inv_cancel]
    exact htf (θ a₀ * a₀⁻¹) (fun h => ha₀ (eq_of_mul_inv_eq_one h)) p hp.pos hdiff_pow
  have hprod_a' : (∏ j : Fin p, θ^[j.val] a') = 1 := by
    have h1 : ∀ j : Fin p, θ^[j.val] a' = (θ^[j.val] a₀) ^ p * prod_a₀⁻¹ := by
      intro j
      dsimp only [a']
      rw [hθ_iter_mul]
      have hpow : ∀ n : ℕ, ∀ x : M₀, θ^[j.val] (x ^ n) = (θ^[j.val] x) ^ n := by
        intro n x; induction n with
        | zero =>
          rw [pow_zero, pow_zero]
          have hone : ∀ k : ℕ, θ^[k] (1 : M₀) = 1 := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk => simp [Function.iterate_succ_apply', ihk]
          exact hone j.val
        | succ n ihn => rw [pow_succ, pow_succ, hθ_iter_mul, ihn]
      have hinv_fix : θ^[j.val] prod_a₀⁻¹ = prod_a₀⁻¹ := by
        have hfix : ∀ n : ℕ, θ^[n] prod_a₀⁻¹ = prod_a₀⁻¹ := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_inv, hθ_prod_a₀]
        exact hfix j.val
      rw [hpow, hinv_fix]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    change prod_a₀ ^ p * (prod_a₀⁻¹) ^ p = 1
    rw [inv_pow, mul_inv_cancel]
  -- Step 4: Orbit of a' under θ.symm is pairwise distinct of equal norm
  let orb (j : Fin p) : M₀ := (θ.symm)^[j.val] a'
  have horb_norm (j : Fin p) : ip (orb j) (orb j) = ip a' a' := by
    dsimp only [orb]
    induction j.val with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hip_θ_symm, ih]
  have horb_inj : Function.Injective orb := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hne (Fin.ext h.symm)))
    let d := j.val - i.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < p := by omega
    have hfix_d : (θ.symm)^[d] a' = a' := by
      have h1 : (θ.symm)^[i.val] ((θ.symm)^[d] a') = (θ.symm)^[i.val] a' := by
        rw [← Function.iterate_add_apply, show i.val + d = j.val by omega]
        exact hij.symm
      exact (θ.symm.injective.iterate i.val) h1
    have hθ_symm_ord : ∀ m : M₀, (θ.symm)^[p] m = m := by
      intro m
      apply θ.injective.iterate p
      have hcomp : ∀ n : ℕ, ∀ z : M₀, θ^[n] ((θ.symm)^[n] z) = z := by
        intro n; induction n with
        | zero => intro z; rfl
        | succ n ihn =>
          intro z
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihn, θ.apply_symm_apply]
      rw [hcomp p m, hθ_ord]
    have hfix_1 : θ.symm a' = a' := by
      have hcop : Nat.Coprime d p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
      have hu_ex : ∃ u : ℕ, (u * d) % p = 1 := by
        let u0 : ℤ := Nat.gcdA d p % (p : ℤ)
        have hu0_nn : 0 ≤ u0 := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        refine ⟨u0.toNat, ?_⟩
        have hbez : (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p = 1 := by
          have h := Nat.gcd_eq_gcd_ab d p
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h.symm
        have hmodZ : ((u0.toNat * d : ℕ) : ℤ) % (p : ℤ) = 1 := by
          push_cast
          rw [Int.toNat_of_nonneg hu0_nn]
          dsimp only [u0]
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm (Nat.gcdA d p)]
          have : ((d : ℤ) * Nat.gcdA d p) % (p : ℤ) =
              ((d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p) % (p : ℤ) := by
            rw [Int.add_mul_emod_self_left]
          rw [this, hbez, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)]
        exact_mod_cast hmodZ
      obtain ⟨u, hu⟩ := hu_ex
      have hiter_fix : ∀ n : ℕ, (θ.symm)^[n * d] a' = a' := by
        intro n; induction n with
        | zero => simp
        | succ n ihn => rw [Nat.succ_mul, Function.iterate_add_apply, hfix_d, ihn]
      have hmod : ∀ n : ℕ, (θ.symm)^[n] a' = (θ.symm)^[n % p] a' := by
        intro n
        have hdiv := Nat.div_add_mod n p
        conv_lhs => rw [← hdiv, Function.iterate_add_apply]
        have hp_iter : ∀ q : ℕ, (θ.symm)^[p * q] ((θ.symm)^[n % p] a') = (θ.symm)^[n % p] a' := by
          intro q; induction q with
          | zero => simp
          | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hθ_symm_ord, ihq]
        exact hp_iter (n / p)
      have h := hiter_fix u
      rw [hmod (u * d), hu] at h
      simpa using h
    have hθ_fix : θ a' = a' := by
      have h := congrArg θ hfix_1; simpa using h.symm
    have hiter_θ : ∀ n : ℕ, θ^[n] a' = a' := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [Function.iterate_succ_apply', ihn, hθ_fix]
    have hap : a' ^ p = 1 := by
      have h := hprod_a'
      simp_rw [hiter_θ] at h
      simpa using h
    exact htf a' ha'_ne1 p hp.pos hap
  have hip_fixed (x : M₀) (hx : θ x = x) (j : Fin p) : ip x (orb j) = 0 := by
    have h1 : ∀ z : M₀, ip x z = ip x (θ z) := by
      intro z
      calc ip x z = ip (θ x) (θ z) := (hip_θ x z).symm
        _ = ip x (θ z) := by rw [hx]
    have h2 : ip x (orb j) = ip x a' := by
      dsimp only [orb]
      induction j.val with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← ih, h1 (θ.symm ((θ.symm)^[n] a')), θ.apply_symm_apply]
    rw [h2]
    have hsum : ∑ r : Fin p, ip x (θ^[r.val] a') = 0 := by
      have hprod := hip_prod_left Finset.univ (fun r : Fin p => θ^[r.val] a') x
      rw [hprod_a', hip_one_left] at hprod
      have heq : ∑ r : Fin p, ip x (θ^[r.val] a') = ∑ r : Fin p, ip (θ^[r.val] a') x :=
        Finset.sum_congr rfl fun r _ => hip_comm _ _
      rw [heq]; exact hprod.symm
    have hconst : ∀ r : Fin p, ip x (θ^[r.val] a') = ip x a' := by
      intro r
      induction r.val with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ← h1, ih]
    simp_rw [hconst] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact (mul_eq_zero.mp hsum).resolve_left hp_ne
  -- Step 5: Pick k minimizing ip (orb j) a' and define μ
  obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin p => ip (orb j) a')
    ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
  have hk_ne0 : k ≠ ⟨0, hp.pos⟩ := by
    intro hk0
    subst hk0
    let one_p : Fin p := ⟨1, hp.one_lt⟩
    have h10 : one_p ≠ ⟨0, hp.pos⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [one_p] at hv
      omega
    have hlt := hip_lt_of_eq_norm (fun h => h10 (horb_inj h)) (by rw [horb_norm, horb_norm])
    have hle := hk_min one_p (Finset.mem_univ _)
    change ip a' a' ≤ ip (orb one_p) a' at hle
    change ip (orb one_p) a' < ip (orb one_p) (orb one_p) at hlt
    rw [horb_norm] at hlt
    linarith
  have hip_abs_le (i j : Fin p) : |ip (orb i) (orb j)| ≤ ip a' a' := by
    have h1 := hip_nonneg (orb i * orb j)
    have h2 := hip_nonneg (orb i * (orb j)⁻¹)
    rw [hip_mul_left, hip_mul_right, hip_mul_right, horb_norm, horb_norm, hip_comm (orb j)] at h1
    rw [hip_mul_left, hip_mul_right, hip_mul_right, hip_inv_left, hip_inv_right, hip_inv_left,
      hip_inv_right, horb_norm, horb_norm, hip_comm (orb j)] at h2
    rw [abs_le]
    constructor <;> linarith
  let B : ℤ := 2 * ip a' a' + 1
  let μ (x : M₀) : ℤ := B * ip x a' - ip x (orb k)
  refine ⟨a', k, μ, ha'_ne1, hk_ne0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only [μ]; rw [hip_mul_left, hip_mul_left]; ring
  · dsimp only [μ]; rw [hip_one_left, hip_one_left]; ring
  · intro x hx
    dsimp only [μ]
    have h0 : ip x a' = 0 := hip_fixed x hx ⟨0, hp.pos⟩
    have hk0 : ip x (orb k) = 0 := hip_fixed x hx k
    rw [h0, hk0]; ring
  · intro j hj0
    dsimp only [μ]
    have hlt : ip (orb j) a' < ip a' a' := by
      have h := hip_lt_of_eq_norm (fun heq => hj0 (horb_inj heq)) (by rw [horb_norm, horb_norm])
      rw [horb_norm] at h
      exact h
    have hb1 := abs_le.mp (hip_abs_le j k)
    have hb2 : -ip a' a' ≤ ip a' (orb k) ∧ ip a' (orb k) ≤ ip a' a' :=
      abs_le.mp (hip_abs_le ⟨0, hp.pos⟩ k)
    have hnorm_pos : 0 < ip a' a' := hip_pos_of_ne_one ha'_ne1
    have hdiff : ip (orb j) a' + 1 ≤ ip a' a' := hlt
    have hB : B = 2 * ip a' a' + 1 := rfl
    nlinarith
  · intro j hjk
    dsimp only [μ]
    have hle : ip (orb k) a' ≤ ip (orb j) a' := hk_min j (Finset.mem_univ _)
    by_cases heq : ip (orb k) a' = ip (orb j) a'
    · rw [heq]
      have hlt : ip (orb j) (orb k) < ip (orb k) (orb k) := by
        have h := hip_lt_of_eq_norm (fun h => hjk (horb_inj h)) (by rw [horb_norm, horb_norm])
        rw [horb_norm] at h
        rw [horb_norm]
        exact h
      linarith
    · have hlt : ip (orb k) a' + 1 ≤ ip (orb j) a' := by omega
      have hb1 := abs_le.mp (hip_abs_le j k)
      have hb2 := abs_le.mp (hip_abs_le k k)
      have hnorm_pos : 0 < ip a' a' := hip_pos_of_ne_one ha'_ne1
      have hB : B = 2 * ip a' a' + 1 := rfl
      nlinarith

/-! ### Section 4c: Discrete valuation `valK : FractionRing (MonoidAlgebra (ZMod 2) M₀) → WithBot ℤ` -/

lemma exists_valuation_on_fractionRing {M₀ : Type} [CommGroup M₀]
    (hndM : ∀ a b : MonoidAlgebra (ZMod 2) M₀, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (μ : M₀ → ℤ) (hμ_mul : ∀ x y : M₀, μ (x * y) = μ x + μ y) (hμ_one : μ 1 = 0) :
    haveI : NoZeroDivisors (MonoidAlgebra (ZMod 2) M₀) :=
      ⟨fun {a b} hab => by by_contra h; push Not at h; exact hndM a b h.1 h.2 hab⟩
    haveI : Nontrivial (MonoidAlgebra (ZMod 2) M₀) := ⟨⟨1, 0, fun h => by
      have h1 := congrArg (fun f : MonoidAlgebra (ZMod 2) M₀ => f.coeff 1) h
      simp [MonoidAlgebra.coeff_one_one] at h1⟩⟩
    haveI : IsDomain (MonoidAlgebra (ZMod 2) M₀) := NoZeroDivisors.to_isDomain _
    ∃ valK : FractionRing (MonoidAlgebra (ZMod 2) M₀) → WithBot ℤ,
      valK 0 = ⊥ ∧
      (∀ x, valK x = ⊥ ↔ x = 0) ∧
      (∀ m : M₀, valK (algebraMap _ _ (MonoidAlgebra.single m (1 : ZMod 2))) = (μ m : WithBot ℤ)) ∧
      (∀ t : M₀, t ≠ 1 → μ t = 0 →
        valK (algebraMap _ _ (1 + MonoidAlgebra.single t (1 : ZMod 2))) = (0 : WithBot ℤ)) ∧
      (∀ x y, valK (x * y) = valK x + valK y) ∧
      (∀ x y, valK (x + y) ≤ max (valK x) (valK y)) ∧
      (∀ x, valK (-x) = valK x) ∧
      (∀ x y, valK y < valK x → valK (x + y) = valK x) := by
  classical
  let R := MonoidAlgebra (ZMod 2) M₀
  haveI : NoZeroDivisors R :=
    ⟨fun {a b} hab => by by_contra h; push Not at h; exact hndM a b h.1 h.2 hab⟩
  haveI : Nontrivial R := ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun f : R => f.coeff 1) h
    simp [MonoidAlgebra.coeff_one_one] at h1⟩⟩
  haveI : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let valR (f : R) : WithBot ℤ := f.coeff.support.sup (fun m => (μ m : WithBot ℤ))
  have hvalR_zero : valR 0 = ⊥ := by simp [valR]
  have hvalR_bot (f : R) : valR f = ⊥ ↔ f = 0 := by
    constructor
    · intro h
      have hsupp : f.coeff.support = ∅ := by
        by_contra hne
        obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hle : (μ m : WithBot ℤ) ≤ valR f := Finset.le_sup (f := fun x => (μ x : WithBot ℤ)) hm
        rw [h] at hle
        exact not_le_of_gt (WithBot.bot_lt_coe (μ m)) hle
      exact MonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hsupp)
    · rintro rfl; exact hvalR_zero
  have hvalR_coe (f : R) (hf : f ≠ 0) : ∃ n : ℤ, valR f = (n : WithBot ℤ) ∧
      (∃ m ∈ f.coeff.support, μ m = n) ∧ (∀ m ∈ f.coeff.support, μ m ≤ n) := by
    have hne : f.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hf (MonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hemp))
    obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image f.coeff.support μ hne
    refine ⟨μ m₀, ?_, ⟨m₀, hm₀, rfl⟩, hmax⟩
    apply le_antisymm
    · exact Finset.sup_le fun m hm => WithBot.coe_le_coe.mpr (hmax m hm)
    · exact Finset.le_sup (f := fun x => (μ x : WithBot ℤ)) hm₀
  have hvalR_add (f g : R) : valR (f + g) ≤ max (valR f) (valR g) := by
    apply Finset.sup_le
    intro m hm
    have hsub : m ∈ f.coeff.support ∨ m ∈ g.coeff.support :=
      Finset.mem_union.mp (Finsupp.support_add hm)
    rcases hsub with hf | hg
    · exact le_trans (Finset.le_sup (f := fun x => (μ x : WithBot ℤ)) hf) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun x => (μ x : WithBot ℤ)) hg) (le_max_right _ _)
  have hvalR_mul (f g : R) : valR (f * g) = valR f + valR g := by
    by_cases hf : f = 0
    · subst hf; simp [hvalR_zero]
    by_cases hg : g = 0
    · subst hg; simp [hvalR_zero]
    obtain ⟨nf, hnf, ⟨mf, hmf, hμmf⟩, hle_f⟩ := hvalR_coe f hf
    obtain ⟨ng, hng, ⟨mg, hmg, hμmg⟩, hle_g⟩ := hvalR_coe g hg
    rw [hnf, hng, ← WithBot.coe_add]
    apply le_antisymm
    · apply Finset.sup_le
      intro m hm
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hm
      simp only [Finsupp.sum] at hm
      obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_ne
      have hxy : x * y = m := by
        by_contra hne; exact hy_ne (if_neg hne)
      rw [← hxy, hμ_mul]
      exact WithBot.coe_le_coe.mpr (add_le_add (hle_f x hx_mem) (hle_g y hy_mem))
    · -- Top-degree parts f_top and g_top multiply to a nonzero element at degree nf + ng
      let f_top : R := MonoidAlgebra.ofCoeff (f.coeff.filter (fun x => μ x = nf))
      let g_top : R := MonoidAlgebra.ofCoeff (g.coeff.filter (fun x => μ x = ng))
      have hft_ne : f_top ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : R => r.coeff mf) h0
        simp only [f_top, MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Finsupp.filter_apply, hμmf, ↓reduceIte] at hc
        exact (Finsupp.mem_support_iff.mp hmf) hc
      have hgt_ne : g_top ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : R => r.coeff mg) h0
        simp only [g_top, MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Finsupp.filter_apply, hμmg, ↓reduceIte] at hc
        exact (Finsupp.mem_support_iff.mp hmg) hc
      have hprod_ne : f_top * g_top ≠ 0 := hndM f_top g_top hft_ne hgt_ne
      have hprod_supp : (f_top * g_top).coeff.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hprod_ne (MonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hemp))
      obtain ⟨m₀, hm₀⟩ := hprod_supp
      have hm₀_coeff : (f_top * g_top).coeff m₀ ≠ 0 := Finsupp.mem_support_iff.mp hm₀
      have hμm₀ : μ m₀ = nf + ng := by
        rw [MonoidAlgebra.coeff_mul] at hm₀_coeff
        simp only [Finsupp.sum] at hm₀_coeff
        obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm₀_coeff
        obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_ne
        have hxy : x * y = m₀ := by by_contra hne; exact hy_ne (if_neg hne)
        have hx : μ x = nf := (Finsupp.mem_support_iff.mp hx_mem |> fun h => by
          simp only [f_top, Finsupp.filter_apply] at h
          by_contra hne; exact h (if_neg hne))
        have hy : μ y = ng := (Finsupp.mem_support_iff.mp hy_mem |> fun h => by
          simp only [g_top, Finsupp.filter_apply] at h
          by_contra hne; exact h (if_neg hne))
        rw [← hxy, hμ_mul, hx, hy]
      -- At m₀, (f * g).coeff m₀ = (f_top * g_top).coeff m₀ ≠ 0!
      have hfg_eq : (f * g).coeff m₀ = (f_top * g_top).coeff m₀ := by
        rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
        simp only [Finsupp.sum, ← Finset.sum_product']
        have hsub : (f_top.coeff.support ×ˢ g_top.coeff.support) ⊆ (f.coeff.support ×ˢ g.coeff.support) := by
          intro ⟨x, y⟩ hxy
          rw [Finset.mem_product] at hxy ⊢
          refine ⟨?_, ?_⟩
          · have h := Finsupp.mem_support_iff.mp hxy.1
            simp only [f_top, Finsupp.filter_apply] at h
            rw [Finsupp.mem_support_iff]
            intro h0; exact h (by simp [h0])
          · have h := Finsupp.mem_support_iff.mp hxy.2
            simp only [g_top, Finsupp.filter_apply] at h
            rw [Finsupp.mem_support_iff]
            intro h0; exact h (by simp [h0])
        symm
        apply Finset.sum_subset_zero_on_sdiff hsub
        · intro ⟨x, y⟩ hmem
          rw [Finset.mem_sdiff, Finset.mem_product] at hmem
          by_cases hxy : x * y = m₀
          · exfalso
            apply hmem.2
            rw [Finset.mem_product]
            have hle1 : μ x ≤ nf := hle_f x hmem.1.1
            have hle2 : μ y ≤ ng := hle_g y hmem.1.2
            have hsum : μ x + μ y = nf + ng := by rw [← hμ_mul, hxy, hμm₀]
            have hx : μ x = nf := by omega
            have hy : μ y = ng := by omega
            refine ⟨?_, ?_⟩
            · rw [Finsupp.mem_support_iff]
              simp only [f_top, Finsupp.filter_apply, hx, ↓reduceIte]
              exact Finsupp.mem_support_iff.mp hmem.1.1
            · rw [Finsupp.mem_support_iff]
              simp only [g_top, Finsupp.filter_apply, hy, ↓reduceIte]
              exact Finsupp.mem_support_iff.mp hmem.1.2
          · exact if_neg hxy
        · intro ⟨x, y⟩ hxy
          rw [Finset.mem_product] at hxy
          have hx : μ x = nf := by
            have h := Finsupp.mem_support_iff.mp hxy.1
            simp only [f_top, Finsupp.filter_apply] at h
            by_contra hne; exact h (if_neg hne)
          have hy : μ y = ng := by
            have h := Finsupp.mem_support_iff.mp hxy.2
            simp only [g_top, Finsupp.filter_apply] at h
            by_contra hne; exact h (if_neg hne)
          simp only [f_top, g_top, Finsupp.filter_apply, hx, hy, ↓reduceIte]
      have hm₀_fg : m₀ ∈ (f * g).coeff.support :=
        Finsupp.mem_support_iff.mpr (hfg_eq ▸ hm₀_coeff)
      rw [← hμm₀]
      exact Finset.le_sup (f := fun x => (μ x : WithBot ℤ)) hm₀_fg
  -- Extend valR to K = FractionRing R
  let valInt (f : R) : ℤ :=
    if hf : f = 0 then 0 else Classical.choose (hvalR_coe f hf)
  have hvalInt_spec (f : R) (hf : f ≠ 0) : valR f = (valInt f : WithBot ℤ) := by
    dsimp only [valInt]; rw [dif_neg hf]; exact (Classical.choose_spec (hvalR_coe f hf)).1
  have hvalInt_mul (f g : R) (hf : f ≠ 0) (hg : g ≠ 0) :
      valInt (f * g) = valInt f + valInt g := by
    have hfg : f * g ≠ 0 := hndM f g hf hg
    have h := hvalR_mul f g
    rw [hvalInt_spec (f * g) hfg, hvalInt_spec f hf, hvalInt_spec g hg, ← WithBot.coe_add] at h
    exact WithBot.coe_injective h
  let valK (x : K) : WithBot ℤ :=
    if hx : x = 0 then ⊥
    else
      let pair := Classical.choose (IsLocalization.surj (nonZeroDivisors R) x)
      ((valInt pair.1 - valInt pair.2.1 : ℤ) : WithBot ℤ)
  have hvalK_zero : valK 0 = ⊥ := dif_pos rfl
  have hvalK_bot (x : K) : valK x = ⊥ ↔ x = 0 := by
    by_cases hx : x = 0
    · simp [hx, hvalK_zero]
    · simp only [valK, dif_neg hx, hx, iff_false]
      exact WithBot.coe_ne_bot
  have hvalK_eq (x : K) (a b : R) (hb : b ≠ 0)
      (h : x * algebraMap R K b = algebraMap R K a) :
      valK x + valR b = valR a := by
    by_cases hx : x = 0
    · subst hx
      rw [zero_mul] at h
      have ha : a = 0 := IsFractionRing.injective R K (h.symm.trans (map_zero _).symm)
      subst ha; simp [hvalK_zero, hvalR_zero]
    · have ha : a ≠ 0 := by
        intro ha0; subst ha0; rw [map_zero] at h
        have hbK : algebraMap R K b ≠ 0 :=
          fun hb0 => hb (IsFractionRing.injective R K (hb0.trans (map_zero _).symm))
        exact hx ((mul_eq_zero.mp h).resolve_right hbK)
      let pair := Classical.choose (IsLocalization.surj (nonZeroDivisors R) x)
      have hpair : x * algebraMap R K pair.2.1 = algebraMap R K pair.1 :=
        Classical.choose_spec (IsLocalization.surj (nonZeroDivisors R) x)
      have hp2_ne : pair.2.1 ≠ 0 := nonZeroDivisors.ne_zero pair.2.2
      have hp1_ne : pair.1 ≠ 0 := by
        intro hp1; rw [hp1, map_zero] at hpair
        have hbK : algebraMap R K pair.2.1 ≠ 0 :=
          fun hb0 => hp2_ne (IsFractionRing.injective R K (hb0.trans (map_zero _).symm))
        exact hx ((mul_eq_zero.mp hpair).resolve_right hbK)
      have hcross : pair.1 * b = a * pair.2.1 := by
        apply IsFractionRing.injective R K
        rw [map_mul, map_mul, ← hpair, ← h]
        ring
      have hv_eq : valInt pair.1 + valInt b = valInt a + valInt pair.2.1 := by
        rw [← hvalInt_mul pair.1 b hp1_ne hb, ← hvalInt_mul a pair.2.1 ha hp2_ne, hcross]
      have hvalK_x : valK x = ((valInt pair.1 - valInt pair.2.1 : ℤ) : WithBot ℤ) := by
        dsimp only [valK]; rw [dif_neg hx]
      rw [hvalK_x, hvalInt_spec b hb, hvalInt_spec a ha, ← WithBot.coe_add]
      congr 1; linarith
  have hvalK_alg (f : R) : valK (algebraMap R K f) = valR f := by
    have h := hvalK_eq (algebraMap R K f) f 1 one_ne_zero (by simp)
    have h1 : valR (1 : R) = (0 : WithBot ℤ) := by
      have h1s : (1 : R).coeff.support = {1} := by
        rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero _ one_ne_zero]
      simp [valR, h1s, hμ_one]
    rw [h1] at h
    simpa using h
  have hvalK_single (m : M₀) :
      valK (algebraMap R K (MonoidAlgebra.single m (1 : ZMod 2))) = (μ m : WithBot ℤ) := by
    rw [hvalK_alg]
    have hs : (MonoidAlgebra.single m (1 : ZMod 2)).coeff.support = {m} := by
      rw [MonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero _ one_ne_zero]
    simp [valR, hs]
  have hvalK_one_add (t : M₀) (ht : t ≠ 1) (hμt : μ t = 0) :
      valK (algebraMap R K (1 + MonoidAlgebra.single t (1 : ZMod 2))) = (0 : WithBot ℤ) := by
    rw [hvalK_alg]
    let f : R := 1 + MonoidAlgebra.single t (1 : ZMod 2)
    have hf1 : f.coeff 1 = 1 := by
      dsimp only [f]
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      simp [ht]
    have hft : f.coeff t = 1 := by
      dsimp only [f]
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      simp [ht.symm]
    have hsub : f.coeff.support ⊆ {1, t} := by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      apply hx
      dsimp only [f]
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      simp [Ne.symm hne.1, Ne.symm hne.2]
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
      · simp [hμ_one]
      · rw [Finset.mem_singleton.mp hx']; simp [hμt]
    · have hm1 : (1 : M₀) ∈ f.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hf1]; exact one_ne_zero)
      have hle := Finset.le_sup (f := fun x => (μ x : WithBot ℤ)) hm1
      rw [hμ_one] at hle
      exact hle
  have hvalK_mul (x y : K) : valK (x * y) = valK x + valK y := by
    obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors R) x
    obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors R) y
    have hb1 : b₁.1 ≠ 0 := nonZeroDivisors.ne_zero b₁.2
    have hb2 : b₂.1 ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    have hxy : (x * y) * algebraMap R K (b₁.1 * b₂.1) = algebraMap R K (a₁ * a₂) := by
      rw [map_mul, map_mul, ← h₁, ← h₂]; ring
    have e1 := hvalK_eq x a₁ b₁.1 hb1 h₁
    have e2 := hvalK_eq y a₂ b₂.1 hb2 h₂
    have e3 := hvalK_eq (x * y) (a₁ * a₂) (b₁.1 * b₂.1) (hndM b₁.1 b₂.1 hb1 hb2) hxy
    rw [hvalR_mul, hvalR_mul] at e3
    by_cases hx : x = 0
    · subst hx; simp [hvalK_zero]
    by_cases hy : y = 0
    · subst hy; simp [hvalK_zero]
    have hxy_ne : x * y ≠ 0 := mul_ne_zero hx hy
    obtain ⟨vx, hvx⟩ := WithBot.ne_bot_iff_exists.mp (mt (hvalK_bot x).mp hx)
    obtain ⟨vy, hvy⟩ := WithBot.ne_bot_iff_exists.mp (mt (hvalK_bot y).mp hy)
    obtain ⟨vxy, hvxy⟩ := WithBot.ne_bot_iff_exists.mp (mt (hvalK_bot (x * y)).mp hxy_ne)
    rw [← hvx, hvalInt_spec b₁.1 hb1] at e1
    rw [← hvy, hvalInt_spec b₂.1 hb2] at e2
    rw [← hvxy, hvalInt_spec b₁.1 hb1, hvalInt_spec b₂.1 hb2] at e3
    rw [← hvx, ← hvy, ← hvxy, ← WithBot.coe_add]
    have ha1_ne : a₁ ≠ 0 := fun h => by
      subst h; rw [hvalR_zero, ← WithBot.coe_add] at e1; exact WithBot.coe_ne_bot e1
    have ha2_ne : a₂ ≠ 0 := fun h => by
      subst h; rw [hvalR_zero, ← WithBot.coe_add] at e2; exact WithBot.coe_ne_bot e2
    rw [hvalInt_spec a₁ ha1_ne] at e1 e3
    rw [hvalInt_spec a₂ ha2_ne] at e2 e3
    simp only [← WithBot.coe_add] at e1 e2 e3
    have i1 := WithBot.coe_injective e1
    have i2 := WithBot.coe_injective e2
    have i3 := WithBot.coe_injective e3
    congr 1; linarith
  have hvalK_add (x y : K) : valK (x + y) ≤ max (valK x) (valK y) := by
    obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors R) x
    obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors R) y
    have hb1 : b₁.1 ≠ 0 := nonZeroDivisors.ne_zero b₁.2
    have hb2 : b₂.1 ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    have hxy : (x + y) * algebraMap R K (b₁.1 * b₂.1) = algebraMap R K (a₁ * b₂.1 + a₂ * b₁.1) := by
      rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring
    have e1 := hvalK_eq x a₁ b₁.1 hb1 h₁
    have e2 := hvalK_eq y a₂ b₂.1 hb2 h₂
    have e3 := hvalK_eq (x + y) (a₁ * b₂.1 + a₂ * b₁.1) (b₁.1 * b₂.1) (hndM b₁.1 b₂.1 hb1 hb2) hxy
    have hle := hvalR_add (a₁ * b₂.1) (a₂ * b₁.1)
    rw [← e3, hvalR_mul, hvalR_mul, hvalR_mul, ← e1, ← e2] at hle
    have hle' : valK (x + y) + (valR b₁.1 + valR b₂.1) ≤
        max (valK x + (valR b₁.1 + valR b₂.1)) (valK y + (valR b₁.1 + valR b₂.1)) := by
      calc valK (x + y) + (valR b₁.1 + valR b₂.1)
          ≤ max (valK x + valR b₁.1 + valR b₂.1) (valK y + valR b₂.1 + valR b₁.1) := hle
        _ = max (valK x + (valR b₁.1 + valR b₂.1)) (valK y + (valR b₁.1 + valR b₂.1)) := by
            rw [add_assoc, add_assoc, add_comm (valR b₂.1) (valR b₁.1)]
    rw [hvalInt_spec b₁.1 hb1, hvalInt_spec b₂.1 hb2, ← WithBot.coe_add] at hle'
    cases h1 : valK (x + y) with
    | bot => exact bot_le
    | coe vxy =>
      rw [h1] at hle'
      cases h2 : max (valK x) (valK y) with
      | bot =>
        have hx0 : valK x = ⊥ := eq_bot_iff.mpr ((le_max_left _ _).trans_eq h2)
        have hy0 : valK y = ⊥ := eq_bot_iff.mpr ((le_max_right _ _).trans_eq h2)
        rw [hx0, hy0] at hle'
        simp only [WithBot.bot_add, max_self, ← WithBot.coe_add] at hle'
        exact (not_le_of_gt (WithBot.bot_lt_coe _) hle').elim
      | coe vm =>
        have hle_max : max (valK x + ((valInt b₁.1 + valInt b₂.1 : ℤ) : WithBot ℤ))
            (valK y + ((valInt b₁.1 + valInt b₂.1 : ℤ) : WithBot ℤ)) ≤
            ((vm + (valInt b₁.1 + valInt b₂.1) : ℤ) : WithBot ℤ) := by
          apply max_le
          · have hxm : valK x ≤ (vm : WithBot ℤ) := (le_max_left _ _).trans_eq h2
            cases hx' : valK x with
            | bot => simp
            | coe vx =>
              rw [hx'] at hxm
              rw [← WithBot.coe_add, WithBot.coe_le_coe]
              linarith [WithBot.coe_le_coe.mp hxm]
          · have hym : valK y ≤ (vm : WithBot ℤ) := (le_max_right _ _).trans_eq h2
            cases hy' : valK y with
            | bot => simp
            | coe vy =>
              rw [hy'] at hym
              rw [← WithBot.coe_add, WithBot.coe_le_coe]
              linarith [WithBot.coe_le_coe.mp hym]
        have hfin := hle'.trans hle_max
        rw [← WithBot.coe_add, WithBot.coe_le_coe] at hfin
        rw [WithBot.coe_le_coe]
        linarith
  have hvalK_neg (x : K) : valK (-x) = valK x := by
    have h1 : valK (-1 : K) = (0 : WithBot ℤ) := by
      have hsq : (-1 : K) * (-1 : K) = 1 := by ring
      have h1k : valK (1 : K) = (0 : WithBot ℤ) := by
        have := hvalK_single 1
        rw [hμ_one, ← MonoidAlgebra.one_def, map_one] at this
        exact this
      have hm := hvalK_mul (-1 : K) (-1 : K)
      rw [hsq, h1k] at hm
      cases h : valK (-1 : K) with
      | bot => rw [h] at hm; simp at hm
      | coe v =>
        rw [h, ← WithBot.coe_add] at hm
        have hv : v + v = 0 := WithBot.coe_injective hm.symm
        have hv0 : v = 0 := by omega
        subst hv0; rfl
    calc valK (-x) = valK ((-1 : K) * x) := by rw [neg_one_mul]
      _ = valK (-1 : K) + valK x := hvalK_mul (-1) x
      _ = (0 : WithBot ℤ) + valK x := by rw [h1]
      _ = valK x := by cases valK x <;> simp
  have hvalK_ultra (x y : K) (hlt : valK y < valK x) : valK (x + y) = valK x := by
    apply le_antisymm
    · exact (hvalK_add x y).trans (max_le le_rfl (le_of_lt hlt))
    · by_contra hnot
      have hlt' : valK (x + y) < valK x := lt_of_not_ge hnot
      have hback : valK x ≤ max (valK (x + y)) (valK (-y)) := by
        have h := hvalK_add (x + y) (-y)
        rwa [add_neg_cancel_right] at h
      rw [hvalK_neg] at hback
      exact not_lt_of_ge hback (max_lt hlt' hlt)
  exact ⟨valK, hvalK_zero, hvalK_bot, hvalK_single, hvalK_one_add, hvalK_mul, hvalK_add, hvalK_neg, hvalK_ultra⟩

/-! ### Section 5: Explicit `p × p` representation, ultrametric ping-pong, and `OMA.disproof` -/

lemma ultrametric_pingpong_free {K₀ : Type} [Field K₀]
    (valK : K₀ → WithBot ℤ)
    (hvalK_zero : valK 0 = ⊥)
    (hvalK_bot : ∀ x : K₀, valK x = ⊥ ↔ x = 0)
    (hvalK_mul : ∀ x y : K₀, valK (x * y) = valK x + valK y)
    (hvalK_add : ∀ x y : K₀, valK (x + y) ≤ max (valK x) (valK y))
    (hvalK_ultra : ∀ x y : K₀, valK y < valK x → valK (x + y) = valK x)
    {p : ℕ} (hp : p.Prime)
    (k : Fin p) (hk0 : k ≠ ⟨0, hp.pos⟩)
    (d : Fin p → K₀) (v : Fin p → ℤ)
    (hv_d : ∀ j : Fin p, valK (d j) = (v j : WithBot ℤ))
    (hv_max : ∀ j : Fin p, j ≠ ⟨0, hp.pos⟩ → v j < v ⟨0, hp.pos⟩)
    (hv_min : ∀ j : Fin p, j ≠ k → v k < v j)
    (t_K : K₀) (hval_t : valK t_K = (0 : WithBot ℤ))
    (J_mat : Matrix (Fin p) (Fin p) K₀)
    (hJ_val : ∀ i j : Fin p, valK (J_mat i j) = (0 : WithBot ℤ))
    (B_mat : Matrix (Fin p) (Fin p) K₀)
    (hB_def : ∀ i j : Fin p, B_mat i j =
      if i.val = (j.val + 1) % p then (if j.val + 1 < p then (1 : K₀) else t_K) else 0)
    (hJh : J_mat * (1 + B_mat) = 1)
    (hhJ : (1 + B_mat) * J_mat = 1) :
    let A : Matrix (Fin p) (Fin p) K₀ := Matrix.diagonal d
    let A_inv : Matrix (Fin p) (Fin p) K₀ := Matrix.diagonal (fun j => (d j)⁻¹)
    let h_mat : Matrix (Fin p) (Fin p) K₀ := 1 + B_mat
    let g : Matrix (Fin p) (Fin p) K₀ := J_mat * A * h_mat
    let g_inv : Matrix (Fin p) (Fin p) K₀ := J_mat * A_inv * h_mat
    let D : ℤ := v ⟨0, hp.pos⟩ - v k
    let N : ℕ := D.toNat + 1
    let u : Matrix (Fin p) (Fin p) K₀ := A ^ N
    let u_inv : Matrix (Fin p) (Fin p) K₀ := A_inv ^ N
    let w : Matrix (Fin p) (Fin p) K₀ := g * u * g_inv
    let w_inv : Matrix (Fin p) (Fin p) K₀ := g * u_inv * g_inv
    let evalLetter : Bool × Bool → Matrix (Fin p) (Fin p) K₀ := fun c =>
      match c with
      | (true, true) => u
      | (true, false) => u_inv
      | (false, true) => w
      | (false, false) => w_inv
    ∀ L : List (Bool × Bool), L ≠ [] → FreeGroup.IsReduced L →
      (L.map evalLetter).prod ≠ 1 := by
  classical
  intro A A_inv h_mat g g_inv D N u u_inv w w_inv evalLetter
  -- Basic valuation helpers
  have hvalK_one : valK (1 : K₀) = (0 : WithBot ℤ) := by
    obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp (mt (hvalK_bot 1).mp one_ne_zero)
    have h := hvalK_mul 1 1
    rw [mul_one, ← hz, ← WithBot.coe_add] at h
    have hz0 : z = 0 := by linarith [WithBot.coe_injective h]
    rw [← hz, hz0]; rfl
  have hd_ne : ∀ j : Fin p, d j ≠ 0 := fun j h0 => by
    have h := hv_d j; rw [h0, hvalK_zero] at h; exact WithBot.coe_ne_bot h.symm
  have hvalK_inv_d : ∀ j : Fin p, valK (d j)⁻¹ = ((-v j : ℤ) : WithBot ℤ) := by
    intro j
    have hne : (d j)⁻¹ ≠ 0 := inv_ne_zero (hd_ne j)
    obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp (mt (hvalK_bot _).mp hne)
    have h := hvalK_mul (d j) (d j)⁻¹
    rw [mul_inv_cancel₀ (hd_ne j), hvalK_one, hv_d j, ← hz, ← WithBot.coe_add] at h
    have hz_eq : z = -v j := by linarith [WithBot.coe_injective h.symm]
    rw [← hz, hz_eq]
  have hvalK_pow_d : ∀ (j : Fin p) (n : ℕ), valK ((d j) ^ n) = (((n : ℤ) * v j : ℤ) : WithBot ℤ) := by
    intro j n; induction n with
    | zero => simp [hvalK_one]
    | succ n ih =>
      rw [pow_succ, hvalK_mul, ih, hv_d j, ← WithBot.coe_add]
      congr 1; push_cast; ring
  have hvalK_pow_dinv : ∀ (j : Fin p) (n : ℕ),
      valK (((d j)⁻¹) ^ n) = ((-(n : ℤ) * v j : ℤ) : WithBot ℤ) := by
    intro j n; induction n with
    | zero => simp [hvalK_one]
    | succ n ih =>
      rw [pow_succ, hvalK_mul, ih, hvalK_inv_d j, ← WithBot.coe_add]
      congr 1; push_cast; ring
  have hvalK_sum_lt : ∀ {ι : Type} (S : Finset ι) (f : ι → K₀) (B : ℤ),
      (∀ i ∈ S, valK (f i) < (B : WithBot ℤ)) → valK (∑ i ∈ S, f i) < (B : WithBot ℤ) := by
    intro ι S f B h
    induction S using Finset.induction with
    | empty => simp [hvalK_zero, WithBot.bot_lt_coe]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hvalK_add _ _).trans_lt
        (max_lt (h a (Finset.mem_insert_self a s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
  -- Basic algebraic identities among A, A_inv, g, g_inv, u, u_inv, w, w_inv
  have hAA_inv : A * A_inv = 1 := by
    ext i j
    simp only [A, A_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (hd_ne i)
    · rfl
  have hA_invA : A_inv * A = 1 := by
    ext i j
    simp only [A, A_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact inv_mul_cancel₀ (hd_ne i)
    · rfl
  have hgg_inv : g * g_inv = 1 := by
    dsimp only [g, g_inv]
    calc J_mat * A * h_mat * (J_mat * A_inv * h_mat)
        = J_mat * A * (h_mat * J_mat) * A_inv * h_mat := by simp [Matrix.mul_assoc]
      _ = J_mat * (A * A_inv) * h_mat := by rw [hhJ]; simp [Matrix.mul_assoc]
      _ = J_mat * h_mat := by rw [hAA_inv]; simp
      _ = 1 := hJh
  have hg_invg : g_inv * g = 1 := by
    dsimp only [g, g_inv]
    calc J_mat * A_inv * h_mat * (J_mat * A * h_mat)
        = J_mat * A_inv * (h_mat * J_mat) * A * h_mat := by simp [Matrix.mul_assoc]
      _ = J_mat * (A_inv * A) * h_mat := by rw [hhJ]; simp [Matrix.mul_assoc]
      _ = J_mat * h_mat := by rw [hA_invA]; simp
      _ = 1 := hJh
  have hu_diag : u = Matrix.diagonal (fun j => (d j) ^ N) := by
    dsimp only [u, A]; rw [Matrix.diagonal_pow]; rfl
  have hu_inv_diag : u_inv = Matrix.diagonal (fun j => ((d j)⁻¹) ^ N) := by
    dsimp only [u_inv, A_inv]; rw [Matrix.diagonal_pow]; rfl
  have huu_inv : u * u_inv = 1 := by
    rw [hu_diag, hu_inv_diag]
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [← mul_pow, mul_inv_cancel₀ (hd_ne i), one_pow]
    · rfl
  have hu_invu : u_inv * u = 1 := by
    rw [hu_diag, hu_inv_diag]
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [← mul_pow, inv_mul_cancel₀ (hd_ne i), one_pow]
    · rfl
  have hww_inv : w * w_inv = 1 := by
    dsimp only [w, w_inv]
    calc g * u * g_inv * (g * u_inv * g_inv)
        = g * u * (g_inv * g) * u_inv * g_inv := by simp [Matrix.mul_assoc]
      _ = g * (u * u_inv) * g_inv := by rw [hg_invg]; simp [Matrix.mul_assoc]
      _ = g * g_inv := by rw [huu_inv]; simp
      _ = 1 := hgg_inv
  have hw_invw : w_inv * w = 1 := by
    dsimp only [w, w_inv]
    calc g * u_inv * g_inv * (g * u * g_inv)
        = g * u_inv * (g_inv * g) * u * g_inv := by simp [Matrix.mul_assoc]
      _ = g * (u_inv * u) * g_inv := by rw [hg_invg]; simp [Matrix.mul_assoc]
      _ = g * g_inv := by rw [hu_invu]; simp
      _ = 1 := hgg_inv
  have heval_cancel : ∀ b s : Bool, evalLetter (b, s) * evalLetter (b, !s) = 1 := by
    intro b s; cases b <;> cases s
    · exact hw_invw
    · exact hww_inv
    · exact hu_invu
    · exact huu_inv
  -- Valuation inequalities for v, D, N
  let zero_p : Fin p := ⟨0, hp.pos⟩
  have hv_le_max : ∀ j : Fin p, v j ≤ v zero_p := fun j => by
    by_cases hj : j = zero_p
    · rw [hj]
    · exact le_of_lt (hv_max j hj)
  have hv_min_le : ∀ j : Fin p, v k ≤ v j := fun j => by
    by_cases hj : j = k
    · rw [hj]
    · exact le_of_lt (hv_min j hj)
  have hD_pos : 0 < D := by
    dsimp only [D]
    have := hv_max k hk0
    linarith
  have hN_cast : (N : ℤ) = D + 1 := by
    dsimp only [N]
    push_cast
    rw [Int.toNat_of_nonneg (le_of_lt hD_pos)]
  -- Next index modulo p and explicit entries of g and g_inv
  let next (j : Fin p) : Fin p := ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩
  let cB (j : Fin p) : K₀ := if j.val + 1 < p then (1 : K₀) else t_K
  have hnext_ne : ∀ j : Fin p, next j ≠ j := by
    intro j h
    have hv := congrArg Fin.val h
    dsimp only [next] at hv
    have hp2 := hp.two_le
    by_cases hj : j.val + 1 < p
    · rw [Nat.mod_eq_of_lt hj] at hv; omega
    · have hjp : j.val + 1 = p := by omega
      rw [hjp, Nat.mod_self] at hv; omega
  have hval_cB : ∀ j : Fin p, valK (cB j) = (0 : WithBot ℤ) := fun j => by
    dsimp only [cB]; split_ifs
    · exact hvalK_one
    · exact hval_t
  have hmul_h_entry : ∀ (M : Matrix (Fin p) (Fin p) K₀) (i j : Fin p),
      (M * h_mat) i j = M i j + M i (next j) * cB j := by
    intro M i j
    dsimp only [h_mat]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single (next j)]
    · rw [hB_def]; simp [next, cB]
    · intro r _ hr
      rw [hB_def]
      have hne : r.val ≠ (j.val + 1) % p := fun h => hr (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hg_entry : ∀ i j : Fin p,
      g i j = J_mat i j * d j + J_mat i (next j) * d (next j) * cB j := by
    intro i j
    dsimp only [g]
    rw [hmul_h_entry (J_mat * A) i j]
    simp only [A, Matrix.mul_diagonal]
  have hg_inv_entry : ∀ i j : Fin p,
      g_inv i j = J_mat i j * (d j)⁻¹ + J_mat i (next j) * (d (next j))⁻¹ * cB j := by
    intro i j
    dsimp only [g_inv]
    rw [hmul_h_entry (J_mat * A_inv) i j]
    simp only [A_inv, Matrix.mul_diagonal]
  -- Entrywise valuations of g and g_inv
  have hval_g_le : ∀ i j : Fin p, valK (g i j) ≤ (v zero_p : WithBot ℤ) := by
    intro i j
    rw [hg_entry i j]
    apply (hvalK_add _ _).trans (max_le _ _)
    · rw [hvalK_mul, hJ_val, hv_d, zero_add]
      exact WithBot.coe_le_coe.mpr (hv_le_max j)
    · rw [hvalK_mul, hvalK_mul, hJ_val, hv_d, hval_cB, zero_add, add_zero]
      exact WithBot.coe_le_coe.mpr (hv_le_max (next j))
  have hval_g_0 : ∀ i : Fin p, valK (g i zero_p) = (v zero_p : WithBot ℤ) := by
    intro i
    rw [hg_entry i zero_p]
    have hv1 : valK (J_mat i zero_p * d zero_p) = (v zero_p : WithBot ℤ) := by
      rw [hvalK_mul, hJ_val, hv_d, zero_add]
    have hv2 : valK (J_mat i (next zero_p) * d (next zero_p) * cB zero_p) =
        (v (next zero_p) : WithBot ℤ) := by
      rw [hvalK_mul, hvalK_mul, hJ_val, hv_d, hval_cB, zero_add, add_zero]
    rw [hvalK_ultra]
    · exact hv1
    · rw [hv1, hv2, WithBot.coe_lt_coe]
      exact hv_max (next zero_p) (hnext_ne zero_p)
  have hval_g_k : ∀ i : Fin p, valK (g i k) = (v (next k) : WithBot ℤ) := by
    intro i
    rw [hg_entry i k, add_comm]
    have hv1 : valK (J_mat i k * d k) = (v k : WithBot ℤ) := by
      rw [hvalK_mul, hJ_val, hv_d, zero_add]
    have hv2 : valK (J_mat i (next k) * d (next k) * cB k) = (v (next k) : WithBot ℤ) := by
      rw [hvalK_mul, hvalK_mul, hJ_val, hv_d, hval_cB, zero_add, add_zero]
    rw [hvalK_ultra]
    · exact hv2
    · rw [hv1, hv2, WithBot.coe_lt_coe]
      exact hv_min (next k) (hnext_ne k)
  have hval_ginv_le : ∀ i j : Fin p, valK (g_inv i j) ≤ ((-v k : ℤ) : WithBot ℤ) := by
    intro i j
    rw [hg_inv_entry i j]
    apply (hvalK_add _ _).trans (max_le _ _)
    · rw [hvalK_mul, hJ_val, hvalK_inv_d, zero_add]
      exact WithBot.coe_le_coe.mpr (neg_le_neg (hv_min_le j))
    · rw [hvalK_mul, hvalK_mul, hJ_val, hvalK_inv_d, hval_cB, zero_add, add_zero]
      exact WithBot.coe_le_coe.mpr (neg_le_neg (hv_min_le (next j)))
  have hval_ginv_0 : ∀ i : Fin p, valK (g_inv i zero_p) = ((-v (next zero_p) : ℤ) : WithBot ℤ) := by
    intro i
    rw [hg_inv_entry i zero_p, add_comm]
    have hv1 : valK (J_mat i zero_p * (d zero_p)⁻¹) = ((-v zero_p : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hJ_val, hvalK_inv_d, zero_add]
    have hv2 : valK (J_mat i (next zero_p) * (d (next zero_p))⁻¹ * cB zero_p) =
        ((-v (next zero_p) : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hvalK_mul, hJ_val, hvalK_inv_d, hval_cB, zero_add, add_zero]
    rw [hvalK_ultra]
    · exact hv2
    · rw [hv1, hv2, WithBot.coe_lt_coe]
      exact neg_lt_neg (hv_max (next zero_p) (hnext_ne zero_p))
  have hval_ginv_k : ∀ i : Fin p, valK (g_inv i k) = ((-v k : ℤ) : WithBot ℤ) := by
    intro i
    rw [hg_inv_entry i k]
    have hv1 : valK (J_mat i k * (d k)⁻¹) = ((-v k : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hJ_val, hvalK_inv_d, zero_add]
    have hv2 : valK (J_mat i (next k) * (d (next k))⁻¹ * cB k) =
        ((-v (next k) : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hvalK_mul, hJ_val, hvalK_inv_d, hval_cB, zero_add, add_zero]
    rw [hvalK_ultra]
    · exact hv1
    · rw [hv1, hv2, WithBot.coe_lt_coe]
      exact neg_lt_neg (hv_min (next k) (hnext_ne k))
  -- Regions: EqVal and InCone
  let EqVal (x : Fin p → K₀) : Prop :=
    ∃ α : ℤ, ∀ i : Fin p, valK (x i) = (α : WithBot ℤ)
  let InCone (idx : Fin p) (x : Fin p → K₀) : Prop :=
    ∃ α : ℤ, valK (x idx) = (α : WithBot ℤ) ∧
      ∀ j : Fin p, j ≠ idx → valK (x j) < ((α - D : ℤ) : WithBot ℤ)
  have hdisj : ∀ idx x, EqVal x → ¬ InCone idx x := by
    intro idx x ⟨α, hα⟩ ⟨β, hβ, hlt⟩
    have hαβ : α = β := WithBot.coe_injective ((hα idx).symm.trans hβ)
    subst hαβ
    have hne : next idx ≠ idx := hnext_ne idx
    have h := hlt (next idx) hne
    rw [hα (next idx), WithBot.coe_lt_coe] at h
    linarith
  -- Action of g and g_inv on InCone 0 and InCone k
  have hg_cone0 : ∀ x, InCone zero_p x → EqVal (g.mulVec x) := by
    intro x ⟨α, hα, hlt⟩
    refine ⟨v zero_p + α, fun i => ?_⟩
    have hsplit : (g.mulVec x) i = g i zero_p * x zero_p +
        ∑ j ∈ Finset.univ.erase zero_p, g i j * x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zero_p)]
    rw [hsplit]
    have hmain : valK (g i zero_p * x zero_p) = ((v zero_p + α : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hval_g_0 i, hα, ← WithBot.coe_add]
    have hrest : valK (∑ j ∈ Finset.univ.erase zero_p, g i j * x j) <
        ((v zero_p + α : ℤ) : WithBot ℤ) := by
      apply hvalK_sum_lt
      intro j hj
      have hjne : j ≠ zero_p := (Finset.mem_erase.mp hj).1
      rw [hvalK_mul]
      cases hxj : valK (x j) with
      | bot => simp [WithBot.bot_lt_coe]
      | coe vj =>
        have hvj : vj < α - D := WithBot.coe_lt_coe.mp (hxj ▸ hlt j hjne)
        cases hgj : valK (g i j) with
        | bot => simp [WithBot.bot_lt_coe]
        | coe vg =>
          have hvg : vg ≤ v zero_p := WithBot.coe_le_coe.mp (hgj ▸ hval_g_le i j)
          rw [← WithBot.coe_add, WithBot.coe_lt_coe]
          linarith
    rw [hvalK_ultra _ _ (hmain ▸ hrest), hmain]
  have hg_conek : ∀ x, InCone k x → EqVal (g.mulVec x) := by
    intro x ⟨α, hα, hlt⟩
    refine ⟨v (next k) + α, fun i => ?_⟩
    have hsplit : (g.mulVec x) i = g i k * x k +
        ∑ j ∈ Finset.univ.erase k, g i j * x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [hsplit]
    have hmain : valK (g i k * x k) = ((v (next k) + α : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hval_g_k i, hα, ← WithBot.coe_add]
    have hrest : valK (∑ j ∈ Finset.univ.erase k, g i j * x j) <
        ((v (next k) + α : ℤ) : WithBot ℤ) := by
      apply hvalK_sum_lt
      intro j hj
      have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [hvalK_mul]
      cases hxj : valK (x j) with
      | bot => simp [WithBot.bot_lt_coe]
      | coe vj =>
        have hvj : vj < α - D := WithBot.coe_lt_coe.mp (hxj ▸ hlt j hjne)
        cases hgj : valK (g i j) with
        | bot => simp [WithBot.bot_lt_coe]
        | coe vg =>
          have hvg : vg ≤ v zero_p := WithBot.coe_le_coe.mp (hgj ▸ hval_g_le i j)
          have hvnk : v k < v (next k) := hv_min (next k) (hnext_ne k)
          rw [← WithBot.coe_add, WithBot.coe_lt_coe]
          dsimp only [D] at hvj
          linarith
    rw [hvalK_ultra _ _ (hmain ▸ hrest), hmain]
  have hginv_cone0 : ∀ x, InCone zero_p x → EqVal (g_inv.mulVec x) := by
    intro x ⟨α, hα, hlt⟩
    refine ⟨-v (next zero_p) + α, fun i => ?_⟩
    have hsplit : (g_inv.mulVec x) i = g_inv i zero_p * x zero_p +
        ∑ j ∈ Finset.univ.erase zero_p, g_inv i j * x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zero_p)]
    rw [hsplit]
    have hmain : valK (g_inv i zero_p * x zero_p) = ((-v (next zero_p) + α : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hval_ginv_0 i, hα, ← WithBot.coe_add]
    have hrest : valK (∑ j ∈ Finset.univ.erase zero_p, g_inv i j * x j) <
        ((-v (next zero_p) + α : ℤ) : WithBot ℤ) := by
      apply hvalK_sum_lt
      intro j hj
      have hjne : j ≠ zero_p := (Finset.mem_erase.mp hj).1
      rw [hvalK_mul]
      cases hxj : valK (x j) with
      | bot => simp [WithBot.bot_lt_coe]
      | coe vj =>
        have hvj : vj < α - D := WithBot.coe_lt_coe.mp (hxj ▸ hlt j hjne)
        cases hgj : valK (g_inv i j) with
        | bot => simp [WithBot.bot_lt_coe]
        | coe vg =>
          have hvg : vg ≤ -v k := WithBot.coe_le_coe.mp (hgj ▸ hval_ginv_le i j)
          have hvn0 : v (next zero_p) < v zero_p := hv_max (next zero_p) (hnext_ne zero_p)
          rw [← WithBot.coe_add, WithBot.coe_lt_coe]
          dsimp only [D] at hvj
          linarith
    rw [hvalK_ultra _ _ (hmain ▸ hrest), hmain]
  have hginv_conek : ∀ x, InCone k x → EqVal (g_inv.mulVec x) := by
    intro x ⟨α, hα, hlt⟩
    refine ⟨-v k + α, fun i => ?_⟩
    have hsplit : (g_inv.mulVec x) i = g_inv i k * x k +
        ∑ j ∈ Finset.univ.erase k, g_inv i j * x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [hsplit]
    have hmain : valK (g_inv i k * x k) = ((-v k + α : ℤ) : WithBot ℤ) := by
      rw [hvalK_mul, hval_ginv_k i, hα, ← WithBot.coe_add]
    have hrest : valK (∑ j ∈ Finset.univ.erase k, g_inv i j * x j) <
        ((-v k + α : ℤ) : WithBot ℤ) := by
      apply hvalK_sum_lt
      intro j hj
      have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [hvalK_mul]
      cases hxj : valK (x j) with
      | bot => simp [WithBot.bot_lt_coe]
      | coe vj =>
        have hvj : vj < α - D := WithBot.coe_lt_coe.mp (hxj ▸ hlt j hjne)
        cases hgj : valK (g_inv i j) with
        | bot => simp [WithBot.bot_lt_coe]
        | coe vg =>
          have hvg : vg ≤ -v k := WithBot.coe_le_coe.mp (hgj ▸ hval_ginv_le i j)
          rw [← WithBot.coe_add, WithBot.coe_lt_coe]
          linarith
    rw [hvalK_ultra _ _ (hmain ▸ hrest), hmain]
  -- Action of u and u_inv on EqVal and InCone
  have hu_mulVec : ∀ (x : Fin p → K₀) (i : Fin p), (u.mulVec x) i = (d i) ^ N * x i := by
    intro x i; rw [hu_diag, Matrix.mulVec_diagonal]
  have hu_inv_mulVec : ∀ (x : Fin p → K₀) (i : Fin p),
      (u_inv.mulVec x) i = ((d i)⁻¹) ^ N * x i := by
    intro x i; rw [hu_inv_diag, Matrix.mulVec_diagonal]
  have hu_eqval : ∀ x, EqVal x → InCone zero_p (u.mulVec x) := by
    intro x ⟨α, hα⟩
    refine ⟨(N : ℤ) * v zero_p + α, ?_, ?_⟩
    · rw [hu_mulVec, hvalK_mul, hvalK_pow_d, hα, ← WithBot.coe_add]
    · intro j hj
      rw [hu_mulVec, hvalK_mul, hvalK_pow_d, hα, ← WithBot.coe_add, WithBot.coe_lt_coe]
      have hlt : v j + 1 ≤ v zero_p := hv_max j hj
      nlinarith [hN_cast, hD_pos]
  have hu_cone0 : ∀ x, InCone zero_p x → InCone zero_p (u.mulVec x) := by
    intro x ⟨α, hα, hlt⟩
    refine ⟨(N : ℤ) * v zero_p + α, ?_, ?_⟩
    · rw [hu_mulVec, hvalK_mul, hvalK_pow_d, hα, ← WithBot.coe_add]
    · intro j hj
      rw [hu_mulVec, hvalK_mul, hvalK_pow_d]
      cases hxj : valK (x j) with
      | bot => simp [WithBot.bot_lt_coe]
      | coe vj =>
        have hvj : vj < α - D := WithBot.coe_lt_coe.mp (hxj ▸ hlt j hj)
        have hltv : v j < v zero_p := hv_max j hj
        rw [← WithBot.coe_add, WithBot.coe_lt_coe]
        nlinarith [hN_cast, hD_pos]
  have hu_inv_eqval : ∀ x, EqVal x → InCone k (u_inv.mulVec x) := by
    intro x ⟨α, hα⟩
    refine ⟨-(N : ℤ) * v k + α, ?_, ?_⟩
    · rw [hu_inv_mulVec, hvalK_mul, hvalK_pow_dinv, hα, ← WithBot.coe_add]
    · intro j hj
      rw [hu_inv_mulVec, hvalK_mul, hvalK_pow_dinv, hα, ← WithBot.coe_add, WithBot.coe_lt_coe]
      have hlt : v k + 1 ≤ v j := hv_min j hj
      nlinarith [hN_cast, hD_pos]
  have hu_inv_conek : ∀ x, InCone k x → InCone k (u_inv.mulVec x) := by
    intro x ⟨α, hα, hlt⟩
    refine ⟨-(N : ℤ) * v k + α, ?_, ?_⟩
    · rw [hu_inv_mulVec, hvalK_mul, hvalK_pow_dinv, hα, ← WithBot.coe_add]
    · intro j hj
      rw [hu_inv_mulVec, hvalK_mul, hvalK_pow_dinv]
      cases hxj : valK (x j) with
      | bot => simp [WithBot.bot_lt_coe]
      | coe vj =>
        have hvj : vj < α - D := WithBot.coe_lt_coe.mp (hxj ▸ hlt j hj)
        have hltv : v k < v j := hv_min j hj
        rw [← WithBot.coe_add, WithBot.coe_lt_coe]
        nlinarith [hN_cast, hD_pos]
  -- 4-region ping-pong
  let Region : Bool × Bool → (Fin p → K₀) → Prop := fun c x =>
    match c with
    | (true, true) => InCone zero_p x
    | (true, false) => InCone k x
    | (false, true) => InCone zero_p (g_inv.mulVec x)
    | (false, false) => InCone k (g_inv.mulVec x)
  have hstep : ∀ (a b : Bool × Bool), (a.1 = b.1 → a.2 = b.2) →
      ∀ x, Region b x → Region a ((evalLetter a).mulVec x) := by
    intro ⟨ab, as_⟩ ⟨bb, bs⟩ hred x hx
    have hginv_w : ∀ M : Matrix (Fin p) (Fin p) K₀,
        g_inv.mulVec ((g * M * g_inv).mulVec x) = M.mulVec (g_inv.mulVec x) := by
      intro M
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc g_inv * (g * M * g_inv) = (g_inv * g) * M * g_inv := by simp [Matrix.mul_assoc]
        _ = M * g_inv := by rw [hg_invg]; simp
    have hg_ginv_x : g.mulVec (g_inv.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, hgg_inv, Matrix.one_mulVec]
    cases ab <;> cases as_ <;> cases bb <;> cases bs
    · -- a = (false, false), b = (false, false)
      dsimp only [Region, evalLetter, w_inv] at hx ⊢
      rw [hginv_w]; exact hu_inv_conek _ hx
    · -- a = (false, false), b = (false, true): impossible
      exact absurd (hred rfl) (by decide)
    · -- a = (false, false), b = (true, false)
      dsimp only [Region, evalLetter, w_inv] at hx ⊢
      rw [hginv_w]; exact hu_inv_eqval _ (hginv_conek _ hx)
    · -- a = (false, false), b = (true, true)
      dsimp only [Region, evalLetter, w_inv] at hx ⊢
      rw [hginv_w]; exact hu_inv_eqval _ (hginv_cone0 _ hx)
    · -- a = (false, true), b = (false, false): impossible
      exact absurd (hred rfl) (by decide)
    · -- a = (false, true), b = (false, true)
      dsimp only [Region, evalLetter, w] at hx ⊢
      rw [hginv_w]; exact hu_cone0 _ hx
    · -- a = (false, true), b = (true, false)
      dsimp only [Region, evalLetter, w] at hx ⊢
      rw [hginv_w]; exact hu_eqval _ (hginv_conek _ hx)
    · -- a = (false, true), b = (true, true)
      dsimp only [Region, evalLetter, w] at hx ⊢
      rw [hginv_w]; exact hu_eqval _ (hginv_cone0 _ hx)
    · -- a = (true, false), b = (false, false)
      dsimp only [Region, evalLetter] at hx ⊢
      exact hu_inv_eqval _ (hg_ginv_x ▸ hg_conek _ hx)
    · -- a = (true, false), b = (false, true)
      dsimp only [Region, evalLetter] at hx ⊢
      exact hu_inv_eqval _ (hg_ginv_x ▸ hg_cone0 _ hx)
    · -- a = (true, false), b = (true, false)
      dsimp only [Region, evalLetter] at hx ⊢
      exact hu_inv_conek _ hx
    · -- a = (true, false), b = (true, true): impossible
      exact absurd (hred rfl) (by decide)
    · -- a = (true, true), b = (false, false)
      dsimp only [Region, evalLetter] at hx ⊢
      exact hu_eqval _ (hg_ginv_x ▸ hg_conek _ hx)
    · -- a = (true, true), b = (false, true)
      dsimp only [Region, evalLetter] at hx ⊢
      exact hu_eqval _ (hg_ginv_x ▸ hg_cone0 _ hx)
    · -- a = (true, true), b = (true, false): impossible
      exact absurd (hred rfl) (by decide)
    · -- a = (true, true), b = (true, true)
      dsimp only [Region, evalLetter] at hx ⊢
      exact hu_cone0 _ hx
  let e₀ : Fin p → K₀ := fun _ => 1
  have he₀ : EqVal e₀ := ⟨0, fun _ => hvalK_one⟩
  let startVec (b₀ : Bool) : Fin p → K₀ := if b₀ then e₀ else g.mulVec e₀
  have hbase : ∀ a : Bool × Bool, Region a ((evalLetter a).mulVec (startVec a.1)) := by
    rintro ⟨ab, as_⟩
    cases ab <;> cases as_
    · dsimp only [Region, evalLetter, w_inv, startVec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hsimp : g_inv * (g * u_inv * g_inv) * g = u_inv := by
        calc g_inv * (g * u_inv * g_inv) * g
            = (g_inv * g) * u_inv * (g_inv * g) := by simp [Matrix.mul_assoc]
          _ = u_inv := by rw [hg_invg]; simp
      rw [hsimp]
      exact hu_inv_eqval e₀ he₀
    · dsimp only [Region, evalLetter, w, startVec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hsimp : g_inv * (g * u * g_inv) * g = u := by
        calc g_inv * (g * u * g_inv) * g
            = (g_inv * g) * u * (g_inv * g) := by simp [Matrix.mul_assoc]
          _ = u := by rw [hg_invg]; simp
      rw [hsimp]
      exact hu_eqval e₀ he₀
    · dsimp only [Region, evalLetter, startVec]; exact hu_inv_eqval e₀ he₀
    · dsimp only [Region, evalLetter, startVec]; exact hu_eqval e₀ he₀
  have hwalk : ∀ (L : List (Bool × Bool)) (a : Bool × Bool) (b₀ : Bool),
      FreeGroup.IsReduced (a :: L) →
      ((a :: L).getLast (List.cons_ne_nil a L)).1 = b₀ →
      Region a (((a :: L).map evalLetter).prod.mulVec (startVec b₀)) := by
    intro L
    induction L with
    | nil =>
      intro a b₀ _ hlast
      simp only [List.getLast_singleton] at hlast
      subst hlast
      simpa [List.map_cons, List.prod_cons] using hbase a
    | cons b tl ih =>
      intro a b₀ hred hlast
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
      have hih := ih b b₀ hred.2 (by simpa using hlast)
      have hprod : ((a :: b :: tl).map evalLetter).prod.mulVec (startVec b₀) =
          (evalLetter a).mulVec (((b :: tl).map evalLetter).prod.mulVec (startVec b₀)) := by
        simp only [List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]
      rw [hprod]
      exact hstep a b hred.1 _ hih
  -- Same-endpoint contradiction
  have hsame : ∀ (L : List (Bool × Bool)) (a : Bool × Bool),
      FreeGroup.IsReduced (a :: L) →
      ((a :: L).getLast (List.cons_ne_nil a L)).1 = a.1 →
      ((a :: L).map evalLetter).prod ≠ 1 := by
    intro L a hred hlast h1
    have hreg := hwalk L a a.1 hred hlast
    rw [h1, Matrix.one_mulVec] at hreg
    rcases a with ⟨ab, as_⟩
    cases ab <;> cases as_
    · dsimp only [Region, startVec] at hreg
      simp only [Bool.false_eq_true, ↓reduceIte] at hreg
      rw [Matrix.mulVec_mulVec, hg_invg, Matrix.one_mulVec] at hreg
      exact hdisj k e₀ he₀ hreg
    · dsimp only [Region, startVec] at hreg
      simp only [Bool.false_eq_true, ↓reduceIte] at hreg
      rw [Matrix.mulVec_mulVec, hg_invg, Matrix.one_mulVec] at hreg
      exact hdisj zero_p e₀ he₀ hreg
    · dsimp only [Region, startVec] at hreg
      exact hdisj k e₀ he₀ hreg
    · dsimp only [Region, startVec] at hreg
      exact hdisj zero_p e₀ he₀ hreg
  -- General case: if endpoints differ, conjugate by a.1-letter
  intro L hne hred h1
  cases L with
  | nil => exact hne rfl
  | cons a tl =>
    by_cases hsame_ep : ((a :: tl).getLast (List.cons_ne_nil a tl)).1 = a.1
    · exact hsame tl a hred hsame_ep h1
    · let c_end : Bool × Bool := (a.1, !a.2)
      let L' : List (Bool × Bool) := a :: ((a :: tl) ++ [c_end])
      have hred_app : FreeGroup.IsReduced ((a :: tl) ++ [c_end]) := by
        rw [FreeGroup.IsReduced] at hred ⊢
        rw [List.isChain_append]
        refine ⟨hred, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a tl)] at hx
        have hxeq : x = (a :: tl).getLast (List.cons_ne_nil a tl) := Option.some.inj hx.symm
        have hyeq : y = c_end := Option.some.inj hy.symm
        subst hxeq; subst hyeq
        intro hfst
        exact absurd hfst hsame_ep
      have hred' : FreeGroup.IsReduced L' := by
        dsimp only [L']
        rw [FreeGroup.IsReduced] at hred_app ⊢
        change List.IsChain _ (a :: a :: (tl ++ [c_end]))
        rw [List.isChain_cons_cons]
        exact ⟨fun _ => rfl, hred_app⟩
      have hlast' : (L'.getLast (List.cons_ne_nil _ _)).1 = a.1 := by
        dsimp only [L']
        have hlast_eq : (a :: ((a :: tl) ++ [c_end])).getLast (List.cons_ne_nil _ _) = c_end := by
          change ((a :: a :: tl) ++ [c_end]).getLast _ = c_end
          exact List.getLast_concat
        rw [hlast_eq]
      have hprod' : (L'.map evalLetter).prod = 1 := by
        dsimp only [L']
        rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, h1,
          List.map_singleton, List.prod_singleton, Matrix.one_mul]
        exact heval_cancel a.1 a.2
      exact hsame ((a :: tl) ++ [c_end]) a hred' hlast' hprod'

lemma exists_matrix_rep_H {G : Type} [Group G]
    {p : ℕ} (hp : p.Prime) (b : G) (M₀ : Subgroup G)
    (hM₀_ab : ∀ x y : M₀, x * y = y * x)
    (hb_norm : ∀ m : M₀, b * m.1 * b⁻¹ ∈ M₀)
    (hbp_mem : b ^ p ∈ M₀)
    (hb_min : ∀ j : ℕ, 0 < j → j < p → b ^ j ∉ M₀)
    (θ : M₀ ≃* M₀) (hθ_val : ∀ m : M₀, (θ m).1 = b * m.1 * b⁻¹)
    (a' : M₀)
    {K₀ : Type} [Field K₀]
    (ιK : MonoidAlgebra (ZMod 2) M₀ →+* K₀)
    (hdK_ne : ∀ j : Fin p, ιK (MonoidAlgebra.single ((θ.symm)^[j.val] a') 1) ≠ 0) :
    let t : M₀ := ⟨b ^ p, hbp_mem⟩
    let orb : Fin p → M₀ := fun j => (θ.symm)^[j.val] a'
    let dK : Fin p → K₀ := fun j => ιK (MonoidAlgebra.single (orb j) 1)
    let t_K : K₀ := ιK (MonoidAlgebra.single t 1)
    ∃ (H : Subgroup G) (Ψ : MonoidAlgebra (ZMod 2) H →+* Matrix (Fin p) (Fin p) K₀)
      (r_a r_a_inv r_b r_h r_J r_c : MonoidAlgebra (ZMod 2) H),
      r_a ≠ 0 ∧ r_a_inv ≠ 0 ∧
      r_a * r_a_inv = 1 ∧
      r_h * r_J = r_c ∧ r_J * r_h = r_c ∧
      (∀ x : MonoidAlgebra (ZMod 2) H, x * r_c = r_c * x) ∧
      Ψ r_a = Matrix.diagonal dK ∧
      Ψ r_a_inv = Matrix.diagonal (fun j => (dK j)⁻¹) ∧
      (∀ i j : Fin p, Ψ r_b i j =
        if i.val = (j.val + 1) % p then (if j.val + 1 < p then (1 : K₀) else t_K) else 0) ∧
      Ψ r_h = 1 + Ψ r_b ∧
      Ψ r_c = (1 + t_K) • (1 : Matrix (Fin p) (Fin p) K₀) ∧
      (∀ i j : Fin p, Ψ r_J i j = if j.val ≤ i.val then (1 : K₀) else t_K) := by
  classical
  intro t orb dK t_K
  let R_M := MonoidAlgebra (ZMod 2) M₀
  have hθ_symm_val : ∀ m : M₀, (θ.symm m).1 = b⁻¹ * m.1 * b := by
    intro m
    have h := hθ_val (θ.symm m)
    rw [θ.apply_symm_apply] at h
    calc (θ.symm m).1 = b⁻¹ * (b * (θ.symm m).1 * b⁻¹) * b := by group
      _ = b⁻¹ * m.1 * b := by rw [← h]
  have hθ_symm_iter_val : ∀ (n : ℕ) (m : M₀), ((θ.symm)^[n] m).1 = (b ^ n)⁻¹ * m.1 * b ^ n := by
    intro n; induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      rw [Function.iterate_succ_apply', hθ_symm_val, ih m, pow_succ, mul_inv_rev]; group
  let H : Subgroup G := Subgroup.closure ((M₀ : Set G) ∪ {b})
  let R_H := MonoidAlgebra (ZMod 2) H
  let incl : M₀ →* H :=
    { toFun := fun m => ⟨m.1, Subgroup.subset_closure (Or.inl m.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun x : H => x.1) h)
  let b_H : H := ⟨b, Subgroup.subset_closure (Or.inr rfl)⟩
  let repH (j : Fin p) : H := b_H ^ j.val
  have hrepH_val (j : Fin p) : (repH j).1 = b ^ j.val := by
    dsimp only [repH]; rw [Subgroup.coe_pow]
  -- Every element of H is uniquely repH j * incl m
  have hH_decomp_ex : ∀ h : H, ∃ (j : Fin p) (m : M₀), h = repH j * incl m := by
    intro ⟨g, hg⟩
    have hmem : ∃ (j : Fin p) (m : M₀), g = b ^ j.val * m.1 := by
      refine Subgroup.closure_induction
        (p := fun x _ => ∃ (j : Fin p) (m : M₀), x = b ^ j.val * m.1) ?_ ?_ ?_ ?_ hg
      · rintro x (hxM | rfl)
        · exact ⟨⟨0, hp.pos⟩, ⟨x, hxM⟩, by simp⟩
        · exact ⟨⟨1, hp.one_lt⟩, 1, by simp⟩
      · exact ⟨⟨0, hp.pos⟩, 1, by simp⟩
      · rintro x y _ _ ⟨i, m₁, rfl⟩ ⟨j, m₂, rfl⟩
        have hswap : m₁.1 * b ^ j.val = b ^ j.val * ((θ.symm)^[j.val] m₁).1 := by
          rw [hθ_symm_iter_val]; group
        by_cases hij : i.val + j.val < p
        · refine ⟨⟨i.val + j.val, hij⟩, (θ.symm)^[j.val] m₁ * m₂, ?_⟩
          simp only [Subgroup.coe_mul, pow_add, mul_assoc]
          rw [← mul_assoc m₁.1, hswap, mul_assoc]
        · refine ⟨⟨i.val + j.val - p, by omega⟩, t * ((θ.symm)^[j.val] m₁ * m₂), ?_⟩
          have hpow : b ^ i.val * b ^ j.val = b ^ (i.val + j.val - p) * b ^ p := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
          calc b ^ i.val * m₁.1 * (b ^ j.val * m₂.1)
              = b ^ i.val * (m₁.1 * b ^ j.val) * m₂.1 := by group
            _ = b ^ i.val * (b ^ j.val * ((θ.symm)^[j.val] m₁).1) * m₂.1 := by rw [hswap]
            _ = (b ^ i.val * b ^ j.val) * (((θ.symm)^[j.val] m₁).1 * m₂.1) := by group
            _ = b ^ (i.val + j.val - p) * (b ^ p * (((θ.symm)^[j.val] m₁).1 * m₂.1)) := by
                rw [hpow, mul_assoc]
      · rintro x _ ⟨j, m, rfl⟩
        by_cases hj0 : j.val = 0
        · refine ⟨⟨0, hp.pos⟩, m⁻¹, ?_⟩
          simp [hj0]
        · have hlt : p - j.val < p := by omega
          refine ⟨⟨p - j.val, hlt⟩, (θ.symm)^[p - j.val] m⁻¹ * t⁻¹, ?_⟩
          have hswap : m.1⁻¹ * b ^ (p - j.val) = b ^ (p - j.val) * ((θ.symm)^[p - j.val] m⁻¹).1 := by
            rw [hθ_symm_iter_val]; simp only [Subgroup.coe_inv]; group
          have hbinv : (b ^ j.val)⁻¹ = b ^ (p - j.val) * (b ^ p)⁻¹ := by
            apply eq_mul_inv_of_mul_eq
            rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' (le_of_lt j.2)]
          calc (b ^ j.val * m.1)⁻¹ = m.1⁻¹ * (b ^ j.val)⁻¹ := by rw [mul_inv_rev]
            _ = (m.1⁻¹ * b ^ (p - j.val)) * (b ^ p)⁻¹ := by rw [hbinv, mul_assoc]
            _ = b ^ (p - j.val) * (((θ.symm)^[p - j.val] m⁻¹).1 * (b ^ p)⁻¹) := by
                rw [hswap, mul_assoc]
    obtain ⟨j, m, hgm⟩ := hmem
    exact ⟨j, m, Subtype.ext (by rw [Subgroup.coe_mul, hrepH_val]; exact hgm)⟩
  have hH_decomp_uniq : ∀ (i j : Fin p) (m₁ m₂ : M₀),
      repH i * incl m₁ = repH j * incl m₂ → i = j ∧ m₁ = m₂ := by
    intro i j m₁ m₂ heq
    have hval : b ^ i.val * m₁.1 = b ^ j.val * m₂.1 := by
      have h1 := congrArg (fun x : H => x.1) heq
      simp only [Subgroup.coe_mul, hrepH_val] at h1
      exact h1
    have hij : i = j := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · have hmem : b ^ (j.val - i.val) ∈ M₀ := by
          have h1 : b ^ (j.val - i.val) = m₁.1 * m₂.1⁻¹ := by
            apply eq_mul_inv_of_mul_eq
            have h2 : b ^ i.val * (b ^ (j.val - i.val) * m₂.1) = b ^ i.val * m₁.1 := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hval]
            exact mul_left_cancel h2
          rw [h1]; exact M₀.mul_mem m₁.2 (M₀.inv_mem m₂.2)
        exact hb_min (j.val - i.val) (by omega) (by omega) hmem
      · have hmem : b ^ (i.val - j.val) ∈ M₀ := by
          have h1 : b ^ (i.val - j.val) = m₂.1 * m₁.1⁻¹ := by
            apply eq_mul_inv_of_mul_eq
            have h2 : b ^ j.val * (b ^ (i.val - j.val) * m₁.1) = b ^ j.val * m₂.1 := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hval]
            exact mul_left_cancel h2
          rw [h1]; exact M₀.mul_mem m₂.2 (M₀.inv_mem m₁.2)
        exact hb_min (i.val - j.val) (by omega) (by omega) hmem
    subst hij
    exact ⟨rfl, hincl_inj (mul_left_cancel heq)⟩
  -- Build Ψ₀ : R_H → Matrix (Fin p) (Fin p) R_M and Ψ : R_H →+* Matrix (Fin p) (Fin p) K₀
  let jM : R_M →+* R_H := MonoidAlgebra.mapDomainRingHom (ZMod 2) incl
  have hmul_inj (i : Fin p) : Function.Injective (fun m : M₀ => repH i * incl m) :=
    fun _ _ h => (hH_decomp_uniq i i _ _ h).2
  let coord (f : R_H) (i : Fin p) : R_M :=
    f.comapDomain (fun m : M₀ => repH i * incl m) (hmul_inj i)
  have hcoord_coeff (f : R_H) (i : Fin p) (m : M₀) :
      (coord f i).coeff m = f.coeff (repH i * incl m) :=
    Finsupp.comapDomain_apply _ _ _ _
  have hcoord_add (f₁ f₂ : R_H) (i : Fin p) : coord (f₁ + f₂) i = coord f₁ i + coord f₂ i := by
    apply MonoidAlgebra.coeff_injective; ext m
    rw [hcoord_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, hcoord_coeff, hcoord_coeff]
  have hcoord_zero (i : Fin p) : coord 0 i = 0 := by
    apply MonoidAlgebra.coeff_injective; ext m
    simp only [hcoord_coeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hcoord_single (j : Fin p) (y : R_M) (i : Fin p) :
      coord (MonoidAlgebra.single (repH j) (1 : ZMod 2) * jM y) i = if i = j then y else 0 := by
    apply MonoidAlgebra.coeff_injective; ext m
    rw [hcoord_coeff]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := incl m) (by
        intro m' _; exact ⟨fun h => mul_left_cancel h, fun h => h ▸ rfl⟩)]
      rw [one_mul]
      change (Finsupp.mapDomain incl y.coeff) (incl m) = y.coeff m
      exact Finsupp.mapDomain_apply hincl_inj y.coeff m
    · rw [if_neg hij, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := (repH j)⁻¹ * (repH i * incl m)) (by
        intro m' _; exact ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩)]
      rw [one_mul]
      change (Finsupp.mapDomain incl y.coeff) ((repH j)⁻¹ * (repH i * incl m)) = 0
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨m', hm'⟩
      have heq : repH j * incl m' = repH i * incl m := by rw [hm']; group
      exact hij (hH_decomp_uniq j i _ _ heq).1.symm
  have hreconst (f : R_H) :
      f = ∑ i : Fin p, MonoidAlgebra.single (repH i) (1 : ZMod 2) * jM (coord f i) := by
    apply MonoidAlgebra.coeff_injective; ext g
    obtain ⟨i₀, m₀, rfl⟩ := hH_decomp_ex g
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i : Fin p,
        (MonoidAlgebra.single (repH i) (1 : ZMod 2) * jM (coord f i)).coeff (repH i₀ * incl m₀) =
        (coord (MonoidAlgebra.single (repH i) (1 : ZMod 2) * jM (coord f i)) i₀).coeff m₀ :=
      fun _ => (hcoord_coeff _ i₀ m₀).symm
    simp_rw [hterm, hcoord_single]
    rw [Finset.sum_eq_single i₀]
    · simp [hcoord_coeff]
    · intro i _ hi
      rw [if_neg (Ne.symm hi), MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hcoord_mul_right (f : R_H) (y : R_M) (i : Fin p) :
      coord (f * jM y) i = coord f i * y := by
    conv_lhs => rw [hreconst f, Finset.sum_mul]
    have hsum : ∀ (S : Finset (Fin p)) (F : Fin p → R_H),
        coord (∑ j ∈ S, F j) i = ∑ j ∈ S, coord (F j) i := by
      intro S F
      induction S using Finset.cons_induction with
      | empty => simp [hcoord_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hcoord_add, ih]
    rw [hsum]
    have hterm : ∀ j : Fin p,
        coord (MonoidAlgebra.single (repH j) (1 : ZMod 2) * jM (coord f j) * jM y) i =
        if i = j then coord f j * y else 0 := by
      intro j
      rw [mul_assoc, ← map_mul]
      exact hcoord_single j (coord f j * y) i
    simp_rw [hterm]
    simp
  let Ψ₀ (f : R_H) : Matrix (Fin p) (Fin p) R_M :=
    fun i j => coord (f * MonoidAlgebra.single (repH j) (1 : ZMod 2)) i
  have hΨ₀_one : Ψ₀ 1 = 1 := by
    apply Matrix.ext; intro i j
    dsimp only [Ψ₀]
    rw [one_mul]
    have h := hcoord_single j 1 i
    rw [map_one, mul_one] at h
    rw [h, Matrix.one_apply]
  have hΨ₀_add (f₁ f₂ : R_H) : Ψ₀ (f₁ + f₂) = Ψ₀ f₁ + Ψ₀ f₂ := by
    apply Matrix.ext; intro i j; dsimp only [Ψ₀]; rw [add_mul, hcoord_add]; rfl
  have hΨ₀_mul (f₁ f₂ : R_H) : Ψ₀ (f₁ * f₂) = Ψ₀ f₁ * Ψ₀ f₂ := by
    apply Matrix.ext; intro i j
    dsimp only [Ψ₀, Matrix.mul_apply]
    rw [mul_assoc, hreconst (f₂ * MonoidAlgebra.single (repH j) (1 : ZMod 2)), Finset.mul_sum]
    have hsum : ∀ (S : Finset (Fin p)) (F : Fin p → R_H),
        coord (∑ r ∈ S, F r) i = ∑ r ∈ S, coord (F r) i := by
      intro S F
      induction S using Finset.cons_induction with
      | empty => simp [hcoord_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hcoord_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc]
    exact hcoord_mul_right (f₁ * MonoidAlgebra.single (repH r) 1) _ i
  let Ψ : R_H →+* Matrix (Fin p) (Fin p) K₀ :=
    { toFun := fun f => (Ψ₀ f).map ιK
      map_one' := by rw [hΨ₀_one]; apply Matrix.ext; intro i j; simp [Matrix.one_apply]
      map_mul' := fun f₁ f₂ => by rw [hΨ₀_mul]; exact Matrix.map_mul
      map_zero' := by
        apply Matrix.ext; intro i j
        change ιK (Ψ₀ 0 i j) = 0
        simp [Ψ₀, hcoord_zero]
      map_add' := fun f₁ f₂ => by rw [hΨ₀_add]; apply Matrix.ext; intro i j; simp }
  have hΨ_apply (f : R_H) (i j : Fin p) : Ψ f i j = ιK (Ψ₀ f i j) := rfl
  -- Key elements of R_H and their Ψ-images
  let r_a : R_H := MonoidAlgebra.single (incl a') 1
  let r_a_inv : R_H := MonoidAlgebra.single (incl a'⁻¹) 1
  let r_b : R_H := MonoidAlgebra.single b_H 1
  let r_h : R_H := 1 + r_b
  let r_J : R_H := ∑ r : Fin p, MonoidAlgebra.single (b_H ^ r.val) 1
  let r_c : R_H := 1 + MonoidAlgebra.single (incl t) 1
  have hsingle_eval : ∀ (h_el : H) (i j j' : Fin p) (m : M₀),
      h_el * repH j = repH j' * incl m →
      Ψ₀ (MonoidAlgebra.single h_el 1) i j =
        if i = j' then MonoidAlgebra.single m 1 else 0 := by
    intro h_el i j j' m heq
    dsimp only [Ψ₀]
    rw [MonoidAlgebra.single_mul_single, one_mul, heq]
    have hmul : MonoidAlgebra.single (repH j' * incl m) (1 : ZMod 2) =
        MonoidAlgebra.single (repH j') 1 * jM (MonoidAlgebra.single m 1) := by
      change _ = MonoidAlgebra.single (repH j') 1 *
        MonoidAlgebra.mapDomain incl (MonoidAlgebra.single m 1)
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul]
    exact hcoord_single j' (MonoidAlgebra.single m 1) i
  have hra_ne : r_a ≠ 0 := fun h => by
    have := congrArg (fun f : R_H => f.coeff (incl a')) h
    simp [r_a] at this
  have hra_inv_ne : r_a_inv ≠ 0 := fun h => by
    have := congrArg (fun f : R_H => f.coeff (incl a'⁻¹)) h
    simp [r_a_inv] at this
  have hra_mul : r_a * r_a_inv = 1 := by
    dsimp only [r_a, r_a_inv]
    rw [MonoidAlgebra.single_mul_single, ← map_mul, mul_inv_cancel, map_one, one_mul,
      ← MonoidAlgebra.one_def]
  have hΨ_ra : Ψ r_a = Matrix.diagonal dK := by
    apply Matrix.ext; intro i j
    rw [hΨ_apply, Matrix.diagonal_apply]
    have heq : incl a' * repH j = repH j * incl (orb j) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, hrepH_val]
      change a'.1 * b ^ j.val = b ^ j.val * ((θ.symm)^[j.val] a').1
      rw [hθ_symm_iter_val]; group
    dsimp only [r_a]
    rw [hsingle_eval (incl a') i j j (orb j) heq]
    split_ifs with hij
    · subst hij; rfl
    · exact map_zero ιK
  have hΨ_ra_inv : Ψ r_a_inv = Matrix.diagonal (fun j => (dK j)⁻¹) := by
    have hprod : Matrix.diagonal dK * Ψ r_a_inv = 1 := by
      rw [← hΨ_ra, ← map_mul, hra_mul, map_one]
    apply Matrix.ext; intro i j
    have h1 := congrFun (congrFun hprod i) j
    rw [Matrix.diagonal_mul, Matrix.one_apply] at h1
    rw [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      simp only [↓reduceIte] at h1
      exact mul_left_cancel₀ (hdK_ne i) (h1.trans (mul_inv_cancel₀ (hdK_ne i)).symm)
    · simp only [hij, ↓reduceIte] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hdK_ne i)
  have hB_def : ∀ i j : Fin p, Ψ r_b i j =
      if i.val = (j.val + 1) % p then (if j.val + 1 < p then (1 : K₀) else t_K) else 0 := by
    intro i j
    rw [hΨ_apply]; dsimp only [r_b]
    by_cases hj : j.val + 1 < p
    · have heq : b_H * repH j = repH ⟨j.val + 1, hj⟩ * incl 1 := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, hrepH_val, map_one, mul_one]
        change b * b ^ j.val = b ^ (j.val + 1)
        rw [pow_succ']
      rw [hsingle_eval b_H i j ⟨j.val + 1, hj⟩ 1 heq, Nat.mod_eq_of_lt hj, if_pos hj]
      by_cases hi : i.val = j.val + 1
      · have hif : i = ⟨j.val + 1, hj⟩ := Fin.ext hi
        rw [if_pos hif, if_pos hi, ← MonoidAlgebra.one_def, map_one]
      · have hif : i ≠ ⟨j.val + 1, hj⟩ := fun h => hi (congrArg Fin.val h)
        rw [if_neg hif, if_neg hi, map_zero]
    · have hjp : j.val + 1 = p := by omega
      have heq : b_H * repH j = repH ⟨0, hp.pos⟩ * incl t := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, hrepH_val, pow_zero, one_mul]
        change b * b ^ j.val = b ^ p
        rw [← pow_succ', hjp]
      rw [hsingle_eval b_H i j ⟨0, hp.pos⟩ t heq, if_neg hj, hjp, Nat.mod_self]
      by_cases hi : i.val = 0
      · have hif : i = ⟨0, hp.pos⟩ := Fin.ext hi
        rw [if_pos hif, if_pos hi]
      · have hif : i ≠ ⟨0, hp.pos⟩ := fun h => hi (congrArg Fin.val h)
        rw [if_neg hif, if_neg hi, map_zero]
  have hΨ_rh : Ψ r_h = 1 + Ψ r_b := by dsimp only [r_h]; rw [map_add, map_one]
  have hΨ_rc : Ψ r_c = (1 + t_K) • (1 : Matrix (Fin p) (Fin p) K₀) := by
    dsimp only [r_c]
    rw [map_add, map_one]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have heq : incl t * repH j = repH j * incl t := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, hrepH_val]
      change b ^ p * b ^ j.val = b ^ j.val * b ^ p
      rw [← pow_add, ← pow_add, add_comm]
    rw [hΨ_apply, hsingle_eval (incl t) i j j t heq]
    split_ifs <;> simp [t_K]
  have hΨ_rJ_entry : ∀ i j : Fin p,
      (Ψ r_J) i j = if j.val ≤ i.val then (1 : K₀) else t_K := by
    intro i j
    dsimp only [r_J]
    rw [map_sum, Matrix.sum_apply]
    have hterm : ∀ r : Fin p, (Ψ (MonoidAlgebra.single (b_H ^ r.val) 1)) i j =
        if (r.val + j.val) % p = i.val then (if r.val + j.val < p then (1 : K₀) else t_K) else 0 := by
      intro r
      rw [hΨ_apply]
      by_cases hrj : r.val + j.val < p
      · have heq : b_H ^ r.val * repH j = repH ⟨r.val + j.val, hrj⟩ * incl 1 := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, hrepH_val, Subgroup.coe_pow, map_one, mul_one]
          change b ^ r.val * b ^ j.val = b ^ (r.val + j.val)
          rw [pow_add]
        rw [hsingle_eval (b_H ^ r.val) i j ⟨r.val + j.val, hrj⟩ 1 heq, Nat.mod_eq_of_lt hrj,
          if_pos hrj]
        by_cases hi : r.val + j.val = i.val
        · have hif : i = ⟨r.val + j.val, hrj⟩ := Fin.ext hi.symm
          rw [if_pos hif, if_pos hi, ← MonoidAlgebra.one_def, map_one]
        · have hif : i ≠ ⟨r.val + j.val, hrj⟩ := fun h => hi (congrArg Fin.val h).symm
          rw [if_neg hif, if_neg hi, map_zero]
      · have hlt : r.val + j.val - p < p := by omega
        have hmod : (r.val + j.val) % p = r.val + j.val - p := by
          have h1 : r.val + j.val = (r.val + j.val - p) + p := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have heq : b_H ^ r.val * repH j = repH ⟨r.val + j.val - p, hlt⟩ * incl t := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, hrepH_val, Subgroup.coe_pow]
          change b ^ r.val * b ^ j.val = b ^ (r.val + j.val - p) * b ^ p
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hsingle_eval (b_H ^ r.val) i j ⟨r.val + j.val - p, hlt⟩ t heq, hmod, if_neg hrj]
        by_cases hi : r.val + j.val - p = i.val
        · have hif : i = ⟨r.val + j.val - p, hlt⟩ := Fin.ext hi.symm
          rw [if_pos hif, if_pos hi]
        · have hif : i ≠ ⟨r.val + j.val - p, hlt⟩ := fun h => hi (congrArg Fin.val h).symm
          rw [if_neg hif, if_neg hi, map_zero]
    simp_rw [hterm]
    by_cases hji : j.val ≤ i.val
    · rw [if_pos hji]
      let r₀ : Fin p := ⟨i.val - j.val, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · have h1 : r₀.val + j.val = i.val := by dsimp only [r₀]; omega
        rw [h1, Nat.mod_eq_of_lt i.2, if_pos rfl, if_pos i.2]
      · intro r _ hr
        rw [if_neg]
        intro hmod
        apply hr; apply Fin.ext; dsimp only [r₀]
        by_cases hrj : r.val + j.val < p
        · rw [Nat.mod_eq_of_lt hrj] at hmod; omega
        · have h1 : r.val + j.val = (r.val + j.val - p) + p := by omega
          conv_lhs at hmod => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · rw [if_neg hji]
      let r₀ : Fin p := ⟨i.val + p - j.val, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · have h1 : r₀.val + j.val = i.val + p := by dsimp only [r₀]; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2, if_pos rfl, if_neg (by omega)]
      · intro r _ hr
        rw [if_neg]
        intro hmod
        apply hr; apply Fin.ext; dsimp only [r₀]
        by_cases hrj : r.val + j.val < p
        · rw [Nat.mod_eq_of_lt hrj] at hmod; omega
        · have h1 : r.val + j.val = (r.val + j.val - p) + p := by omega
          conv_lhs at hmod => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro h; exact absurd (Finset.mem_univ r₀) h
  -- Telescoping identities in R_H (characteristic 2)
  have hr_char2 : ∀ x : R_H, x + x = 0 := by
    intro x
    apply MonoidAlgebra.coeff_injective; ext g
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hrb_rJ : r_b * r_J = ∑ r : Fin p, MonoidAlgebra.single (b_H ^ (r.val + 1)) 1 := by
    dsimp only [r_b, r_J]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, pow_succ']
  have hrJ_rb : r_J * r_b = r_b * r_J := by
    dsimp only [r_b, r_J]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, ← pow_succ, ← pow_succ']
  have hrh_rJ : r_h * r_J = r_c := by
    dsimp only [r_h]
    rw [add_mul, one_mul, hrb_rJ]
    let zero_p : Fin p := ⟨0, hp.pos⟩
    let last_p : Fin p := ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
    let S : R_H := ∑ r ∈ Finset.univ.erase last_p, MonoidAlgebra.single (b_H ^ (r.val + 1)) 1
    have hmid_eq : (∑ r ∈ Finset.univ.erase zero_p, MonoidAlgebra.single (b_H ^ r.val) 1) = S := by
      dsimp only [S]
      refine Finset.sum_nbij (fun r : Fin p => ⟨r.val - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        rw [Finset.mem_erase]
        refine ⟨fun h => ?_, Finset.mem_univ _⟩
        have hv := congrArg Fin.val h; dsimp only [last_p] at hv; omega
      · intro r₁ hr₁ r₂ hr₂ h
        have h1 : r₁.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₁).1 (Fin.ext h0)
        have h2 : r₂.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₂).1 (Fin.ext h0)
        have hv := congrArg Fin.val h; dsimp at hv
        exact Fin.ext (by omega)
      · intro s hs
        have hsn : s.val ≠ p - 1 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
        refine ⟨⟨s.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        rw [Finset.mem_coe, Finset.mem_erase]
        refine ⟨fun h => ?_, Finset.mem_univ _⟩
        have hv := congrArg Fin.val h; dsimp only [zero_p] at hv; omega
      · intro r hr
        have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        congr 2; dsimp; omega
    have hsplit1 : r_J = 1 + S := by
      rw [← hmid_eq]
      dsimp only [r_J]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zero_p)]
      simp only [zero_p, pow_zero, ← MonoidAlgebra.one_def]
    have hsplit2 : (∑ r : Fin p, MonoidAlgebra.single (b_H ^ (r.val + 1)) 1) =
        MonoidAlgebra.single (incl t) 1 + S := by
      dsimp only [S]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last_p)]
      congr 1
      have hbp_eq : b_H ^ (last_p.val + 1) = incl t := by
        apply Subtype.ext
        rw [Subgroup.coe_pow]
        change b ^ (p - 1 + 1) = b ^ p
        rw [Nat.sub_add_cancel hp.one_le]
      rw [hbp_eq]
    calc r_J + ∑ r : Fin p, MonoidAlgebra.single (b_H ^ (r.val + 1)) 1
        = (1 + S) + (MonoidAlgebra.single (incl t) 1 + S) := by rw [hsplit1, hsplit2]
      _ = (1 + MonoidAlgebra.single (incl t) 1) + (S + S) := by abel
      _ = r_c := by rw [hr_char2 S, add_zero]
  have hrJ_rh : r_J * r_h = r_c := by
    dsimp only [r_h]
    rw [mul_add, mul_one, hrJ_rb]
    rw [← hrh_rJ]
    dsimp only [r_h]
    rw [add_mul, one_mul]
  -- r_c is central in R_H
  have ht_comm_H : ∀ h : H, h * incl t = incl t * h := by
    intro ⟨g, hg⟩
    apply Subtype.ext
    change g * b ^ p = b ^ p * g
    refine Subgroup.closure_induction (p := fun x _ => x * b ^ p = b ^ p * x) ?_ ?_ ?_ ?_ hg
    · rintro x (hxM | rfl)
      · exact congrArg Subtype.val (hM₀_ab ⟨x, hxM⟩ t)
      · rw [← pow_succ', ← pow_succ]
    · simp
    · intro x y _ _ ihx ihy
      rw [mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
    · intro x _ ihx
      calc x⁻¹ * b ^ p = x⁻¹ * (b ^ p * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * b ^ p) * x⁻¹ := by rw [← ihx]
        _ = b ^ p * x⁻¹ := by group
  have hrc_central : ∀ x : R_H, x * r_c = r_c * x := by
    intro x
    dsimp only [r_c]
    rw [mul_add, add_mul, mul_one, one_mul]
    congr 1
    apply MonoidAlgebra.coeff_injective; ext g
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
    simp only [MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
    refine Finsupp.sum_congr fun m₁ _ => ?_
    rw [Finsupp.sum_single_index (by simp), one_mul, mul_one, ht_comm_H m₁]
  exact ⟨H, Ψ, r_a, r_a_inv, r_b, r_h, r_J, r_c, hra_ne, hra_inv_ne, hra_mul, hrh_rJ, hrJ_rh,
    hrc_central, hΨ_ra, hΨ_ra_inv, hB_def, hΨ_rh, hΨ_rc, hΨ_rJ_entry⟩

lemma exists_free_subgroup_in_Γ {G : Type} [Group G]
    (hnd : ∀ a b : MonoidAlgebra (ZMod 2) G, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    {Γ : Type} [Group Γ]
    (φ : {x : MonoidAlgebra (ZMod 2) G // x ≠ 0} → Γ)
    (hφ_mul : ∀ a b : {x : MonoidAlgebra (ZMod 2) G // x ≠ 0},
      φ ⟨a.1 * b.1, hnd a.1 b.1 a.2 b.2⟩ = φ a * φ b)
    (hφ_inj : Function.Injective φ)
    {p : ℕ} (hp : p.Prime) (b : G) (M₀ : Subgroup G)
    (hM₀_fg : Group.FG M₀) (htf : IsTorsionFree G)
    (hM₀_ab : ∀ x y : M₀, x * y = y * x)
    (hb_norm : ∀ m : M₀, b * m.1 * b⁻¹ ∈ M₀)
    (hbp_mem : b ^ p ∈ M₀)
    (hb_min : ∀ j : ℕ, 0 < j → j < p → b ^ j ∉ M₀)
    (hM₀_nt : ∃ a₀ : M₀, b * a₀.1 * b⁻¹ ≠ a₀.1)
    (hbp_ne1 : b ^ p ≠ 1) :
    ∃ f : FreeGroup Bool →* Γ, Function.Injective f := by
  classical
  let : CommGroup M₀ := { (inferInstance : Group M₀) with mul_comm := hM₀_ab }
  -- Define conjugation automorphism θ : M₀ ≃* M₀
  have hbinv_norm : ∀ m : M₀, b⁻¹ * m.1 * b ∈ M₀ := by
    intro m
    have hiter : ∀ n : ℕ, ∀ x : M₀, b ^ n * x.1 * (b ^ n)⁻¹ ∈ M₀ := by
      intro n; induction n with
      | zero => intro x; simp [x.2]
      | succ n ih =>
        intro x
        have h1 : b ^ (n + 1) * x.1 * (b ^ (n + 1))⁻¹ =
            b * (b ^ n * x.1 * (b ^ n)⁻¹) * b⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
        rw [h1]
        exact hb_norm ⟨_, ih x⟩
    have hp1 : b⁻¹ * m.1 * b = (b ^ p)⁻¹ * (b ^ (p - 1) * m.1 * (b ^ (p - 1))⁻¹) * b ^ p := by
      have hbp_eq' : b ^ p = b ^ (p - 1) * b := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      calc b⁻¹ * m.1 * b
          = (b ^ (p - 1) * b)⁻¹ * (b ^ (p - 1) * m.1 * (b ^ (p - 1))⁻¹) * (b ^ (p - 1) * b) := by
            rw [mul_inv_rev]; group
        _ = (b ^ p)⁻¹ * (b ^ (p - 1) * m.1 * (b ^ (p - 1))⁻¹) * b ^ p := by rw [← hbp_eq']
    rw [hp1]
    exact M₀.mul_mem (M₀.mul_mem (M₀.inv_mem hbp_mem) (hiter (p - 1) m)) hbp_mem
  let θ : M₀ ≃* M₀ :=
    { toFun := fun m => ⟨b * m.1 * b⁻¹, hb_norm m⟩
      invFun := fun m => ⟨b⁻¹ * m.1 * b, hbinv_norm m⟩
      left_inv := fun m => Subtype.ext (by group)
      right_inv := fun m => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hθ_iter_val : ∀ (n : ℕ) (m : M₀), (θ^[n] m).1 = b ^ n * m.1 * (b ^ n)⁻¹ := by
    intro n; induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      rw [Function.iterate_succ_apply']
      change b * (θ^[n] m).1 * b⁻¹ = _
      rw [ih m, pow_succ', mul_inv_rev]; group
  have hθ_ord : ∀ m : M₀, θ^[p] m = m := by
    intro m
    apply Subtype.ext
    rw [hθ_iter_val]
    have hcomm := congrArg Subtype.val (hM₀_ab ⟨b ^ p, hbp_mem⟩ m)
    change b ^ p * m.1 = m.1 * b ^ p at hcomm
    rw [hcomm]; group
  have hθ_nt : ∃ a₀ : M₀, θ a₀ ≠ a₀ := by
    obtain ⟨a₀, ha₀⟩ := hM₀_nt
    exact ⟨a₀, fun h => ha₀ (congrArg Subtype.val h)⟩
  have hM₀_tf : ∀ x : M₀, x ≠ 1 → ∀ n : ℕ, 0 < n → x ^ n ≠ 1 := by
    intro x hx n hn hpow
    exact htf x.1 (fun h => hx (Subtype.ext h)) n hn (congrArg Subtype.val hpow)
  -- Apply Section 4b to get a', k, μ
  obtain ⟨a', k, μ, _ha'_ne1, hk0, hμ_mul, hμ_one, hμ_fix, hμ_max, hμ_min⟩ :=
    exists_valuation_hom hM₀_fg hM₀_tf hp θ hθ_ord hθ_nt
  let orb (j : Fin p) : M₀ := (θ.symm)^[j.val] a'
  let t : M₀ := ⟨b ^ p, hbp_mem⟩
  have ht_ne1 : t ≠ 1 := fun h => hbp_ne1 (congrArg Subtype.val h)
  have hθ_t : θ t = t := Subtype.ext (by change b * b ^ p * b⁻¹ = b ^ p; rw [← pow_succ', pow_succ]; group)
  have hμ_t : μ t = 0 := hμ_fix t hθ_t
  -- Domain property for R_M and valuation valK on K₀ = FractionRing R_M
  let R_M := MonoidAlgebra (ZMod 2) M₀
  let R_G := MonoidAlgebra (ZMod 2) G
  have hndM : ∀ x y : R_M, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
    intro x y hx hy hxy
    let jM_G : R_M →+* R_G := MonoidAlgebra.mapDomainRingHom (ZMod 2) M₀.subtype
    have hj_inj : Function.Injective jM_G := MonoidAlgebra.mapDomain_injective Subtype.val_injective
    have hx' : jM_G x ≠ 0 := fun h => hx (hj_inj (h.trans (map_zero _).symm))
    have hy' : jM_G y ≠ 0 := fun h => hy (hj_inj (h.trans (map_zero _).symm))
    exact hnd _ _ hx' hy' (by rw [← map_mul, hxy, map_zero])
  have : NoZeroDivisors R_M :=
    ⟨fun {x y} hxy => by by_contra h; push Not at h; exact hndM x y h.1 h.2 hxy⟩
  have : Nontrivial R_M := ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun f : R_M => f.coeff 1) h
    simp only [MonoidAlgebra.coeff_one_one, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1⟩⟩
  have : IsDomain R_M := NoZeroDivisors.to_isDomain R_M
  let K₀ := FractionRing R_M
  obtain ⟨valK, hvalK_zero, hvalK_bot, hvalK_single, hvalK_one_add, hvalK_mul, hvalK_add,
    _hvalK_neg, hvalK_ultra⟩ := exists_valuation_on_fractionRing hndM μ hμ_mul hμ_one
  let dK (j : Fin p) : K₀ := algebraMap R_M K₀ (MonoidAlgebra.single (orb j) 1)
  let t_K : K₀ := algebraMap R_M K₀ (MonoidAlgebra.single t 1)
  have hdK_ne : ∀ j : Fin p, dK j ≠ 0 := fun j h0 => by
    have hv := hvalK_single (orb j)
    change valK (dK j) = _ at hv
    rw [h0, hvalK_zero] at hv
    exact WithBot.coe_ne_bot hv.symm
  -- Apply exists_matrix_rep_H
  obtain ⟨H, Ψ, r_a, r_a_inv, r_b, r_h, r_J, r_c, hra_ne, hra_inv_ne, hra_mul, hrh_rJ, hrJ_rh,
    hrc_central, hΨ_ra, hΨ_ra_inv, hB_def, hΨ_rh, hΨ_rc, hΨ_rJ_entry⟩ :=
    exists_matrix_rep_H hp b M₀ hM₀_ab hb_norm hbp_mem hb_min θ (fun _ => rfl) a'
      (algebraMap R_M K₀) hdK_ne
  let R_H := MonoidAlgebra (ZMod 2) H
  -- Invertibility and valuation of 1 + t_K and J_mat
  have hval_one_add_t : valK (1 + t_K) = (0 : WithBot ℤ) := by
    have h := hvalK_one_add t ht_ne1 hμ_t
    simpa only [map_add, map_one, t_K] using h
  have h1t_ne0 : (1 : K₀) + t_K ≠ 0 := fun h0 => by
    rw [h0, hvalK_zero] at hval_one_add_t; exact WithBot.coe_ne_bot hval_one_add_t.symm
  have hval1 : valK (1 : K₀) = (0 : WithBot ℤ) := by
    have := hvalK_single 1; rw [hμ_one, ← MonoidAlgebra.one_def, map_one] at this; exact this
  have hvalt : valK t_K = (0 : WithBot ℤ) := by
    have := hvalK_single t; rw [hμ_t] at this; exact this
  have hval_1t_inv : valK (1 + t_K)⁻¹ = (0 : WithBot ℤ) := by
    obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp (mt (hvalK_bot _).mp (inv_ne_zero h1t_ne0))
    have h := hvalK_mul (1 + t_K) (1 + t_K)⁻¹
    rw [mul_inv_cancel₀ h1t_ne0, hval1, hval_one_add_t, ← hz, zero_add] at h
    rw [← hz]; exact h.symm
  let B_mat : Matrix (Fin p) (Fin p) K₀ := Ψ r_b
  let J_mat : Matrix (Fin p) (Fin p) K₀ := (1 + t_K)⁻¹ • Ψ r_J
  have hJ_val : ∀ i j : Fin p, valK (J_mat i j) = (0 : WithBot ℤ) := by
    intro i j
    dsimp only [J_mat]
    rw [Matrix.smul_apply, smul_eq_mul, hvalK_mul, hval_1t_inv, hΨ_rJ_entry i j]
    split_ifs
    · rw [hval1]; rfl
    · rw [hvalt]; rfl
  have hJh : J_mat * (1 + B_mat) = 1 := by
    dsimp only [J_mat, B_mat]
    rw [← hΨ_rh, Matrix.smul_mul, ← map_mul, hrJ_rh, hΨ_rc, smul_smul, inv_mul_cancel₀ h1t_ne0,
      one_smul]
  have hhJ : (1 + B_mat) * J_mat = 1 := by
    dsimp only [J_mat, B_mat]
    rw [← hΨ_rh, Matrix.mul_smul, ← map_mul, hrh_rJ, hΨ_rc, smul_smul, inv_mul_cancel₀ h1t_ne0,
      one_smul]
  -- Apply Lemma 5.1 (ultrametric_pingpong_free)
  have hpingpong := ultrametric_pingpong_free valK hvalK_zero hvalK_bot hvalK_mul hvalK_add
    hvalK_ultra hp k hk0 dK (fun j => μ (orb j)) (fun j => hvalK_single (orb j))
    (fun j hj => hμ_max j hj) (fun j hj => hμ_min j hj)
    t_K hvalt J_mat hJ_val B_mat hB_def hJh hhJ
  -- Embed R_H into Γ via iH and φ
  let iH : R_H →+* R_G := MonoidAlgebra.mapDomainRingHom (ZMod 2) H.subtype
  have hiH_inj : Function.Injective iH := MonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hndH : ∀ x y : R_H, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := fun x y hx hy hxy =>
    hnd (iH x) (iH y) (fun h => hx (hiH_inj (h.trans (map_zero _).symm)))
      (fun h => hy (hiH_inj (h.trans (map_zero _).symm))) (by rw [← map_mul, hxy, map_zero])
  let φH (x : R_H) (hx : x ≠ 0) : Γ :=
    φ ⟨iH x, fun h => hx (hiH_inj (h.trans (map_zero _).symm))⟩
  have hφH_mul : ∀ (x y : R_H) (hx : x ≠ 0) (hy : y ≠ 0),
      φH (x * y) (hndH x y hx hy) = φH x hx * φH y hy := by
    intro x y hx hy
    dsimp only [φH]
    have h := hφ_mul ⟨iH x, fun h0 => hx (hiH_inj (h0.trans (map_zero _).symm))⟩
      ⟨iH y, fun h0 => hy (hiH_inj (h0.trans (map_zero _).symm))⟩
    convert h using 2
    ext1; exact map_mul iH x y
  have hφH_inj : ∀ (x y : R_H) (hx : x ≠ 0) (hy : y ≠ 0), φH x hx = φH y hy → x = y := by
    intro x y hx hy h
    exact hiH_inj (congrArg Subtype.val (hφ_inj h))
  have h1_ne : (1 : R_H) ≠ 0 := fun h => by
    have := congrArg (fun f : R_H => f.coeff 1) h
    simp only [MonoidAlgebra.coeff_one_one, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact one_ne_zero this
  have hφH_one : φH 1 h1_ne = 1 := by
    have h := hφH_mul 1 1 h1_ne h1_ne
    simp only [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hpow_ne : ∀ (x : R_H), x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := by
    intro x hx n; induction n with
    | zero => exact h1_ne
    | succ n ih => rw [pow_succ]; exact hndH _ _ ih hx
  have hφH_pow : ∀ (x : R_H) (hx : x ≠ 0) (n : ℕ),
      φH (x ^ n) (hpow_ne x hx n) = (φH x hx) ^ n := by
    intro x hx n; induction n with
    | zero => simpa using hφH_one
    | succ n ih =>
      have h := hφH_mul (x ^ n) x (hpow_ne x hx n) hx
      rw [ih] at h
      simpa [pow_succ] using h
  have hrc_ne : r_c ≠ 0 := fun h => by
    have h1 := congrArg Ψ h
    rw [hΨ_rc, map_zero] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hp.pos⟩) ⟨0, hp.pos⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
    exact h1t_ne0 h00
  have hrh_ne : r_h ≠ 0 := fun h => hrc_ne (by rw [← hrh_rJ, h, zero_mul])
  have hrJ_ne : r_J ≠ 0 := fun h => hrc_ne (by rw [← hrh_rJ, h, mul_zero])
  -- Centrality of φH r_c and its inverse in image of φH
  have hφc_comm : ∀ (x : R_H) (hx : x ≠ 0), φH x hx * φH r_c hrc_ne = φH r_c hrc_ne * φH x hx := by
    intro x hx
    rw [← hφH_mul x r_c hx hrc_ne, ← hφH_mul r_c x hrc_ne hx]
    congr 1; exact hrc_central x
  have hφc_inv_comm : ∀ (x : R_H) (hx : x ≠ 0),
      φH x hx * (φH r_c hrc_ne)⁻¹ = (φH r_c hrc_ne)⁻¹ * φH x hx := by
    intro x hx
    calc φH x hx * (φH r_c hrc_ne)⁻¹
        = (φH r_c hrc_ne)⁻¹ * (φH r_c hrc_ne * φH x hx) * (φH r_c hrc_ne)⁻¹ := by group
      _ = (φH r_c hrc_ne)⁻¹ * (φH x hx * φH r_c hrc_ne) * (φH r_c hrc_ne)⁻¹ := by
          rw [← hφc_comm x hx]
      _ = (φH r_c hrc_ne)⁻¹ * φH x hx := by group
  have hφc_inv_pow_comm : ∀ (x : R_H) (hx : x ≠ 0) (n : ℕ),
      ((φH r_c hrc_ne)⁻¹) ^ n * φH x hx = φH x hx * ((φH r_c hrc_ne)⁻¹) ^ n := by
    intro x hx n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, ← hφc_inv_comm x hx, ← mul_assoc, ih, mul_assoc]
  have hφa_inv : (φH r_a hra_ne)⁻¹ = φH r_a_inv hra_inv_ne := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hφH_mul r_a r_a_inv hra_ne hra_inv_ne]
    convert hφH_one
  have hφh_inv : (φH r_h hrh_ne)⁻¹ = φH r_J hrJ_ne * (φH r_c hrc_ne)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, ← hφH_mul r_h r_J hrh_ne hrJ_ne]
    have : φH (r_h * r_J) (hndH r_h r_J hrh_ne hrJ_ne) = φH r_c hrc_ne := by congr 1
    rw [this, mul_inv_cancel]
  -- Define generators u_Γ and w_Γ in Γ
  let D : ℤ := μ (orb ⟨0, hp.pos⟩) - μ (orb k)
  let N : ℕ := D.toNat + 1
  let u_Γ : Γ := (φH r_a hra_ne) ^ N
  let g_Γ : Γ := (φH r_h hrh_ne)⁻¹ * φH r_a hra_ne * φH r_h hrh_ne
  let w_Γ : Γ := g_Γ * u_Γ * g_Γ⁻¹
  let f : FreeGroup Bool →* Γ := FreeGroup.lift (fun c => if c then u_Γ else w_Γ)
  refine ⟨f, ?_⟩
  rw [injective_iff_map_eq_one]
  intro word hfw
  by_contra hword_ne1
  let L : List (Bool × Bool) := word.toWord
  have hL_ne : L ≠ [] := fun h => hword_ne1 (by
    dsimp only [L] at h
    rw [← FreeGroup.mk_toWord (x := word), h]; rfl)
  have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  let evalΓLetter (c : Bool × Bool) : Γ :=
    match c with
    | (true, true) => u_Γ
    | (true, false) => u_Γ⁻¹
    | (false, true) => w_Γ
    | (false, false) => w_Γ⁻¹
  have hf_mk : ∀ W : List (Bool × Bool), f (FreeGroup.mk W) = (W.map evalΓLetter).prod := by
    intro W
    induction W with
    | nil => exact map_one f
    | cons c tl ih =>
      have hcons : FreeGroup.mk (c :: tl) = FreeGroup.mk [c] * FreeGroup.mk tl := rfl
      rw [hcons, map_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      rcases c with ⟨b1, b2⟩
      cases b1 <;> cases b2
      · change f (FreeGroup.of false)⁻¹ = w_Γ⁻¹
        rw [map_inv, FreeGroup.lift_apply_of]; rfl
      · change f (FreeGroup.of false) = w_Γ
        rw [FreeGroup.lift_apply_of]; rfl
      · change f (FreeGroup.of true)⁻¹ = u_Γ⁻¹
        rw [map_inv, FreeGroup.lift_apply_of]; rfl
      · change f (FreeGroup.of true) = u_Γ
        rw [FreeGroup.lift_apply_of]; rfl
  have hf_word : f word = (L.map evalΓLetter).prod := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := word)]
    exact hf_mk L
  -- Clear central denominators for each letter
  let A_mat : Matrix (Fin p) (Fin p) K₀ := Matrix.diagonal dK
  let A_inv_mat : Matrix (Fin p) (Fin p) K₀ := Matrix.diagonal (fun j => (dK j)⁻¹)
  let h_mat : Matrix (Fin p) (Fin p) K₀ := 1 + B_mat
  let g_mat : Matrix (Fin p) (Fin p) K₀ := J_mat * A_mat * h_mat
  let g_inv_mat : Matrix (Fin p) (Fin p) K₀ := J_mat * A_inv_mat * h_mat
  let evalMatLetter (c : Bool × Bool) : Matrix (Fin p) (Fin p) K₀ :=
    match c with
    | (true, true) => A_mat ^ N
    | (true, false) => A_inv_mat ^ N
    | (false, true) => g_mat * A_mat ^ N * g_inv_mat
    | (false, false) => g_mat * A_inv_mat ^ N * g_inv_mat
  have hΨ_rJ_eq : Ψ r_J = (1 + t_K) • J_mat := by
    dsimp only [J_mat]; rw [smul_smul, mul_inv_cancel₀ h1t_ne0, one_smul]
  have hg_form : g_Γ = φH (r_J * r_a * r_h) (hndH _ _ (hndH _ _ hrJ_ne hra_ne) hrh_ne) *
      (φH r_c hrc_ne)⁻¹ := by
    dsimp only [g_Γ]
    rw [hφh_inv]
    calc φH r_J hrJ_ne * (φH r_c hrc_ne)⁻¹ * φH r_a hra_ne * φH r_h hrh_ne
        = φH r_J hrJ_ne * ((φH r_c hrc_ne)⁻¹ * φH r_a hra_ne) * φH r_h hrh_ne := by group
      _ = φH r_J hrJ_ne * (φH r_a hra_ne * (φH r_c hrc_ne)⁻¹) * φH r_h hrh_ne := by
          rw [← hφc_inv_comm r_a hra_ne]
      _ = (φH r_J hrJ_ne * φH r_a hra_ne) * ((φH r_c hrc_ne)⁻¹ * φH r_h hrh_ne) := by group
      _ = (φH r_J hrJ_ne * φH r_a hra_ne) * (φH r_h hrh_ne * (φH r_c hrc_ne)⁻¹) := by
          rw [← hφc_inv_comm r_h hrh_ne]
      _ = φH (r_J * r_a * r_h) (hndH _ _ (hndH _ _ hrJ_ne hra_ne) hrh_ne) * (φH r_c hrc_ne)⁻¹ := by
          rw [hφH_mul (r_J * r_a) r_h (hndH _ _ hrJ_ne hra_ne) hrh_ne,
            hφH_mul r_J r_a hrJ_ne hra_ne]; group
  have hginv_form : g_Γ⁻¹ =
      φH (r_J * r_a_inv * r_h) (hndH _ _ (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne) *
      (φH r_c hrc_ne)⁻¹ := by
    have h1 : g_Γ⁻¹ = (φH r_h hrh_ne)⁻¹ * (φH r_a hra_ne)⁻¹ * φH r_h hrh_ne := by
      dsimp only [g_Γ]; group
    rw [h1, hφh_inv, hφa_inv]
    calc φH r_J hrJ_ne * (φH r_c hrc_ne)⁻¹ * φH r_a_inv hra_inv_ne * φH r_h hrh_ne
        = φH r_J hrJ_ne * ((φH r_c hrc_ne)⁻¹ * φH r_a_inv hra_inv_ne) * φH r_h hrh_ne := by group
      _ = φH r_J hrJ_ne * (φH r_a_inv hra_inv_ne * (φH r_c hrc_ne)⁻¹) * φH r_h hrh_ne := by
          rw [← hφc_inv_comm r_a_inv hra_inv_ne]
      _ = (φH r_J hrJ_ne * φH r_a_inv hra_inv_ne) * ((φH r_c hrc_ne)⁻¹ * φH r_h hrh_ne) := by group
      _ = (φH r_J hrJ_ne * φH r_a_inv hra_inv_ne) * (φH r_h hrh_ne * (φH r_c hrc_ne)⁻¹) := by
          rw [← hφc_inv_comm r_h hrh_ne]
      _ = φH (r_J * r_a_inv * r_h) (hndH _ _ (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne) *
          (φH r_c hrc_ne)⁻¹ := by
          rw [hφH_mul (r_J * r_a_inv) r_h (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne,
            hφH_mul r_J r_a_inv hrJ_ne hra_inv_ne]; group
  have hconj_clear : ∀ (X₂ : R_H) (hX₂ : X₂ ≠ 0),
      let P : R_H := r_J * r_a * r_h * X₂ * (r_J * r_a_inv * r_h)
      have hP : P ≠ 0 :=
        hndH _ _ (hndH _ _ (hndH _ _ (hndH _ _ hrJ_ne hra_ne) hrh_ne) hX₂)
          (hndH _ _ (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne)
      g_Γ * φH X₂ hX₂ * g_Γ⁻¹ = φH P hP * ((φH r_c hrc_ne)⁻¹) ^ 2 ∧
      Ψ P = g_mat * Ψ X₂ * g_inv_mat * (Ψ r_c) ^ 2 := by
    intro X₂ hX₂ P hP
    constructor
    · rw [hginv_form, hg_form]
      set X₁ := r_J * r_a * r_h
      set X₃ := r_J * r_a_inv * r_h
      have hX₁ : X₁ ≠ 0 := hndH _ _ (hndH _ _ hrJ_ne hra_ne) hrh_ne
      have hX₃ : X₃ ≠ 0 := hndH _ _ (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne
      calc φH X₁ hX₁ * (φH r_c hrc_ne)⁻¹ * φH X₂ hX₂ * (φH X₃ hX₃ * (φH r_c hrc_ne)⁻¹)
          = φH X₁ hX₁ * ((φH r_c hrc_ne)⁻¹ * φH X₂ hX₂) * φH X₃ hX₃ * (φH r_c hrc_ne)⁻¹ := by
            group
        _ = φH X₁ hX₁ * (φH X₂ hX₂ * (φH r_c hrc_ne)⁻¹) * φH X₃ hX₃ * (φH r_c hrc_ne)⁻¹ := by
            rw [← hφc_inv_comm X₂ hX₂]
        _ = φH X₁ hX₁ * φH X₂ hX₂ * ((φH r_c hrc_ne)⁻¹ * φH X₃ hX₃) * (φH r_c hrc_ne)⁻¹ := by
            group
        _ = φH X₁ hX₁ * φH X₂ hX₂ * (φH X₃ hX₃ * (φH r_c hrc_ne)⁻¹) * (φH r_c hrc_ne)⁻¹ := by
            rw [← hφc_inv_comm X₃ hX₃]
        _ = φH P hP * ((φH r_c hrc_ne)⁻¹) ^ 2 := by
            dsimp only [P]
            rw [hφH_mul (X₁ * X₂) X₃ (hndH _ _ hX₁ hX₂) hX₃, hφH_mul X₁ X₂ hX₁ hX₂, pow_two]; group
    · dsimp only [P]
      simp only [map_mul, hΨ_rJ_eq, hΨ_ra, hΨ_ra_inv, hΨ_rh, hΨ_rc]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, Matrix.mul_one, g_mat,
        g_inv_mat, h_mat, B_mat, A_mat, A_inv_mat]
      rfl
  have hletter_clear : ∀ c : Bool × Bool, ∃ (P : R_H) (hP : P ≠ 0) (E : ℕ),
      evalΓLetter c = φH P hP * ((φH r_c hrc_ne)⁻¹) ^ E ∧
      Ψ P = evalMatLetter c * (Ψ r_c) ^ E := by
    intro ⟨b1, b2⟩
    cases b1 <;> cases b2
    · -- (false, false): w_Γ⁻¹
      have huinv_form : u_Γ⁻¹ = φH (r_a_inv ^ N) (hpow_ne r_a_inv hra_inv_ne N) := by
        dsimp only [u_Γ]; rw [← inv_pow, hφa_inv, hφH_pow]
      have hw_inv_eq : w_Γ⁻¹ = g_Γ * u_Γ⁻¹ * g_Γ⁻¹ := by dsimp only [w_Γ]; group
      obtain ⟨h1, h2⟩ := hconj_clear (r_a_inv ^ N) (hpow_ne r_a_inv hra_inv_ne N)
      refine ⟨r_J * r_a * r_h * r_a_inv ^ N * (r_J * r_a_inv * r_h),
        hndH _ _ (hndH _ _ (hndH _ _ (hndH _ _ hrJ_ne hra_ne) hrh_ne) (hpow_ne _ hra_inv_ne N))
          (hndH _ _ (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne), 2, ?_, ?_⟩
      · dsimp only [evalΓLetter]; rw [hw_inv_eq, huinv_form]; exact h1
      · dsimp only [evalMatLetter]; rw [map_pow, hΨ_ra_inv] at h2; exact h2
    · -- (false, true): w_Γ
      have hu_form : u_Γ = φH (r_a ^ N) (hpow_ne r_a hra_ne N) := (hφH_pow r_a hra_ne N).symm
      obtain ⟨h1, h2⟩ := hconj_clear (r_a ^ N) (hpow_ne r_a hra_ne N)
      refine ⟨r_J * r_a * r_h * r_a ^ N * (r_J * r_a_inv * r_h),
        hndH _ _ (hndH _ _ (hndH _ _ (hndH _ _ hrJ_ne hra_ne) hrh_ne) (hpow_ne _ hra_ne N))
          (hndH _ _ (hndH _ _ hrJ_ne hra_inv_ne) hrh_ne), 2, ?_, ?_⟩
      · dsimp only [evalΓLetter, w_Γ]; rw [hu_form]; exact h1
      · dsimp only [evalMatLetter]; rw [map_pow, hΨ_ra] at h2; exact h2
    · -- (true, false): u_Γ⁻¹
      refine ⟨r_a_inv ^ N, hpow_ne r_a_inv hra_inv_ne N, 0, ?_, ?_⟩
      · dsimp only [evalΓLetter, u_Γ]
        rw [← inv_pow, hφa_inv, hφH_pow, pow_zero, mul_one]
      · dsimp only [evalMatLetter]
        rw [map_pow, hΨ_ra_inv, pow_zero, Matrix.mul_one]
    · -- (true, true): u_Γ
      refine ⟨r_a ^ N, hpow_ne r_a hra_ne N, 0, ?_, ?_⟩
      · dsimp only [evalΓLetter, u_Γ]
        rw [hφH_pow, pow_zero, mul_one]
      · dsimp only [evalMatLetter]
        rw [map_pow, hΨ_ra, pow_zero, Matrix.mul_one]
  -- Induction on word list to clear all central denominators
  have hword_clear : ∀ W : List (Bool × Bool), ∃ (P : R_H) (hP : P ≠ 0) (E : ℕ),
      (W.map evalΓLetter).prod = φH P hP * ((φH r_c hrc_ne)⁻¹) ^ E ∧
      Ψ P = (W.map evalMatLetter).prod * (Ψ r_c) ^ E := by
    intro W
    induction W with
    | nil =>
      refine ⟨1, h1_ne, 0, ?_, ?_⟩
      · simp [hφH_one]
      · simp
    | cons c tl ih =>
      obtain ⟨P₁, hP₁, E₁, hΓ₁, hΨ₁⟩ := hletter_clear c
      obtain ⟨P₂, hP₂, E₂, hΓ₂, hΨ₂⟩ := ih
      refine ⟨P₁ * P₂, hndH P₁ P₂ hP₁ hP₂, E₁ + E₂, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, hΓ₁, hΓ₂]
        calc φH P₁ hP₁ * ((φH r_c hrc_ne)⁻¹) ^ E₁ * (φH P₂ hP₂ * ((φH r_c hrc_ne)⁻¹) ^ E₂)
            = φH P₁ hP₁ * (((φH r_c hrc_ne)⁻¹) ^ E₁ * φH P₂ hP₂) * ((φH r_c hrc_ne)⁻¹) ^ E₂ := by
              group
          _ = φH P₁ hP₁ * (φH P₂ hP₂ * ((φH r_c hrc_ne)⁻¹) ^ E₁) * ((φH r_c hrc_ne)⁻¹) ^ E₂ := by
              rw [hφc_inv_pow_comm P₂ hP₂ E₁]
          _ = (φH P₁ hP₁ * φH P₂ hP₂) * (((φH r_c hrc_ne)⁻¹) ^ E₁ * ((φH r_c hrc_ne)⁻¹) ^ E₂) := by
              group
          _ = φH (P₁ * P₂) (hndH P₁ P₂ hP₁ hP₂) * ((φH r_c hrc_ne)⁻¹) ^ (E₁ + E₂) := by
              rw [← hφH_mul, ← pow_add]
      · rw [List.map_cons, List.prod_cons, map_mul, hΨ₁, hΨ₂]
        have hΨc_comm : ∀ M : Matrix (Fin p) (Fin p) K₀, (Ψ r_c) ^ E₁ * M = M * (Ψ r_c) ^ E₁ := by
          intro M
          rw [hΨ_rc, smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one]
        calc evalMatLetter c * (Ψ r_c) ^ E₁ * ((tl.map evalMatLetter).prod * (Ψ r_c) ^ E₂)
            = evalMatLetter c * ((Ψ r_c) ^ E₁ * (tl.map evalMatLetter).prod) * (Ψ r_c) ^ E₂ := by
              simp [Matrix.mul_assoc]
          _ = evalMatLetter c * ((tl.map evalMatLetter).prod * (Ψ r_c) ^ E₁) * (Ψ r_c) ^ E₂ := by
              rw [hΨc_comm]
          _ = evalMatLetter c * (tl.map evalMatLetter).prod * (Ψ r_c) ^ (E₁ + E₂) := by
              rw [pow_add]; simp [Matrix.mul_assoc]
  obtain ⟨P, hP, E, hΓL, hΨL⟩ := hword_clear L
  have hΓ1 : φH P hP * ((φH r_c hrc_ne)⁻¹) ^ E = 1 := by
    rw [← hΓL, ← hf_word, hfw]
  have hφP_eq : φH P hP = φH (r_c ^ E) (hpow_ne r_c hrc_ne E) := by
    rw [hφH_pow r_c hrc_ne E]
    rw [inv_pow] at hΓ1
    exact eq_of_mul_inv_eq_one hΓ1
  have hP_eq : P = r_c ^ E := hφH_inj P (r_c ^ E) hP (hpow_ne r_c hrc_ne E) hφP_eq
  rw [hP_eq, map_pow] at hΨL
  have hL_mat_eq1 : (L.map evalMatLetter).prod = 1 := by
    have h1 : (L.map evalMatLetter).prod * ((1 + t_K) ^ E • (1 : Matrix (Fin p) (Fin p) K₀)) =
        (1 + t_K) ^ E • (1 : Matrix (Fin p) (Fin p) K₀) := by
      have := hΨL.symm
      rw [hΨ_rc, smul_pow, one_pow] at this
      exact this
    rw [Matrix.mul_smul, Matrix.mul_one] at h1
    have hpow_ne0 : ((1 : K₀) + t_K) ^ E ≠ 0 := pow_ne_zero E h1t_ne0
    have h2 := congrArg (fun M : Matrix (Fin p) (Fin p) K₀ => (((1 + t_K) ^ E)⁻¹) • M) h1
    simp only [smul_smul, inv_mul_cancel₀ hpow_ne0, one_smul] at h2
    exact h2
  exact hpingpong L hL_ne hL_red hL_mat_eq1

end MO386507

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386507.main) := by
  rintro ⟨G, instG, hfg, htf, ⟨A, hA_fi, hA_ab⟩, hnc, hnd, ham⟩
  classical
  let N : Subgroup G := A.normalCore
  have hN_fi : N.FiniteIndex := Subgroup.finiteIndex_normalCore A
  have hN_ab : ∀ x y : N, x * y = y * x := by
    intro x y
    apply Subtype.ext
    have hx : x.1 ∈ A := A.normalCore_le x.2
    have hy : y.1 ∈ A := A.normalCore_le y.2
    exact congrArg (fun z : A => z.1) (hA_ab ⟨x.1, hx⟩ ⟨y.1, hy⟩)
  have hN_not_center : ¬ (N ≤ Subgroup.center G) :=
    MO386507.not_le_center_of_torsionFree htf hnc hN_fi
  obtain ⟨Γ, instΓ, _, hΓ_am, φ, hφ_mul, hφ_inj⟩ :=
    MO386507.exists_leftAmenable_matrix_rep hN_fi hN_ab hnd ham
  obtain ⟨p, hp, b, M₀, _hM₀_fi, hM₀_fg, hM₀_ab, hb_norm, hbp_mem, hb_min, hM₀_nt, hbp_ne1⟩ :=
    MO386507.exists_prime_action hfg htf hN_fi hN_ab hN_not_center
  obtain ⟨f, hf_inj⟩ :=
    MO386507.exists_free_subgroup_in_Γ hnd φ hφ_mul hφ_inj hp b M₀ hM₀_fg htf hM₀_ab
      hb_norm hbp_mem hb_min hM₀_nt hbp_ne1
  exact MO386507.not_leftAmenable_freeGroup_bool
    (MO386507.leftAmenable_of_inj_hom hΓ_am f hf_inj)
