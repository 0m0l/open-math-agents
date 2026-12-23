import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Kaplansky.idempotent_conjecture.R2.H2.R1.H1` (Zalesskii's Trace Theorem, 1972)

We prove both halves of the bridge:
1. **Zalesskii's characteristic-`p` trace theorem**: writing `p = m + 1` and expanding
   `a = a ^ p = ∑_{w : Fin p → S} single (wordProd w) (wordProd (a.coeff ∘ w))`,
   we split the sum for `a.coeff 1 = (a ^ p).coeff 1` into constant and non-constant words:
   - Constant words `w = fun _ => g` have product `g ^ p`; by `Monoid.IsTorsionFree G`,
     `g ^ p = 1 ↔ g = 1`, yielding total contribution `(a.coeff 1) ^ p`.
   - Non-constant words are preserved by cyclic rotation `σ`, which conjugates `wordProd w` in `G`
     (preserving `wordProd w = 1`) and preserves the commutative coefficient product in `K`.
     Because `p` is prime, every non-constant word has a `σ`-orbit of exact size `p`, contributing
     `p • F w = 0` in characteristic `p`; strong induction on cardinality shows the entire
     non-constant sum vanishes.
2. **Support `≤ 1` discharge**: if `a.coeff.support = ∅`, `a = 0`; if `a.coeff.support = {g}`,
   then `a = single g c` (`c ≠ 0`), and `a * a = a` forces `g * g = g` (hence `g = 1`) and
   `c * c = c` (hence `c = 1`), giving `a = 1`.
-/

private def q1 {M : Type} [Monoid M] : ∀ n : ℕ, (Fin n → M) → M
  | 0, _ => 1
  | n + 1, w => q1 n (fun i => w i.castSucc) * w (Fin.last n)

private lemma q2 {M : Type} [Monoid M] (x : M) (n : ℕ) :
    q1 n (fun _ : Fin n => x) = x ^ n := by
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    change q1 n (fun _ : Fin n => x) * x = x ^ (n + 1)
    rw [ih, pow_succ]

private lemma q3 {M : Type} [Monoid M] (n : ℕ) (w : Fin (n + 1) → M) :
    q1 (n + 1) w = w 0 * q1 n (fun i => w i.succ) := by
  induction n with
  | zero =>
    change 1 * w 0 = w 0 * 1
    rw [one_mul, mul_one]
  | succ n ih =>
    change q1 (n + 1) (fun i => w i.castSucc) * w (Fin.last (n + 1)) =
      w 0 * (q1 n (fun i => w i.castSucc.succ) * w (Fin.last n).succ)
    rw [ih (fun i => w i.castSucc), mul_assoc]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
    have z32 : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
    have z39 : (fun i : Fin n => w i.succ.castSucc) = (fun i : Fin n => w i.castSucc.succ) := by
      funext i
      congr 1
    rw [h0, z32, z39]

private lemma q4 {K G : Type} [Semiring K] [Monoid G] [DecidableEq G]
    (a : MonoidAlgebra K G) (n : ℕ) :
    a ^ n = ∑ w ∈ Fintype.piFinset (fun _ : Fin n => a.coeff.support),
      MonoidAlgebra.single (q1 n w) (q1 n (fun i => a.coeff (w i))) := by
  let S : Finset G := a.coeff.support
  induction n with
  | zero =>
    have z42 : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
      ext w
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _
        funext i
        exact Fin.elim0 i
      · intro _ i
        exact Fin.elim0 i
    rw [pow_zero, z42, Finset.sum_singleton]
    exact MonoidAlgebra.one_def
  | succ n ih =>
    have z23 : a = ∑ g ∈ S, MonoidAlgebra.single g (a.coeff g) :=
      a.sum_coeff_single.symm
    rw [pow_succ, ih]
    conv_lhs => arg 2; rw [z23]
    rw [Finset.sum_mul]
    have z34 : (∑ w ∈ Fintype.piFinset (fun _ : Fin n => S),
        MonoidAlgebra.single (q1 n w) (q1 n (fun i => a.coeff (w i))) *
        ∑ g ∈ S, MonoidAlgebra.single g (a.coeff g)) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ S,
          MonoidAlgebra.single (q1 n p.1 * p.2)
            (q1 n (fun i => a.coeff (p.1 i)) * a.coeff p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact MonoidAlgebra.single_mul_single _ _ _ _
    rw [z34]
    let z0 : (Fin n → G) × G → (Fin (n + 1) → G) := fun p => Fin.snoc p.1 p.2
    have z9 : Function.Injective z0 := by
      intro p q z17
      have h1 : p.1 = q.1 := by
        funext i
        have hi := congrFun z17 i.castSucc
        simpa only [z0, Fin.snoc_castSucc] using hi
      have h2 : p.2 = q.2 := by
        have hl := congrFun z17 (Fin.last n)
        simpa only [z0, Fin.snoc_last] using hl
      exact Prod.ext h1 h2
    have z37 : (Fintype.piFinset (fun _ : Fin n => S) ×ˢ S).image z0 =
        Fintype.piFinset (fun _ : Fin (n + 1) => S) := by
      ext w
      rw [Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨v, g⟩, z13, rfl⟩ i
        rw [Finset.mem_product, Fintype.mem_piFinset] at z13
        by_cases hi : i.val < n
        · have z1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
          rw [z1]
          dsimp only [z0]
          rw [Fin.snoc_castSucc]
          exact z13.1 ⟨i.val, hi⟩
        · have z1 : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
          rw [z1]
          dsimp only [z0]
          rw [Fin.snoc_last]
          exact z13.2
      · intro hw
        refine ⟨(fun i => w i.castSucc, w (Fin.last n)), ?_, ?_⟩
        · rw [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨fun i => hw i.castSucc, hw (Fin.last n)⟩
        · funext i
          dsimp only [z0]
          by_cases hi : i.val < n
          · have z1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
            rw [z1, Fin.snoc_castSucc]
          · have z1 : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
            rw [z1, Fin.snoc_last]
    rw [← z37, Finset.sum_image (fun x _ y _ h => z9 h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have z43 : q1 (n + 1) (z0 p) = q1 n p.1 * p.2 := by
      dsimp only [q1, z0]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have z44 : q1 (n + 1) (fun i => a.coeff (z0 p i)) =
        q1 n (fun i => a.coeff (p.1 i)) * a.coeff p.2 := by
      dsimp only [q1, z0]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [z43, z44]

private lemma q5 {K α : Type} [Field K] [DecidableEq α]
    {p : ℕ} [CharP K p] (hp : p.Prime)
    (σ : α → α) (hσ_inj : Function.Injective σ) (hσ_pow : ∀ x : α, σ^[p] x = x)
    (F : α → K) (hF : ∀ x : α, F (σ x) = F x)
    (T : Finset α) (z4 : ∀ x ∈ T, σ x ∈ T)
    (z2 : ∀ x ∈ T, σ x ≠ x) :
    ∑ x ∈ T, F x = 0 := by
  have z3 : ∀ {U : Finset α}, (∀ x ∈ U, σ x ∈ U) →
      ∀ (k : ℕ) {x : α}, x ∈ U → σ^[k] x ∈ U := by
    intro U hU k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hU _ (ih hx)
  have z18 : ∀ (k : ℕ) (x : α), F (σ^[k] x) = F x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', hF, ih]
  have z10 : ∀ (d u : ℕ) (x : α), σ^[d] x = x → σ^[u * d] x = x := by
    intro d u x hx
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hx]
  have z14 : ∀ x : α, σ x ≠ x → Function.Injective (fun k : Fin p => σ^[k.val] x) := by
    intro x hx k₁ k₂ hk
    dsimp only at hk
    by_contra hne
    have z25 : k₁.val < k₂.val ∨ k₂.val < k₁.val := by
      have : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
      omega
    have z12 : ∃ d : ℕ, 0 < d ∧ d < p ∧ σ^[d] x = x := by
      rcases z25 with z40 | z40
      · refine ⟨k₂.val - k₁.val, by omega, by omega, ?_⟩
        have z11 : k₁.val + (k₂.val - k₁.val) = k₂.val := by omega
        have z1 : σ^[k₁.val] (σ^[k₂.val - k₁.val] x) = σ^[k₁.val] x := by
          rw [← Function.iterate_add_apply, z11, hk]
        exact (hσ_inj.iterate k₁.val) z1
      · refine ⟨k₁.val - k₂.val, by omega, by omega, ?_⟩
        have z11 : k₂.val + (k₁.val - k₂.val) = k₁.val := by omega
        have z1 : σ^[k₂.val] (σ^[k₁.val - k₂.val] x) = σ^[k₂.val] x := by
          rw [← Function.iterate_add_apply, z11, hk.symm]
        exact (hσ_inj.iterate k₂.val) z1
    obtain ⟨d, hd0, hdp, hfix_d⟩ := z12
    have z35 : Nat.Coprime d p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd0 hdp)).symm
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let u : ℕ := ((d : ZMod p)⁻¹).val
    have z20 : (u * d) % p = 1 := by
      have hz : ((u * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_mul, Nat.cast_one]
        have z28 : (u : ZMod p) = (d : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
        rw [z28, mul_comm]
        exact ZMod.coe_mul_inv_eq_one d z35
      have z5 : u * d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff (u * d) 1 p).mp hz
      change (u * d) % p = 1 % p at z5
      rw [Nat.mod_eq_of_lt hp.one_lt] at z5
      exact z5
    have z36 : u * d = p * (u * d / p) + 1 := by
      rw [← z20, Nat.div_add_mod]
    have z31 : σ x = x := by
      have h1 : σ^[u * d] x = x := z10 d u x hfix_d
      rw [z36, add_comm, Function.iterate_add_apply] at h1
      have z17 : σ^[p * (u * d / p)] x = x := by
        rw [mul_comm]
        exact z10 p (u * d / p) x (hσ_pow x)
      rw [z17] at h1
      rw [Function.iterate_one] at h1
      exact h1
    exact hx z31
  suffices ∀ (n : ℕ) (U : Finset α), U.card = n → (∀ x ∈ U, σ x ∈ U) → (∀ x ∈ U, σ x ≠ x) →
      ∑ x ∈ U, F x = 0 from this T.card T rfl z4 z2
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T z45 z4 z2
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, z29⟩
    · simp
    · let O : Finset α := (Finset.univ : Finset (Fin p)).image (fun k => σ^[k.val] x₀)
      have z6 : O ⊆ T := by
        intro y hy
        simp only [O, Finset.mem_image] at hy
        obtain ⟨k, _, rfl⟩ := hy
        exact z3 z4 k.val z29
      have z19 : O.card = p := by
        dsimp only [O]
        rw [Finset.card_image_of_injective _ (z14 x₀ (z2 x₀ z29)), Finset.card_fin]
      have z22 : ∑ y ∈ O, F y = 0 := by
        have z24 : ∑ y ∈ O, F y = ∑ _y ∈ O, F x₀ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          simp only [O, Finset.mem_image] at hy
          obtain ⟨k, _, rfl⟩ := hy
          exact z18 k.val x₀
        rw [z24, Finset.sum_const, z19, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
      have z21 : ∀ y ∈ O, σ y ∈ O := by
        intro y hy
        simp only [O, Finset.mem_image] at hy ⊢
        obtain ⟨k, _, rfl⟩ := hy
        by_cases hk : k.val + 1 < p
        · refine ⟨⟨k.val + 1, hk⟩, Finset.mem_univ _, ?_⟩
          rw [Function.iterate_succ_apply']
        · refine ⟨⟨0, hp.pos⟩, Finset.mem_univ _, ?_⟩
          have z38 : k.val.succ = p := by omega
          change σ^[0] x₀ = σ (σ^[k.val] x₀)
          rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' σ k.val x₀, z38,
            hσ_pow x₀]
      have z15 : ∀ y ∈ T \ O, σ y ∈ T \ O := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨z4 y hy.1, fun z30 => hy.2 ?_⟩
        simp only [O, Finset.mem_image] at z30
        obtain ⟨k, _, hk⟩ := z30
        have z33 : σ^[p - 1] (σ y) = y := by
          rw [← Function.iterate_succ_apply]
          have z26 : 0 < p := hp.pos
          have z41 : (p - 1).succ = p := by omega
          rw [z41, hσ_pow y]
        rw [← z33, ← hk]
        exact z3 z21 (p - 1) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have z7 : (T \ O).card < n := by
        have hs : (T \ O).card + O.card = T.card := Finset.card_sdiff_add_card_eq_card z6
        have z26 : 0 < p := hp.pos
        omega
      have z8 : ∀ y ∈ T \ O, σ y ≠ y := fun y hy => z2 y (Finset.mem_sdiff.mp hy).1
      have z16 : ∑ y ∈ T \ O, F y = 0 := ih (T \ O).card z7 (T \ O) rfl z15 z8
      have z27 : ∑ y ∈ T, F y = (∑ y ∈ T \ O, F y) + ∑ y ∈ O, F y :=
        (Finset.sum_sdiff z6).symm
      rw [z27, z16, z22, add_zero]

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro p K _ _ G _ hp z47 a ha
    classical
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    have z31 : a ^ (m + 1) = a := ha.pow_succ_eq m
    have z19 : a.coeff 1 = (a ^ (m + 1)).coeff 1 := by rw [z31]
    let S : Finset G := a.coeff.support
    let W : Finset (Fin (m + 1) → G) := Fintype.piFinset (fun _ : Fin (m + 1) => S)
    let F : (Fin (m + 1) → G) → K := fun w =>
      if q1 (m + 1) w = 1 then q1 (m + 1) (fun i => a.coeff (w i)) else 0
    have z17 : (a ^ (m + 1)).coeff 1 = ∑ w ∈ W, F w := by
      rw [q4 a (m + 1), MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    let Wc : Finset (Fin (m + 1) → G) := W.filter (fun w => ∀ i : Fin (m + 1), w i = w 0)
    let Wnc : Finset (Fin (m + 1) → G) := W.filter (fun w => ¬ ∀ i : Fin (m + 1), w i = w 0)
    have z27 : ∑ w ∈ Wc, F w + ∑ w ∈ Wnc, F w = ∑ w ∈ W, F w :=
      Finset.sum_filter_add_sum_filter_not W (fun w => ∀ i : Fin (m + 1), w i = w 0) F
    have z18 : ∑ w ∈ Wc, F w = (a.coeff 1) ^ (m + 1) := by
      let w₁ : Fin (m + 1) → G := fun _ => 1
      have z2 : ∀ w ∈ Wc, w ≠ w₁ → F w = 0 := by
        intro w hw z13
        simp only [Wc, Finset.mem_filter] at hw
        have z8 : w = fun _ => w 0 := funext hw.2
        have z25 : w 0 ≠ 1 := by
          intro h1
          apply z13
          rw [z8]
          funext _
          exact h1
        have z20 : q1 (m + 1) w ≠ 1 := by
          rw [z8, q2]
          intro z33
          have z34 : IsOfFinOrder (w 0) :=
            isOfFinOrder_iff_pow_eq_one.mpr ⟨m + 1, Nat.succ_pos m, z33⟩
          exact z25 (z47.eq_one_of_isOfFinOrder z34)
        dsimp only [F]
        exact if_neg z20
      by_cases h1S : (1 : G) ∈ S
      · have z21 : w₁ ∈ Wc := by
          simp only [Wc, W, Finset.mem_filter, Fintype.mem_piFinset]
          exact ⟨fun _ => h1S, fun _ => rfl⟩
        rw [Finset.sum_eq_single w₁ (fun w hw z13 => z2 w hw z13)
          (fun z38 => False.elim (z38 z21))]
        dsimp only [F, w₁]
        rw [q2, one_pow, if_pos rfl, q2]
      · have z30 : ∀ w ∈ Wc, F w = 0 := by
          intro w hw
          have z13 : w ≠ w₁ := by
            intro z43
            rw [z43] at hw
            simp only [Wc, W, Finset.mem_filter, Fintype.mem_piFinset] at hw
            exact h1S (hw.1 0)
          exact z2 w hw z13
        rw [Finset.sum_eq_zero z30]
        have z40 : a.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1S
        rw [z40, zero_pow (Nat.succ_ne_zero m)]
    let z0 : Fin (m + 1) → Fin (m + 1) :=
      fun i => ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    let σ : (Fin (m + 1) → G) → (Fin (m + 1) → G) := fun w i => w (z0 i)
    have z5 : ∀ (k : ℕ) (i : Fin (m + 1)),
        z0^[k] i = ⟨(i.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
      intro k
      induction k with
      | zero =>
        intro i
        apply Fin.ext
        simpa only [Function.iterate_zero_apply, add_zero] using (Nat.mod_eq_of_lt i.isLt).symm
      | succ k ih =>
        intro i
        rw [Function.iterate_succ_apply', ih i]
        apply Fin.ext
        dsimp only [z0]
        have z7 : ((i.val + k) % (m + 1) + 1) % (m + 1) = (i.val + (k + 1)) % (m + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        exact z7
    have z9 : ∀ (k : ℕ) (w : Fin (m + 1) → G) (i : Fin (m + 1)),
        (σ^[k] w) i = w (z0^[k] i) := by
      intro k
      induction k with
      | zero => intro w i; rfl
      | succ k ih =>
        intro w i
        rw [Function.iterate_succ_apply']
        dsimp only [σ]
        rw [ih w (z0 i), ← Function.iterate_succ_apply]
    have z29 : ∀ w : Fin (m + 1) → G, σ^[p] w = w := by
      intro w
      funext i
      rw [z9, z5, hm]
      congr 1
      apply Fin.ext
      have z7 : (i.val + (m + 1)) % (m + 1) = i.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      exact z7
    have z1 : Function.Surjective z0 := by
      intro j
      refine ⟨⟨(j.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, ?_⟩
      apply Fin.ext
      dsimp only [z0]
      have z7 : ((j.val + m) % (m + 1) + 1) % (m + 1) = j.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      exact z7
    have z28 : Function.Injective σ := by
      intro w₁ w₂ h
      funext j
      obtain ⟨i, rfl⟩ := z1 j
      exact congrFun h i
    have z22 : ∀ w : Fin (m + 1) → G, F (σ w) = F w := by
      intro w
      have z4 : ∀ i : Fin m, z0 i.castSucc = i.succ := by
        intro i
        apply Fin.ext
        change (i.val + 1) % (m + 1) = i.val + 1
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
      have z6 : z0 (Fin.last m) = 0 := by
        apply Fin.ext
        dsimp only [z0]
        exact Nat.mod_self (m + 1)
      have z48 : q1 (m + 1) (σ w) = (w 0)⁻¹ * q1 (m + 1) w * w 0 := by
        have z16 : q1 (m + 1) (σ w) = q1 m (fun i => w i.succ) * w 0 := by
          change q1 m (fun i => w (z0 i.castSucc)) * w (z0 (Fin.last m)) = _
          simp only [z4, z6]
        rw [z16, q3, inv_mul_cancel_left]
      have z26 : q1 (m + 1) (σ w) = 1 ↔ q1 (m + 1) w = 1 := by
        rw [z48]
        constructor
        · intro h
          calc q1 (m + 1) w
              = w 0 * ((w 0)⁻¹ * q1 (m + 1) w * w 0) * (w 0)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel_right, ← mul_assoc, mul_inv_cancel, one_mul]
            _ = w 0 * 1 * (w 0)⁻¹ := by rw [h]
            _ = 1 := by rw [mul_one, mul_inv_cancel]
        · intro h
          rw [h, mul_one, inv_mul_cancel]
      have z49 : q1 (m + 1) (fun i => a.coeff (σ w i)) =
          q1 (m + 1) (fun i => a.coeff (w i)) := by
        have z16 : q1 (m + 1) (fun i => a.coeff (σ w i)) =
            q1 m (fun i => a.coeff (w i.succ)) * a.coeff (w 0) := by
          change q1 m (fun i => a.coeff (w (z0 i.castSucc))) *
            a.coeff (w (z0 (Fin.last m))) = _
          simp only [z4, z6]
        rw [z16, mul_comm]
        exact (q3 m (fun i => a.coeff (w i))).symm
      dsimp only [F]
      by_cases hw1 : q1 (m + 1) w = 1
      · rw [if_pos (z26.mpr hw1), if_pos hw1, z49]
      · rw [if_neg (mt z26.mp hw1), if_neg hw1]
    have z14 : ∀ w ∈ Wnc, σ w ∈ Wnc := by
      intro w hw
      simp only [Wnc, W, Finset.mem_filter, Fintype.mem_piFinset] at hw ⊢
      refine ⟨fun i => hw.1 (z0 i), fun z12 => hw.2 fun i => ?_⟩
      obtain ⟨j, rfl⟩ := z1 i
      obtain ⟨j₀, hj₀⟩ := z1 0
      have h1 : w (z0 j) = w (z0 0) := z12 j
      have h2 : w (z0 j₀) = w (z0 0) := z12 j₀
      rw [hj₀] at h2
      rw [h1, ← h2]
    have z11 : ∀ w ∈ Wnc, σ w ≠ w := by
      intro w hw z35
      simp only [Wnc, Finset.mem_filter] at hw
      apply hw.2
      intro i
      have z32 : ∀ k : ℕ, σ^[k] w = w := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, z35]
      have hi := congrFun (z32 i.val) 0
      rw [z9, z5] at hi
      have z36 : (⟨((0 : Fin (m + 1)).val + i.val) % (m + 1),
          Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i := by
        apply Fin.ext
        simpa only [Fin.val_zero, zero_add] using Nat.mod_eq_of_lt i.isLt
      rwa [z36] at hi
    have z15 : ∑ w ∈ Wnc, F w = 0 :=
      q5 hp σ z28 z29 F z22 Wnc z14 z11
    calc (a.coeff 1) ^ p
        = (a.coeff 1) ^ (m + 1) := by rw [hm]
      _ = ∑ w ∈ Wc, F w + ∑ w ∈ Wnc, F w := by rw [z18, z15, add_zero]
      _ = ∑ w ∈ W, F w := z27
      _ = (a ^ (m + 1)).coeff 1 := z17.symm
      _ = a.coeff 1 := z19.symm
  · intro K _ G _ a ha z50
    rcases (by omega : a.coeff.support.card = 0 ∨ a.coeff.support.card = 1) with h0 | h1
    · left
      rw [Finset.card_eq_zero, Finsupp.support_eq_empty] at h0
      exact MonoidAlgebra.coeff_eq_zero.mp h0
    · right
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
      have z24 : g ∈ a.coeff.support := by rw [hg]; exact Finset.mem_singleton_self g
      have z10 : a.coeff g ≠ 0 := Finsupp.mem_support_iff.mp z24
      have z3 : a = MonoidAlgebra.single g (a.coeff g) := by
        conv_lhs => rw [← a.sum_coeff_single]
        rw [Finsupp.sum, hg, Finset.sum_singleton]
      have z46 : MonoidAlgebra.single (g * g) (a.coeff g * a.coeff g) =
          MonoidAlgebra.single g (a.coeff g) := by
        rw [← MonoidAlgebra.single_mul_single, ← z3]
        exact ha
      have z23 : a.coeff g * a.coeff g ≠ 0 := mul_ne_zero z10 z10
      have z37 := (MonoidAlgebra.single_inj).mp z46
      rcases z37 with ⟨z45, z42⟩ | ⟨z39, _⟩
      · have z44 : g = 1 := mul_left_cancel (z45.trans (mul_one g).symm)
        have z41 : a.coeff g = 1 := mul_left_cancel₀ z10 (z42.trans (mul_one (a.coeff g)).symm)
        rw [z3, z41, z44, ← MonoidAlgebra.one_def]
      · exact False.elim (z23 z39)
