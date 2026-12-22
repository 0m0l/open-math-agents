import OMAStatements.S_mo_401301

namespace OMA.S_mo_401301
open Finset

section Generic

lemma free_reps {H X : Type*} [Group H] [Fintype H] [Fintype X] [MulAction H X]
    (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) (M : Type*) [AddCommMonoid M]
    (N : ℕ) (hN : Fintype.card X / Fintype.card H = N) :
    ∃ reps : Fin N → X,
      ∀ f : X → M, ∑ k, ∑ h : H, f (h • reps k) = ∑ x, f x := by
  classical
  subst hN
  let Q := MulAction.orbitRel.Quotient H X
  let e : Q × H → X := fun qh => qh.2 • qh.1.out
  have hinj : Function.Injective e := by
    rintro ⟨q1, h1⟩ ⟨q2, h2⟩ hq
    simp only [e] at hq
    have hq12 : q1 = q2 := by
      rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
      apply Quotient.sound
      change q1.out ∈ MulAction.orbit H q2.out
      exact ⟨h1⁻¹ * h2, by show (h1⁻¹ * h2) • q2.out = q1.out; rw [mul_smul, ← hq, inv_smul_smul]⟩
    subst hq12
    have := hfree (h1⁻¹ * h2) q1.out (by rw [mul_smul, ← hq, inv_smul_smul])
    simp only [Prod.mk.injEq, true_and]
    rw [inv_mul_eq_one] at this
    exact this
  have hsurj : Function.Surjective e := by
    intro x
    have hx := Quotient.mk_out (s := MulAction.orbitRel H X) x
    obtain ⟨h, hh⟩ : x ∈ MulAction.orbit H (Quotient.mk _ x : Q).out := by
      exact (MulAction.orbitRel H X).symm hx
    exact ⟨(Quotient.mk _ x, h), hh⟩
  let eq := Equiv.ofBijective e ⟨hinj, hsurj⟩
  have hcard : Fintype.card X / Fintype.card H = Fintype.card Q := by
    rw [← Fintype.card_congr eq, Fintype.card_prod, Nat.mul_div_cancel _ Fintype.card_pos]
  rw [hcard]
  refine ⟨fun k => ((Fintype.equivFin Q).symm k).out, fun f => ?_⟩
  rw [← Fintype.sum_equiv eq (fun qh => f (e qh)) f (fun _ => rfl), Fintype.sum_prod_type]
  exact Fintype.sum_equiv (Fintype.equivFin Q).symm _ _ (fun _ => rfl)

end Generic


section Chars

variable {p : ℕ} [Fact p.Prime]

@[simp] lemma mul_base (x y : WreathCyclic p) :
    (x * y).base = x.base + fun i => y.base (i - x.top) := rfl
@[simp] lemma mul_top (x y : WreathCyclic p) : (x * y).top = x.top + y.top := rfl
@[simp] lemma one_base : (1 : WreathCyclic p).base = 0 := rfl
@[simp] lemma one_top : (1 : WreathCyclic p).top = 0 := rfl

lemma sum_shift (f : ZMod p → ZMod p) (t : ZMod p) : ∑ i, f (i - t) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.subRight t) _ _ (fun _ => rfl)

variable {E : Type*} [Field E] (ψ : AddChar (ZMod p) E)

/-- linear characters -/
def lam (a : ZMod p × ZMod p) : WreathCyclic p →* E where
  toFun g := ψ (a.1 * ∑ i, g.base i + a.2 * g.top)
  map_one' := by simp
  map_mul' x y := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [mul_base, mul_top, Pi.add_apply, Finset.sum_add_distrib, sum_shift]
    ring

/-- induced representations, indexed by ZMod p -/
def rho0 (r : ZMod p → ZMod p) : WreathCyclic p →* Matrix (ZMod p) (ZMod p) E where
  toFun g := Matrix.of fun i j => if i = j + g.top then ψ (∑ k, r (k - i) * g.base k) else 0
  map_one' := by
    ext i j
    simp [Matrix.one_apply]
  map_mul' x y := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_base, mul_top, Pi.add_apply]
    conv_rhs => rw [Finset.sum_eq_single (i - x.top) (by
      intro l _ hl
      have : ¬ i = l + x.top := by intro h; apply hl; rw [h]; ring
      simp [this]) (by simp)]
    · simp only [sub_add_cancel, if_true, ite_mul, zero_mul, mul_ite, mul_zero]
      by_cases hij : i = j + (x.top + y.top)
      · have h2 : i - x.top = j + y.top := by linear_combination hij
        rw [if_pos hij, if_pos h2, ← AddChar.map_add_eq_mul]
        congr 1
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← Fintype.sum_equiv (Equiv.addRight x.top) (fun k => r (k - (i - x.top)) * y.base k) _
          (fun k => by simp only [Equiv.coe_addRight, add_sub_cancel_right]; congr 2; ring)]
      · have h2 : ¬ i - x.top = j + y.top := by
          intro h; apply hij; linear_combination h
        rw [if_neg hij, if_neg h2]

end Chars

section Orth

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] (ψ : AddChar (ZMod p) E)

lemma psi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma sum_pair (hψ : ψ.IsPrimitive) (s t : ZMod p) :
    ∑ v : ZMod p × ZMod p, ψ (v.1 * s + v.2 * t) = if s = 0 ∧ t = 0 then (p : E) ^ 2 else 0 := by
  simp only [Fintype.sum_prod_type, AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul_sum, AddChar.sum_mulShift s hψ, AddChar.sum_mulShift t hψ, ZMod.card]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht, sq]

lemma sum_vec (hψ : ψ.IsPrimitive) (f : ZMod p → ZMod p) :
    ∑ v : ZMod p → ZMod p, ψ (∑ k, v k * f k) = if f = 0 then (p : E) ^ p else 0 := by
  simp only [psi_sum]
  rw [← Fintype.prod_sum (fun k a => ψ (a * f k))]
  simp only [AddChar.sum_mulShift _ hψ, ZMod.card]
  split_ifs with hf
  · subst hf; simp [Finset.prod_const, ZMod.card]
  · obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by
      by_contra h; push_neg at h; exact hf (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma trace_rho0 (r : ZMod p → ZMod p) (g : WreathCyclic p) :
    Matrix.trace (rho0 ψ r g) = if g.top = 0 then ∑ i, ψ (∑ k, r (k - i) * g.base k) else 0 := by
  simp only [Matrix.trace, Matrix.diag, rho0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  split_ifs with h
  · simp [h]
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h'; apply h; linear_combination -h'

lemma wc_eq_one (g : WreathCyclic p) : g = 1 ↔ g.base = 0 ∧ g.top = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    cases g
    simp only at h1 h2
    subst h1 h2
    rfl

end Orth

section Ident

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] (ψ : AddChar (ZMod p) E)

open Classical in
lemma char_identity (hψ : ψ.IsPrimitive) (u : ZMod p) (d : ℕ) (σ : ℕ → E →+* E)
    (hσ : ∀ m y, σ m (ψ y) = ψ (u ^ m * y)) {a b : ℕ}
    (linReps : Fin a → ZMod p × ZMod p)
    (hL : ∀ h : ZMod p × ZMod p → E,
      ∑ k, ∑ m ∈ range d, h (u ^ m * (linReps k).1, u ^ m * (linReps k).2) = ∑ v, h v - h 0)
    (matReps : Fin b → (ZMod p → ZMod p))
    (hM : ∀ h : (ZMod p → ZMod p) → E,
      ∑ k, ∑ m ∈ range d, ∑ i, h (fun j => u ^ m * matReps k (j - i)) =
        ∑ v, h v - ∑ c, h (fun _ => c))
    (g : WreathCyclic p) :
    1 + ∑ k, ∑ m ∈ range d, σ m (lam ψ (linReps k) g) +
      (p : E) * ∑ k, ∑ m ∈ range d, σ m (Matrix.trace (rho0 ψ (matReps k) g)) =
      if g = 1 then (p : E) ^ (p + 1) else 0 := by
  set S := ∑ i, g.base i with hS
  have h1 : ∑ k, ∑ m ∈ range d, σ m (lam ψ (linReps k) g) =
      (if S = 0 ∧ g.top = 0 then (p : E) ^ 2 else 0) - 1 := by
    have := hL (fun v => ψ (v.1 * S + v.2 * g.top))
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, AddChar.map_zero_eq_one] at this
    rw [sum_pair ψ hψ] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [lam, MonoidHom.coe_mk, OneHom.coe_mk, hσ]
    congr 1; rw [← hS]; ring
  have h2 : ∑ k, ∑ m ∈ range d, σ m (Matrix.trace (rho0 ψ (matReps k) g)) =
      if g.top = 0 then ((if g.base = 0 then (p : E) ^ p else 0) -
        (if S = 0 then (p : E) else 0)) else 0 := by
    have := hM (fun v => ψ (∑ k, v k * g.base k))
    rw [sum_vec ψ hψ] at this
    have hc : ∑ c : ZMod p, ψ (∑ k, (fun _ => c) k * g.base k) = if S = 0 then (p : E) else 0 := by
      simp only [← Finset.mul_sum]
      rw [← hS]
      rw [AddChar.sum_mulShift _ hψ, ZMod.card]
      split_ifs <;> simp
    rw [hc] at this
    by_cases ht : g.top = 0
    · rw [if_pos ht, ← this]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      rw [trace_rho0, if_pos ht, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [if_neg ht]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro m _
      rw [trace_rho0, if_neg ht, map_zero]
  rw [h1, h2, wc_eq_one]
  by_cases ht : g.top = 0
  · by_cases hb : g.base = 0
    · have hS0 : S = 0 := by rw [hS, hb]; simp
      simp only [ht, hb, hS0, and_self, if_true]
      ring
    · simp only [ht, hb, and_true, if_true, if_false, false_and]
      split_ifs <;> ring
  · simp only [ht, and_false, if_false]
    ring

end Ident

section Reps

variable {p : ℕ} [Fact p.Prime]

lemma sum_zpowers {M : Type*} [AddCommMonoid M] (u : (ZMod p)ˣ) [Fintype (Subgroup.zpowers u)]
    (F : (ZMod p)ˣ → M) :
    ∑ h : Subgroup.zpowers u, F h = ∑ m ∈ range (orderOf u), F (u ^ m) := by
  have hu : IsOfFinOrder u := isOfFinOrder_of_finite u
  rw [← Fintype.sum_equiv (finEquivZPowers hu) (fun n => F (u ^ (n : ℕ))) _ (fun n => by
    rw [finEquivZPowers_apply])]
  exact Fin.sum_univ_eq_sum_range (fun m => F (u ^ m)) _

lemma lin_reps (u : (ZMod p)ˣ) {E : Type*} [AddCommGroup E] (d : ℕ) (hd : orderOf u = d) :
    ∃ linReps : Fin ((p ^ 2 - 1) / d) → ZMod p × ZMod p,
      ∀ h : ZMod p × ZMod p → E,
        ∑ k, ∑ m ∈ range d,
          h ((u : ZMod p) ^ m * (linReps k).1, (u : ZMod p) ^ m * (linReps k).2) = ∑ v, h v - h 0 := by
  classical
  subst hd
  let X := {v : ZMod p × ZMod p // v ≠ 0}
  let H := Subgroup.zpowers u
  letI : MulAction H X :=
    { smul := fun h x => ⟨((h : (ZMod p)ˣ) : ZMod p) • x.1, by
        intro h0
        rcases (smul_eq_zero.mp h0) with h1 | h1
        · exact (Units.ne_zero _) h1
        · exact x.2 h1⟩
      one_smul := fun x => Subtype.ext (by
        show (((1 : H) : (ZMod p)ˣ) : ZMod p) • x.1 = x.1
        simp)
      mul_smul := fun a b x => Subtype.ext (by
        show (((a * b : H) : (ZMod p)ˣ) : ZMod p) • x.1 = ((a : (ZMod p)ˣ) : ZMod p) • ((b : (ZMod p)ˣ) : ZMod p) • x.1
        simp [mul_smul]) }
  have hfree : ∀ (h : H) (x : X), h • x = x → h = 1 := by
    intro h x hx
    have hx' : ((h : (ZMod p)ˣ) : ZMod p) • x.1 = x.1 := congrArg Subtype.val hx
    have : ((h : (ZMod p)ˣ) : ZMod p) = 1 := by
      have h2 : (((h : (ZMod p)ˣ) : ZMod p) - 1) • x.1 = 0 := by rw [sub_smul, hx', one_smul, sub_self]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · exact sub_eq_zero.mp h3
      · exact absurd h3 x.2
    apply Subtype.ext
    exact Units.ext this
  have hX : Fintype.card X = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, ZMod.card, sq]
  have hH : Fintype.card H = orderOf u := Fintype.card_zpowers
  obtain ⟨reps, hreps⟩ := free_reps hfree E _ (by rw [hX, hH])
  refine ⟨fun k => (reps k).1, fun h => ?_⟩
  have h1 := hreps (fun x => h x.1)
  rw [Fintype.sum_eq_add_sum_subtype_ne h 0, add_sub_cancel_left]
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ∑ g : H, h (g • reps k).1 = ∑ g : H, h (((g : (ZMod p)ˣ) : ZMod p) • (reps k).1) from rfl,
    sum_zpowers u (fun g => h ((g : ZMod p) • (reps k).1))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Units.val_pow_eq_pow_val]
  rfl

lemma const_sum {E : Type*} [AddCommGroup E] (h : (ZMod p → ZMod p) → E) :
    ∑ x : {v : ZMod p → ZMod p // ∃ c, v = fun _ => c}, h x.1 = ∑ c, h (fun _ => c) := by
  refine (Fintype.sum_equiv (Equiv.ofBijective (fun c : ZMod p =>
    (⟨fun _ => c, c, rfl⟩ : {v : ZMod p → ZMod p // ∃ c, v = fun _ => c})) ⟨?_, ?_⟩) _ _
    (fun _ => rfl)).symm
  · intro a b hab
    have := congrArg (fun x => x.1 0) hab
    simpa using this
  · rintro ⟨v, c, rfl⟩
    exact ⟨c, rfl⟩

lemma card_const :
    Fintype.card {v : ZMod p → ZMod p // ∃ c, v = fun _ => c} = p := by
  classical
  have := const_sum (p := p) (E := ℤ) (fun _ => 1)
  simpa using this

lemma mat_reps (u : (ZMod p)ˣ) {E : Type*} [AddCommGroup E] (d : ℕ) (hd : orderOf u = d) :
    ∃ matReps : Fin ((p ^ (p - 1) - 1) / d) → (ZMod p → ZMod p),
      ∀ h : (ZMod p → ZMod p) → E,
        ∑ k, ∑ m ∈ range d, ∑ i, h (fun j => (u : ZMod p) ^ m * matReps k (j - i)) =
          ∑ v, h v - ∑ c, h (fun _ => c) := by
  classical
  subst hd
  let P : (ZMod p → ZMod p) → Prop := fun v => ∃ c, v = fun _ => c
  let X := {v : ZMod p → ZMod p // ¬ P v}
  let H := Subgroup.zpowers u × Multiplicative (ZMod p)
  letI : MulAction H X :=
    { smul := fun h x => ⟨fun j => ((h.1 : (ZMod p)ˣ) : ZMod p) * x.1 (j - h.2.toAdd), by
        rintro ⟨c, hc⟩
        apply x.2
        refine ⟨(((h.1 : (ZMod p)ˣ)⁻¹ : (ZMod p)ˣ) : ZMod p) * c, funext fun i => ?_⟩
        have := congrFun hc (i + h.2.toAdd)
        simp only [add_sub_cancel_right] at this
        rw [← this, ← mul_assoc, Units.inv_mul, one_mul]⟩
      one_smul := fun x => Subtype.ext (funext fun j => by
        show (((1 : H).1 : (ZMod p)ˣ) : ZMod p) * x.1 (j - (1 : H).2.toAdd) = x.1 j
        simp)
      mul_smul := fun a b x => Subtype.ext (funext fun j => by
        show (((a * b).1 : (ZMod p)ˣ) : ZMod p) * x.1 (j - (a * b).2.toAdd) =
          ((a.1 : (ZMod p)ˣ) : ZMod p) * ((((b.1 : (ZMod p)ˣ) : ZMod p)) * x.1 (j - a.2.toAdd - b.2.toAdd))
        have e1 : (((a * b).1 : (ZMod p)ˣ) : ZMod p) =
          ((a.1 : (ZMod p)ˣ) : ZMod p) * ((b.1 : (ZMod p)ˣ) : ZMod p) := rfl
        have e2 : (a * b).2.toAdd = a.2.toAdd + b.2.toAdd := rfl
        rw [e1, e2, sub_sub, mul_assoc]) }
  have hfree : ∀ (h : H) (x : X), h • x = x → h = 1 := by
    intro h x hx
    set c : ZMod p := ((h.1 : (ZMod p)ˣ) : ZMod p) with hc
    set s : ZMod p := h.2.toAdd with hs
    have hx' : ∀ j, c * x.1 (j - s) = x.1 j := fun j => congrFun (congrArg Subtype.val hx) j
    have hiter : ∀ k : ℕ, ∀ j, c ^ k * x.1 (j - k * s) = x.1 j := by
      intro k
      induction k with
      | zero => intro j; simp
      | succ k ih =>
        intro j
        rw [← ih j, ← hx' (j - k * s), pow_succ]
        push_cast
        rw [sub_sub, add_mul, one_mul]
        ring
    obtain ⟨j0, hj0⟩ : ∃ j, x.1 j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact x.2 ⟨0, funext hcon⟩
    have hcp : c ^ p = 1 := by
      have := hiter p j0
      rw [ZMod.natCast_self, zero_mul, sub_zero] at this
      have h2 : (c ^ p - 1) * x.1 j0 = 0 := by rw [sub_mul, this, one_mul, sub_self]
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact sub_eq_zero.mp h3
      · exact absurd h3 hj0
    have hc0 : c ≠ 0 := Units.ne_zero _
    have hc1 : c = 1 := by
      have h1 := ZMod.pow_card_sub_one_eq_one hc0
      have hp1 : c ^ p = c ^ (p - 1) * c := by
        rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
      rw [hp1, h1, one_mul] at hcp
      exact hcp
    have hs0 : s = 0 := by
      by_contra hs0
      apply x.2
      refine ⟨x.1 0, funext fun i => ?_⟩
      have := hiter (((0 - i) * s⁻¹).val) 0
      rw [hc1, one_pow, one_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hs0,
        mul_one, sub_sub_cancel] at this
      exact this
    apply Prod.ext
    · apply Subtype.ext
      apply Units.ext
      exact hc1
    · exact hs0
  have hX : Fintype.card X = p ^ p - p := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card]
    congr 1
    exact card_const
  have hH : Fintype.card H = orderOf u * p := by
    rw [Fintype.card_prod, Fintype.card_zpowers]
    congr 1
    exact (Fintype.card_congr Multiplicative.ofAdd).symm.trans (ZMod.card p)
  have hdiv : Fintype.card X / Fintype.card H = (p ^ (p - 1) - 1) / orderOf u := by
    rw [hX, hH]
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have : p ^ p - p = (p ^ (p - 1) - 1) * p := by
      rw [Nat.sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp0]
    rw [this, Nat.mul_div_mul_right _ _ hp0]
  obtain ⟨reps, hreps⟩ := free_reps hfree E _ hdiv
  refine ⟨fun k => (reps k).1, fun h => ?_⟩
  have h1 := hreps (fun x => h x.1)
  have h2 := Fintype.sum_subtype_add_sum_subtype P h
  rw [const_sum] at h2
  rw [← h2, add_sub_cancel_left, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  rw [show ∑ g1 : Subgroup.zpowers u, ∑ g2 : Multiplicative (ZMod p), h ((g1, g2) • reps k).1 =
    ∑ g1 : Subgroup.zpowers u, ∑ g2 : Multiplicative (ZMod p),
      h (fun j => ((g1 : (ZMod p)ˣ) : ZMod p) * (reps k).1 (j - g2.toAdd)) from rfl]
  rw [sum_zpowers u (fun g => ∑ g2 : Multiplicative (ZMod p),
      h (fun j => (g : ZMod p) * (reps k).1 (j - g2.toAdd)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun i => ?_)
  simp only [Units.val_pow_eq_pow_val, toAdd_ofAdd]

end Reps

section Main

lemma arith (p d : ℕ) (hp : 1 ≤ p) (h1 : d ∣ p ^ 2 - 1) (h2 : d ∣ p ^ (p - 1) - 1) :
    1 + ((p ^ 2 - 1) / d * d + (p ^ (p - 1) - 1) / d * (p * p * d)) = p ^ p * p := by
  rw [Nat.div_mul_cancel h1,
    show (p ^ (p - 1) - 1) / d * (p * p * d) = (p ^ (p - 1) - 1) / d * d * (p * p) by ring,
    Nat.div_mul_cancel h2]
  have hA : p ^ p = p ^ (p - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hA1 : 1 ≤ p ^ (p - 1) := Nat.one_le_pow _ _ hp
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
  rw [hA]
  zify [hA1, hp2]
  ring
open FiniteField

lemma frob_pow_apply (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] (m : ℕ) (x : E) :
    ((frobeniusAlgHom F E) ^ m) x = x ^ (Fintype.card F ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgHom.mul_apply, coe_frobeniusAlgHom, ih]
    show (x ^ Fintype.card F ^ m) ^ Fintype.card F = _
    rw [← pow_mul, pow_succ]

variable (p : ℕ) [Fact p.Prime]

lemma main_core (F : Type) [Field F] [Fintype F] (E : Type) [Field E] [Algebra F E]
    [FiniteDimensional F E] (d : ℕ) (hdE : Module.finrank F E = d)
    (u : (ZMod p)ˣ) (hu : (u : ZMod p) = (Fintype.card F : ZMod p)) (hd : orderOf u = d)
    (ψ : AddChar (ZMod p) E) (hψ : ψ.IsPrimitive) (hpF : (p : F) ≠ 0) :
    Nonempty (MonoidAlgebra F (WreathCyclic p) ≃ₐ[F]
          F × (Fin ((p ^ 2 - 1) / d) → E) ×
            (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)) := by
  classical
  obtain ⟨linReps, hL⟩ := lin_reps u (E := E) d hd
  obtain ⟨matReps, hM⟩ := mat_reps u (E := E) d hd
  let B := F × (Fin ((p ^ 2 - 1) / d) → E) × (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)
  let e : ZMod p ≃ Fin p := (ZMod.finEquiv p).symm.toEquiv
  let Φ : WreathCyclic p →* B := MonoidHom.prod 1 (MonoidHom.prod
    (MonoidHom.pi fun k => lam ψ (linReps k))
    (MonoidHom.pi fun k => (Matrix.reindexAlgEquiv F E e).toMonoidHom.comp (rho0 ψ (matReps k))))
  let φ : MonoidAlgebra F (WreathCyclic p) →ₐ[F] B := MonoidAlgebra.lift F B (WreathCyclic p) Φ
  let σ : ℕ → E →ₐ[F] E := fun m => (frobeniusAlgHom F E) ^ m
  let τ : B →ₗ[F] E :=
    (Algebra.linearMap F E) ∘ₗ (LinearMap.fst F F _)
    + ∑ k : Fin ((p ^ 2 - 1) / d), ∑ m ∈ range d, (σ m).toLinearMap ∘ₗ (LinearMap.proj k) ∘ₗ (LinearMap.fst F _ _)
        ∘ₗ (LinearMap.snd F F _)
    + (p : F) • ∑ k : Fin ((p ^ (p - 1) - 1) / d), ∑ m ∈ range d, (σ m).toLinearMap ∘ₗ (Matrix.traceLinearMap (Fin p) F E)
        ∘ₗ (LinearMap.proj k) ∘ₗ (LinearMap.snd F _ _) ∘ₗ (LinearMap.snd F F _)
  have hσ : ∀ m y, (σ m : E →+* E) (ψ y) = ψ ((u : ZMod p) ^ m * y) := by
    intro m y
    show (σ m) (ψ y) = _
    simp only [σ]
    rw [frob_pow_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hu]
    push_cast
    rfl
  have htr : ∀ M : Matrix (ZMod p) (ZMod p) E,
      Matrix.trace (Matrix.reindexAlgEquiv F E e M) = Matrix.trace M := by
    intro M
    rw [Matrix.reindexAlgEquiv_apply]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hτΦ : ∀ g, τ (Φ g) = if g = 1 then (p : E) ^ (p + 1) else 0 := by
    intro g
    rw [← char_identity ψ hψ (u : ZMod p) d (fun m => (σ m : E →+* E)) hσ linReps hL matReps hM g]
    simp only [τ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_sum, Finset.sum_apply]
    show algebraMap F E 1 + ∑ k, ∑ m ∈ range d, σ m (lam ψ (linReps k) g) +
      (p : F) • ∑ k, ∑ m ∈ range d, σ m (Matrix.trace (Matrix.reindexAlgEquiv F E e
        (rho0 ψ (matReps k) g))) = _
    simp only [htr, Algebra.smul_def, map_natCast, map_one]
    rfl
  have hℓ : ∀ y : MonoidAlgebra F (WreathCyclic p),
      τ (φ y) = (p : E) ^ (p + 1) * algebraMap F E (y.coeff 1) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, mul_add]
    | single g r =>
      rw [show φ (MonoidAlgebra.single g r) = r • Φ g from MonoidAlgebra.lift_single _ _ _,
        map_smul, hτΦ, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg; simp [Algebra.smul_def, mul_comm]
      · simp [hg, Ne.symm hg]
  have hc : (p : E) ^ (p + 1) ≠ 0 := pow_ne_zero _ (by
    rw [← map_natCast (algebraMap F E)]; exact (map_ne_zero _).mpr hpF)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply MonoidAlgebra.coeff_injective
    ext g
    have h1 := hℓ (y * MonoidAlgebra.single g⁻¹ 1)
    rw [map_mul, hy, zero_mul, map_zero, MonoidAlgebra.coeff_mul_single_apply, one_mul, inv_inv,
      mul_one] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left hc
    rw [map_eq_zero_iff _ (algebraMap F E).injective] at h2
    simpa using h2
  haveI : Module.Finite F (Matrix (Fin p) (Fin p) E) :=
    inferInstanceAs (Module.Finite F (Fin p → Fin p → E))
  have hcardG : Fintype.card (WreathCyclic p) = p ^ p * p := by
    rw [Fintype.card_congr (α := WreathCyclic p) (β := (ZMod p → ZMod p) × ZMod p)
      { toFun := fun g => (g.base, g.top), invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl },
      Fintype.card_prod, Fintype.card_fun, ZMod.card]
  have hdimA : Module.finrank F (MonoidAlgebra F (WreathCyclic p)) = p ^ p * p := by
    rw [(MonoidAlgebra.coeffLinearEquiv F).finrank_eq, Module.finrank_finsupp_self, hcardG]
  have hdimB : Module.finrank F B = p ^ p * p := by
    simp only [B]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, hdE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hdp : d ∣ p - 1 := hd ▸ ZMod.orderOf_units_dvd_card_sub_one u
    apply arith p d hp1
    · exact hdp.trans (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)
    · exact hdp.trans (by simpa using Nat.sub_dvd_pow_sub_pow p 1 (p - 1))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdimA.trans hdimB.symm) (f := φ.toLinearMap)).mp hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

end Main

end OMA.S_mo_401301

theorem OMA.solution : type_of% @OMA.S_mo_401301.main := by
  intro p _ F _ _ hcop d
  classical
  have hcp : (ringChar F).Prime := CharP.char_is_prime F _
  haveI : Fact (ringChar F).Prime := ⟨hcp⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime (Fintype.card F) hcop.symm
  have hu : (u : ZMod p) = (Fintype.card F : ZMod p) := rfl
  have hd : orderOf u = d := by
    show orderOf u = orderOf ((Fintype.card F : ℕ) : ZMod p)
    rw [← hu, orderOf_units]
  have hd0 : 0 < d := hd ▸ orderOf_pos u
  haveI : NeZero d := ⟨hd0.ne'⟩
  let E := FiniteField.Extension F (ringChar F) d
  have h1 := FiniteField.natCard_extension F (ringChar F) d
  have h2 := FiniteField.finrank_extension F (ringChar F) d
  letI : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = Fintype.card F ^ d := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact h1
  have hpF : (p : F) ≠ 0 := by
    intro h
    have a1 := ringChar.dvd h
    have a2 := ringChar.dvd (FiniteField.cast_card_eq_zero F)
    have := Nat.dvd_gcd a1 a2
    rw [hcop] at this
    exact hcp.one_lt.ne' (Nat.dvd_one.mp this)
  have hpdvd : p ∣ Fintype.card Eˣ := by
    rw [Fintype.card_units, hcardE, ← ZMod.natCast_eq_zero_iff]
    have hq1 : 1 ≤ Fintype.card F ^ d := Nat.one_le_pow _ _ Fintype.card_pos
    rw [Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    show ((Fintype.card F : ℕ) : ZMod p) ^ orderOf ((Fintype.card F : ℕ) : ZMod p) = 1
    exact pow_orderOf_eq_one _
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card p hpdvd
  have hζp : IsPrimitiveRoot (ζ : E) p := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hζ]; exact IsPrimitiveRoot.orderOf ζ
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hζp
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcardE,
    OMA.S_mo_401301.main_core p F E d h2 u hu hd _ hψ hpF⟩
