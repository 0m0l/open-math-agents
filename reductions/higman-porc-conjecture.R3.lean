import OMAStatements.S_higman_porc_conjecture

namespace OMA.R_higman_porc_conjecture_R3

open OMA.S_higman_porc_conjecture

/-- Classical Higman-Sims / O'Brien-Vaughan-Lee regime (`3 ≤ n ≤ 7`): for `3 ≤ n ≤ 7`, the number
of isomorphism classes of groups of order `p^n` is PORC in the prime `p`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 7 →
    ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

/-- Open Higman PORC frontier (`8 ≤ n`): for every `n ≥ 8`, the number of isomorphism classes of
groups of order `p^n` is PORC in the prime `p`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

section

private lemma pow_mod_eq {G : Type} [Group G] {a : G} {p : ℕ} (ha : a ^ p = 1) (n : ℕ) :
    a ^ (n % p) = a ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, ha, one_pow, one_mul]

/-- Transfer a group structure along an equivalence `α ≃ β` so that the equivalence becomes a
`MulEquiv`. -/
private lemma exists_group_on_fin {m : ℕ} {G : Type} [Group G] (e : Fin m ≃ G) :
    ∃ inst : Group (Fin m), Nonempty (@MulEquiv (Fin m) G inst.toMul _) := by
  let inst : Group (Fin m) := e.group
  refine ⟨inst, ⟨@MulEquiv.mk (Fin m) G inst.toMul _ e (fun x y => by
      change e (e.symm (e x * e y)) = e x * e y
      exact e.apply_symm_apply _)⟩⟩

/-- Any two cyclic groups of the same finite order `m` (with `0 < m`) are isomorphic. -/
private lemma mulEquiv_of_isCyclic_card_eq {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]
    (hcard : Fintype.card G = Fintype.card H) :
    Nonempty (G ≃* H) := by
  classical
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt hpos⟩
  rcases IsCyclic.exists_generator (α := G) with ⟨g, hg⟩
  rcases IsCyclic.exists_generator (α := H) with ⟨h, hh⟩
  have hordG : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hordH : orderOf h = Fintype.card H := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hh, Nat.card_eq_fintype_card]
  have hgpow : g ^ Fintype.card G = 1 := by rw [← hordG, pow_orderOf_eq_one]
  have hhpow : h ^ Fintype.card G = 1 := by rw [hcard, ← hordH, pow_orderOf_eq_one]
  let fG : Multiplicative (ZMod (Fintype.card G)) →* G := {
    toFun := fun x => g ^ (Multiplicative.toAdd x).val
    map_one' := by simp
    map_mul' := fun x y => by
      change g ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
        g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
      rw [ZMod.val_add, ← pow_add]
      exact pow_mod_eq hgpow _
  }
  let fH : Multiplicative (ZMod (Fintype.card G)) →* H := {
    toFun := fun x => h ^ (Multiplicative.toAdd x).val
    map_one' := by simp
    map_mul' := fun x y => by
      change h ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
        h ^ (Multiplicative.toAdd x).val * h ^ (Multiplicative.toAdd y).val
      rw [ZMod.val_add, ← pow_add]
      exact pow_mod_eq hhpow _
  }
  have hfG_inj : Function.Injective fG := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hdvd : orderOf g ∣ (Multiplicative.toAdd x).val := orderOf_dvd_iff_pow_eq_one.mpr hx
    rw [hordG] at hdvd
    have hv0 : (Multiplicative.toAdd x).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd x).val_lt
    have hx0 : Multiplicative.toAdd x = 0 := (ZMod.val_eq_zero _).mp hv0
    exact Multiplicative.toAdd.injective hx0
  have hfH_inj : Function.Injective fH := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hdvd : orderOf h ∣ (Multiplicative.toAdd x).val := orderOf_dvd_iff_pow_eq_one.mpr hx
    rw [hordH, ← hcard] at hdvd
    have hv0 : (Multiplicative.toAdd x).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd x).val_lt
    have hx0 : Multiplicative.toAdd x = 0 := (ZMod.val_eq_zero _).mp hv0
    exact Multiplicative.toAdd.injective hx0
  have hfG_bij : Function.Bijective fG :=
    (Fintype.bijective_iff_injective_and_card fG).mpr ⟨hfG_inj, by simp [ZMod.card]⟩
  have hfH_bij : Function.Bijective fH :=
    (Fintype.bijective_iff_injective_and_card fH).mpr ⟨hfH_inj, by simp [ZMod.card, hcard]⟩
  exact ⟨(MulEquiv.ofBijective fG hfG_bij).symm.trans (MulEquiv.ofBijective fH hfH_bij)⟩

/-- For `m = 1`, there is exactly one isomorphism class of groups of order 1. -/
private lemma groupCount_one : groupCount 1 = 1 := by
  have _ : Nonempty (Group (Fin 1)) := by
    let e : Fin 1 ≃ PUnit :=
      ⟨fun _ => PUnit.unit, fun _ => 0, fun x => Fin.ext (by omega), fun _ => rfl⟩
    rcases exists_group_on_fin e with ⟨inst, _⟩
    exact ⟨inst⟩
  have _ : Subsingleton (Quotient (groupIso 1)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.ind with
    | _ G =>
      induction b using Quotient.ind with
      | _ H =>
        apply Quotient.sound
        exact ⟨@MulEquiv.mk (Fin 1) (Fin 1) G.toMul H.toMul (Equiv.refl (Fin 1))
          (fun _ _ => Subsingleton.elim _ _)⟩
  have _ : Unique (Quotient (groupIso 1)) := uniqueOfSubsingleton (Quotient.mk (groupIso 1) (Classical.arbitrary _))
  exact Nat.card_unique

/-- For any prime `p`, there is exactly one isomorphism class of groups of order `p`. -/
private lemma groupCount_prime {p : ℕ} (hp : p.Prime) : groupCount p = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Nonempty (Group (Fin p)) := by
    let e : Fin p ≃ Multiplicative (ZMod p) :=
      (Fintype.equivFinOfCardEq (by simp [ZMod.card] : Fintype.card (Multiplicative (ZMod p)) = p)).symm
    rcases exists_group_on_fin e with ⟨inst, _⟩
    exact ⟨inst⟩
  have _ : Subsingleton (Quotient (groupIso p)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.ind with
    | _ G =>
      induction b using Quotient.ind with
      | _ H =>
        apply Quotient.sound
        have hcycG : @IsCyclic (Fin p) G.toPow :=
          @isCyclic_of_prime_card (Fin p) G p ⟨hp⟩ (by simp [Nat.card_eq_fintype_card])
        have hcycH : @IsCyclic (Fin p) H.toPow :=
          @isCyclic_of_prime_card (Fin p) H p ⟨hp⟩ (by simp [Nat.card_eq_fintype_card])
        exact @mulEquiv_of_isCyclic_card_eq (Fin p) (Fin p) G H _ _ hcycG hcycH rfl
  have _ : Unique (Quotient (groupIso p)) := uniqueOfSubsingleton (Quotient.mk (groupIso p) (Classical.arbitrary _))
  exact Nat.card_unique

/-- Classification of groups of order `p^2`: every group of order `p^2` is isomorphic to either
`Multiplicative (ZMod (p^2))` or `Multiplicative (ZMod p × ZMod p)`. -/
private lemma group_prime_sq_classification {p : ℕ} (hp : p.Prime)
    {G : Type} [Group G] [Fintype G] (hcard : Fintype.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
    Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcomm : ∀ x y : G, x * y = y * x := by
    have hcard_nat : Nat.card G = p ^ 2 := by rw [Nat.card_eq_fintype_card, hcard]
    let _ : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hcard_nat
    intro x y
    exact mul_comm x y
  by_cases hcyc : IsCyclic G
  · left
    have hcardZ : Fintype.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 := by
      simp [ZMod.card]
    exact mulEquiv_of_isCyclic_card_eq (hcard.trans hcardZ.symm)
  · right
    have hpow_p : ∀ x : G, x ^ p = 1 := by
      intro x
      have hdvd : orderOf x ∣ p ^ 2 := by
        rw [← hcard]
        exact orderOf_dvd_card
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk2, hordk⟩
      have hk_ne2 : k ≠ 2 := by
        intro hk2eq
        subst hk2eq
        apply hcyc
        refine ⟨⟨x, fun y => ?_⟩⟩
        have hcard_sub : Nat.card (Subgroup.zpowers x) = Nat.card G := by
          rw [Nat.card_zpowers, hordk, Nat.card_eq_fintype_card, hcard]
        have htop : Subgroup.zpowers x = ⊤ :=
          Subgroup.eq_top_of_card_eq _ hcard_sub
        have hy : y ∈ Subgroup.zpowers x := by rw [htop]; trivial
        exact hy
      have hk_le1 : k ≤ 1 := by omega
      have hdvd_p : orderOf x ∣ p := by
        rw [hordk]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with rfl | rfl
        · simp
        · simp
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_p
    have hgt1 : 1 < Fintype.card G := by
      rw [hcard]
      have := hp.two_le
      nlinarith
    rcases Fintype.exists_ne_of_one_lt_card hgt1 (1 : G) with ⟨a, ha1⟩
    have hord_a : orderOf a = p := by
      have hdvd : orderOf a ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (hpow_p a)
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) ha1
      · exact hp_eq
    have hcard_a : Nat.card (Subgroup.zpowers a) = p := by
      rw [Nat.card_zpowers, hord_a]
    have hne_top : Subgroup.zpowers a ≠ ⊤ := by
      intro htop
      have h1 : Nat.card (Subgroup.zpowers a) = Nat.card G :=
        Nat.card_congr (Equiv.ofBijective Subtype.val
          ⟨Subtype.val_injective, fun x => ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩⟩)
      rw [hcard_a, Nat.card_eq_fintype_card, hcard] at h1
      have := hp.two_le
      nlinarith
    have hex_b : ∃ b : G, b ∉ Subgroup.zpowers a := by
      by_contra hall
      push Not at hall
      apply hne_top
      ext x
      simp [hall x]
    rcases hex_b with ⟨b, hb_not⟩
    let f : Multiplicative (ZMod p × ZMod p) →* G := {
      toFun := fun x => a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y => by
        have h1 : a ^ (((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val) =
            a ^ (Multiplicative.toAdd x).1.val * a ^ (Multiplicative.toAdd y).1.val := by
          rw [ZMod.val_add, ← pow_add]
          exact pow_mod_eq (hpow_p a) _
        have h2 : b ^ (((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2).val) =
            b ^ (Multiplicative.toAdd x).2.val * b ^ (Multiplicative.toAdd y).2.val := by
          rw [ZMod.val_add, ← pow_add]
          exact pow_mod_eq (hpow_p b) _
        change a ^ (((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val) *
            b ^ (((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2).val) = _
        rw [h1, h2]
        calc
          a ^ (Multiplicative.toAdd x).1.val * a ^ (Multiplicative.toAdd y).1.val *
              (b ^ (Multiplicative.toAdd x).2.val * b ^ (Multiplicative.toAdd y).2.val)
              = a ^ (Multiplicative.toAdd x).1.val *
                (a ^ (Multiplicative.toAdd y).1.val * b ^ (Multiplicative.toAdd x).2.val) *
                b ^ (Multiplicative.toAdd y).2.val := by simp [mul_assoc]
          _ = a ^ (Multiplicative.toAdd x).1.val *
                (b ^ (Multiplicative.toAdd x).2.val * a ^ (Multiplicative.toAdd y).1.val) *
                b ^ (Multiplicative.toAdd y).2.val := by
                rw [hcomm (a ^ (Multiplicative.toAdd y).1.val) (b ^ (Multiplicative.toAdd x).2.val)]
          _ = a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val *
                (a ^ (Multiplicative.toAdd y).1.val * b ^ (Multiplicative.toAdd y).2.val) := by
                simp [mul_assoc]
    }
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro x hx
      rcases x with ⟨i, j⟩
      have hmul1 : a ^ i.val * b ^ j.val = 1 := hx
      have hbj_mem : b ^ j.val ∈ Subgroup.zpowers a := by
        have heq : b ^ j.val = (a ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right hmul1
        rw [heq]
        exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
      have hj0 : j = 0 := by
        by_contra hjne
        let k : ℕ := (j⁻¹).val
        have hjk : (j.val * k) % p = 1 := by
          have h1 : ((j.val * k : ℕ) : ZMod p) = 1 := by
            push_cast
            simp [k, mul_inv_cancel₀ hjne]
          have h2 : (j.val * k) % p = ((j.val * k : ℕ) : ZMod p).val := by
            rw [ZMod.val_natCast]
          rw [h2, h1, ZMod.val_one]
        have hbp : b = (b ^ j.val) ^ k := by
          rw [← pow_mul]
          have hmod := pow_mod_eq (hpow_p b) (j.val * k)
          rw [hjk, pow_one] at hmod
          exact hmod
        have hb_in : b ∈ Subgroup.zpowers a := by
          rw [hbp]
          exact Subgroup.pow_mem _ hbj_mem k
        exact hb_not hb_in
      subst hj0
      simp only [ZMod.val_zero, pow_zero, mul_one] at hmul1
      have hi0 : i = 0 := by
        have hdvd : orderOf a ∣ i.val := orderOf_dvd_iff_pow_eq_one.mpr hmul1
        rw [hord_a] at hdvd
        exact (ZMod.val_eq_zero i).mp (Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt)
      subst hi0
      rfl
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by simp [ZMod.card, hcard, sq]⟩
    exact ⟨(MulEquiv.ofBijective f hf_bij).symm⟩

/-- For any prime `p`, there are exactly 2 isomorphism classes of groups of order `p^2`. -/
private lemma groupCount_prime_sq {p : ℕ} (hp : p.Prime) : groupCount (p ^ 2) = 2 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let e1 : Fin (p ^ 2) ≃ Multiplicative (ZMod (p ^ 2)) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card] : Fintype.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2)).symm
  have hcard2 : Fintype.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
    simp [ZMod.card, sq]
  let e2 : Fin (p ^ 2) ≃ Multiplicative (ZMod p × ZMod p) :=
    (Fintype.equivFinOfCardEq hcard2).symm
  rcases exists_group_on_fin e1 with ⟨G1, ⟨iso1⟩⟩
  rcases exists_group_on_fin e2 with ⟨G2, ⟨iso2⟩⟩
  let q1 : Quotient (groupIso (p ^ 2)) := Quotient.mk (groupIso (p ^ 2)) G1
  let q2 : Quotient (groupIso (p ^ 2)) := Quotient.mk (groupIso (p ^ 2)) G2
  have hq_ne : q1 ≠ q2 := by
    intro heq
    rcases Quotient.exact heq with ⟨e12⟩
    let iso : Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod p × ZMod p) :=
      @MulEquiv.trans _ _ _ _ G2.toMul _
        (@MulEquiv.trans _ _ _ _ G1.toMul G2.toMul (@MulEquiv.symm _ _ G1.toMul _ iso1) e12) iso2
    let gen : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd (1 : ZMod (p ^ 2))
    have hpow_rhs : (iso gen) ^ p = 1 := by
      rcases hpair : Multiplicative.toAdd (iso gen) with ⟨a, b⟩
      have hiso : iso gen = Multiplicative.ofAdd (a, b) := by rw [← hpair]; rfl
      rw [hiso, ← ofAdd_nsmul]
      change Multiplicative.ofAdd (p • a, p • b) = Multiplicative.ofAdd (0, 0)
      congr 1
      ext
      · simp
      · simp
    have hpow_lhs : gen ^ p = 1 := by
      apply iso.injective
      rw [map_pow, map_one, hpow_rhs]
    have hmod : (p : ZMod (p ^ 2)) = 0 := by
      have : Multiplicative.toAdd (gen ^ p) = Multiplicative.toAdd (1 : Multiplicative (ZMod (p ^ 2))) :=
        congrArg Multiplicative.toAdd hpow_lhs
      simpa [gen] using this
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hmod
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    have := hp.two_le
    nlinarith
  have hcov : ∀ q : Quotient (groupIso (p ^ 2)), q = q1 ∨ q = q2 := by
    intro q
    induction q using Quotient.ind with
    | _ G =>
      rcases @group_prime_sq_classification p hp (Fin (p ^ 2)) G _ (Fintype.card_fin (p ^ 2)) with h1 | h2
      · rcases h1 with ⟨eG1⟩
        left
        apply Quotient.sound
        exact ⟨@MulEquiv.trans _ _ _ G.toMul _ G1.toMul eG1 (@MulEquiv.symm _ _ G1.toMul _ iso1)⟩
      · rcases h2 with ⟨eG2⟩
        right
        apply Quotient.sound
        exact ⟨@MulEquiv.trans _ _ _ G.toMul _ G2.toMul eG2 (@MulEquiv.symm _ _ G2.toMul _ iso2)⟩
  -- Build a bijection `Fin 2 ≃ Quotient (groupIso (p ^ 2))`.
  let b : Fin 2 → Quotient (groupIso (p ^ 2)) := fun i => if i = 0 then q1 else q2
  have hb_bij : Function.Bijective b := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hq_ne
      · exact absurd hij.symm hq_ne
      · rfl
    · intro q
      rcases hcov q with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have heq_card : Nat.card (Fin 2) = groupCount (p ^ 2) :=
    Nat.card_congr (Equiv.ofBijective b hb_bij)
  rw [← heq_card, Nat.card_eq_fintype_card, Fintype.card_fin]

end

theorem main : H1 → H2 → type_of% @OMA.S_higman_porc_conjecture.main := by
  intro h1 h2 n
  match n with
  | 0 =>
    refine ⟨1, Nat.one_pos, fun _ => Polynomial.C 1, fun p _ => ?_⟩
    simp [groupCount_one]
  | 1 =>
    refine ⟨1, Nat.one_pos, fun _ => Polynomial.C 1, fun p hp => ?_⟩
    simp [groupCount_prime hp]
  | 2 =>
    refine ⟨1, Nat.one_pos, fun _ => Polynomial.C 2, fun p hp => ?_⟩
    simp [groupCount_prime_sq hp]
  | n + 3 =>
    by_cases hle : n + 3 ≤ 7
    · exact h1 (n + 3) (by omega) hle
    · exact h2 (n + 3) (by omega)

end OMA.R_higman_porc_conjecture_R3
