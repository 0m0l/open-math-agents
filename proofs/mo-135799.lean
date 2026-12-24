import OMAStatements.S_mo_135799
import Mathlib
-- Credit: @pankajarm

namespace OMA.X159w3B

open OMA.S_mo_135799

theorem self_add_eq {R : CommRingData} (N : ModData R) (x : N.carrier)
    (h : N.add x x = x) : x = N.zero := by
  calc x = N.add N.zero x := (N.zero_add x).symm
    _ = N.add (N.add (N.neg x) x) x := by rw [N.add_left_neg]
    _ = N.add (N.neg x) (N.add x x) := N.add_assoc _ _ _
    _ = N.add (N.neg x) x := by rw [h]
    _ = N.zero := N.add_left_neg x

theorem hom_zero {R : CommRingData} {M N : ModData R} (f : ModHomData M N) :
    f.toFun M.zero = N.zero := by
  apply self_add_eq
  rw [← f.map_add, M.zero_add]

theorem smul_zero' {R : CommRingData} (N : ModData R) (r : R.carrier) :
    N.smul r N.zero = N.zero := by
  apply self_add_eq
  rw [← N.smul_add, N.zero_add]

theorem hom_neg_zero {R : CommRingData} {M N : ModData R} (f : ModHomData M N)
    (v : M.carrier) (hv : f.toFun v = N.zero) : f.toFun (M.neg v) = N.zero := by
  have h1 : N.add (f.toFun (M.neg v)) (f.toFun v) = N.zero := by
    rw [← f.map_add, M.add_left_neg, hom_zero]
  rw [hv, N.add_comm, N.zero_add] at h1
  exact h1

def subMod {R : CommRingData} (M : ModData R) (p : M.carrier → Prop)
    (h0 : p M.zero) (hadd : ∀ x y, p x → p y → p (M.add x y))
    (hneg : ∀ x, p x → p (M.neg x)) (hsmul : ∀ r x, p x → p (M.smul r x)) : ModData R where
  carrier := {x // p x}
  zero := ⟨M.zero, h0⟩
  add := fun x y => ⟨M.add x.1 y.1, hadd _ _ x.2 y.2⟩
  neg := fun x => ⟨M.neg x.1, hneg _ x.2⟩
  smul := fun r x => ⟨M.smul r x.1, hsmul r _ x.2⟩
  add_assoc := fun x y z => Subtype.ext (M.add_assoc _ _ _)
  add_comm := fun x y => Subtype.ext (M.add_comm _ _)
  zero_add := fun x => Subtype.ext (M.zero_add _)
  add_left_neg := fun x => Subtype.ext (M.add_left_neg _)
  one_smul := fun x => Subtype.ext (M.one_smul _)
  mul_smul := fun r s x => Subtype.ext (M.mul_smul _ _ _)
  smul_add := fun r x y => Subtype.ext (M.smul_add _ _ _)
  add_smul := fun r s x => Subtype.ext (M.add_smul _ _ _)

theorem fg_res (P : CommRingData) (hN : OMA.S_mo_135799.IsNoetherianRing P) :
    ∀ (m : Nat) (M : ModData P), IsFinitelyGeneratedMod M → HasFreeResOfLength m M := by
  intro m
  induction m with
  | zero => intro M ⟨n, ε, hs⟩; exact HasFreeResOfLength.zero n ε hs
  | succ m ih =>
    intro M ⟨n, ε, hs⟩
    have hadd : ∀ x y, ε.toFun x = M.zero → ε.toFun y = M.zero →
        ε.toFun ((freeMod P n).add x y) = M.zero := by
      intro x y hx hy; rw [ε.map_add, hx, hy, M.zero_add]
    have hsm : ∀ r x, ε.toFun x = M.zero → ε.toFun ((freeMod P n).smul r x) = M.zero := by
      intro r x hx; rw [ε.map_smul, hx, smul_zero']
    let S : SubmodData (freeMod P n) :=
      { mem := fun v => ε.toFun v = M.zero
        zero_mem := hom_zero ε
        add_mem := fun hx hy => hadd _ _ hx hy
        smul_mem := fun r _ hx => hsm r _ hx }
    obtain ⟨m', π, hπ⟩ := hN n S
    let K := subMod (freeMod P n) (fun v => ε.toFun v = M.zero) (hom_zero ε) hadd
      (fun x hx => hom_neg_zero ε x hx) hsm
    let ι : ModHomData K (freeMod P n) := ⟨fun k => k.1, fun _ _ => rfl, fun _ _ => rfl⟩
    let q : ModHomData (freeMod P m') K :=
      ⟨fun u => ⟨π.toFun u, (hπ _).2 ⟨u, rfl⟩⟩, fun u w => Subtype.ext (π.map_add u w),
        fun r u => Subtype.ext (π.map_smul r u)⟩
    have hKfg : IsFinitelyGeneratedMod K := by
      refine ⟨m', q, fun k => ?_⟩
      obtain ⟨u, hu⟩ := (hπ k.1).1 k.2
      exact ⟨u, Subtype.ext hu⟩
    exact HasFreeResOfLength.succ n ε hs m' π
      ⟨fun a => (hπ _).2 ⟨a, rfl⟩, fun b hb => (hπ b).1 hb⟩ K ι
      (fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩)
      (fun k1 k2 h => Subtype.ext h) (ih K hKfg)

theorem noeth_of_equiv (R : CommRingData) (S : Type) [CommRing S] [_root_.IsNoetherianRing S]
    (e : R.carrier ≃ S) (he0 : e R.zero = 0) (headd : ∀ a b, e (R.add a b) = e a + e b)
    (hemul : ∀ a b, e (R.mul a b) = e a * e b) :
    OMA.S_mo_135799.IsNoetherianRing R := by
  intro n P
  let N : Submodule S (Fin n → S) :=
  { carrier := {v | P.mem (fun i => e.symm (v i))}
    add_mem' := by
      intro a b ha hb
      have := P.add_mem ha hb
      have heq : (fun i => e.symm ((a + b) i)) =
          (freeMod R n).add (fun i => e.symm (a i)) (fun i => e.symm (b i)) := by
        funext i
        show e.symm ((a + b) i) = R.add (e.symm (a i)) (e.symm (b i))
        apply e.injective; simp [headd]
      show P.mem (fun i => e.symm ((a + b) i))
      rw [heq]; exact this
    zero_mem' := by
      have := P.zero_mem
      have heq : (fun i => e.symm ((0 : Fin n → S) i)) = (freeMod R n).zero := by
        funext i
        show e.symm ((0 : Fin n → S) i) = R.zero
        apply e.injective; simp [he0]
      show P.mem (fun i => e.symm ((0 : Fin n → S) i))
      rw [heq]; exact this
    smul_mem' := by
      intro c v hv
      have := P.smul_mem (e.symm c) hv
      have heq : (fun i => e.symm ((c • v) i)) =
          (freeMod R n).smul (e.symm c) (fun i => e.symm (v i)) := by
        funext i
        show e.symm ((c • v) i) = R.mul (e.symm c) (e.symm (v i))
        apply e.injective; simp [hemul]
      show P.mem (fun i => e.symm ((c • v) i))
      rw [heq]; exact this }
  have hfg : N.FG := IsNoetherian.noetherian N
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let π : ModHomData (freeMod R m) (freeMod R n) :=
    { toFun := fun u i => e.symm ((∑ j, e (u j) • s j) i)
      map_add := by
        intro u w
        funext i
        show e.symm ((∑ j, e (R.add (u j) (w j)) • s j) i) =
          R.add (e.symm ((∑ j, e (u j) • s j) i)) (e.symm ((∑ j, e (w j) • s j) i))
        apply e.injective
        simp [headd, add_smul, Finset.sum_add_distrib]
      map_smul := by
        intro r u
        funext i
        show e.symm ((∑ j, e (R.mul r (u j)) • s j) i) =
          R.mul r (e.symm ((∑ j, e (u j) • s j) i))
        apply e.injective
        simp [hemul, mul_smul, ← Finset.smul_sum, Finset.mul_sum] }
  refine ⟨m, π, fun v => ?_⟩
  have h1 : P.mem v ↔ (fun i => e (v i)) ∈ N := by
    show P.mem v ↔ P.mem (fun i => e.symm (e (v i)))
    rw [show (fun i => e.symm (e (v i))) = v from funext fun i => e.symm_apply_apply (v i)]
  rw [h1, ← hs, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => e.symm (c j), ?_⟩
    funext i
    show e.symm ((∑ j, e (e.symm (c j)) • s j) i) = v i
    have hh : ∀ j, e (e.symm (c j)) = c j := fun j => e.apply_symm_apply _
    simp only [hh]
    rw [hc]
    exact e.symm_apply_apply (v i)
  · rintro ⟨u, hu⟩
    refine ⟨fun j => e (u j), ?_⟩
    funext i
    rw [← hu]
    show (∑ j, e (u j) • s j) i = e (e.symm ((∑ j, e (u j) • s j) i))
    simp

/-! ## The rationals -/

def toQ : RatQ → ℚ := Quotient.lift (s := ratSetoid) (fun a : RatPre => (a.num : ℚ) / (a.den : ℚ)) (by
  intro a b h
  have h' : a.num * (b.den : ℤ) = b.num * (a.den : ℤ) := h
  have ha : (a.den : ℚ) ≠ 0 := by have := a.den_pos; positivity
  have hb : (b.den : ℚ) ≠ 0 := by have := b.den_pos; positivity
  rw [div_eq_div_iff ha hb]
  exact_mod_cast h')

def ofQ (q : ℚ) : RatQ := Quotient.mk ratSetoid ⟨q.num, q.den, q.pos⟩

theorem toQ_mk (a : RatPre) : toQ (Quotient.mk ratSetoid a) = (a.num : ℚ) / (a.den : ℚ) := rfl

theorem toQ_ofQ (q : ℚ) : toQ (ofQ q) = q := by
  rw [ofQ, toQ_mk]; exact Rat.num_div_den q

theorem toQ_inj (x y : RatQ) (h : toQ x = toQ y) : x = y := by
  revert h
  refine Quotient.inductionOn₂ (s₁ := ratSetoid) (s₂ := ratSetoid) x y ?_
  intro a b h
  apply Quotient.sound
  show a.num * Int.ofNat b.den = b.num * Int.ofNat a.den
  rw [toQ_mk, toQ_mk] at h
  have ha : (a.den : ℚ) ≠ 0 := by have := a.den_pos; positivity
  have hb : (b.den : ℚ) ≠ 0 := by have := b.den_pos; positivity
  rw [div_eq_div_iff ha hb] at h
  simp only [Int.ofNat_eq_natCast]
  exact_mod_cast h

theorem toQ_add (x y : ratRing.carrier) : toQ (ratRing.add x y) = toQ x + toQ y := by
  refine Quotient.inductionOn₂ (s₁ := ratSetoid) (s₂ := ratSetoid) x y ?_
  intro a b
  show toQ (Quotient.mk ratSetoid (ratPreAdd a b)) = toQ (Quotient.mk ratSetoid a) + toQ (Quotient.mk ratSetoid b)
  simp only [toQ_mk, ratPreAdd, Int.ofNat_eq_natCast]
  have ha : (a.den : ℚ) ≠ 0 := by have := a.den_pos; positivity
  have hb : (b.den : ℚ) ≠ 0 := by have := b.den_pos; positivity
  push_cast
  field_simp

theorem toQ_mul (x y : ratRing.carrier) : toQ (ratRing.mul x y) = toQ x * toQ y := by
  refine Quotient.inductionOn₂ (s₁ := ratSetoid) (s₂ := ratSetoid) x y ?_
  intro a b
  show toQ (Quotient.mk ratSetoid (ratPreMul a b)) = toQ (Quotient.mk ratSetoid a) * toQ (Quotient.mk ratSetoid b)
  simp only [toQ_mk, ratPreMul]
  push_cast
  rw [div_mul_div_comm]

theorem toQ_zero : toQ ratRing.zero = 0 := by
  show toQ (Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩) = 0
  rw [toQ_mk]; simp

theorem toQ_int' (r : intRing.carrier) : toQ (intToRat.toFun r) = Int.cast (R := ℚ) r := by
  show toQ (Quotient.mk ratSetoid ⟨r, 1, Nat.zero_lt_one⟩) = Int.cast (R := ℚ) r
  rw [toQ_mk]; simp

theorem toQ_int (r : Int) : toQ (intToRat.toFun r) = (r : ℚ) := toQ_int' r

def eQ : ratRing.carrier ≃ ℚ where
  toFun := toQ
  invFun := ofQ
  left_inv := fun x => toQ_inj _ _ (toQ_ofQ (toQ x))
  right_inv := toQ_ofQ

theorem finSumMod_toQ : ∀ {n : Nat} (f : Fin n → RatQ),
    toQ (finSumMod (restrictMod intToRat) f) = ∑ i, toQ (f i)
  | 0, _ => by simp [finSumMod]; exact toQ_zero
  | n + 1, f => by
    rw [Fin.sum_univ_succ]
    refine (toQ_add (f 0) (finSumMod (restrictMod intToRat) (fun i => f i.succ))).trans ?_
    rw [finSumMod_toQ]

theorem finSumRing_int : ∀ {n : Nat} (f : Fin n → Int),
    finSumRing intRing f = ∑ i, f i
  | 0, _ => by simp [finSumRing]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ]
    have := finSumRing_int (fun i => f i.succ)
    exact congrArg (fun t : Int => f 0 + t) this

theorem flat_Q : IsFlatMod (restrictMod intToRat) := by
  intro n r m h
  obtain ⟨r, rfl⟩ : ∃ r' : Fin n → Int, r' = r := ⟨r, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m' : Fin n → RatQ, m' = m := ⟨m, rfl⟩
  have h' := congrArg toQ h
  erw [finSumMod_toQ] at h'
  have hsum : ∑ i, (r i : ℚ) * toQ (m i) = 0 := by
    refine Eq.trans ?_ (h'.trans toQ_zero)
    apply Finset.sum_congr rfl; intro i _
    exact ((toQ_mul (intToRat.toFun (r i)) (m i)).trans (by rw [toQ_int])).symm
  let D : Nat := ∏ i, (toQ (m i)).den
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (toQ (m i)).pos)
  have hz : ∀ i, ∃ z : Int, (D : ℚ) * toQ (m i) = z := by
    intro i
    obtain ⟨c, hc⟩ : (toQ (m i)).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨c * (toQ (m i)).num, ?_⟩
    rw [hc]; push_cast
    rw [mul_comm ((toQ (m i)).den : ℚ) (c : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose z hz using hz
  refine ⟨1, fun i _ => z i, fun _ => ofQ (1 / (D : ℚ)), ?_, ?_⟩
  · intro i
    apply toQ_inj
    refine Eq.trans ?_ (finSumMod_toQ _).symm
    rw [Fin.sum_univ_one]
    refine Eq.trans ?_ (toQ_mul (intToRat.toFun (z i)) (ofQ (1 / (D : ℚ)))).symm
    rw [toQ_int, toQ_ofQ, ← hz i]
    have : (D : ℚ) ≠ 0 := by positivity
    field_simp
  · intro j
    refine (finSumRing_int (fun i => r i * z i)).trans ?_
    show ∑ i, r i * z i = (0 : Int)
    have : ((∑ i, r i * z i : Int) : ℚ) = 0 := by
      push_cast
      simp_rw [← hz]
      rw [show ∑ i, (r i : ℚ) * ((D : ℚ) * toQ (m i)) = (D : ℚ) * ∑ i, (r i : ℚ) * toQ (m i) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
      rw [hsum, mul_zero]
    exact_mod_cast this

theorem subalg_den {r : Nat} (g : Fin r → ratRing.carrier) (D : Nat)
    (hD : ∀ i, (toQ (g i)).den ∣ D) (x : ratRing.carrier) (hx : IsInSubalg intToRat g x) :
    ∃ (k : Nat) (z : Int), (D : ℚ) ^ k * toQ x = z := by
  induction hx with
  | ofBase a => exact ⟨0, a, by rw [toQ_int']; simp⟩
  | ofGen i =>
    obtain ⟨c, hc⟩ := hD i
    refine ⟨1, c * (toQ (g i)).num, ?_⟩
    rw [hc]; push_cast
    rw [pow_one, mul_comm ((toQ (g i)).den : ℚ) (c : ℚ), mul_assoc, Rat.den_mul_eq_num]
  | add _ _ ih1 ih2 =>
    obtain ⟨k1, z1, h1⟩ := ih1
    obtain ⟨k2, z2, h2⟩ := ih2
    refine ⟨k1 + k2, (D : Int) ^ k2 * z1 + (D : Int) ^ k1 * z2, ?_⟩
    show _ * toQ (ratRing.add _ _) = _
    rw [toQ_add]; push_cast
    rw [← h1, ← h2]; ring
  | mul _ _ ih1 ih2 =>
    obtain ⟨k1, z1, h1⟩ := ih1
    obtain ⟨k2, z2, h2⟩ := ih2
    refine ⟨k1 + k2, z1 * z2, ?_⟩
    show _ * toQ (ratRing.mul _ _) = _
    rw [toQ_mul]; push_cast
    rw [← h1, ← h2]; ring

theorem not_ft : ¬ IsFiniteTypeAlg intToRat := by
  rintro ⟨r, g, hg⟩
  let D : Nat := ∏ i, (toQ (g i)).den
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (toQ (g i)).pos)
  obtain ⟨p, hpD, hp⟩ := Nat.exists_infinite_primes (D + 1)
  obtain ⟨k, z, hkz⟩ := subalg_den g D (fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    (ofQ (1 / (p : ℚ))) (hg _)
  rw [toQ_ofQ] at hkz
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : ((D ^ k : Nat) : ℚ) = ((p : Int) * z : Int) := by
    push_cast
    rw [← hkz]; field_simp
  have h3 : ((D ^ k : Nat) : Int) = (p : Int) * z := by exact_mod_cast h2
  have h4 : (p : Int) ∣ ((D ^ k : Nat) : Int) := ⟨z, h3⟩
  have h5 : p ∣ D ^ k := by exact_mod_cast h4
  have h6 : p ∣ D := hp.dvd_of_dvd_pow h5
  have := Nat.le_of_dvd hDpos h6
  omega

theorem subalg_map {A P B : CommRingData} (ι : RingHomData A P) (π : RingHomData P B)
    (φ : RingHomData A B) (hc : ∀ a, π.toFun (ι.toFun a) = φ.toFun a) {r : Nat}
    (g : Fin r → P.carrier) (x : P.carrier) (hx : IsInSubalg ι g x) :
    IsInSubalg φ (fun i => π.toFun (g i)) (π.toFun x) := by
  induction hx with
  | ofBase a => rw [hc]; exact IsInSubalg.ofBase a
  | ofGen i => exact IsInSubalg.ofGen i
  | add _ _ ih1 ih2 => rw [π.map_add]; exact IsInSubalg.add ih1 ih2
  | mul _ _ ih1 ih2 => rw [π.map_mul]; exact IsInSubalg.mul ih1 ih2

theorem not_pc : ¬ IsPseudoCoherentMap intToRat := by
  rintro ⟨P, ι, π, hcomm, ⟨r, g, hg⟩, hsurj, _⟩
  apply not_ft
  refine ⟨r, fun i => π.toFun (g i), fun b => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj b
  exact subalg_map ι π intToRat hcomm g p (hg p)

theorem pres_pc (A B : CommRingData) (φ : RingHomData A B)
    (h : HasFiniteTypeNoetherianPres φ) : IsPseudoCoherentMap φ := by
  obtain ⟨P, ι, π, hcomm, hN, hft, hsurj⟩ := h
  refine ⟨P, ι, π, hcomm, hft, hsurj, ?_⟩
  intro m
  apply fg_res P hN
  refine ⟨1, ⟨fun v => π.toFun (v 0), fun u w => π.map_add _ _, fun r u => π.map_mul _ _⟩, ?_⟩
  intro b
  obtain ⟨p, hp⟩ := hsurj b
  exact ⟨fun _ => p, hp⟩

theorem result :
    ((∀ (P : CommRingData) (M : ModData P),
        OMA.S_mo_135799.IsNoetherianRing P → IsFinitelyGeneratedMod M → IsPseudoCoherentMod M) ∧
     (∀ (A B : CommRingData) (φ : RingHomData A B),
        HasFiniteTypeNoetherianPres φ → IsPseudoCoherentMap φ)) ∧
    ((∀ (A B : CommRingData) (φ : RingHomData A B),
        IsPerfectMap φ → HasFiniteTorDim φ) ∧
     (∀ (A B : CommRingData) (φ : RingHomData A B),
        HasFiniteTypeNoetherianPres φ → (HasFiniteTorDim φ ↔ IsPerfectMap φ))) ∧
    (OMA.S_mo_135799.IsNoetherianRing intRing ∧
     OMA.S_mo_135799.IsNoetherianRing ratRing ∧
     IsFlatMod (restrictMod intToRat) ∧
     HasFiniteTorDim intToRat ∧
     ¬ IsFiniteTypeAlg intToRat ∧
     ¬ IsPseudoCoherentMap intToRat ∧
     ¬ IsPerfectMap intToRat) := by
  refine ⟨⟨fun P M hN hM m => fg_res P hN m M hM, pres_pc⟩,
    ⟨fun _ _ _ h => h.2, fun A B φ h => ⟨fun ht => ⟨pres_pc A B φ h, ht⟩, fun hp => hp.2⟩⟩,
    ?_, ?_, flat_Q, ⟨0, HasFlatResOfLength.zero flat_Q⟩, not_ft, not_pc, fun h => not_pc h.1⟩
  · exact noeth_of_equiv intRing Int (Equiv.refl Int) rfl (fun _ _ => rfl) (fun _ _ => rfl)
  · exact noeth_of_equiv ratRing ℚ eQ toQ_zero toQ_add toQ_mul

end OMA.X159w3B

theorem OMA.solution : type_of% @OMA.S_mo_135799.main := OMA.X159w3B.result
