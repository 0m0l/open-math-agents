import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

/-!
# Two-isogeny descent and the higher-order Mordell–Weil rank upper bound

For an integral model y² = x³ + ax² + bx with rational two-torsion, put
b' = a² − 4b. The quotient sizes for the two isogenies multiply to four
times 2^rank. Bound each index by the number of signed squarefree labels
admitting a nontrivial rational point on its quartic covering. At the real
place one side has only positive labels, so rank + 1 ≤ ω(b) + ω(b').
Only models exceeding the resulting support cutoff need an analytic bound
on the label counts. For trivial rational two-torsion the ordinary doubling
quotient alone suffices. The geometric descent datum is a separate input.

The two-isogeny calculation and real-place bound are classical; see
Silverman–Tate, Rational Points on Elliptic Curves, Chapter III, and
Dujella, Elliptic Curves, §15.5. We prove the abstract index calculation
and the sign and counting arguments here. The curve identifications and
the bounds relating the remaining counts to Taylor order are hypotheses.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1

theorem composition {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) :
    f.range.index * g.range.index * Nat.card (g.comp f).ker =
      (g.comp f).range.index * Nat.card f.ker * Nat.card g.ker := by
  let H := f.range
  let K := g.ker
  let I : AddSubgroup B := H ⊓ K
  let u := f.comp (g.comp f).ker.subtype
  have image : u.range = I := by
    ext b
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,rfl⟩,x.property⟩
    · rintro ⟨⟨a,rfl⟩,ha⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have ek : u.ker ≃ f.ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by change g (f x.val) = 0; rw [show f x.val = 0 from x.property,map_zero]⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have kc : Nat.card (g.comp f).ker = Nat.card I * Nat.card f.ker := by
    rw [← image,← Nat.card_congr ek,← AddSubgroup.index_ker]
    exact u.ker.index_mul_card.symm
  have eI : H.addSubgroupOf K ≃ I :=
    { toFun := fun x => ⟨x.val.val,x.property,x.val.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cardK : Nat.card g.ker = H.relIndex K * Nat.card I := by
    rw [← Nat.card_congr eI]
    exact (H.addSubgroupOf K).index_mul_card.symm
  have idxH : f.range.index = H.relIndex K * (H ⊔ K).index := by
    have h := (AddSubgroup.relIndex_mul_index (show H ≤ H ⊔ K from le_sup_left)).symm
    rwa [AddSubgroup.relIndex_sup_left] at h
  have idxComp : (g.comp f).range.index = (H ⊔ K).index * g.range.index := by
    rw [← AddMonoidHom.map_range]; exact AddSubgroup.index_map _ _
  rw [idxH,kc,idxComp,cardK]
  ring

theorem index_nsmul {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) (hm : m ≠ 0) :
    (nsmulAddMonoidHom (α:=A) m).range.index = m^Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α:=A) m).ker := by
  let T := Submodule.torsion ℤ A
  let π := T.mkQ.toAddMonoidHom
  let mulA := nsmulAddMonoidHom (α:=A) m
  let mulQ := nsmulAddMonoidHom (α:=A ⧸ T) m
  have comm : π.comp mulA = mulQ.comp π := by ext; exact map_nsmul π _ _
  have surj : Function.Surjective π := T.mkQ_surjective
  have top : π.range = ⊤ := AddMonoidHom.range_eq_top.mpr surj
  have kr : (π.comp mulA).ker = π.ker := by
    rw [comm]; ext x
    change mulQ (π x) = 0 ↔ π x = 0
    have inj : Function.Injective mulQ := AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hm
    exact ⟨fun h => inj (h.trans (map_zero mulQ).symm),fun h => by rw [h,map_zero]⟩
  have img : (π.comp mulA).range = mulQ.range := by
    rw [comm,← AddMonoidHom.map_range,top,← AddMonoidHom.range_eq_map]
  have kt : π.ker = T.toAddSubgroup := by ext; simp [π,AddMonoidHom.mem_ker]
  have fin : Finite T := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have fk : Finite π.ker := by rw [kt]; exact fin
  have positive := @Nat.card_pos π.ker _ fk
  have ratio := composition mulA π
  rw [top,AddSubgroup.index_top,mul_one,kr,img] at ratio
  change mulA.range.index = _
  have eq := Nat.eq_of_mul_eq_mul_right positive ratio
  have freeIndex : mulQ.range.index = m^Module.finrank ℤ A := by
    rw [show Module.finrank ℤ A = Module.finrank ℤ (A ⧸ T) from
      (finrank_quotient_eq_of_le_torsion (le_refl T)).symm]
    exact AddSubgroup.index_range_nsmul _ _
  simpa only [freeIndex] using eq

theorem factored_rank {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A]
    (m : ℕ) (hm : m ≠ 0) (f : A →+ B) (g : B →+ A) (factorization : g.comp f = nsmulAddMonoidHom m) :
    f.range.index * g.range.index = m^Module.finrank ℤ A * Nat.card f.ker * Nat.card g.ker := by
  let T := Submodule.torsion ℤ A
  have fin : Finite T := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have hker : (nsmulAddMonoidHom (α:=A) m).ker ≤ T.toAddSubgroup := by
    intro a ha
    change a ∈ Submodule.torsion ℤ A
    apply (Submodule.mem_torsion_iff a).mpr
    refine ⟨⟨(m:ℤ),mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hm)⟩,?_⟩
    change (m:ℤ) • a = 0
    simpa using (show m • a = 0 from ha)
  letI : Finite T.toAddSubgroup := fin
  letI : Finite (nsmulAddMonoidHom (α:=A) m).ker := Finite.of_injective _ (AddSubgroup.inclusion_injective hker)
  have positive : 0 < Nat.card (nsmulAddMonoidHom (α:=A) m).ker := Nat.card_pos
  have eq := composition f g
  rw [factorization,index_nsmul m hm] at eq
  apply Nat.eq_of_mul_eq_mul_right positive
  calc
    _ = _ := eq
    _ = _ := by ring

private theorem no_negative_label {a b d u v w : ℚ} (negative : d < 0)
    (place : a^2-4*b < 0 ∨ (a ≤ 0 ∧ 0 < b)) (primitive : u ≠ 0 ∨ v ≠ 0) :
    w^2 ≠ d*u^4 + a*u^2*v^2 + (b/d)*v^4 := by
  intro equation
  by_cases zero : v = 0
  · subst v
    have nonzero := primitive.resolve_right (not_not.mpr rfl)
    have neg := mul_neg_of_neg_of_pos negative (show 0 < u^4 by positivity)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at equation
    linarith [sq_nonneg w]
  rcases place with disc | ⟨ha,hb⟩
  · have identity : 4*d*w^2 = (2*d*u^2 + a*v^2)^2 - (a^2-4*b)*v^4 := by
      rw [equation]; field_simp [negative.ne]; ring
    have left := mul_nonpos_of_nonpos_of_nonneg (show 4*d ≤ 0 by linarith) (sq_nonneg w)
    have right := mul_neg_of_neg_of_pos disc (show 0 < v^4 by positivity)
    linarith [sq_nonneg (2*d*u^2+a*v^2)]
  · have first := mul_nonpos_of_nonpos_of_nonneg negative.le (show 0 ≤ u^4 by positivity)
    have second := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg u)) (sq_nonneg v)
    have third := mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hb negative) (show 0 < v^4 by positivity)
    linarith [sq_nonneg w]

private theorem positive_on_one_side (a b : ℚ) (nonzero : b ≠ 0) (disc : a^2-4*b ≠ 0) :
    (a^2-4*b < 0 ∨ (a ≤ 0 ∧ 0 < b)) ∨
    ((-2*a)^2-4*(a^2-4*b) < 0 ∨ (-2*a ≤ 0 ∧ 0 < a^2-4*b)) := by
  by_cases hb : b < 0
  · right; left; nlinarith
  by_cases hd : a^2-4*b < 0
  · exact Or.inl (Or.inl hd)
  by_cases ha : a ≤ 0
  · exact Or.inl (Or.inr ⟨ha,lt_of_le_of_ne (not_lt.mp hb) (Ne.symm nonzero)⟩)
  · exact Or.inr (Or.inr ⟨by linarith,lt_of_le_of_ne (not_lt.mp hd) (Ne.symm disc)⟩)

private theorem signed_count_bound (a b : ℤ) (admissible : Bool × ↥(b.natAbs.primeFactors.powerset) → Prop)
    (covering : ∀ s, admissible s →
      let m : ℚ := ∏ p ∈ s.2.val, (p:ℚ)
      let d := if s.1 then -m else m
      ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = d*u^4 + (a:ℚ)*u^2*v^2 + ((b:ℚ)/d)*v^4) :
    Nat.card {s // admissible s} ≤ 2^(b.natAbs.primeFactors.card+1) ∧
    (((a:ℚ)^2-4*(b:ℚ) < 0 ∨ ((a:ℚ) ≤ 0 ∧ 0 < (b:ℚ))) →
      Nat.card {s // admissible s} ≤ 2^b.natAbs.primeFactors.card) := by
  classical
  let T := ↥(b.natAbs.primeFactors.powerset)
  have count : Nat.card T = 2^b.natAbs.primeFactors.card := by
    change Nat.card ↥(b.natAbs.primeFactors.powerset) = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset]
  constructor
  · have h : Nat.card {s // admissible s} ≤ Nat.card (Bool × T) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [Nat.card_prod,count,show Nat.card Bool = 2 by simp] at h
    exact h.trans_eq (by rw [pow_succ,Nat.mul_comm])
  · intro place
    have sign (s : Bool × T) (hs : admissible s) : s.1 = false := by
      by_contra other
      have neg : s.1 = true := by cases h : s.1 <;> simp_all
      have pos : 0 < ∏ p ∈ s.2.val, (p:ℚ) := Finset.prod_pos fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp s.2.property) hp)).pos
      obtain ⟨u,v,w,primitive,equation⟩ := covering s hs
      simp only [neg,if_true] at equation
      exact no_negative_label (neg_lt_zero.mpr pos) place primitive equation
    rw [←count]
    apply Nat.card_le_card_of_injective (fun s : {s // admissible s} => s.val.2)
    intro x y eq
    exact Subtype.ext (Prod.ext ((sign x.val x.property).trans (sign y.val y.property).symm) eq)

theorem quartic_capacity (a b : ℤ) (nz : b ≠ 0) (disc : a^2-4*b ≠ 0) :
  let C := fun a b : ℤ => Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p:ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = d*u^4 + (a:ℚ)*u^2*v^2 + ((b:ℚ)/d)*v^4}
  let t : ℤ := a^2-4*b
  C a b * C (-2*a) t ≤ 2^(b.natAbs.primeFactors.card + t.natAbs.primeFactors.card + 1) := by
  intro C t
  have cap (u v : ℤ) : C u v ≤ 2^(v.natAbs.primeFactors.card+1) ∧
      (((u:ℚ)^2-4*(v:ℚ)<0 ∨ ((u:ℚ)≤0 ∧ 0<(v:ℚ))) → C u v ≤ 2^v.natAbs.primeFactors.card) := by
    dsimp only [C]
    apply signed_count_bound
    exact fun s hs => hs
  have qt : (t:ℚ) = (a:ℚ)^2-4*(b:ℚ) := by dsimp [t]; push_cast; ring
  have dn : (a:ℚ)^2-4*(b:ℚ) ≠ 0 := by exact_mod_cast disc
  rcases positive_on_one_side (a:ℚ) (b:ℚ) (by exact_mod_cast nz) dn with h | h
  · refine (Nat.mul_le_mul ((cap a b).2 h) (cap (-2*a) t).1).trans_eq ?_
    rw [←pow_add] <;> congr 1 <;> omega
  · have h' : ((↑(-2*a : ℤ) : ℚ)^2-4*(t:ℚ)<0 ∨ ((↑(-2*a : ℤ) : ℚ)≤0 ∧ 0<(t:ℚ))) := by
      push_cast; rw [qt]; exact h
    refine (Nat.mul_le_mul (cap a b).1 ((cap (-2*a) t).2 h')).trans_eq ?_
    rw [←pow_add] <;> congr 1 <;> omega

/-- Classical geometric input: Mordell–Weil and the integral two-isogeny
normal form, together with the two quartic-descent image bounds. -/
def H1 : Prop :=
  let C := fun a b : ℤ => Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p:ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = d*u^4 + (a:ℚ)*u^2*v^2 + ((b:ℚ)/d)*v^4}
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point ∧
    ((∃ x : E.Point, x ≠ 0 ∧ (2:ℕ) • x = 0) → ∃ a b : ℤ,
      let t : ℤ := a^2-4*b
      b ≠ 0 ∧ t ≠ 0 ∧ (∃ v : WeierstrassCurve.VariableChange ℚ, v • E = (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve ℚ)) ∧
      let E' : WeierstrassCurve.Affine ℚ := ⟨0,(-2*(a:ℚ)),0,(t:ℚ),0⟩
      ∃ (φ : E.Point →+ E'.Point) (ψ : E'.Point →+ E.Point),
        ψ.comp φ = nsmulAddMonoidHom 2 ∧ Nat.card φ.ker = 2 ∧ Nat.card ψ.ker = 2 ∧
        φ.range.index ≤ C (-2*a) t ∧ ψ.range.index ≤ C a b)

/-- Without rational nonzero two-torsion, produce at most 2^n points
whose images cover the ordinary doubling quotient. Repetitions are allowed. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ i : ℕ, 1 ≤ i → (UpperHalfPlane.qExpansion 1 f).coeff i = (E.LFunction i : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ n : ℕ, 2 ≤ n → (∀ j < n, iteratedDeriv j L 1 = 0) → iteratedDeriv n L 1 ≠ 0 →
    (∀ x : E.Point, (2:ℕ) • x = 0 → x=0) →
    ∃ reps : Fin (2^n) → E.Point, Function.Surjective
      (fun i => QuotientAddGroup.mk' (nsmulAddMonoidHom (α:=E.Point) 2).range (reps i))

/-- In the rational two-torsion case only the models above the support
cutoff require a bound on the number of rationally soluble labels. -/
def H3 : Prop :=
  let C := fun a b : ℤ => Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p:ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = d*u^4 + (a:ℚ)*u^2*v^2 + ((b:ℚ)/d)*v^4}
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ i : ℕ, 1 ≤ i → (UpperHalfPlane.qExpansion 1 f).coeff i = (E.LFunction i : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ n : ℕ, 2 ≤ n → (∀ j < n, iteratedDeriv j L 1 = 0) → iteratedDeriv n L 1 ≠ 0 →
    ∀ a b : ℤ, let t : ℤ := a^2-4*b
    b ≠ 0 → t ≠ 0 → (∃ v : WeierstrassCurve.VariableChange ℚ, v • E = (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve ℚ)) →
    n+2 ≤ b.natAbs.primeFactors.card + t.natAbs.primeFactors.card →
    C a b * C (-2*a) t ≤ 2^(n+2)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H3 := by
  intro geometry noTwo wide E instE N instN f coeff n hn earlier nonzero
  let C := fun a b : ℤ => Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p:ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = d*u^4 + (a:ℚ)*u^2*v^2 + ((b:ℚ)/d)*v^4}
  obtain ⟨fg,descent⟩ := geometry E
  letI : Module.Finite ℤ E.Point := fg
  by_cases torsion : ∃ x : E.Point, x ≠ 0 ∧ (2:ℕ) • x=0
  · obtain ⟨a,b,nz,disc,model,φ,ψ,comp,kφ,kψ,iφ,iψ⟩ := descent torsion
    let t : ℤ := a^2-4*b
    have labels : C a b * C (-2*a) t ≤ 2^(n+2) := by
      by_cases high : n+2 ≤ b.natAbs.primeFactors.card + t.natAbs.primeFactors.card
      · exact wide E N f coeff n hn earlier nonzero a b nz disc model high
      · have support : b.natAbs.primeFactors.card + t.natAbs.primeFactors.card + 1 ≤ n+2 := by omega
        exact (quartic_capacity a b nz disc).trans (Nat.pow_le_pow_right (by decide) support)
    have combined := factored_rank 2 (by decide) φ ψ comp
    rw [kφ,kψ] at combined
    have powers : 2^(Module.finrank ℤ E.Point+2) ≤ 2^(n+2) := calc
      _ = 2^Module.finrank ℤ E.Point * 2 * 2 := by rw [pow_add]; ring
      _ = φ.range.index * ψ.range.index := combined.symm
      _ ≤ C (-2*a) t * C a b := Nat.mul_le_mul iφ iψ
      _ = C a b * C (-2*a) t := Nat.mul_comm _ _
      _ ≤ _ := labels
    by_contra! lt
    exact powers.not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.add_lt_add_right lt 2))
  · have trivial (x : E.Point) (hx : (2:ℕ) • x=0) : x=0 := by
      by_contra ne
      exact torsion ⟨x,ne,hx⟩
    obtain ⟨reps,surj⟩ := noTwo E N f coeff n hn earlier nonzero trivial
    let dbl := nsmulAddMonoidHom (α:=E.Point) 2
    have bound : dbl.range.index ≤ 2^n := by
      simpa only [AddSubgroup.index_eq_card,Nat.card_fin] using
        (Nat.card_le_card_of_surjective (fun i => QuotientAddGroup.mk' dbl.range (reps i)) surj)
    have ker : dbl.ker = ⊥ := bot_unique fun x hx => trivial x hx
    have eq : dbl.range.index = 2^Module.finrank ℤ E.Point * Nat.card dbl.ker := index_nsmul 2 (by decide)
    rw [ker] at eq
    have card : Nat.card (⊥ : AddSubgroup E.Point) = 1 := by simp
    rw [card,mul_one] at eq
    by_contra! lt
    exact (eq.symm.trans_le bound).not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1
