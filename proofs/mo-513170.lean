import OMAStatements.S_mo_513170
import Mathlib

-- Problem: mo-513170
-- Upstream: https://mathoverflow.net/questions/513170
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_513170
open OMA.S_mo_513170

lemma countSum {n : ℕ} (P : Fin n → Bool) :
    countFin P = ∑ i, if P i then 1 else 0 := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin, Fin.sum_univ_castSucc, ih]
    rfl

lemma countCard {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    countFin (fun i => decide (P i)) = Nat.card {i // P i} := by
  simp [countSum, Nat.card_eq_fintype_card, Fintype.card_subtype]

abbrev grp {n : ℕ} (G : FinGroup n) : Group (Fin n) :=
  letI : Mul (Fin n) := ⟨G.mul⟩
  letI : Inv (Fin n) := ⟨G.inv⟩
  letI : One (Fin n) := ⟨G.one⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

def hom {m n : ℕ} {G : FinGroup m} {H : FinGroup n} (f : FinHom G H) :
    letI := grp G
    letI := grp H
    Fin m →* Fin n :=
  letI := grp G
  letI := grp H
  MonoidHom.mk' f.toFun f.map_mul

lemma cards {m n : ℕ} {G : FinGroup m} {H : FinGroup n} (f : FinHom G H) :
    imCard f * kerCard f = m ∧ imCard f ∣ n ∧ imCard f ∣ m := by
  let := grp G
  let := grp H
  have hi : imCard f = Nat.card (hom f).range := by
    unfold imCard
    exact @countCard n (fun y => ∃ x, f.toFun x = y) (fun _ => Classical.propDecidable _)
  have hk : kerCard f = Nat.card (hom f).ker := by
    unfold kerCard
    rw [countCard]
    rfl
  rw [hi, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Subgroup.index_ker, mul_comm, Subgroup.card_mul_index]
    simp
  · simpa using (hom f).range.card_subgroup_dvd_card
  · simpa using Subgroup.card_range_dvd (hom f)

lemma divK {w r c t : ℕ} (S : RayClassSetup w r c t) :
    kerCard (iotaMap S) ∣ w := by
  let := grp S.Z
  let := grp S.R
  let := grp S.U
  let := grp S.Cl
  have sub : (hom (iotaMap S)).ker.map (hom S.j) ≤ (hom S.uMap).range := by
    rintro y ⟨x, hx, rfl⟩
    exact (S.exact_pi _).mp hx
  have d := Subgroup.card_dvd_of_le sub
  rw [Subgroup.card_map_of_injective (show Function.Injective (hom S.j) from
    fun _ _ h => S.j_inj _ _ h)] at d
  unfold kerCard
  rw [countCard]
  exact d.trans (by simpa using Subgroup.card_range_dvd (hom S.uMap))

lemma bound {w r c t : ℕ} (S : RayClassSetup w r c t) :
    t ≤ w * imCard (iotaMap S) := by
  have hw : 0 < w := Nat.zero_lt_of_lt S.U.one.isLt
  calc
    t = kerCard (iotaMap S) * imCard (iotaMap S) := by
      rw [mul_comm, (cards _).1]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_dvd hw (divK S))

lemma phi (n : ℕ) : totient n = n.totient := by
  unfold totient
  rw [countSum, Nat.totient_eq_card_coprime]
  simp only [decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if Nat.gcd i n = 1 then 1 else 0)]
  simp [Nat.Coprime, Nat.gcd_comm]

lemma lower (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow]
      have h := hp.two_le
      have hq : p ^ n ≤ (p ^ n)^2 := Nat.le_self_pow (by decide) _
      constructor
      · rw [mul_left_comm]
        exact Nat.mul_le_mul hq (by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)])
      · intro hd
        have h3 : 3 ≤ p := by
          by_contra! h'
          exact hd (dvd_mul_of_dvd_right (by omega : 2 ∣ p) _)
        exact Nat.mul_le_mul hq (by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)])
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · by_cases h : 2 ∣ a
      · have k : ¬ 2 ∣ b := fun k => by
          have d := Nat.dvd_gcd h k
          rw [hab.gcd_eq_one] at d
          contradiction
        rw [← mul_assoc]
        exact Nat.mul_le_mul ha.1 (hb.2 k)
      · rw [mul_left_comm]
        exact Nat.mul_le_mul (ha.2 h) hb.1
    · intro h
      exact Nat.mul_le_mul (ha.2 fun d => h (dvd_mul_of_dvd_left d _))
        (hb.2 fun d => h (dvd_mul_of_dvd_right d _))

lemma normDvd {p : ℕ} {a b : ℤ} (he : a*a+b*b = p)
    {z w : GaussInt} (h : gMod z w ⟨a,b⟩) :
    (p : ℤ) ∣ (z.re-w.re)^2 + (z.im-w.im)^2 := by
  obtain ⟨q,hq⟩ := h
  simp only [gSub, gMul, GaussInt.mk.injEq] at hq
  refine ⟨q.re^2 + q.im^2, ?_⟩
  rw [hq.1, hq.2, ← he]
  ring

lemma bez {p : ℕ} {a b : ℤ} (hp : p.Prime) (he : a*a+b*b = p) :
    a * a.gcdA b + b * a.gcdB b = 1 := by
  rw [← Int.gcd_eq_gcd_ab]
  let d := a.gcd b
  have hd : d*d ∣ p := by
    have h : (d : ℤ)*d ∣ (p : ℤ) := by
      rw [← he]
      exact dvd_add (mul_dvd_mul (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _))
        (mul_dvd_mul (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    exact_mod_cast h
  have h1 : d = 1 := by
    rcases (Nat.prime_def.mp hp).2 d (dvd_trans (dvd_mul_right d d) hd) with h|h
    · exact h
    · rw [h] at hd
      nlinarith [Nat.le_of_dvd hp.pos hd, hp.two_le]
  exact_mod_cast h1

lemma residue {p : ℕ} {a b : ℤ} (hp : p.Prime) (he : a*a+b*b = p)
    (z : GaussInt) : ∃ r : ℕ, r < p ∧ gMod z (gOfInt r) ⟨a,b⟩ := by
  let u := a.gcdB b * z.im
  let v := a.gcdA b * z.im
  let t := z.re - (a*u-b*v)
  have h : (0 : ℤ) < p := by exact_mod_cast hp.pos
  refine ⟨(t % p).toNat, by have := Int.emod_lt_of_pos t h; omega, ⟨u+a*(t/p), v-b*(t/p)⟩, ?_⟩
  simp only [gSub, gOfInt, gMul, GaussInt.mk.injEq, Int.toNat_of_nonneg
    (Int.emod_nonneg t h.ne')]
  constructor
  · rw [Int.emod_def, ← he]
    unfold t
    ring
  · unfold u v
    linear_combination -z.im * bez hp he

lemma inert {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (x y : ℤ) :
    (p : ℤ) ∣ x*x+y*y ↔ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul]
  constructor
  · intro h
    by_cases hy : (y : ZMod p) = 0
    · simp [hy] at h
      exact ⟨h,hy⟩
    · exfalso
      have hs : IsSquare (-1 : ZMod p) := by
        refine ⟨x / (y : ZMod p), ?_⟩
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
        linear_combination -h
      simp [FiniteField.isSquare_neg_one_iff, ZMod.card, hm] at hs
  · rintro ⟨hx,hy⟩
    simp [hx,hy]

lemma units {p : ℕ} {a b : ℤ} (h5 : 5 ≤ p) (he : a*a+b*b = p)
    (i j : Fin 4) (h : gMod (gUnit i) (gUnit j) ⟨a,b⟩) : i = j := by
  have d := normDvd he h
  have h2 : ¬ (p : ℤ) ∣ 2 := fun hd => by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
    omega
  have h4 : ¬ (p : ℤ) ∣ 4 := fun hd => by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 4) hd
    omega
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h2 d).elim | exact (h4 d).elim

lemma unitMod {p : ℕ} (hp : p.Prime) (r : ℤ) :
    (∃ k : Fin 4, gMod (gOfInt r) (gUnit k) (gOfInt p)) ↔
      (p : ℤ) ∣ r - 1 ∨ (p : ℤ) ∣ r + 1 := by
  constructor
  · rintro ⟨k,q,h⟩
    have hn : ¬ (p : ℤ) ∣ 1 := fun hd => by
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
      have := hp.two_le
      omega
    fin_cases k <;> norm_num [gSub,gOfInt,gUnit,gMul] at h
    · exact Or.inl ⟨q.re,h.1⟩
    · exact Or.inr ⟨q.re,h.1⟩
    · exact (hn (by simpa using (show (p : ℤ) ∣ -1 from ⟨q.im,h.2⟩))).elim
    · exact (hn ⟨q.im,h.2⟩).elim
  · rintro (⟨t,ht⟩|⟨t,ht⟩)
    · exact ⟨0,⟨t,0⟩,by norm_num [gSub,gOfInt,gUnit,gMul,ht]⟩
    · exact ⟨1,⟨t,0⟩,by norm_num [gSub,gOfInt,gUnit,gMul,ht]⟩

end OMA.Aux_mo_513170

open OMA.S_mo_513170 OMA.Aux_mo_513170

theorem OMA.solution : type_of% @OMA.S_mo_513170.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w r c t S
    obtain ⟨hm,hd,ht⟩ := cards (iotaMap S)
    refine ⟨?_, hm, divK S, bound S, Nat.le_of_dvd (Nat.zero_lt_of_lt S.Z.one.isLt) ht,
      hd, ?_⟩
    · intro n A χ
      unfold IsAdmissibleTwist
      constructor
      · rintro h _ ⟨x,rfl⟩
        exact h x
      · exact fun h x => h _ ⟨x,rfl⟩
    · conv => lhs; rhs; rw [← hm]
      rw [← mul_assoc, Nat.div_mul_cancel hd]
  · intro f _
    rw [phi, mul_assoc, ← sq]
    exact (lower f).1
  · intro w r c f N S _ hn
    have h : N ≤ 4 * w ^ 4 * imCard (iotaMap S) ^ 4 := by
      have hf : f ≤ 2 * (w * imCard (iotaMap S))^2 := by
        have hb := bound S
        conv at hb => lhs; rw [phi]
        exact (lower f).1.trans (by gcongr)
      exact hn.trans ((Nat.mul_le_mul hf hf).trans_eq (by ring))
    refine ⟨h, fun B hb => ?_⟩
    by_contra! hle
    exact hb.not_ge (h.trans (by gcongr))
  · intro p a b hp h5 he
    have prime := Nat.prime_def.mpr hp
    refine ⟨residue prime he, ?_, units h5 he⟩
    intro x y
    constructor
    · intro h
      have d := normDvd he h
      simp only [gOfInt, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at d
      have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr prime
      exact pr.dvd_of_dvd_pow d
    · rintro ⟨t,ht⟩
      refine ⟨⟨a*t,-b*t⟩, ?_⟩
      simp only [gSub,gOfInt,gMul,GaussInt.mk.injEq,ht,← he]
      constructor <;> ring
  · intro p hp hm
    have prime := Nat.prime_def.mpr hp
    refine ⟨inert prime hm, unitMod prime, ?_⟩
    let k := p / 4
    have h1 : (p - 1) / 2 = 2*k+1 := by omega
    have h2 : (p + 1) / 2 = 2*k+2 := by omega
    have h3 : p*p = 4*((2*k+1)*(2*k+2))+1 := by
      have e : p = 4*k+3 := by omega
      rw [e]
      ring
    rw [h1,h2,h3]
    omega
