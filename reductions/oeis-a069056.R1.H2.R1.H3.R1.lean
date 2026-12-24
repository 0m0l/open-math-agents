import OMAReductions.R_oeis_a069056_R1_H2_R1

-- Reduction oeis-a069056.R1.H2.R1.H3.R1 of step oeis-a069056.R1.H2.R1.H3
-- Credit: @bravehon8690

namespace OMA.R_oeis_a069056_R1_H2_R1_H3_R1


/-- A separation problem for two explicit integers, independent of arbitrary
prime sets. The radical of 2^l-1 should not divide l^l-1. -/
def H1 : Prop := ∀ l : ℕ, l.Prime → 5 ≤ l →
    (∀ p : ℕ, p.Prime → p ∣ 2^l-1 → p^2 ≤ l*2^l) →
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^l-1 ∧ ¬ p ∣ l^l-1

/-- The remaining obstruction is a finite closed set with an asymmetric
pair of exact-order edges 2 -> p -> q. In particular the reverse edge
q -> p is absent. -/
def H2 : Prop := ∀ l : ℕ, l.Prime → 5 ≤ l → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ l ∣ p-1) →
    (∀ r : ℕ, r.Prime → r ∣ 2^l-1 → r ∈ P) →
    ∀ p ∈ P, ∀ q ∈ P, l ∣ p-1 → l ∣ q-1 → p ∣ 2^l-1 → ¬ p ∣ l^l-1 →
      q ∣ p^l-1 → ¬ q ∣ p-1 → ¬ p ∣ q^l-1 →
      ¬ ∀ x ∈ P, ∀ y : ℕ, y.Prime → y ∣ x^l-1 → ¬ y ∣ x-1 → y ∈ P

lemma orderStep {l x q : ℕ} (hl : l.Prime) (hx : 1 ≤ x) (hq : q.Prime)
    (hd : q ∣ x^l-1) (hne : ¬ q ∣ x-1) : l ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have hm := ((Nat.modEq_iff_dvd' (Nat.one_le_pow l x hx)).2 hd).symm
  have hpow : (x : ZMod q)^l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (x^l) 1 q).2 hm
  have hn : (x : ZMod q) ≠ 1 := by
    intro e
    apply hne
    exact (Nat.modEq_iff_dvd' hx).mp ((ZMod.natCast_eq_natCast_iff 1 x q).mp (by simpa using e.symm))
  have hz : (x : ZMod q) ≠ 0 := by
    intro e
    simp [e, hl.ne_zero] at hpow
  have ho : orderOf (x : ZMod q) = l := orderOf_eq_prime hpow hn
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hz

lemma prodRoots {l p : ℕ} (s : List ℕ) (h : ∀ q ∈ s, (q : ZMod p)^l = 1) :
    (s.prod : ZMod p)^l = 1 := by
  induction s with
  | nil => simp
  | cons q s ih =>
    rw [List.prod_cons,Nat.cast_mul,mul_pow,h q (by simp), one_mul]
    exact ih fun r hr => h r (by simp [hr])

lemma geometric {l p : ℕ} (hp : 1 < p) :
    (∑ i ∈ Finset.range l, p^i) * (p-1) = p^l-1 := by
  have e := geom_sum_mul (p : ℤ) l
  have h1 := Nat.one_le_pow l p hp.le
  exact_mod_cast (show (((∑ i ∈ Finset.range l, p^i) * (p-1) : ℕ) : ℤ) =
      ((p^l-1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hp.le, Nat.cast_sub h1]
    exact e)

lemma asymmetric {l p : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hp : p.Prime)
    (hd : l ∣ p-1) (bad : ¬ p ∣ l^l-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p^l-1 ∧ ¬ q ∣ p-1 ∧ ¬ p ∣ q^l-1 := by
  let _ : Fact l.Prime := ⟨hl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let g := ∑ i ∈ Finset.range l, p^i
  have he : g*(p-1) = p^l-1 := geometric hp.one_lt
  have hlp := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  have hne : ¬ l ∣ p := fun e =>
    (show l ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq hl hp).mp e)
  have gp : g ≠ 0 := by
    have : 1 < p^l := one_lt_pow₀ hp.one_lt hl.ne_zero
    intro h
    rw [h,zero_mul] at he
    omega
  have hv : padicValNat l g = 1 := by
    have hw := padicValNat.pow_sub_pow (hl.odd_of_ne_two (by omega)) hp.one_lt hd hne hl.ne_zero
    rw [one_pow, ← he, padicValNat.mul gp (by have := hp.one_lt; omega),
      padicValNat.self hl.one_lt] at hw
    omega
  have split : l ∣ g := by
    have h : l^padicValNat l g ∣ g := pow_padicValNat_dvd
    simpa [hv] using h
  obtain ⟨w,hw⟩ := split
  have wn : w ≠ 0 := by intro e; simp [e] at hw; exact gp hw
  have nw : ¬ l ∣ w := by
    intro e
    obtain ⟨u,eu⟩ := e
    have un : u ≠ 0 := by rintro rfl; simp at eu; contradiction
    have pos : 0 < padicValNat l w := by
      rw [eu,padicValNat.mul hl.ne_zero un,padicValNat.self hl.one_lt]
      omega
    rw [hw,padicValNat.mul hl.ne_zero wn,padicValNat.self hl.one_lt] at hv
    omega
  by_contra! none
  have roots : (w : ZMod p)^l = 1 := by
    rw [← Nat.prod_primeFactorsList wn]
    apply prodRoots
    intro q hq
    obtain ⟨prime,dvd⟩ := (Nat.mem_primeFactorsList wn).mp hq
    have dg : q ∣ g := hw.symm ▸ dvd_mul_of_dvd_right dvd l
    have d : q ∣ p^l-1 := by rw [← he]; exact dvd_mul_of_dvd_left dg _
    have dn : ¬ q ∣ p-1 := by
      intro eq
      have hq1 : (p : ZMod q) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff p 1 q).mpr
          ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr eq).symm
      have zz : (g : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff g q).mpr dg
      simp [g,hq1] at zz
      have dql := (ZMod.natCast_eq_zero_iff l q).mp zz
      exact nw ((Nat.prime_dvd_prime_iff_eq prime hl).mp dql ▸ dvd)
    have dm := none q prime d dn
    simpa using (ZMod.natCast_eq_natCast_iff (q^l) 1 p).mpr
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.one_le)).mpr dm).symm
  have zg : (g : ZMod p) = 1 := by
    have hh := congrArg (Nat.cast : ℕ → ZMod p) he
    push_cast [Nat.cast_sub hp.one_le, Nat.cast_sub (Nat.one_le_pow l p hp.one_le)] at hh
    simpa [hl.ne_zero] using hh
  rw [hw,Nat.cast_mul] at zg
  have endpow := congrArg (· ^ l) zg
  rw [mul_pow,roots,mul_one,one_pow] at endpow
  apply bad
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow l l hl.one_le)).mp
    ((ZMod.natCast_eq_natCast_iff 1 (l^l) p).mp (by simpa using endpow.symm))

lemma smallCommon {l p : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hp : p.Prime)
    (hd : p ∣ 2^l-1) (he : p ∣ l^l-1) : p^2 ≤ l * 2^l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have h2 : (2 : ZMod p)^l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (2^l) 1 p).mpr
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow l 2 (by decide))).mpr hd).symm
  have hne : (2 : ZMod p) ≠ 1 := by
    intro e
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination e)
  have ho : orderOf (2 : ZMod p) = l := orderOf_eq_prime h2 hne
  have prim : IsPrimitiveRoot (2 : ZMod p) l :=
    ⟨h2,fun _ h => ho ▸ orderOf_dvd_of_pow_eq_one h⟩
  have hlp : (l : ZMod p)^l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (l^l) 1 p).mpr
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow l l hl.one_le)).mpr he).symm
  obtain ⟨i,hi,h⟩ := prim.eq_pow_of_pow_eq_one hlp
  have hmod : 2^i ≡ l [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using h
  have pp := orderStep hl (by decide : 1 ≤ 2) hp hd (by simpa using hp.ne_one)
  have lt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) pp
  have small : p ≤ 2^i := by
    by_contra! hsmall
    have eq : 2^i = l := by
      unfold Nat.ModEq at hmod
      rwa [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt (by omega : l < p)] at hmod
    have : 2 ∣ l := by
      rw [← eq]
      exact dvd_pow_self _ (by rintro rfl; simp at eq; omega)
    exact hl.odd_of_ne_two (by omega) |>.not_two_dvd_nat this
  have hm := hmod.symm.mul_right (2^(l-i))
  rw [← pow_add, Nat.add_sub_of_le hi.le] at hm
  have hw : 1 ≡ l * 2^(l-i) [MOD p] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow l 2 (by decide))).mpr hd).trans hm.symm
  have big : 1 < l*2^(l-i) :=
    lt_of_lt_of_le hl.one_lt (Nat.le_mul_of_pos_right _ (by positivity))
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt big) ((Nat.modEq_iff_dvd' big.le).mp hw)
  calc
    p^2 = p*p := pow_two _
    _ ≤ 2^i*(l*2^(l-i)) := Nat.mul_le_mul small (by omega)
    _ = l*2^l := by rw [mul_left_comm, ← pow_add,Nat.add_sub_of_le hi.le]

theorem main : H1 → H2 → OMA.R_oeis_a069056_R1_H2_R1.H3 := by
  intro h1 h2 l hl hl5 P hP ht _ _ closed
  have witness : ∃ p : ℕ, p.Prime ∧ p ∣ 2^l-1 ∧ ¬p ∣ l^l-1 := by
    by_contra! h
    obtain ⟨r,hr,e,f⟩ := h1 l hl hl5 (fun p hp hd => smallCommon hl hl5 hp hd (h p hp hd))
    exact f (h r hr e)
  obtain ⟨p,hp,d,bad⟩ := witness
  have hd := orderStep hl (by decide : 1 ≤ 2) hp d (by simpa using hp.ne_one)
  obtain ⟨q,hq,e,n,r⟩ := asymmetric hl hl5 hp hd bad
  let T := P.filter (fun x => l ∣ x-1)
  have seeds (r : ℕ) (hr : r.Prime) (dr : r ∣ 2^l-1) : r ∈ T :=
    Finset.mem_filter.mpr ⟨closed 2 ht r hr dr,orderStep hl (by decide : 1 ≤ 2) hr dr
      (by simpa using hr.ne_one)⟩
  have core (x) (hx : x ∈ T) (y) (hy : Nat.Prime y) (dy : y ∣ x^l-1) (ny : ¬y ∣ x-1) :
      y ∈ T := by
    have xm := (Finset.mem_filter.mp hx).1
    exact Finset.mem_filter.mpr ⟨closed x xm y hy dy,orderStep hl (hP x xm).one_le hy dy ny⟩
  have pm := seeds p hp d
  exact h2 l hl hl5 T (fun x hx => ⟨hP x (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hx).2⟩) seeds p pm q (core p pm q hq e n) hd
    (orderStep hl hp.one_le hq e n) d bad e n r core

end OMA.R_oeis_a069056_R1_H2_R1_H3_R1
