import OMAReductions.R_mo_445673_R1

/-! A certificate specifies a prime and a product of monic polynomials.
Each factor is checked by the finite-field Frobenius criterion. The bit
in position k of a subset-sum table says exactly whether the product has
a monic divisor of degree k. Repeated factors each contribute a separate
shift, so primes dividing the discriminant may still be used. -/
-- Credit: @ordinarybob
namespace OMA.R_mo_445673_R1_H1_R1
open Polynomial

/-- Find explicit polynomial certificates for the Pascal matrices.
Only modular products, divisibility, coprimality and a table of integers
are tested. No factor-degree divisor search occurs in this statement. -/
def H1 : Prop := ∀ n : ℕ, 2≤n →
  let P := Matrix.charpoly (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ)+(j.val.choose i.val : ℤ))
  let Q := if P.coeff 0=0 then P /ₘ X else P
  ∀ k, 0<k → 2*k≤Q.natDegree → ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]),
    Q.map (Int.castRingHom (ZMod p))=L.prod ∧
    (∀ f∈L, f.Monic ∧ 0<f.natDegree ∧ f ∣ X^(p^f.natDegree)-X ∧
      ∀ r : ℕ, r.Prime → r ∣ f.natDegree → IsCoprime f (X^(p^(f.natDegree/r))-X)) ∧
    (L.foldr (fun f (mask : ℕ) => mask ||| (mask <<< f.natDegree)) 1).testBit k=false

/-- Each occurrence of an irreducible contributes its degree once,
including repetitions. The table detects all possible divisor degrees. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ L : List ((ZMod p)[X]),
  (∀ f∈L, f.Monic ∧ Irreducible f) → ∀ k : ℕ,
    (L.foldr (fun f (mask : ℕ) => mask ||| (mask <<< f.natDegree)) 1).testBit k=true ↔
      ∃ a : (ZMod p)[X], a.Monic ∧ a.natDegree=k ∧ a ∣ L.prod

/-- Rabin's irreducibility test using only the prime divisors of the
degree and Frobenius powers. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → ∀ f : (ZMod p)[X],
  f.Monic → 0<f.natDegree → f ∣ X^(p^f.natDegree)-X →
  (∀ r : ℕ, r.Prime → r ∣ f.natDegree → IsCoprime f (X^(p^(f.natDegree/r))-X)) →
  Irreducible f

theorem rabin_test : H3 := by
  intro p hp f fm positive full proper
  letI : Fact p.Prime := ⟨hp⟩
  have card : Nat.card (ZMod p)=p := by simp [Nat.card_eq_fintype_card]
  obtain ⟨g,gm,gi,gd⟩ := f.exists_monic_irreducible_factor
    (fun u => (by omega : f.natDegree≠0) (natDegree_eq_zero_of_isUnit u))
  have factorRule (e : ℕ) : g.natDegree ∣ e ↔ g ∣ X^(p^e)-X := by
    simpa only [card] using (gi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=e))
  obtain ⟨m,hm⟩ := (factorRule _).2 (gd.trans full)
  by_cases same : f.natDegree≤g.natDegree
  · rwa [eq_of_monic_of_dvd_of_natDegree_le gm fm gd same]
  have mn : m≠1 := by intro e; rw [e,mul_one] at hm; omega
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd mn
  have rf : r ∣ f.natDegree := by rw [hm]; exact dvd_mul_of_dvd_right rd _
  have gr : g.natDegree ∣ f.natDegree/r := ⟨m/r,by rw [hm,Nat.mul_div_assoc _ rd]⟩
  exact (gi.not_isUnit ((proper r hr rf).isUnit_of_dvd' gd ((factorRule _).1 gr))).elim

theorem degree_table : H2 := by
  intro p hp L
  letI : Fact p.Prime := ⟨hp⟩
  induction L with
  | nil =>
    intro _ k
    simp only [List.foldr_nil,List.prod_nil,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨1,monic_one,natDegree_one,dvd_rfl⟩
    · rintro ⟨a,_,hk,hd⟩
      rw [←hk]
      exact natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd)
  | cons f L ih =>
    intro facts k
    obtain ⟨fm,fi⟩:=facts f (by simp)
    have tail := ih (fun a ha => facts a (List.mem_cons_of_mem _ ha))
    simp only [List.foldr_cons,List.prod_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (skip|⟨le,take⟩)
      · obtain ⟨a,am,ad,av⟩ := (tail _).1 skip
        exact ⟨a,am,ad,av.trans (dvd_mul_left _ _)⟩
      · obtain ⟨a,am,ad,av⟩ := (tail _).1 take
        refine ⟨f*a,fm.mul am,?_,mul_dvd_mul_left f av⟩
        rw [natDegree_mul fm.ne_zero am.ne_zero,ad]
        omega
    · rintro ⟨a,am,ad,av⟩
      rcases fi.isCoprime_or_dvd a with cop|dvd
      · exact Or.inl ((tail _).2 ⟨a,am,ad,cop.symm.dvd_of_dvd_mul_left av⟩)
      · obtain ⟨b,rfl⟩:=dvd
        have bm:=fm.of_mul_monic_left am
        have bd:= (mul_dvd_mul_iff_left fm.ne_zero).1 av
        rw [natDegree_mul fm.ne_zero bm.ne_zero] at ad
        exact Or.inr ⟨by omega,(tail _).2 ⟨b,bm,by omega,bd⟩⟩

/-- The Frobenius conditions are necessary as well as sufficient. -/
theorem rabin_iff (p : ℕ) (hp : p.Prime) (f : (ZMod p)[X]) (fm : f.Monic) :
    Irreducible f ↔ 0<f.natDegree ∧ f ∣ X^(p^f.natDegree)-X ∧
      ∀ r : ℕ, r.Prime → r ∣ f.natDegree → IsCoprime f (X^(p^(f.natDegree/r))-X) := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro fg
    have card : Nat.card (ZMod p)=p := by simp [Nat.card_eq_fintype_card]
    have rule (e : ℕ) : f.natDegree ∣ e ↔ f ∣ X^(p^e)-X := by
      simpa only [card] using (fg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=e))
    refine ⟨fg.natDegree_pos,(rule _).1 dvd_rfl,?_⟩
    intro r hr rd
    apply (fg.isCoprime_or_dvd _).resolve_right
    intro bad
    have pos := Nat.div_pos (Nat.le_of_dvd fg.natDegree_pos rd) hr.pos
    have lower := Nat.le_of_dvd pos ((rule _).2 bad)
    have upper := Nat.div_lt_self fg.natDegree_pos hr.one_lt
    omega
  · rintro ⟨pos,whole,smaller⟩
    exact rabin_test p hp f fm pos whole smaller

theorem monic_factor_list (F : Type*) [Field F] (a : F[X]) (h : a.Monic) :
    ∃ L : List (F[X]), a=L.prod ∧ ∀ f∈L, f.Monic ∧ Irreducible f := by
  induction ha : a.natDegree using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases zero : d=0
    · have z : a.natDegree=0 := ha.trans zero
      have c0 : a.coeff 0=1 := by simpa only [← z] using (show a.coeff a.natDegree=1 from h)
      have eq : a=1 := (eq_C_of_natDegree_eq_zero z).trans (by rw [c0,C_1])
      exact ⟨[],by simpa using eq,by simp⟩
    · have nu : ¬IsUnit a := fun unit => zero (ha.symm.trans (natDegree_eq_zero_of_isUnit unit))
      obtain ⟨g,gm,gi,b,eq⟩:=a.exists_monic_irreducible_factor nu
      have bm := gm.of_mul_monic_left (eq ▸ h)
      have degrees : d=g.natDegree+b.natDegree := by rw [← ha,eq,natDegree_mul gm.ne_zero bm.ne_zero]
      have small : b.natDegree<d := by have := gi.natDegree_pos; omega
      obtain ⟨L,hL,good⟩ := ih b.natDegree small b bm rfl
      refine ⟨g::L,by simp [eq,hL],?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with e|e
      · subst f; exact ⟨gm,gi⟩
      · exact good f e

/-- For a monic polynomial, a certificate exists whenever the degree is
absent. Thus the arithmetic certificate adds no conjectural restriction. -/
theorem certificate_iff (p : ℕ) (hp : p.Prime) (a : (ZMod p)[X]) (hm : a.Monic) (k : ℕ) :
    (∀ b : (ZMod p)[X], b.Monic → b.natDegree=k → ¬b∣a) ↔
      ∃ L : List ((ZMod p)[X]), a=L.prod ∧
        (∀ f∈L, f.Monic ∧ 0<f.natDegree ∧ f∣X^(p^f.natDegree)-X ∧
          ∀ r : ℕ, r.Prime → r∣f.natDegree → IsCoprime f (X^(p^(f.natDegree/r))-X)) ∧
        (L.foldr (fun f (m : ℕ) => m ||| (m <<< f.natDegree)) 1).testBit k=false := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro absent
    obtain ⟨L,prod,good⟩:=monic_factor_list (ZMod p) a hm
    refine ⟨L,prod,fun f hf => ⟨(good f hf).1,(rabin_iff p hp f (good f hf).1).1 (good f hf).2⟩,?_⟩
    apply Bool.eq_false_iff.mpr
    intro bit
    obtain ⟨b,bm,bd,bv⟩:=(degree_table p hp L good k).1 bit
    exact absent b bm bd (prod ▸ bv)
  · rintro ⟨L,prod,cert,hbit⟩ b bm bd bv
    have good (f) (hf : f∈L) : f.Monic ∧ Irreducible f :=
      ⟨(cert f hf).1,(rabin_iff p hp f (cert f hf).1).2 (cert f hf).2⟩
    have bit:=(degree_table p hp L good k).2 ⟨b,bm,bd,prod ▸ bv⟩
    rw [hbit] at bit
    contradiction

theorem main : H1 → H2 → H3 → OMA.R_mo_445673_R1.H1 := by
  intro certificates table rabin n hn
  intro P Q k hk hd
  obtain ⟨p,hp,L,product,tests,missing⟩ := certificates n hn k hk hd
  have good (f) (h : f∈L) : f.Monic ∧ Irreducible f := by
    obtain ⟨hm,hd,hpwr,hsmall⟩:=tests f h
    exact ⟨hm,rabin p hp f hm hd hpwr hsmall⟩
  refine ⟨p,hp,?_⟩
  intro a am ad av
  rw [product] at av
  have found:=(table p hp L good k).2 ⟨a,am,ad,av⟩
  rw [missing] at found
  contradiction

end OMA.R_mo_445673_R1_H1_R1
