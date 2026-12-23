import OMAStatements.S_oeis_a248007

namespace OMA.R_oeis_a248007_R1

-- Scaling by a repeated prime follows Salvo Tringali’s observation on
-- https://mathoverflow.net/questions/303516. The small witness table is checked in Lean.

-- Prove existence on squarefree inputs missed by both elementary constructions.
def H1 : Prop :=
  ∀ n : ℕ, 290 < n → Squarefree n → 2 * n.totient ≤ n + 2 →
    (∀ t : ℕ, t ∣ (n.gcd n.totient).totient → n < t * n.totient → 2 * n < t * n.totient) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient

-- Eventually the remaining squarefree inputs have witnesses no larger than themselves.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → Squarefree n → 2 * n.totient ≤ n + 2 →
    (∀ t : ℕ, t ∣ (n.gcd n.totient).totient → n < t * n.totient → 2 * n < t * n.totient) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m + n ∣ m.totient * n.totient

-- For each exceptional squarefree root, find one successful exponent for each remaining prime.
def H3 : Prop :=
  ∀ d p : ℕ, 290 < d → Squarefree d → p.Prime → p ∣ d →
    (∃ k : ℕ, 0 < k ∧ k < p ∧ k ∣ p * (p - 1) ∧ ∀ c : ℕ, c ∣ p * (p - 1) → k < c → 2 * k < c) →
    (∀ m : ℕ, 0 < m → m ≤ d → ¬ m + d ∣ m.totient * d.totient) →
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧ m + d * p ^ e ∣ m.totient * (d * p ^ e).totient

lemma doubleTotientWitness (n : ℕ) (hn : n + 2 < 2 * n.totient) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m + n ∣ m.totient * n.totient := by
  let m := 2 * n.totient - n
  have hm : 2 < m := by dsimp [m]; omega
  have he : m+n = 2*n.totient := by dsimp [m]; omega
  refine ⟨m, by omega, ?_, ?_⟩
  · have h := n.totient_le
    omega
  · rw [he]
    exact Nat.mul_dvd_mul_right (even_iff_two_dvd.mp (Nat.totient_even hm)) n.totient

lemma commonDivisorWitness {n d g : ℕ} (hgn : g ∣ n) (hgφ : g ∣ n.totient)
    (hd : d ∣ g.totient) (hlo : n < d*n.totient) (hhi : d*n.totient ≤ 2*n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m + n ∣ m.totient * n.totient := by
  let m := d*n.totient-n
  have hm : m+n = d*n.totient := by dsimp [m]; omega
  have hgm : g ∣ m := Nat.dvd_sub (dvd_mul_of_dvd_right hgφ _) hgn
  refine ⟨m, by dsimp [m]; omega, by omega, ?_⟩
  rw [hm]
  exact Nat.mul_dvd_mul_right (hd.trans (Nat.totient_dvd_of_dvd hgm)) _

lemma primeFiberBounds {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    let k := p*d
    let n := d*p^(k+2)
    let g := p^(k+1)
    g ∣ n ∧ g ∣ n.totient ∧ n < p^k * n.totient := by
  let k := p*d
  let n := d*p^(k+2)
  let g := p^(k+1)
  change g ∣ n ∧ g ∣ n.totient ∧ n < p^k*n.totient
  have hpow : p^(k+2) ∣ n := dvd_mul_left _ _
  have hgn : g ∣ n := (pow_dvd_pow p (by omega : k+1 ≤ k+2)).trans hpow
  have hφ := Nat.totient_dvd_of_dvd hpow
  rw [Nat.totient_prime_pow_succ hp] at hφ
  have hgφ : g ∣ n.totient := (dvd_mul_right _ _).trans hφ
  have hless : k < p^k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hp.two_le k)
  have hn : 0 < n := mul_pos hd (pow_pos hp.pos _)
  have hle : g ≤ n.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hgφ
  refine ⟨hgn,hgφ,?_⟩
  calc
    n = k*g := by dsimp [n,k,g]; rw [pow_succ p (p*d+1)]; ring
    _ < p^k*g := Nat.mul_lt_mul_of_pos_right hless (pow_pos hp.pos _)
    _ ≤ p^k*n.totient := Nat.mul_le_mul_left _ hle

lemma denseDivisorScale {p a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbp : b < p*a)
    (hdense : ∀ t : ℕ, 0 < t → t < p → ∃ c : ℕ, c ∣ p*(p-1) ∧ t < c ∧ c ≤ 2*t) :
    ∃ c : ℕ, c ∣ p*(p-1) ∧ b < c*a ∧ c*a ≤ 2*b := by
  have hlo : 0 < b/a := Nat.div_pos hab ha
  have hhi : b/a < p := (Nat.div_lt_iff_lt_mul ha).mpr hbp
  obtain ⟨c, hcd, htc, hct⟩ := hdense (b/a) hlo hhi
  refine ⟨c, hcd, (Nat.div_lt_iff_lt_mul ha).mp htc, ?_⟩
  calc
    c*a ≤ (2*(b/a))*a := Nat.mul_le_mul_right _ hct
    _ = 2*(b/a*a) := Nat.mul_assoc _ _ _
    _ ≤ 2*b := Nat.mul_le_mul_left _ (Nat.div_mul_le_self b a)

lemma denseCommonDivisorWitness {p n g k : ℕ} (hgn : g ∣ n) (hgφ : g ∣ n.totient)
    (hd : p^k*(p-1) ∣ g.totient) (hlo : n < p^k*n.totient)
    (hdense : ∀ t : ℕ, 0 < t → t < p → ∃ c : ℕ, c ∣ p*(p-1) ∧ t < c ∧ c ≤ 2*t) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m + n ∣ m.totient * n.totient := by
  let P (j : ℕ) := n < p^j*n.totient
  have hex : ∃ j, P j := ⟨k,hlo⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex hlo
  cases h : j with
  | zero => simp [P,h, Nat.not_lt.mpr n.totient_le] at hj
  | succ z =>
    have hz : z < Nat.find hex := by change z < j; omega
    have hpre := Nat.find_min hex hz
    change ¬ n < p^z*n.totient at hpre
    have hlt : n < p*(p^z*n.totient) := by simpa [P,h,pow_succ',mul_assoc] using hj
    have hpos : 0 < p^z*n.totient := by
      by_contra! hzero
      have he : p^z*n.totient=0 := by omega
      simp [he] at hlt
    obtain ⟨c,hcd,hl,hu⟩ := denseDivisorScale hpos (by omega) hlt hdense
    have hd' : c*p^z ∣ g.totient := by
      apply Dvd.dvd.trans _ hd
      calc
        c*p^z ∣ (p*(p-1))*p^z := Nat.mul_dvd_mul_right hcd _
        _ = p^(z+1)*(p-1) := by rw [pow_succ]; ring
        _ ∣ p^k*(p-1) := Nat.mul_dvd_mul_right (pow_dvd_pow p (by omega)) _
    apply commonDivisorWitness hgn hgφ hd' <;> simpa only [mul_assoc] using ‹_›

lemma densePrimeFiberWitness {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hdense : ∀ t : ℕ, 0 < t → t < p → ∃ c : ℕ, c ∣ p*(p-1) ∧ t < c ∧ c ≤ 2*t) :
    ∃ e m : ℕ, 0 < m ∧ m ≤ d*p^e ∧ m+d*p^e ∣ m.totient * (d*p^e).totient := by
  let k := p*d
  obtain ⟨hgn,hgφ,hbound⟩ := primeFiberBounds hp hd
  refine ⟨k+2, denseCommonDivisorWitness hgn hgφ ?_ hbound hdense⟩
  simp [Nat.totient_prime_pow_succ hp]

lemma denseDivisorsOfAdjacent {p : ℕ}
    (h : ∀ t : ℕ, 0 < t → t < p → t ∣ p*(p-1) →
      ∃ c : ℕ, c ∣ p*(p-1) ∧ t < c ∧ c ≤ 2*t) :
    ∀ k : ℕ, 0 < k → k < p → ∃ c : ℕ, c ∣ p*(p-1) ∧ k < c ∧ c ≤ 2*k := by
  intro k hk hkp
  let Q (t : ℕ) := t ∣ p*(p-1)
  let t := Nat.findGreatest Q k
  have hone : Q 1 := one_dvd _
  have ht : Q t := Nat.findGreatest_spec (by omega : 1 ≤ k) hone
  have htpos : 1 ≤ t := Nat.le_findGreatest (by omega : 1 ≤ k) hone
  have htk : t ≤ k := Nat.findGreatest_le k
  obtain ⟨c,hcd,hc,hu⟩ := h t htpos (lt_of_le_of_lt htk hkp) ht
  refine ⟨c,hcd,?_,by omega⟩
  by_contra! hck
  have hct : c ≤ t := Nat.le_findGreatest hck (show Q c from hcd)
  omega

lemma lift_solution {p m n : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (h : m + n ∣ m.totient * n.totient) :
    p * m + p * n ∣ (p * m).totient * (p * n).totient := by
  have hm : m.totient ∣ (p * m).totient := Nat.totient_dvd_of_dvd (dvd_mul_left _ _)
  have hd := h.trans (mul_dvd_mul hm (dvd_refl n.totient))
  rw [← Nat.mul_add, Nat.totient_mul_of_prime_of_dvd hp hn]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using Nat.mul_dvd_mul_left p hd

lemma lift_existence {p n : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (h : ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient) :
    ∃ m : ℕ, 0 < m ∧ m + p * n ∣ m.totient * (p * n).totient := by
  obtain ⟨m, hpos, hm⟩ := h
  exact ⟨p*m, Nat.mul_pos hp.pos hpos, lift_solution hp hn hm⟩

lemma lift_bounded {p n : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (h : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m + n ∣ m.totient * n.totient) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p*n ∧ m + p*n ∣ m.totient * (p*n).totient := by
  obtain ⟨m, hpos, hle, hm⟩ := h
  exact ⟨p*m, Nat.mul_pos hp.pos hpos, Nat.mul_le_mul_left _ hle, lift_solution hp hn hm⟩

lemma existence_from_squarefree
    (hbase : ∀ n : ℕ, 6 < n → Squarefree n →
      ∃ m : ℕ, 0 < m ∧ m+n ∣ m.totient*n.totient) :
    ∀ n : ℕ, 6 < n → ∃ m : ℕ, 0 < m ∧ m+n ∣ m.totient*n.totient := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsq : Squarefree n
    · exact hbase n hn hsq
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p,hp,k,hk⟩ := hsq
    let s := p*k
    have he : n = p*s := by simpa only [s,mul_assoc] using hk
    have hs : 0 < s := by
      by_contra! h
      have hz : s = 0 := by omega
      simp [hz] at he
      omega
    have hd : p ∣ s := dvd_mul_right _ _
    by_cases hs' : 6 < s
    · have hlt : s < n := by rw [he]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hs
      rw [he]
      exact lift_existence hp hd (ih s hlt hs')
    have hp' := Nat.le_of_dvd hs hd
    have cases_small : ∀ a b : Fin 7, a.val.Prime → a.val ∣ b.val → 6 < a.val*b.val →
        a.val*b.val ∈ ([8,9,12,18,25] : List ℕ) := by decide
    have small := cases_small ⟨p,by omega⟩ ⟨s,by omega⟩ hp hd (he ▸ hn)
    change p*s ∈ ([8,9,12,18,25] : List ℕ) at small
    rw [← he] at small
    simp only [List.mem_cons, List.not_mem_nil, or_false] at small
    rcases small with rfl | rfl | rfl | rfl | rfl
    · exact ⟨8, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨20, by decide⟩
    · exact ⟨18, by decide⟩
    · exact ⟨15, by decide⟩

open UniqueFactorizationMonoid

lemma propagate_from_seed {B : ℕ → Prop}
    (step : ∀ p n : ℕ, p.Prime → p ∣ n → B n → B (p*n))
    {n a d : ℕ} (hn : 0 < n) (hda : d ∣ a) (han : a ∣ n)
    (hs : n.primeFactors ⊆ d.primeFactors) (ha : B a) : B n := by
  obtain ⟨k,hk⟩ := han
  have hkpos : k ≠ 0 := by rintro rfl; simp at hk; omega
  have support : ∀ q : ℕ, q.Prime → q ∣ k → q ∣ a := by
    intro q hq hqk
    have hqn : q ∣ n := hk ▸ dvd_mul_of_dvd_right hqk a
    exact (Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.ne'⟩))).trans hda
  have lift_k (u : ℕ) (hu : u ≠ 0) (hsu : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ a) : B (u*a) := by
    induction u using induction_on_primes with
    | zero => contradiction
    | one => simpa using ha
    | prime_mul p b hp ih =>
      rw [mul_assoc]
      apply step _ _ hp (dvd_mul_of_dvd_right (hsu p hp (dvd_mul_right _ _)) _)
      exact ih (fun h => hu (by simp [h])) (fun q hq hqb => hsu q hq (dvd_mul_of_dvd_right hqb p))
  simpa only [hk,mul_comm k a] using lift_k k hkpos support

lemma finite_from_prime_axes {B : ℕ → Prop}
    (step : ∀ p n : ℕ, p.Prime → p ∣ n → B n → B (p*n))
    (finiteSq : {d : ℕ | 6 < d ∧ Squarefree d ∧ ¬ B d}.Finite)
    (axes : ∀ d : ℕ, 2 ≤ d → Squarefree d → ¬ B d →
      ∀ p : ℕ, p.Prime → p ∣ d → ∃ e : ℕ, B (d * p ^ e)) :
    {n : ℕ | 6 < n ∧ ¬ B n}.Finite := by
  classical
  let bases := {d : ℕ | 2 ≤ d ∧ Squarefree d ∧ ¬ B d}
  have hbases : bases.Finite := by
    apply ((Set.finite_Iic (6 : ℕ)).union finiteSq).subset
    intro d hd
    by_cases h : d ≤ 6
    · exact Or.inl h
    · exact Or.inr ⟨by omega,hd.2⟩
  let fiber (d : ℕ) := {n : ℕ | 6 < n ∧ radical n = d ∧ ¬ B n}
  have fibers (d : ℕ) (hd : d ∈ bases) : (fiber d).Finite := by
    have seed (p : ℕ) (hp : p ∈ d.primeFactors) : ∃ e : ℕ, B (d*p^e) :=
      axes d hd.1 hd.2.1 hd.2.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    let e (p : ℕ) : ℕ := if hp : p ∈ d.primeFactors then (seed p hp).choose else 0
    have good (p : ℕ) (hp : p ∈ d.primeFactors) : B (d*p^(e p)) := by
      simpa only [e,dif_pos hp] using (seed p hp).choose_spec
    apply (Set.finite_Iic (d * ∏ p ∈ d.primeFactors, p^(e p))).subset
    rintro n ⟨hn,hrad,hbad⟩
    have npos : 0 < n := by omega
    have hpr : d.primeFactors = n.primeFactors := hrad ▸ Nat.primeFactors_radical n
    have hdn : d ∣ n := hrad ▸ radical_dvd_self
    obtain ⟨a,heq⟩ := hdn
    have ha : a ≠ 0 := by rintro rfl; simp at heq; omega
    have hsub : a.primeFactors ⊆ d.primeFactors := by
      rw [hpr]
      exact Nat.primeFactors_mono (heq ▸ dvd_mul_left a d) npos.ne'
    have exponent (p : ℕ) (hp : p ∈ a.primeFactors) : a.factorization p ≤ e p := by
      by_contra! h
      have hdiv := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization ha).mpr h.le
      apply hbad
      apply propagate_from_seed step npos (dvd_mul_right d _) (heq ▸ Nat.mul_dvd_mul_left d hdiv) hpr.symm.subset
      exact good p (hsub hp)
    have abound : a ≤ ∏ p ∈ d.primeFactors, p^(e p) := by
      calc
        a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := Nat.prod_primeFactors_pow_factorization ha
        _ ≤ ∏ p ∈ a.primeFactors, p ^ (e p) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
          Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp) (exponent p hp))
        _ ≤ ∏ p ∈ d.primeFactors, p ^ (e p) := Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
          Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hp)
    exact heq ▸ Nat.mul_le_mul_left d abound
  apply (hbases.biUnion fibers).subset
  rintro n ⟨hn,hbad⟩
  let d := radical n
  have hs : d.primeFactors = n.primeFactors := Nat.primeFactors_radical n
  have hd : d ∈ bases := by
    refine ⟨Nat.two_le_radical_iff.mpr (by omega),squarefree_radical,?_⟩
    intro h
    exact hbad (propagate_from_seed step (by omega) (dvd_refl d) radical_dvd_self hs.symm.subset h)
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, hn,rfl,hbad⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_totient_witness (n : ℕ) (hn : 6 < n) (hb : n ≤ 290) :
    ∃ m : ℕ, 0 < m ∧ (n ∉ ([10, 12, 22, 26, 42, 78, 166, 266, 290] : List ℕ) → m ≤ n) ∧
      m + n ∣ Nat.totient m * Nat.totient n := by
  let data : List ℕ :=
    [0, 0, 0, 0, 0, 0, 0, 5, 8, 3, 14, 9, 20, 11, 10, 9, 16, 7, 18, 5, 12, 3,
     38, 21, 8, 15, 58, 9, 20, 11, 18, 14, 32, 7, 14, 13, 12, 35, 22, 9, 24, 7, 46, 13,
     31, 3, 42, 45, 16, 11, 30, 13, 44, 19, 27, 25, 40, 15, 26, 28, 36, 35, 28, 9, 64, 7,
     54, 21, 28, 19, 26, 13, 24, 35, 61, 5, 20, 13, 82, 17, 48, 27, 38, 81, 12, 43, 46, 25,
     40, 31, 54, 5, 84, 27, 90, 13, 32, 71, 28, 21, 60, 19, 26, 33, 24, 39, 102, 52, 36, 11,
     50, 17, 16, 15, 30, 61, 44, 27, 56, 41, 8, 55, 83, 37, 56, 35, 90, 17, 128, 11, 14, 89,
     28, 83, 31, 9, 56, 33, 82, 29, 52, 43, 26, 17, 48, 79, 43, 21, 122, 73, 10, 69, 40, 23,
     26, 5, 36, 51, 76, 49, 96, 15, 81, 53, 28, 155, 244, 165, 24, 39, 150, 45, 52, 59, 50, 17,
     80, 55, 62, 177, 12, 29, 94, 47, 168, 31, 129, 133, 19, 27, 26, 37, 64, 63, 142, 29, 44, 67,
     42, 41, 120, 63, 98, 21, 52, 35, 106, 33, 48, 7, 78, 69, 76, 67, 104, 25, 72, 98, 46, 69,
     100, 35, 66, 65, 32, 15, 222, 112, 60, 47, 122, 9, 88, 79, 198, 87, 112, 75, 82, 41, 16, 23,
     33, 81, 140, 7, 74, 41, 72, 79, 150, 29, 36, 22, 34, 129, 256, 127, 22, 11, 28, 75, 178, 130,
     56, 55, 301, 85, 62, 66, 54, 17, 112, 15, 66, 45, 76, 91, 90, 71, 104, 39, 270, 77, 52, 3,
     34, 33, 96, 95, 350]
  have h : ∀ i : Fin 291, 6 < i.val →
      let m := data[i.val]?.getD 0
      0 < m ∧ (i.val ∉ ([10, 12, 22, 26, 42, 78, 166, 266, 290] : List ℕ) → m ≤ i.val) ∧
      m + i.val ∣ Nat.totient m * Nat.totient i.val := by
    decide
  exact ⟨_, h ⟨n, by omega⟩ hn⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma child_totient_witness {n p : ℕ} (hn : n ∈ ([10, 12, 22, 26, 42, 78, 166, 266, 290] : List ℕ))
    (hp : Nat.Prime p) (hd : p ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p * n ∧ m + p * n ∣ Nat.totient m * Nat.totient (p * n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hp' := (Nat.mem_primeFactorsList hn0).mpr ⟨hp, hd⟩
  let cert : List (ℕ × ℕ) :=
    [(20, 12), (24, 8), (36, 12), (44, 31), (50, 30), (52, 44),
     (84, 12), (126, 90), (156, 36), (234, 198), (242, 33), (294, 42),
     (332, 37), (338, 78), (532, 332), (580, 316), (1014, 234), (1450, 150),
     (1862, 406), (5054, 130), (8410, 2958), (13778, 13446)]
  have check : ∀ z ∈ cert, 0 < z.2 ∧ z.2 ≤ z.1 ∧
      z.2 + z.1 ∣ Nat.totient z.2 * Nat.totient z.1 := by
    simp only [cert, List.forall_mem_cons,
      Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors, Nat.primeFactorsList_ofNat]
    repeat' apply And.intro
    all_goals decide
  have candidates : p * n ∈ cert.map Prod.fst := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;> decide
  obtain ⟨⟨a,b⟩, hab, heq⟩ := List.mem_map.mp candidates
  change a = p * n at heq
  exact ⟨b, heq ▸ check (a,b) hab⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a248007.main := by
  classical
  intro hex hfin haxis
  let B (n : ℕ) := ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m + n ∣ m.totient * n.totient
  let noDivisor (n : ℕ) := ∀ t : ℕ, t ∣ (n.gcd n.totient).totient → n < t * n.totient → 2 * n < t * n.totient
  have hard (n : ℕ) (h : ¬ B n) : 2 * n.totient ≤ n + 2 ∧ noDivisor n := by
    constructor
    · by_contra! hi
      exact h (doubleTotientWitness n hi)
    · intro t ht hlo
      by_contra! hhi
      exact h (commonDivisorWitness (Nat.gcd_dvd_left n n.totient) (Nat.gcd_dvd_right n n.totient) ht hlo hhi)
  have existAll := existence_from_squarefree (by
    intro n hn hsf
    by_cases hs : n ≤ 290
    · obtain ⟨m, hm, _, hdiv⟩ := small_totient_witness n hn hs
      exact ⟨m, hm, hdiv⟩
    by_cases hb : B n
    · obtain ⟨m, hm, _, hdiv⟩ := hb
      exact ⟨m, hm, hdiv⟩
    exact hex n (by omega) hsf (hard n hb).1 (hard n hb).2)
  refine ⟨existAll, ?_⟩
  obtain ⟨N, hN⟩ := hfin
  have roots : {n : ℕ | 6 < n ∧ Squarefree n ∧ ¬ B n}.Finite := by
    refine (Set.finite_Iic N).subset ?_
    intro n hn
    change n ≤ N
    by_contra! hgt
    exact hn.2.2 (hN n hgt hn.2.1 (hard n hn.2.2).1 (hard n hn.2.2).2)
  have seed (d p : ℕ) (hd : 0 < d) (hf : Squarefree d) (hp : p.Prime) (hdp : p ∣ d) : ∃ e : ℕ, B (d * p ^ e) := by
    by_cases hdB : B d
    · exact ⟨0, by simpa using hdB⟩
    by_cases dense : ∀ k : ℕ, 0 < k → k < p → k ∣ p * (p - 1) → ∃ c : ℕ, c ∣ p * (p - 1) ∧ k < c ∧ c ≤ 2 * k
    · exact densePrimeFiberWitness hp hd (denseDivisorsOfAdjacent dense)
    push_neg at dense
    by_cases hd6 : d ≤ 6
    · have hpd := Nat.le_of_dvd hd hdp
      obtain ⟨k, hk, hkp, _, gap⟩ := dense
      have small : ∀ i j : Fin 7, i.val.Prime → 0 < j.val → j.val < i.val →
          ∃ c : Fin 13, c.val ∣ i.val * (i.val - 1) ∧ j.val < c.val ∧ c.val ≤ 2 * j.val := by decide
      obtain ⟨c, hc, hkc, hle⟩ := small ⟨p, by omega⟩ ⟨k, by omega⟩ hp hk hkp
      exact (not_lt_of_ge hle (gap c.val hc hkc)).elim
    by_cases hd290 : d ≤ 290
    · obtain ⟨m, hm, hle, hdiv⟩ := small_totient_witness d (by omega) hd290
      by_cases he : d ∈ ([10,12,22,26,42,78,166,266,290] : List ℕ)
      · refine ⟨1, ?_⟩
        simpa only [pow_one, Nat.mul_comm d p] using child_totient_witness he hp hdp
      exact (hdB ⟨m, hm, hle he, hdiv⟩).elim
    exact haxis d p (by omega) hf hp hdp dense (fun m hm hle hc => hdB ⟨m,hm,hle,hc⟩)
  have hbad : {n : ℕ | 6 < n ∧ ¬ B n}.Finite :=
    finite_from_prime_axes (B := B) (fun p n hp hd h => lift_bounded hp hd h) roots
      (fun d hd hf _ p hp hdp => seed d p (by omega) hf hp hdp)
  exact hbad.subset (by rintro n ⟨hn, h⟩; exact ⟨hn, fun ⟨m, hm, hle, hdiv⟩ => h m hm hle hdiv⟩)

end OMA.R_oeis_a248007_R1
