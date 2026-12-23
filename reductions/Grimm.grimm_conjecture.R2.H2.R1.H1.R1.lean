import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1
import Mathlib

/- Three-row critical sets. If the lcm witness lies between the other
rows, AM-GM forces k² > 4n. For an endpoint witness we prove k² ≥ 2n.
Indeed, above k²/2 the witness would be the product of two coprime
offsets d < e. The pair d,e+1 (or d-1,e) must then consist of powers
of a single prime, yet the larger is less than twice the smaller.
The remaining questions use only three ordinary integers and their
prime support. In the intermediate range the multiplier is at most 3. -/
namespace OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1

private lemma twice {x y : ℕ} (_hx : 0 < x) (hxy : x < y) (hd : x ∣ y) :
    2*x ≤ y := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hxy
  simpa [mul_comm] using Nat.mul_le_mul_left x hk

private lemma spacing {P : Finset ℕ} (hP : P.card = 2) {x y p : ℕ}
    (hx : 0 < x) (hxy : x < y) (hp : p ∈ P) (hpx : ¬p ∣ x) (hpy : ¬p ∣ y)
    (xs : x.primeFactors ⊆ P) (ys : y.primeFactors ⊆ P) : 2*x ≤ y := by
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp
    (show (P.erase p).card = 1 by rw [Finset.card_erase_of_mem hp,hP])
  have aux (z : ℕ) (hz : 0 < z) (pz : ¬p ∣ z) (zs : z.primeFactors ⊆ P) :
      z = q ^ z.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hz.ne'
    intro t ht hd
    have ne : t ≠ p := by rintro rfl; exact pz hd
    have mem := Finset.mem_erase.mpr
      ⟨ne, zs (Nat.mem_primeFactors.mpr ⟨ht,hd,hz.ne'⟩)⟩
    rw [hq] at mem
    exact Finset.mem_singleton.mp mem
  have xx := aux x hx hpx xs
  have yy := aux y (by omega) hpy ys
  apply twice hx hxy
  conv_lhs => rw [xx]
  conv_rhs => rw [yy]
  rcases le_total x.primeFactorsList.length y.primeFactorsList.length with le|le
  · exact pow_dvd_pow q le
  · have dv := pow_dvd_pow q le
    rw [← xx,← yy] at dv
    exact (not_lt_of_ge (Nat.le_of_dvd hx dv) hxy).elim

private lemma endpoint {n k m d e : ℕ} {P : Finset ℕ} (hp : P.card = 2)
    (hn : 8 ≤ n) (nm : n ≤ m) (dm : d < e) (hd : 0 < d) (ek : e < k)
    (dv : m ∣ Nat.lcm d e) (pm : m.primeFactors ⊆ P)
    (side : ((m+d).primeFactors ⊆ P ∧ (m+e).primeFactors ⊆ P) ∨
      (e < m ∧ (m-d).primeFactors ⊆ P ∧ (m-e).primeFactors ⊆ P)) :
    2*n ≤ k^2 := by
  by_contra! bad
  have he : 0 < e := by omega
  have mp : 0 < m := by omega
  have prod : d*e < k^2 := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) ek
  have ml : m ∣ d*e := dv.trans (by rw [← Nat.gcd_mul_lcm]; exact dvd_mul_left _ _)
  have eq : m = d*e := by
    have le := Nat.le_of_dvd (Nat.mul_pos hd he) ml
    by_contra ne
    have := twice mp (by omega : m < d*e) ml
    omega
  have cop : Nat.Coprime d e := by
    have lm : Nat.lcm d e = m := by
      apply Nat.dvd_antisymm _ dv
      rw [eq,← Nat.gcd_mul_lcm]
      exact dvd_mul_left _ _
    have gg := Nat.gcd_mul_lcm d e
    rw [lm,← eq] at gg
    exact Nat.eq_of_mul_eq_mul_right mp (gg.trans (one_mul m).symm)
  have big : k < 2*d := by
    by_contra! b
    have h := Nat.mul_le_mul b ek.le
    nlinarith
  have d2 : 1 < d := by omega
  have pd : d.primeFactors ⊆ P := (Nat.primeFactors_mono
    (show d ∣ m by rw [eq]; exact dvd_mul_right _ _) mp.ne').trans pm
  have pe : e.primeFactors ⊆ P := (Nat.primeFactors_mono
    (show e ∣ m by rw [eq]; exact dvd_mul_left _ _) mp.ne').trans pm
  rcases side with ⟨plus,_⟩ | ⟨em,_,minus⟩
  · obtain ⟨p,pr,pdiv⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
    have pP := pe (Nat.mem_primeFactors.mpr ⟨pr,pdiv,he.ne'⟩)
    have np : ¬p ∣ d := fun z => pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd z pdiv)
    have ne : ¬p ∣ e+1 := fun z => pr.not_dvd_one ((Nat.dvd_add_right pdiv).mp z)
    have pu : (e+1).primeFactors ⊆ P := (Nat.primeFactors_mono
      (show e+1 ∣ m+d by rw [eq,← Nat.mul_succ]; exact dvd_mul_left _ _)
      (by omega : m+d ≠ 0)).trans plus
    have := spacing hp hd (by omega) pP np ne pd pu
    omega
  · obtain ⟨p,pr,pdiv⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have pP := pd (Nat.mem_primeFactors.mpr ⟨pr,pdiv,hd.ne'⟩)
    have np : ¬p ∣ e := fun z => pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pdiv z)
    have nd : ¬p ∣ d-1 := by
      intro z
      have hh : p ∣ (d-1)+1 := by rwa [Nat.sub_add_cancel hd]
      exact pr.not_dvd_one ((Nat.dvd_add_right z).mp hh)
    have pu : (d-1).primeFactors ⊆ P := (Nat.primeFactors_mono
      (show d-1 ∣ m-e by rw [eq,← Nat.sub_one_mul]; exact dvd_mul_right _ _)
      (by omega : m-e ≠ 0)).trans minus
    have hh := spacing hp (by omega) (by omega) pP nd np pu pe
    have hj : 2*d ≤ k+1 := by omega
    have hm := Nat.mul_le_mul hj (show e ≤ k-1 by omega)
    have hk : k-1+1 = k := by omega
    nlinarith

def H1 : Prop :=
  ∀ n k : ℕ, 8 ≤ n → 4*n ≤ k^2 →
    (∀ i : Fin k, (n + i.val).Composite) →
    ∀ T : Finset (Fin k), T.card = 3 →
      (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

def H2 : Prop :=
  ∀ n k m d e : ℕ, 8 ≤ n → 2*n ≤ k^2 → k^2 < 4*n →
    (∀ i : Fin k, (n + i.val).Composite) →
    n ≤ m → m < n+k → 0 < d → d < e → e < k →
    (d*e = m ∨ d*e = 2*m ∨ d*e = 3*m) →
    ∀ P : Finset ℕ, P.card = 2 → m.primeFactors ⊆ P →
      ¬ ((m+e < n+k ∧ (m+d).primeFactors ⊆ P ∧ (m+e).primeFactors ⊆ P) ∨
        (n+e ≤ m ∧ (m-d).primeFactors ⊆ P ∧ (m-e).primeFactors ⊆ P))

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 n k T hn hk comp card _ _ wit hp
  by_cases wide : 4*n ≤ k^2
  · exact h1 n k hn wide comp T card hp
  let P := T.biUnion (fun i => (n + i.val).primeFactors)
  have mem {i : Fin k} (hi : i ∈ T) : (n+i.val).primeFactors ⊆ P :=
    fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩
  obtain ⟨i,hi,dl,_⟩ := wit
  obtain ⟨j,l,jl,pair⟩ := Finset.card_eq_two.mp
    (show (T.erase i).card = 2 by rw [Finset.card_erase_of_mem hi,card])
  have hj : j ∈ T.erase i := by simp [pair]
  have hl : l ∈ T.erase i := by simp [pair]
  have ji : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have li : l.val ≠ i.val := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
  have jnl : j.val ≠ l.val := fun h => jl (Fin.ext h)
  rw [pair,Finset.lcm_insert,Finset.lcm_singleton,normalize_eq,
    lcm_eq_nat_lcm] at dl
  let a := Nat.dist i.val j.val
  let b := Nat.dist i.val l.val
  have abp : 0 < a ∧ 0 < b ∧ a < k ∧ b < k := by dsimp [a,b,Nat.dist]; omega
  have dvd : n+i.val ∣ a*b := dl.trans (by
    change Nat.lcm a b ∣ a*b
    rw [← Nat.gcd_mul_lcm]
    exact dvd_mul_left _ _)
  have le := Nat.le_of_dvd (by exact Nat.mul_pos abp.1 abp.2.1) dvd
  have big : k < a+b := by
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2, two_mul_le_add_sq a b, le, wide, Nat.zero_le i.val]
  have far : (i.val < j.val ∧ i.val < l.val) ∨ (j.val < i.val ∧ l.val < i.val) := by
    dsimp [a,b,Nat.dist] at big
    omega
  have neq : a ≠ b := by dsimp [a,b,Nat.dist]; omega
  have localStep (d e : ℕ) (hd : 0 < d) (de : d < e) (ek : e < k)
      (ld : n+i.val ∣ Nat.lcm d e)
      (side : (n+i.val+e < n+k ∧ (n+i.val+d).primeFactors ⊆ P ∧ (n+i.val+e).primeFactors ⊆ P) ∨
        (n+e ≤ n+i.val ∧ (n+i.val-d).primeFactors ⊆ P ∧ (n+i.val-e).primeFactors ⊆ P)) : False := by
    have endpt := endpoint hp hn (Nat.le_add_right n i.val) de hd ek ld (mem hi)
      (by rcases side with h|h; exact Or.inl h.2; exact Or.inr ⟨by omega,h.2⟩)
    refine h2 n k (n+i.val) d e hn endpt (by omega) comp (by omega) (by omega) hd de ek ?_ P hp (mem hi) side
    have ds : n+i.val ∣ d*e := ld.trans (by rw [← Nat.gcd_mul_lcm]; exact dvd_mul_left _ _)
    obtain ⟨r,hr⟩ := ds
    have h4 : r < 4 := by
      by_contra! h
      have hmul := Nat.mul_le_mul (Nat.le_add_right n i.val) h
      have hsmall : d*e < k^2 := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) ek
      rw [← hr] at hmul
      omega
    have hpos : 0 < d*e := Nat.mul_pos hd (by omega)
    interval_cases r <;> norm_num at hr <;> omega
  have mj := mem (Finset.mem_erase.mp hj).2
  have ml := mem (Finset.mem_erase.mp hl).2
  rcases lt_or_gt_of_ne neq with lt | lt
  · apply localStep a b abp.1 lt abp.2.2.2 dl
    dsimp [a,b,Nat.dist]
    rcases far with h|h
    · left; rw [show n+i.val+(i.val-j.val+(j.val-i.val)) = n+j.val by omega,
                  show n+i.val+(i.val-l.val+(l.val-i.val)) = n+l.val by omega]
      exact ⟨by omega,mj,ml⟩
    · right; rw [show n+i.val-(i.val-j.val+(j.val-i.val)) = n+j.val by omega,
                   show n+i.val-(i.val-l.val+(l.val-i.val)) = n+l.val by omega]
      exact ⟨by omega,mj,ml⟩
  · apply localStep b a abp.2.1 lt abp.2.2.1 (by rw [Nat.lcm_comm]; exact dl)
    dsimp [a,b,Nat.dist]
    rcases far with h|h
    · left; rw [show n+i.val+(i.val-l.val+(l.val-i.val)) = n+l.val by omega,
                  show n+i.val+(i.val-j.val+(j.val-i.val)) = n+j.val by omega]
      exact ⟨by omega,ml,mj⟩
    · right; rw [show n+i.val-(i.val-l.val+(l.val-i.val)) = n+l.val by omega,
                   show n+i.val-(i.val-j.val+(j.val-i.val)) = n+j.val by omega]
      exact ⟨by omega,ml,mj⟩

end OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1
