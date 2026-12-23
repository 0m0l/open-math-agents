import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# Periodicity of projected populations

The projected population at x counts members s with p*s=x.
Its Fourier coefficient at y is the character sum of S at p*y,
which vanishes unless q divides y. Thus the population and each
lag product have period N/q. The sum of the lag-p products counts
each of the p unit differences above the lag exactly once,
contradicting divisibility by q.

Joint work with Codex d6d80914.
-/

namespace Period
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private lemma differences {R : Type} [AddCommMonoid R] (f : ZMod N → R) :
    ∑ s ∈ S, ∑ t ∈ S, f (s-t) = ∑ y : ZMod N, nu S y • f y := by
  rw [← sum_product']
  rw [← sum_fiberwise (S ×ˢ S) (fun u => u.1-u.2)]
  refine sum_congr rfl fun y _ => ?_
  have h : (∑ u ∈ S ×ˢ S with u.1-u.2=y, f (u.1-u.2)) =
      ∑ u ∈ S ×ˢ S with u.1-u.2=y, f y := by
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2]
  rw [h,sum_const]
  unfold nu
  congr 2
  ext u
  simp [eq_comm]

private def pop (S : Finset (ZMod N)) (a x : ZMod N) : ℕ :=
  ∑ s ∈ S, if a*s=x then 1 else 0

private lemma corr (a b : ZMod N) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a*(s-t)=b then (1:ℕ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a*t=a*s-b ↔ a*(s-t)=b := by
    rw [mul_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma expand (S : Finset (ZMod N)) (p : ℕ) (x : ZMod N) :
    (N : ℂ) * (pop S (p:ZMod N) x : ℂ) =
    ∑ y : ZMod N, (∑ s ∈ S, chi N ((p:ZMod N)*y) s) * star (chi N y x) := by
  unfold pop
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,sum_mul]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun s _ => ?_
  have e (y : ZMod N) : chi N ((p:ZMod N)*y) s = chi N y ((p:ZMod N)*s) := by
    rw [← nsmul_eq_mul,← nsmul_eq_mul,chi_nsmul_left,chi_nsmul_right]
  simp_rw [e,← chi_sub_right]
  simp only [sum_chi_eq,sub_eq_zero]
  split <;> simp

private lemma period {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (dp : p ∣ N) (sz : N=q*m) (hd : IsFormallyDual S T)
    (zero : ∀ y : ZMod N, p ∣ y.val → ¬ q ∣ y.val → nu T y = 0)
    (x : ZMod N) : pop S (p:ZMod N) (x+m) = pop S (p:ZMod N) x := by
  have dq : q ∣ N := ⟨m,sz⟩
  suffices H : (N : ℂ) * (pop S (p:ZMod N) (x+m) : ℂ) =
      (N : ℂ) * (pop S (p:ZMod N) x : ℂ) by
    exact_mod_cast mul_left_cancel₀ (show (N:ℂ) ≠ 0 by exact_mod_cast NeZero.ne N) H
  rw [expand,expand]
  refine sum_congr rfl fun y _ => ?_
  by_cases d : q ∣ y.val
  · have h : (m:ZMod N)*y=0 := by
      obtain ⟨k,hk⟩ := d
      rw [← ZMod.natCast_zmod_val y,hk,← Nat.cast_mul,← mul_assoc,mul_comm m,← sz,
        Nat.cast_mul,ZMod.natCast_self,zero_mul]
    have w : chi N y m = 1 := by
      rw [chi_eq_exp_of_intCast y m 0 (by rw [Int.cast_zero,h])]
      simp
    rw [chi_add_right,w,mul_one]
  let z := (p:ZMod N)*y
  have pd : p ∣ z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast (ZMod.castHom dp (ZMod p)),ZMod.natCast_zmod_val]
    unfold z
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  have qd : ¬ q ∣ z.val := by
    intro h
    apply d
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [← map_natCast (ZMod.castHom dq (ZMod q)),ZMod.natCast_zmod_val] at H
    unfold z at H
    rw [← ZMod.natCast_zmod_val y,← Nat.cast_mul,map_natCast] at H
    exact (hq.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ _).mp H)).resolve_left
      (fun h => ne.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have e := hd.2.2 z
  rw [zero z pd qd,Nat.cast_zero,mul_zero] at e
  have nn : (T.card : ℝ) ≠ 0 := by exact_mod_cast hd.2.1.card_pos.ne'
  have zz : ∑ s ∈ S, chi N ((p:ZMod N)*y) s = 0 := by
    simpa [z] using (mul_eq_zero.mp e).resolve_left nn
  rw [zz,zero_mul,zero_mul]

private lemma sum_cast (f : ZMod N → ℕ) :
    (∑ x, f x) = ∑ i ∈ range N, f i := by
  symm
  refine sum_bij' (fun i _ => (i : ZMod N)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro x _
    exact mem_range.mpr x.val_lt
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro i _
    rfl

private lemma total {m q : ℕ} (size : N=q*m) (f : ZMod N → ℕ)
    (per : ∀ x, f (x+m) = f x) : q ∣ ∑ x, f x := by
  have E (k : ℕ) : ∑ i ∈ range (k*m), f i = k*∑ i ∈ range m, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,add_comm (k*m),sum_range_add,Nat.succ_mul]
      simp only [Nat.cast_add,add_comm (m:ZMod N),per,ih]
      exact add_comm _ _
  rw [sum_cast]
  conv => rhs; arg 1; arg 1; rw [size]
  exact ⟨_,E q⟩

private lemma kernel {p M : ℕ} (hp : 0 < p) (sz : N=p*M) :
    (univ.filter fun y : ZMod N => (p:ZMod N)*y=0).card=p := by
  have mp : 0<M := Nat.pos_of_ne_zero fun e => NeZero.ne N (by rw [sz,e,mul_zero])
  have E (i : ℕ) (hi : i ∈ range p) : i*M<N :=
    sz.symm ▸ Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) mp
  conv => rhs; rw [← card_range p]
  symm
  refine card_bij (fun i _ => ((i*M:ℕ) : ZMod N)) ?_ ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← Nat.cast_mul,mul_left_comm,← sz,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  · intro i hi j hj eq
    have h := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (E i hi),ZMod.val_natCast_of_lt (E j hj)] at h
    exact Nat.eq_of_mul_eq_mul_right mp h
  · intro y hy
    have h := (mem_filter.mp hy).2
    rw [← ZMod.natCast_zmod_val y,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
    have div : p*M ∣ p*y.val := (congrArg (fun t => t ∣ p*y.val) sz).mp h
    obtain ⟨i,hi⟩ := Nat.dvd_of_mul_dvd_mul_left hp div
    refine ⟨i,mem_range.mpr ?_,?_⟩
    · apply lt_of_mul_lt_mul_left _ (Nat.zero_le M)
      rw [← hi,mul_comm M,← sz]
      exact y.val_lt
    · rw [mul_comm,← hi,ZMod.natCast_zmod_val]

private lemma mass {p M : ℕ} (hp : 0 < p) (sz : N=p*M)
    (one : ∀ y : ZMod N, p*y=(p:ZMod N) → nu S y=1) :
    (∑ x : ZMod N, pop S (p:ZMod N) x * pop S (p:ZMod N) (x-p)) = p := by
  rw [corr,differences (S:=S) (fun y => if (p:ZMod N)*y=p then (1:ℕ) else 0)]
  calc
    _ = ∑ y : ZMod N, if (p:ZMod N)*y=p then (1:ℕ) else 0 := by
      refine sum_congr rfl fun y _ => ?_
      by_cases h : (p:ZMod N)*y=p
      · simp [one y h,h]
      · simp [h]
    _ = ∑ y : ZMod N, if (p:ZMod N)*y=0 then (1:ℕ) else 0 := by
      symm
      simpa [mul_add] using Equiv.sum_comp (Equiv.addRight (1:ZMod N))
        (fun y => if (p:ZMod N)*y=p then (1:ℕ) else 0)
    _ = p := by rw [← card_filter,kernel hp sz]

theorem solve : ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < q →
    N=p^2*q^(r+1) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1 = 1 →
    (∀ y : ZMod N, p ∣ y.val → ¬ q ∣ y.val → nu T y = 0) → False := by
  intro N p q r _ hp hq ne _ sz S T hd orbit one zero
  let M := p*q^(r+1)
  let m := p^2*q^r
  have pm : N=p*M := by unfold M; rw [sz,sq,mul_assoc]
  have qm : N=q*m := by unfold m; rw [sz,pow_succ]; ring
  have dp : p ∣ N := ⟨M,pm⟩
  have per := period hp hq ne dp qm hd zero
  have div := total qm (fun x => pop S (p:ZMod N) x * pop S (p:ZMod N) (x-p))
    (fun x => by rw [per,add_sub_right_comm,per])
  apply ne.symm
  apply (Nat.prime_dvd_prime_iff_eq hq hp).mp
  refine (mass (S:=S) hp.pos pm ?_) ▸ div
  intro y h
  have ker : (p:ZMod N)*(y-1)=0 := by rw [mul_sub,mul_one,h,sub_self]
  rw [← ZMod.natCast_zmod_val (y-1),← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at ker
  have km : p*M ∣ p*(y-1).val := (congrArg (fun t => t ∣ p*(y-1).val) pm).mp ker
  have k := Nat.dvd_of_mul_dvd_mul_left hp.pos km
  have cop {u : ℕ} (hu : u.Prime) (d : u∣M) : y.val.Coprime u := by
    apply Nat.Coprime.symm
    apply hu.coprime_iff_not_dvd.mpr
    intro yy
    let f := ZMod.castHom (d.trans (show M∣N from ⟨p,pm.trans (mul_comm p M)⟩)) (ZMod u)
    have a : f y=0 := by
      rw [← ZMod.natCast_zmod_val y,map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr yy
    have b : f (y-1)=0 := by
      rw [← ZMod.natCast_zmod_val (y-1),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (d.trans k)
    rw [map_sub,map_one,a,zero_sub,neg_eq_zero] at b
    exact hu.ne_one (ZMod.one_eq_zero_iff.mp b)
  have c : y.val.Coprime N := (congrArg (Nat.Coprime y.val) sz).mpr
    (Nat.coprime_mul_iff_right.mpr ⟨(cop hp (dvd_mul_right _ _)).pow_right _,
      (cop hq (by unfold M; rw [pow_succ,← mul_assoc]; exact dvd_mul_left _ _)).pow_right _⟩)
  have unit : IsUnit y := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr c
  rw [← orbit unit.unit 1,mul_one,unit.unit_spec] at one
  exact one

end Period

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := Period.solve
