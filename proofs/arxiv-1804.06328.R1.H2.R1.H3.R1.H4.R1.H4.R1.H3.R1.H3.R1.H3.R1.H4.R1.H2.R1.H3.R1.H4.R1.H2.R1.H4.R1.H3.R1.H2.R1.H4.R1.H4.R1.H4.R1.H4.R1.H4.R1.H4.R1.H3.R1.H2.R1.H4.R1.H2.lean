import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Two transverse parity classes and their ordered differences

A difference changing just one odd prime coordinate exists for
each such coordinate. The two witnesses lie in opposite parity
classes and force each class into one fiber. Count the two
orientations of every projected unit difference separately.
-/

namespace PowerSingle
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)


private lemma total (d : M ∣ N) {l : ℕ} (sq : N=M*l) (power : N∣M^2) (un : ∀ u : (ZMod N)ˣ, nu S u=1) :
    freq (ZMod.castHom d (ZMod M)) S 1=l := by
  let f := ZMod.castHom d (ZMod M)
  let A := univ.filter fun y => f y=1
  have size : A.card=l := blocks d l sq 1
  let P := (S ×ˢ S).filter fun z => f (z.1-z.2)=1
  change P.card=l
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=A) (f:=fun z => z.1-z.2)
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)]
  have sum : ∑ _y ∈ A, (1:ℕ) = l := by rw [sum_const,size,smul_eq_mul,mul_one]
  rw [← sum]
  refine sum_congr rfl fun y hy => ?_
  have one : f y=1 := (mem_filter.mp hy).2
  have unit : IsUnit y := by
    have eq : (y.val:ZMod M)=1 := by rw [← map_natCast f,ZMod.natCast_zmod_val,one]
    have cp := (ZMod.isUnit_iff_coprime y.val M).mp (by rw [eq]; exact isUnit_one)
    rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime]
    exact (cp.pow_right 2).of_dvd_right power
  rw [← un unit.unit,unit.unit_spec]
  unfold nu P
  congr 1
  ext z
  simp only [mem_filter]
  grind

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod M) (x : ZMod M) : ℕ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod M) (b : ZMod M) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℕ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N/M*t.val:ℕ):ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val:ZMod M)=f y := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  have z : ((↑(y.val*t.val:ℕ):ℤ):ZMod M) = f y*t := by
    rw [Int.cast_natCast,Nat.cast_mul,link,ZMod.natCast_zmod_val]
  let L : ℕ := N/M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val*(L*t.val)):ℤ)) (by simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,L]),chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N:ℂ)=↑(N/M:ℕ)*(M:ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N/M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N/M:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp


omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (x : ZMod M) :
    (M:ℂ)*pop S f x =
      ∑ j : ZMod M, (∑ u ∈ S, chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul,← chi_add_right]
  rw [sum_comm]
  simp_rw [sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [pop,Nat.cast_sum,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp

private lemma vanish (hd : IsFormallyDual S T) {k p : ℕ} (co : p.Coprime k)
    (no : ∀ x ∈ T, ∀ y ∈ T, k ∣ (x-y).val → p ∣ (x-y).val)
    (d : M ∣ N) (e : N=k*M) (j : ZMod M) (hj : ¬ p ∣ j.val) :
    ∑ u ∈ S, chi M j (ZMod.castHom d (ZMod M) u)=0 := by
  let z := ((N/M*j.val:ℕ):ZMod N)
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at e; exact NeZero.ne N e)
  have zv : z.val=k*j.val := by
    rw [show z=((k*j.val:ℕ):ZMod N) by
      unfold z
      rw [show N/M=k by rw [e,Nat.mul_div_cancel _ (NeZero.pos M)]]]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by rw [e];exact Nat.mul_lt_mul_of_pos_left j.val_lt kp)]
  have v : nu T z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨h,hz⟩ := mem_filter.mp hw
    obtain ⟨a,b⟩ := mem_product.mp h
    have q := no _ a _ b
    rw [← hz,zv] at q
    exact hj (co.dvd_of_dvd_mul_left (q (dvd_mul_right _ _)))
  have h := hd.2.2 z
  rw [v,Nat.cast_zero,mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.2.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  exact (sum_congr rfl (fun u _ => (wave d j u).symm)).trans zf

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M=m*p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x=ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x)=chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y-x).val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast a,ZMod.natCast_zmod_val,map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y-x)*j=0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y-x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y-x)=1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero,z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y+(y-x) by abel]
  rw [chi_add_right,u,mul_one]

private lemma uniform {p k m : ℕ} [NeZero m] (hd : IsFormallyDual S T) (co : p.Coprime k)
    (no : ∀ x ∈ T, ∀ y ∈ T, k ∣ (x-y).val → p ∣ (x-y).val)
    (d : M ∣ N) (e : N=k*M) (b : m ∣ M) (l : M=m*p) (r : m ∣ N) (i : ZMod m) :
    p ∣ pop S (ZMod.castHom r (ZMod m)) i := by
  let g := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom b (ZMod m)
  let A := univ.filter (fun y => a y=i)
  have size : A.card=p := blocks b p l i
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective b i
  have eq (y : ZMod M) (hy : y ∈ A) : pop S g y = pop S g x := by
    have H : a y=a x := (mem_filter.mp hy).2.trans hx.symm
    apply Nat.cast_injective (R:=ℂ)
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M:ℂ) ≠ 0)
    rw [inv,inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : p ∣ j.val
    · rw [flat b l H j hj]
    · have h : ∑ u ∈ S, chi M j (g u)=0 := vanish hd co no d e j hj
      rw [h,zero_mul,zero_mul]
  refine ⟨pop S g x,?_⟩
  have id : p*pop S g x = ∑ y ∈ A, pop S g y := by
    rw [← size,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => (eq y hy).symm
  rw [id,← ZMod.castHom_comp b d]
  unfold pop
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [RingHom.comp_apply,sum_ite_eq,mem_filter,mem_univ,true_and,A,a,g]

theorem power_single :
    ∀ (N p k t : ℕ) [NeZero N], p.Prime → p.Coprime k → N=(p*k)^2*t →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → (∀ u : (ZMod N)ˣ, nu S u=1) →
    ∃ x ∈ T, ∃ y ∈ T, k ∣ (x-y).val ∧ ¬ p ∣ (x-y).val := by
  intro N p k t _ hp co e S T hd un
  by_contra! no
  let m := p*k*t
  have em : N=m*(p*k) := by unfold m;rw [e];ring
  have power : N∣m^2 := ⟨t,by unfold m;rw [e];ring⟩
  have : NeZero m := ⟨by
    intro z;rw [z,zero_mul] at em; exact NeZero.ne N em⟩
  have : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne _) hp.ne_zero⟩
  have d : m ∣ N := ⟨_,em⟩
  have en : N=k*(m*p) := by rw [em];ring
  have dm : m*p ∣ N := ⟨k,by rw [en,mul_comm k]⟩
  let f := ZMod.castHom d (ZMod m)
  have popdiv (i) : p ∣ pop S f i :=
    uniform hd co no dm en (dvd_mul_right _ p) rfl d i
  have h : p*p ∣ p*k := by
    have link : (∑ x, pop S f x * pop S f (x-1))=p*k := by
      rw [corr,← sum_product']
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact total d em power un
    rw [← link]
    exact dvd_sum fun i _ => Nat.mul_dvd_mul (popdiv i) (popdiv _)
  exact (hp.coprime_iff_not_dvd.mp co) (Nat.dvd_of_mul_dvd_mul_left hp.pos h)

end PowerSingle

namespace ParityGeometry

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma dvd_val_iff_cast_eq_zero {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (x : ZMod N) :
    m ∣ x.val ↔ ZMod.castHom hmN (ZMod m) x = 0 := by
  have hcast : ZMod.castHom hmN (ZMod m) x = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]

private lemma dvd_sub_val_iff {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (x y : ZMod N) :
    m ∣ (x - y).val ↔ ZMod.castHom hmN (ZMod m) x = ZMod.castHom hmN (ZMod m) y := by
  rw [dvd_val_iff_cast_eq_zero hmN (x - y), map_sub, sub_eq_zero]

private lemma triple_fiber_card {N q r M : ℕ} [NeZero N] [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q) (hr2 : 2 < r) (hqr : q ≠ r)
    (hN : N = 2 * q * r * M) (h2N : 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (y : ZMod 2 × ZMod q × ZMod r) :
    ((univ : Finset (ZMod N)).filter fun d =>
      (ZMod.castHom h2N (ZMod 2) d, ZMod.castHom hqN (ZMod q) d,
        ZMod.castHom hrN (ZMod r) d) = y).card = M := by
  let f2 := ZMod.castHom h2N (ZMod 2)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  let φ : ZMod N → ZMod 2 × ZMod q × ZMod r := fun d => (f2 d, fq d, fr d)
  have hφ_add : ∀ a b : ZMod N, φ (a + b) = φ a + φ b := by
    intro a b
    simp [φ, map_add]
  have hφ_sub : ∀ a b : ZMod N, φ (a - b) = φ a - φ b := by
    intro a b
    simp [φ, map_sub]
  let kerS : Finset (ZMod N) := univ.filter fun d => φ d = 0
  let emb : Fin M → ZMod N := fun k => ((2 * q * r * k.val : ℕ) : ZMod N)
  have h2qr_pos : 0 < 2 * q * r := Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) hr.pos
  have hinj : Function.Injective emb := by
    intro k1 k2 heq
    dsimp [emb] at heq
    have hmod := (ZMod.natCast_eq_natCast_iff (2 * q * r * k1.val) (2 * q * r * k2.val) N).mp heq
    change (2 * q * r * k1.val) % N = (2 * q * r * k2.val) % N at hmod
    have hlt1 : 2 * q * r * k1.val < N := by
      rw [hN]
      exact Nat.mul_lt_mul_of_pos_left k1.isLt h2qr_pos
    have hlt2 : 2 * q * r * k2.val < N := by
      rw [hN]
      exact Nat.mul_lt_mul_of_pos_left k2.isLt h2qr_pos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left h2qr_pos hmod)
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (by omega)
  have hker_eq : kerS = univ.image emb := by
    ext d
    simp only [kerS, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h0
      have h2 : f2 d = 0 := congrArg Prod.fst h0
      have hq0 : fq d = 0 := congrArg (fun p => p.2.1) h0
      have hr0 : fr d = 0 := congrArg (fun p => p.2.2) h0
      have hd2 : 2 ∣ d.val := (dvd_val_iff_cast_eq_zero h2N d).mpr h2
      have hdq : q ∣ d.val := (dvd_val_iff_cast_eq_zero hqN d).mpr hq0
      have hdr : r ∣ d.val := (dvd_val_iff_cast_eq_zero hrN d).mpr hr0
      have hd2q : 2 * q ∣ d.val := hcop2q.mul_dvd_of_dvd_of_dvd hd2 hdq
      have hd2qr : 2 * q * r ∣ d.val := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd hd2q hdr
      obtain ⟨m, hm⟩ := hd2qr
      have hm_lt : m < M := by
        have hd_lt : 2 * q * r * m < (2 * q * r) * M := by
          rw [← hm, ← hN]
          exact d.val_lt
        exact Nat.lt_of_mul_lt_mul_left hd_lt
      refine ⟨⟨m, hm_lt⟩, ?_⟩
      dsimp [emb]
      rw [← hm, ZMod.natCast_zmod_val]
    · rintro ⟨k, rfl⟩
      change (f2 (emb k), fq (emb k), fr (emb k)) = (0, 0, 0)
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · dsimp [emb]
        rw [map_natCast, show (2 * q * r * k.val : ℕ) = 2 * (q * r * k.val) by ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · dsimp [emb]
        rw [map_natCast, show (2 * q * r * k.val : ℕ) = q * (2 * r * k.val) by ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · dsimp [emb]
        rw [map_natCast, show (2 * q * r * k.val : ℕ) = r * (2 * q * k.val) by ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hker_card : kerS.card = M := by
    rw [hker_eq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hle : ∀ z : ZMod 2 × ZMod q × ZMod r,
      ((univ : Finset (ZMod N)).filter fun d => φ d = z).card ≤ M := by
    intro z
    by_cases hne : ((univ : Finset (ZMod N)).filter fun d => φ d = z).Nonempty
    · obtain ⟨d0, hd0⟩ := hne
      have hd0_eq : φ d0 = z := (mem_filter.mp hd0).2
      have hcard_eq : ((univ : Finset (ZMod N)).filter fun d => φ d = z).card = kerS.card := by
        refine card_bij (fun d _ => d - d0) ?_ ?_ ?_
        · intro d hd
          simp only [kerS, mem_filter, mem_univ, true_and] at hd ⊢
          rw [hφ_sub, hd, hd0_eq, sub_self]
        · intro a _ b _ hab
          exact sub_left_inj.mp hab
        · intro x hx
          refine ⟨x + d0, ?_, add_sub_cancel_right x d0⟩
          simp only [kerS, mem_filter, mem_univ, true_and] at hx ⊢
          rw [hφ_add, hx, hd0_eq, zero_add]
      rw [hcard_eq, hker_card]
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hsum_eq : ∑ z : ZMod 2 × ZMod q × ZMod r,
      ((univ : Finset (ZMod N)).filter fun d => φ d = z).card =
      ∑ _z : ZMod 2 × ZMod q × ZMod r, M := by
    have hlhs : ∑ z : ZMod 2 × ZMod q × ZMod r,
        ((univ : Finset (ZMod N)).filter fun d => φ d = z).card = N := by
      rw [← card_eq_sum_card_fiberwise (f := φ) (s := (univ : Finset (ZMod N)))
        (t := (univ : Finset (ZMod 2 × ZMod q × ZMod r))) (fun _ _ => mem_univ _),
        card_univ, ZMod.card]
    have hrhs : ∑ _z : ZMod 2 × ZMod q × ZMod r, M = N := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, ZMod.card, ZMod.card, smul_eq_mul, hN]
      ring
    rw [hlhs, hrhs]
  exact (sum_eq_sum_iff_of_le (fun z _ => hle z)).mp hsum_eq y (mem_univ y)

private lemma product_count {N q r l : ℕ} [NeZero N] [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q) (hr2 : 2 < r) (hqr : q ≠ r)
    (hN : N = q^(l+2)*2^2*r^2) (h2N : 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (S SA SB : Finset (ZMod N))
    (hdisj : Disjoint SA SB) (hunion : SA ∪ SB = S)
    (hnuS1 : nu S 1 = 1)
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (cA cB : ZMod 2) (hc_ne : cA ≠ cB)
    (hA2 : ∀ x ∈ SA, ZMod.castHom h2N (ZMod 2) x = cA)
    (hB2 : ∀ x ∈ SB, ZMod.castHom h2N (ZMod 2) x = cB)
    (a0 : ZMod q) (hAq : ∀ x ∈ SA, ZMod.castHom hqN (ZMod q) x = a0)
    (b1 : ZMod r) (hBr : ∀ x ∈ SB, ZMod.castHom hrN (ZMod r) x = b1) :
    let A := fun i : ZMod q => (S.filter fun x => ZMod.castHom hqN (ZMod q) x=a0+i).card
    let B := fun j : ZMod r => (S.filter fun x => ZMod.castHom hrN (ZMod r) x=b1+j).card
    ∀ (i : ZMod q) (j : ZMod r), i ≠ 0 → j ≠ 0 →
      A (-i) * B j + A i * B (-j) = 2*q^(l+1)*r := by
  intro A B
  let f2 := ZMod.castHom h2N (ZMod 2)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  let u : ZMod q → ℕ := fun t => (SB.filter fun x => fq x = a0 + t).card
  let v : ZMod r → ℕ := fun s => (SA.filter fun x => fr x = b1 + s).card
  have hu_dvd_ne : ∀ t : ZMod q, t ≠ 0 → u t = A t := by
    intro t ht
    have hfilt : SB.filter (fun x => fq x = a0 + t) = S.filter (fun x => fq x = a0 + t) := by
      ext x
      simp only [mem_filter]
      constructor
      · intro ⟨hx, hfx⟩
        exact ⟨hunion ▸ mem_union_right _ hx, hfx⟩
      · intro ⟨hx, hfx⟩
        rcases mem_union.mp (hunion.symm ▸ hx) with hxA | hxB
        · exfalso
          have h0 : a0 = a0 + t := (hAq x hxA).symm.trans hfx
          exact ht (by linear_combination -h0)
        · exact ⟨hxB, hfx⟩
    dsimp [u]
    rw [hfilt]
  have hv_dvd_ne : ∀ s : ZMod r, s ≠ 0 → v s = B s := by
    intro s hs
    have hfilt : SA.filter (fun x => fr x = b1 + s) = S.filter (fun x => fr x = b1 + s) := by
      ext x
      simp only [mem_filter]
      constructor
      · intro ⟨hx, hfx⟩
        exact ⟨hunion ▸ mem_union_left _ hx, hfx⟩
      · intro ⟨hx, hfx⟩
        rcases mem_union.mp (hunion.symm ▸ hx) with hxA | hxB
        · exact ⟨hxA, hfx⟩
        · exfalso
          have h0 : b1 = b1 + s := (hBr x hxB).symm.trans hfx
          exact hs (by linear_combination -h0)
    dsimp [v]
    rw [hfilt]
  intro t s ht hs
  let P := (S ×ˢ S).filter fun z => fq (z.1 - z.2) = t ∧ fr (z.1 - z.2) = s
  have hP_side1 : P.card = u (-t) * v s + u t * v (-s) := by
    let P1 := (SA.filter fun x => fr x = b1 + s) ×ˢ (SB.filter fun y => fq y = a0 + -t)
    let P2 := (SB.filter fun x => fq x = a0 + t) ×ˢ (SA.filter fun y => fr y = b1 + -s)
    have hdisjP : Disjoint P1 P2 := by
      rw [disjoint_left]
      intro ⟨x, y⟩ hp1 hp2
      have hxA : x ∈ SA := (mem_filter.mp (mem_product.mp hp1).1).1
      have hxB : x ∈ SB := (mem_filter.mp (mem_product.mp hp2).1).1
      exact disjoint_left.mp hdisj hxA hxB
    have hP_eq : P = P1 ∪ P2 := by
      ext ⟨x, y⟩
      simp only [P, P1, P2, mem_filter, mem_product, mem_union, map_sub]
      constructor
      · rintro ⟨⟨hxS, hyS⟩, hfq, hfr⟩
        rcases mem_union.mp (hunion.symm ▸ hxS) with hxA | hxB <;>
          rcases mem_union.mp (hunion.symm ▸ hyS) with hyA | hyB
        · exfalso
          rw [hAq x hxA, hAq y hyA, sub_self] at hfq
          exact ht hfq.symm
        · left
          refine ⟨⟨hxA, ?_⟩, ⟨hyB, ?_⟩⟩
          · rw [hBr y hyB] at hfr; linear_combination hfr
          · rw [hAq x hxA] at hfq; linear_combination -hfq
        · right
          refine ⟨⟨hxB, ?_⟩, ⟨hyA, ?_⟩⟩
          · rw [hAq y hyA] at hfq; linear_combination hfq
          · rw [hBr x hxB] at hfr; linear_combination -hfr
        · exfalso
          rw [hBr x hxB, hBr y hyB, sub_self] at hfr
          exact hs hfr.symm
      · rintro (⟨⟨hxA, hfrx⟩, ⟨hyB, hfqy⟩⟩ | ⟨⟨hxB, hfqx⟩, ⟨hyA, hfry⟩⟩)
        · refine ⟨⟨hunion ▸ mem_union_left _ hxA, hunion ▸ mem_union_right _ hyB⟩, ?_, ?_⟩
          · rw [hAq x hxA, hfqy]; ring
          · rw [hfrx, hBr y hyB]; ring
        · refine ⟨⟨hunion ▸ mem_union_right _ hxB, hunion ▸ mem_union_left _ hyA⟩, ?_, ?_⟩
          · rw [hfqx, hAq y hyA]; ring
          · rw [hBr x hxB, hfry]; ring
    rw [hP_eq, card_union_of_disjoint hdisjP, card_product, card_product]
    dsimp [u, v]
    ring
  have hP_side2 : P.card = 2*q^(l+1)*r := by
    let D : Finset (ZMod N) := univ.filter fun d => (f2 d, fq d, fr d) = (1, t, s)
    have hsub2 : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
    have hP_fib : ∀ z ∈ P, z.1 - z.2 ∈ D := by
      intro ⟨x, y⟩ hxy
      simp only [P, mem_filter, mem_product] at hxy
      simp only [D, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      refine ⟨?_, hxy.2.1, hxy.2.2⟩
      rcases mem_union.mp (hunion.symm ▸ hxy.1.1) with hxA | hxB <;>
        rcases mem_union.mp (hunion.symm ▸ hxy.1.2) with hyA | hyB
      · exfalso
        have h0 : fq (x - y) = 0 := by rw [map_sub, hAq x hxA, hAq y hyA, sub_self]
        exact ht (hxy.2.1.symm.trans h0)
      · rw [map_sub, hA2 x hxA, hB2 y hyB]
        exact hsub2 cA cB hc_ne
      · rw [map_sub, hB2 x hxB, hA2 y hyA]
        exact hsub2 cB cA hc_ne.symm
      · exfalso
        have h0 : fr (x - y) = 0 := by rw [map_sub, hBr x hxB, hBr y hyB, sub_self]
        exact hs (hxy.2.2.symm.trans h0)
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => z.1 - z.2)
      (s := P) (t := D) hP_fib]
    have hterm : ∀ d ∈ D, (P.filter fun z => z.1 - z.2 = d).card = 1 := by
      intro d hd
      have hd_eq : (f2 d, fq d, fr d) = (1, t, s) := (mem_filter.mp hd).2
      have hd2 : f2 d = 1 := congrArg Prod.fst hd_eq
      have hdq : fq d = t := congrArg (fun p => p.2.1) hd_eq
      have hdr : fr d = s := congrArg (fun p => p.2.2) hd_eq
      have hfilt_eq : P.filter (fun z => z.1 - z.2 = d) =
          (S ×ˢ S).filter (fun z => d = z.1 - z.2) := by
        ext z
        simp only [P, mem_filter]
        constructor
        · rintro ⟨⟨hzS, _⟩, hzd⟩; exact ⟨hzS, hzd.symm⟩
        · rintro ⟨hzS, hzd⟩; exact ⟨⟨hzS, hzd.symm ▸ hdq, hzd.symm ▸ hdr⟩, hzd.symm⟩
      rw [hfilt_eq]
      change nu S d = 1
      have hnd2 : ¬ 2 ∣ d.val := fun h => by
        have := (dvd_val_iff_cast_eq_zero h2N d).mp h
        rw [hd2] at this; exact one_ne_zero this
      have hndq : ¬ q ∣ d.val := fun h => ht (hdq.symm.trans ((dvd_val_iff_cast_eq_zero hqN d).mp h))
      have hndr : ¬ r ∣ d.val := fun h => hs (hdr.symm.trans ((dvd_val_iff_cast_eq_zero hrN d).mp h))

      have hcopN : d.val.Coprime N := by
        have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
        have cq := (hq.coprime_iff_not_dvd.mpr hndq).symm
        have cr := (hr.coprime_iff_not_dvd.mpr hndr).symm
        have ct := ((cq.pow_right (l+2)).mul_right (c2.pow_right 2)).mul_right (cr.pow_right 2)
        rwa [← hN] at ct
      have hunit : IsUnit d := by
        rw [← ZMod.natCast_zmod_val d]
        exact (ZMod.isUnit_iff_coprime d.val N).mpr hcopN
      have horb := horbit hunit.unit 1
      rw [mul_one, hunit.unit_spec, hnuS1] at horb
      exact horb
    calc
      ∑ d ∈ D, (P.filter fun z => z.1 - z.2 = d).card = ∑ _d ∈ D, 1 := sum_congr rfl hterm
      _ = D.card := by simp
      _ = 2*q^(l+1)*r := triple_fiber_card hq hr hq2 hr2 hqr
        (by rw [hN]; ring) h2N hqN hrN (1, t, s)
  rw [← hu_dvd_ne t ht, ← hu_dvd_ne (-t) (neg_ne_zero.mpr ht),
    ← hv_dvd_ne s hs, ← hv_dvd_ne (-s) (neg_ne_zero.mpr hs)]
  exact hP_side1.symm.trans hP_side2

private lemma fixed {α β γ : Type} (S : Finset α) (h : α → ZMod 2) (f : α → β) (g : α → γ)
    (line : ∀ x∈S, ∀ y∈S, h x=h y → f x=f y ∨ g x=g y)
    {x y : α} (hx : x∈S) (hy : y∈S) (hxy : h x=h y) (fxy : f x ≠ f y) :
    ∀ z ∈ S, h z=h x → g z=g x := by
  intro z hz hz'
  rcases line z hz x hx hz' with ex | ex
  · rcases line z hz y hy (hz'.trans hxy) with ey | ey
    · exact (fxy (ex.symm.trans ey)).elim
    · exact ey.trans ((line x hx y hy hxy).resolve_left fxy).symm
  · exact ex

theorem solve : ∀ (N p q l : ℕ) [NeZero N] [NeZero p] [NeZero q], p.Prime → q.Prime → p≠q → 2 < p → 2 < q →
    N=p^(l+2)*2^2*q^2 → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    nu S 1=1 → (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ x∈S, ∀ y∈S, 2∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    ∀ (d:p∣N) (e:q∣N) (c:2∣N), let f:=ZMod.castHom d (ZMod p)
    let g:=ZMod.castHom e (ZMod q)
    let h:=ZMod.castHom c (ZMod 2)
    ∃ (a:ZMod p) (b:ZMod q) (t:ZMod 2), (∀ x∈S, h x=t → g x=b) ∧ (∀ x∈S, h x≠t → f x=a) ∧
      ∀ (i:ZMod p) (j:ZMod q), i≠0 → j≠0 →
      let A:=fun u => (S.filter fun x => f x=a+u).card
      let B:=fun v => (S.filter fun x => g x=b+v).card
      A (-i)*B j + A i*B (-j)=2*p^(l+1)*q := by
  intro N p q l _ _ _ hp hq pq op oq eq S T hd ns nt us sep d e c f g h
  have line : ∀ x∈S, ∀ y∈S, h x=h y → f x=f y ∨ g x=g y := by
    intro x hx y hy he
    exact (sep x hx y hy ((dvd_sub_val_iff c x y).mpr he)).imp
      (dvd_sub_val_iff d x y).mp (dvd_sub_val_iff e x y).mp
  have co : p.Coprime q := (Nat.coprime_primes hp hq).mpr pq
  obtain ⟨x,hx,y,hy,dx,ndx⟩ := PowerSingle.power_single N p (2*q) (p^l) hp
    (((Nat.coprime_primes hp Nat.prime_two).mpr op.ne').mul_right co)
    (by rw [eq];ring) T S (isFormallyDual_symm hd) nt
  obtain ⟨u,hu,v,hv,du,ndu⟩ := PowerSingle.power_single N q (2*p) (p^l) hq
    (((Nat.coprime_primes hq Nat.prime_two).mpr oq.ne').mul_right co.symm)
    (by rw [eq];ring) T S (isFormallyDual_symm hd) nt
  have xy : h x=h y := (dvd_sub_val_iff c _ _).mp ((dvd_mul_right _ _).trans dx)
  have uv : h u=h v := (dvd_sub_val_iff c _ _).mp ((dvd_mul_right _ _).trans du)
  have lu := fixed S h f g line hx hy xy (fun a => ndx ((dvd_sub_val_iff d _ _).mpr a))
  have lv := fixed S h g f (fun a ha b hb k => (line a ha b hb k).symm) hu hv uv
    (fun a => ndu ((dvd_sub_val_iff e _ _).mpr a))
  have ne : h u≠h x := fun a => ndu ((dvd_sub_val_iff e _ _).mpr
    ((lu u hu a).trans (lu v hv (uv.symm.trans a)).symm))
  have oth : ∀ z : ZMod 2, z≠h x → z=h u :=
    fun z => (show ∀ a b z : ZMod 2, b≠a → z≠a → z=b by decide) (h x) (h u) z ne
  refine ⟨f u,g x,h x,lu,fun z hz nz => lv z hz (oth _ nz),?_⟩
  let SA := S.filter fun z => h z=h u
  let SB := S.filter fun z => h z=h x
  have dj : Disjoint SA SB := by
    rw [disjoint_left]
    exact fun z a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have un : SA ∪ SB = S := by
    ext z
    simp only [SA,SB,mem_union,mem_filter]
    by_cases hz : h z=h x
    · simp [hz,ne.symm]
    · simp [oth _ hz,ne]
  exact product_count hp hq op oq pq eq c d e S SA SB dj un ns us (h u) (h x) ne
    (fun _ hz => (mem_filter.mp hz).2) (fun _ hz => (mem_filter.mp hz).2) (f u)
    (fun z hz => lv z (mem_filter.mp hz).1 (mem_filter.mp hz).2) (g x)
    (fun z hz => lu z (mem_filter.mp hz).1 (mem_filter.mp hz).2)

end ParityGeometry

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := ParityGeometry.solve
