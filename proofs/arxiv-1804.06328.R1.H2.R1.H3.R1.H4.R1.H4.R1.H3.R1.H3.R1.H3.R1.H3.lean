import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Three classes cannot contain all unit differences

We partition the smaller set into points with a neighbor at distance N/p,
remaining points with a neighbor at distance N/q, and a single residue
class for the rest. No class can contain a unit difference. For p at
least five, the number of units exceeds the capacity between classes.
For p equal to three we also bound the first population using the real
part of the order-three Fourier coefficient. Its share is at most 25/169.
Joint work with Codex 4e1cd5b1.
-/

namespace CycleCount
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private def units (N : ℕ) [NeZero N] :=
  univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))

private lemma total (N : ℕ) [NeZero N] : (units N).card = N.totient := by
  rw [units,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]

private lemma nonzero {x : ZMod N} (h : x ∈ units N) : IsUnit x := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact u.isUnit

private lemma one (us : ∀ (u : (ZMod N)ˣ) y, nu S (↑u*y)=nu S y) (os : nu S 1=1)
    {x : ZMod N} (h : x ∈ units N) : nu S x=1 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  simpa only [mul_one,os] using us u 1

private lemma proper {p : ℕ} (gt : 1<p) (d : p ∣ N) : ((N/p:ℕ):ZMod N) ≠ 0 := by
  have pos := NeZero.pos N
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd pos d) (by omega))
    (Nat.div_lt_self pos gt)

private lemma third (d : 3 ∣ N) {x : ZMod N} (u : x ∈ units N) :
    2 * (chi N ((N/3:ℕ):ZMod N) x).re = -1 := by
  let h := ((N/3:ℕ):ZMod N)
  let z := chi N h x
  have hn : x*h ≠ 0 := by
    intro eq
    exact proper (by decide : 1<3) d ((nonzero u).mul_right_inj.mp (eq.trans (mul_zero x).symm))
  have ne : z ≠ 1 := by
    have e : z = chi N 1 (x*h) := by
      unfold z
      rw [chi_eq_exp_of_intCast h x (↑(x*h).val) (by simp),
        chi_eq_exp_of_intCast 1 (x*h) (↑(x*h).val) (by simp)]
    rw [e]; exact chi_one_ne_one hn
  have eq : z^3=1 := by
    have h3 : 3 • h = 0 := by
      rw [nsmul_eq_mul]
      unfold h
      rw [← Nat.cast_mul,Nat.mul_div_cancel' d,ZMod.natCast_self]
    unfold z
    rw [← chi_nsmul_left,h3,chi_zero_left]
  have z2 : z^2+z+1=0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination eq)).resolve_left
    exact sub_ne_zero.mpr ne
  have bar : z^2=star z := by
    apply mul_left_cancel₀ (show z≠0 by intro h; simp [h] at eq)
    rw [← pow_succ',eq]
    unfold z
    rw [star_chi,← chi_add_right,add_neg_cancel,chi_zero_right]
  rw [bar] at z2
  have E := congrArg Complex.re z2
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.one_re,Complex.zero_re] at E
  change 2*z.re = -1
  linarith

private lemma pressure (d : 3 ∣ N) (ht : IsFormallyDual S T)
    (ut : ∀ (u : (ZMod N)ˣ) y, nu T (↑u*y)=nu T y) (ot : nu T 1=1) :
    3*N.totient*S.card + 2*T.card^2*nu S ((N/3:ℕ):ZMod N) ≤ 2*T.card^2*S.card := by
  let h := ((N/3:ℕ):ZMod N)
  let w (x : ZMod N) := (nu T x:ℝ)*(2-2*(chi N h x).re)
  have lo : 3*(N.totient:ℝ) ≤ ∑ x, w x := by
    calc
      _ = ∑ _x ∈ units N, (3:ℝ) := by rw [sum_const,total,nsmul_eq_mul];ring
      _ = ∑ x ∈ units N, w x := by
        refine sum_congr rfl fun x hx => ?_
        unfold w h
        rw [one ut ot hx,third d hx];norm_num
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro x _ _
        exact mul_nonneg (by positivity) (by
          linarith [Complex.re_le_norm (chi N h x),norm_chi h x])
  have E := congrArg Complex.re (norm_sq_sum_chi_eq T h)
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.re_sum] at E
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at E
  have eq : ∑ x, w x = 2*(T.card:ℝ)^2 - 2*‖∑ t ∈ T, chi N h t‖^2 := by
    rw [E,← Nat.cast_pow,← sum_nu_eq,Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intros;unfold w;ring
  rw [eq] at lo
  have L := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) S.card)
  have F := (isFormallyDual_symm ht).2.2 h
  have Z : 3*(N.totient:ℝ)*S.card + 2*(T.card:ℝ)^2*nu S h ≤ 2*(T.card:ℝ)^2*S.card := by
    linear_combination L - 2*F
  exact_mod_cast Z

private def stays (A : Finset (ZMod N)) (h : ZMod N) := A.filter fun x => x+h ∈ A

private lemma no_cycle {h : ZMod N} (nz : h ≠ 0)
    (us : ∀ (u : (ZMod N)ˣ) y, nu S (↑u*y)=nu S y) (os : nu S 1=1)
    {x y : ZMod N} (a : x ∈ S) (b : y ∈ S) (c : x+h ∈ S) (d : y+h ∈ S) :
    x-y ∉ units N := by
  intro u
  have E := one us os u
  unfold nu at E
  obtain ⟨z,hz⟩ := card_eq_one.mp E
  have m : (x,y) = z := mem_singleton.mp (hz ▸
    (show (x,y) ∈ (S ×ˢ S).filter (fun t => x-y=t.1-t.2) from
    mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,rfl⟩))
  have n : (x+h,y+h)=z := by
    apply mem_singleton.mp
    rw [← hz]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨c,d⟩,by simp⟩
  have ee : x+h=x := congrArg Prod.fst (n.trans m.symm)
  exact nz (add_left_cancel (ee.trans (add_zero _).symm))

private lemma stay_bound (S : Finset (ZMod N)) (h : ZMod N) :
    (stays S h).card ≤ nu S h := by
  refine card_le_card_of_injOn (fun x => (x+h,x)) ?_ ?_
  · intro x a
    obtain ⟨b,c⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_product.mpr ⟨c,b⟩,by simp⟩
  · intro x _ y _ e;exact congrArg Prod.snd e

private lemma coset {r : ℕ} (gt : 1<r) (d : r ∣ N)
    {x y : ZMod N} (e : x.val % r=y.val % r) : x-y ∉ units N := by
  let _ : NeZero r := ⟨by omega⟩
  let f := ZMod.castHom d (ZMod r)
  have fval (x : ZMod N) : (f x).val=x.val%r := by
    rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
  have eq := ZMod.val_injective r ((fval x).trans (e.trans (fval y).symm))
  intro h
  have z := (nonzero h).map f
  rw [map_sub,eq,sub_self] at z
  have one := z.unit_spec
  have bad : (1:ZMod r)=0 := by
    rw [← z.unit.mul_inv,one,zero_mul]
  exact gt.ne (ZMod.one_eq_zero_iff.mp bad).symm

private lemma bound {A B C : Finset (ZMod N)}
    (u : A∪B∪C ⊆ S) (ab : Disjoint A B) (abc : Disjoint (A∪B) C)
    (a : ∀ x ∈ A, ∀ y ∈ A, x-y ∉ units N)
    (b : ∀ x ∈ B, ∀ y ∈ B, x-y ∉ units N)
    (c : ∀ x ∈ C, ∀ y ∈ C, x-y ∉ units N)
    (us : ∀ (u : (ZMod N)ˣ) y, nu S (↑u*y)=nu S y) (os : nu S 1=1) :
    N.totient+A.card^2+B.card^2+C.card^2 ≤ S.card^2 := by
  let U := (S ×ˢ S).filter (fun t => t.1-t.2 ∈ units N)
  have card : U.card = N.totient := by
    rw [card_eq_sum_card_fiberwise (s:=U) (t:=units N) (f:=fun t => t.1-t.2)
      (fun z hz => (mem_filter.mp hz).2), ← total N,show (units N).card = ∑ _y ∈ units N, 1 by simp]
    refine sum_congr rfl fun y hy => ?_
    have eq : (U.filter fun z => z.1-z.2=y) =
        (S ×ˢ S).filter fun z => y=z.1-z.2 := by
      ext z
      simp only [U,mem_filter]
      grind
    rw [eq]
    exact one us os hy
  let K := A ×ˢ A ∪ B ×ˢ B ∪ C ×ˢ C
  have d1 : Disjoint (A ×ˢ A) (B ×ˢ B) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp ab (mem_product.mp h).1 (mem_product.mp k).1
  have d2 : Disjoint (A ×ˢ A ∪ B ×ˢ B) (C ×ˢ C) := by
    refine disjoint_left.mpr fun z h k => disjoint_left.mp abc ?_ (mem_product.mp k).1
    exact mem_union.mpr ((mem_union.mp h).imp (fun t => (mem_product.mp t).1) (fun t => (mem_product.mp t).1))
  have d : Disjoint U K := by
    refine disjoint_left.mpr fun z h k => ?_
    have v := (mem_filter.mp h).2
    simp only [K,mem_union,mem_product] at k
    rcases k with (x|x)|x
    · exact a _ x.1 _ x.2 v
    · exact b _ x.1 _ x.2 v
    · exact c _ x.1 _ x.2 v
  have sub : U ∪ K ⊆ S ×ˢ S := by
    apply union_subset (filter_subset _ _)
    intro z h
    apply mem_product.mpr
    constructor <;> apply u <;> simp only [K,mem_union,mem_product] at * <;> tauto
  have t := card_le_card sub
  rw [card_union_of_disjoint d,card] at t
  unfold K at t
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1,card_product,card_product,
    card_product,card_product] at t
  simpa only [add_assoc,pow_two] using t

private lemma density3 {s t x y z u q : ℕ} (st : s ≤ t) (sp : 0<s)
    (gt : 13≤q) (ratio : (q-1)*t ≤ q*s)
    (lo : 8*(s*t) ≤ 13*u)
    (hi : 3*u*s+2*t^2*x ≤ 2*t^2*s)
    (sum : x+y+z=s) (cut : u+x^2+y^2+z^2≤ s^2) : False := by
  have tr : 12*t ≤ 13*s := by
    have e : q-1+1=q := by omega
    nlinarith
  have le : 169*x ≤ 25*s := by
    apply le_of_mul_le_mul_left _ (pow_pos (lt_of_lt_of_le sp st) 2)
    have R : 288*t^2 ≤ 507*u := by
      have := Nat.mul_le_mul_right t tr
      nlinarith
    nlinarith [Nat.mul_le_mul_right s R]
  have A : 8*s^2≤13*u := by nlinarith
  have D := Nat.mul_le_mul_right s le
  have U : 169^2*(x^2+y^2+z^2) ≥ (25^2+2*72^2)*s^2 := by
    have W := congrArg (· * s) sum
    nlinarith [sq_nonneg ((169:ℤ)*x-25*s), sq_nonneg ((169:ℤ)*y-72*s),
      sq_nonneg ((169:ℤ)*z-72*s)]
  nlinarith

private lemma arith {s t x y z u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (gt : 2<p)
    (lt : p<q) (spec : p=3 → 13≤q) (st : s ≤ t) (sp : 0<s)
    (ratio : (q-1)*t≤q*s) (tot : p*q*u=(p-1)*(q-1)*(s*t))
    (hi : p=3 → 3*u*s+2*t^2*x ≤ 2*t^2*s)
    (sum : x+y+z=s) (cut : u+x^2+y^2+z^2≤ s^2) : False := by
  by_cases three : p=3
  · have L := spec three
    apply density3 st sp L ratio _ (hi three) sum cut
    apply le_of_mul_le_mul_left _ hq.pos
    rw [three] at tot
    norm_num at tot
    nlinarith [Nat.mul_le_mul_right (s*t) (show 12*q ≤ 13*(q-1) by omega)]
  have l : 5≤p ∧ 7≤q := by
    rcases hp.eq_two_or_odd with h|h <;> rcases hq.eq_two_or_odd with k|k <;> omega
  have r : 2*(p*q) < 3*((p-1)*(q-1)) := by
    have u : p-1+1=p := by omega
    have v : q-1+1=q := by omega
    nlinarith [Nat.mul_le_mul (show 5≤p by omega) (show 7≤q by omega)]
  have L : 2*(s*t)<3*u := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p*q))
    have tp : 0<t := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right r (Nat.mul_pos sp tp)]
  have B : s^2≤3*(x^2+y^2+z^2) := by
    rw [← sum]
    nlinarith [sq_nonneg ((x:ℤ)-y),sq_nonneg ((x:ℤ)-z),sq_nonneg ((y:ℤ)-z)]
  nlinarith

theorem exclude : ∀ (N p q a b r : ℕ) [NeZero N], p.Prime → q.Prime → p < q → 2 < p →
    2 ≤ a → 2 ≤ b → N=p^a*q^b → (r=p ∨ r=q) →
    (p=3 → 13 ≤ q) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card ≤ T.card →
    S.card*T.card = N → (q-1)*T.card ≤ q*S.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    (∃ c : ZMod N, ∀ x ∈ S, x.val % r = c.val % r ∨
      (∀ k : ℕ, x + ((k*(N/p):ℕ) : ZMod N) ∈ S) ∨
      (∀ k : ℕ, x + ((k*(N/q):ℕ) : ZMod N) ∈ S)) → False := by
  intro N p q a b r _ hp hq lt gt ap bp e hr spec S T ht st sz ratio us os ut ot cover
  obtain ⟨c,hc⟩ := cover
  have pd : p ∣ N := by rw [e];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have qd : q ∣ N := by rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have rd : r ∣ N := hr.elim (fun h => h.symm ▸ pd) (fun h => h.symm ▸ qd)
  have rg : 1<r := by omega
  let A := stays S (↑(N/p):ZMod N)
  let B := (S \ A).filter (fun x => x+((N/q:ℕ):ZMod N) ∈ S)
  let C := S \ (A ∪ B)
  have ab : Disjoint A B := disjoint_left.mpr
    fun _ x y => (mem_sdiff.mp (mem_filter.mp y).1).2 x
  have abc : Disjoint (A ∪ B) C := disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x
  have all : A ∪ B ∪ C = S := by
    ext x
    simp only [A,B,C,stays,mem_filter,mem_union,mem_sdiff]
    tauto
  have X : ∀ x ∈ A, ∀ y ∈ A, x-y ∉ units N := by
    intro x hx y hy
    exact no_cycle (proper hp.one_lt pd) us os (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have Y : ∀ x ∈ B, ∀ y ∈ B, x-y ∉ units N := by
    intro x hx y hy
    exact no_cycle (proper hq.one_lt qd) us os (mem_sdiff.mp (mem_filter.mp hx).1).1
      (mem_sdiff.mp (mem_filter.mp hy).1).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have rC (x) (hx : x ∈ C) : x.val % r=c.val % r := by
    obtain ⟨a,n⟩ := mem_sdiff.mp hx
    have left : x ∉ A := fun h => n (mem_union_left _ h)
    rcases hc x a with h|h|h
    · exact h
    · exact (left (mem_filter.mpr ⟨a,by simpa only [one_mul] using h 1⟩)).elim
    · exact (n (mem_union_right A (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,left⟩,
        by simpa only [one_mul] using h 1⟩))).elim
  have Z : ∀ x ∈ C, ∀ y ∈ C, x-y ∉ units N :=
    fun x hx y hy => coset rg rd ((rC x hx).trans (rC y hy).symm)
  have cut := bound all.subset ab abc X Y Z us os
  have sum := congrArg Finset.card all
  rw [card_union_of_disjoint abc,card_union_of_disjoint ab] at sum
  have tot : p*q*N.totient=(p-1)*(q-1)*(S.card*T.card) := by
    rw [sz,e]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    have cop := (Nat.coprime_primes hp hq).mpr lt.ne
    rw [Nat.totient_mul ((cop.pow_left _).pow_right _), Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq,pow_succ p,pow_succ q]
    ring
  refine arith hp hq gt lt spec st ht.1.card_pos ratio tot ?_ sum cut
  intro three
  subst p
  apply le_trans _ (pressure pd ht ut ot)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (stay_bound S _)) _

end CycleCount

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := CycleCount.exclude
