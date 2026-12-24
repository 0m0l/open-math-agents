import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# An interval for the directed prime count

For the order p^(l+2) q² r² with p odd, assume the r line condition
fails. Write H = p^(l+1) q r. Counting differences prime to pq and
at least one additional difference prime to p gives (q-1)r H < D_p.
Strictness at p gives D_p < qr H. The full population divisibility
theorem implies that the integer D_p / H is divisible by p.

The preliminary projection, singleton and reflection arguments
come from our earlier joint PowerLines proof.
-/

namespace PrimeStrict
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]


variable {q : ℕ} [Fact q.Prime]

private def mass (S : Finset (ZMod N)) (g : ZMod N →+* ZMod q) (i : ZMod q) :=
  ∑ y : ZMod N with g y = i, nu S y

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma h_ann (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (x : ZMod N) : x * (d:ZMod N) = 0 ↔ g x = 0 := by
  rw [vanish]
  conv => lhs; lhs; lhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [e,Nat.mul_comm d q]
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; exact NeZero.ne N e)
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun h => Nat.mul_dvd_mul_right h _⟩

private lemma count_formula (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (ht : IsFormallyDual S T) (sz : S.card = T.card)
    (same : ∀ i : ZMod q, i ≠ 0 → mass S g 1 = mass S g i) :
    S.card ^ 2 = q * mass S g 1 + S.card * nu T (d:ZMod N) := by
  let h := (d:ZMod N)
  let c (i : ZMod q) := chi N h (i.val:ZMod N)
  have reduce (y : ZMod N) (i : ZMod q) (a : g y = i) : chi N h y = c i := by
    have z : ((i.val:ZMod N)-y)*h = 0 := (h_ann g d e _).mpr (by simp [a])
    have u : chi N h ((i.val:ZMod N)-y) = 1 := by
      rw [chi_eq_exp_of_intCast h _ 0 (by rw [Int.cast_zero,z])]
      simp
    unfold c
    conv => rhs; arg 3; rw [← sub_add_cancel (i.val:ZMod N) y]
    rw [chi_add_right,u,one_mul]
  have nc : chi N h 1 ≠ 1 := by
    rw [chi_symm]
    apply chi_one_ne_one
    intro hz
    exact one_ne_zero (show (1:ZMod q) = 0 by
      simpa only [map_one] using (h_ann g d e 1).mp (by rw [one_mul]; exact hz))
  have ortho : ∑ i, c i = 0 := by
    have eq : chi N h 1 * ∑ i, c i = ∑ i, c i := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) c)
      refine sum_congr rfl fun i _ => ?_
      unfold c
      rw [← chi_add_right]
      exact reduce _ _ (by simp)
    exact (mul_eq_zero.mp (show (chi N h 1 - 1) * (∑ i, c i) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  have all : ∑ i, mass S g i = S.card ^ 2 := (sum_fiberwise univ g (nu S)).trans (sum_nu_eq S)
  have ident : (∑ i, (mass S g i : ℂ) * c i) + q * (mass S g 1 : ℂ) = (S.card:ℂ)^2 := by
    have z : ∑ i, (mass S g i : ℂ) * (c i - 1) =
        ∑ i : ZMod q, (mass S g 1 : ℂ) * (c i - 1) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i=0
      · simp [hi,c,chi_zero_right]
      · rw [same i hi]
    rw [← mul_sum,sum_sub_distrib,ortho,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at z
    simp_rw [mul_sub,mul_one] at z
    rw [sum_sub_distrib,← Nat.cast_sum,all,Nat.cast_pow] at z
    linear_combination z
  have E : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = ∑ i, (mass S g i : ℂ) * c i := by
    rw [norm_sq_sum_chi_eq,← sum_fiberwise univ g]
    refine sum_congr rfl fun i _ => ?_
    rw [mass,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun y hy => by rw [reduce y i (mem_filter.mp hy).2]
  have A := ht.2.2 h
  rw [← sz,sq (S.card:ℝ),mul_assoc] at A
  have B := mul_left_cancel₀ (by exact_mod_cast ht.1.card_pos.ne' : (S.card:ℝ) ≠ 0) A
  have C : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = (S.card:ℂ)*nu T h := by exact_mod_cast B
  rw [← E,C,add_comm] at ident
  exact_mod_cast ident.symm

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

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod q) (x : ZMod q) : ℤ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod q) (b : ZMod q) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℤ) else 0 := by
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

private lemma equi (a : ZMod N →+* ZMod q) (same : mass S a 0 = mass S a 1)
    (x : ZMod q) : pop S a x=pop S a (x-1) := by
  have E (b : ZMod q) : (∑ z, pop S a z * pop S a (z-b)) =
      (mass S a b : ℤ) := by
    rw [corr,differences (fun y => if a y=b then (1:ℤ) else 0),mass, sum_filter]
    simp
  have h : (∑ z, pop S a z * pop S a z) = ∑ z, pop S a z * pop S a (z-1) := by
    have e := E 0
    simp only [sub_zero] at e
    rw [e,E,same]
  have sh : (∑ z, pop S a (z-1) * pop S a (z-1)) = ∑ z, pop S a z * pop S a z := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-1)) (fun z => pop S a z * pop S a z)
  have ss : ∑ z, (pop S a z-pop S a (z-1))^2 = 0 := by
    simp_rw [sub_sq, pow_two]
    rw [sum_add_distrib,sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← mul_sum,sh,h]
    ring
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ss x (mem_univ _)
  nlinarith

private lemma first (a : ZMod N →+* ZMod q) (same : mass S a 0 = mass S a 1) :
    (∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y) = 0 := by
  let f (z : ZMod N) := if a z=1 then z else 0
  have eq : (∑ s ∈ S, ∑ t ∈ S, f (s-t)) =
      ∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y := by
    rw [differences f,sum_filter]
    simp [f,nsmul_eq_mul]
  rw [← eq]
  have e (s t : ZMod N) :
      f (s-t) = (if a t=a s-1 then s else 0) - (if a s=a t+1 then t else 0) := by
    have e1 : a t=a s-1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination -i
    have e2 : a s=a t+1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination i
    unfold f
    simp only [e1,e2]
    split <;> simp
  simp_rw [e, sum_sub_distrib]
  rw [sub_eq_zero]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have sh : pop S a (a s-1) = pop S a (a s+1) :=
    (equi a same (a s)).symm.trans (by simpa using (equi a same (a s+1)).symm)
  have he := congrArg (fun z : ℤ => (z:ZMod N)*s) sh
  simpa only [pop, Int.cast_sum, apply_ite (Int.cast (R:=ZMod N)), Int.cast_one, Int.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul] using he

private lemma reflected {p l : ℕ} (pp : p.Prime) (hp : 2<p)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (d : p ∣ N) (d2 : p^(l+1) ∣ N) :
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^(l+1)))
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    (∑ z ∈ P 1, (g z.1 - g z.2)) = ((P 1).card : ZMod (p^(l+1))) := by
  let : Fact p.Prime := ⟨pp⟩
  intro f g P
  have dp : p ∣ p^(l+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  let a := ZMod.castHom dp (ZMod p)
  let A := univ.filter fun y => a y = 1
  let h := fun z : ZMod N × ZMod N => g z.1 - g z.2
  have link (z) : a (h z) = f z.1 - f z.2 := by
    change a (g z.1 - g z.2) = _
    rw [map_sub,← RingHom.comp_apply,← RingHom.comp_apply,ZMod.castHom_comp]
  have mem (z) (hz : z ∈ P 1) : h z ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(link z).trans (mem_filter.mp hz).2⟩
  have freqA (y) (hy : y ∈ A) :
      ((P 1).filter (fun z => h z=y)).card = freq g S 1 := by
    have one : a y = 1 := (mem_filter.mp hy).2
    have unit : IsUnit y := by
      have eq : (y.val:ZMod p)=1 := by rw [← map_natCast a,ZMod.natCast_zmod_val,one]
      have cp := (ZMod.isUnit_iff_coprime y.val p).mp (by rw [eq]; exact isUnit_one)
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime y.val (p^(l+1))).mpr (cp.pow_right (l+1))
    rw [← equal d2 us y unit]
    unfold freq
    change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
    congr 1
    ext z
    simp only [P,mem_filter,map_sub,← link]
    change ((_ ∧ a (h z)=1) ∧ h z=y) ↔ _ ∧ h z=y
    grind
  have inv : ∑ y ∈ A, (2-y) = ∑ y ∈ A, y := by
    refine sum_bij' (fun y _ => 2-y) (fun y _ => 2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intros; abel
    · intros; abel
    · intros; rfl
  have mean : ∑ y ∈ A, y = (A.card : ZMod (p^(l+1))) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at inv
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr hp.ne
    have u := (ZMod.isUnit_iff_coprime 2 (p^(l+1))).mpr (cp.pow_right (l+1))
    apply u.mul_right_inj.mp
    push_cast
    linear_combination -inv
  have count : (P 1).card = A.card * freq g S 1 := by
    rw [card_eq_sum_card_fiberwise mem,← smul_eq_mul,← sum_const]
    exact sum_congr rfl freqA
  change ∑ z ∈ P 1, h z = _
  rw [← sum_fiberwise_of_maps_to mem h,count,Nat.cast_mul,mul_comm,← mean,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← freqA y hy,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => (mem_filter.mp hz).2


theorem strict :
    ∀ (N p l k : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p → ¬p ∣ k →
    N=p^(l+1)*k → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    S.card=T.card → S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d : p∣N), let f := ZMod.castHom d (ZMod p)
    p*((S ×ˢ S).filter fun z => f z.1-f z.2=1).card < N := by
  intro N p l k _ _ hp gt np e S T hd sc card us d f
  let : Fact p.Prime := ⟨hp⟩
  have fm (u) : freq f S u = mass S f u := by rw [fibers,mass,sum_filter]
  have same (u : ZMod p) (hu : u ≠ 0) : mass S f 1 = mass S f u := by
    rw [← fm,← fm]
    exact (equal d us u (isUnit_iff_ne_zero.mpr hu)).symm
  have sq : S.card^2=N := by rw [pow_two,sc];rwa [sc] at card
  have eq := count_formula f (N/p) (Nat.div_mul_cancel d).symm hd sc same
  rw [sq] at eq
  have fe : ((S ×ˢ S).filter fun z => f z.1-f z.2=1).card = mass S f 1 := by
    simpa only [freq,map_sub] using fm 1
  rw [fe]
  refine lt_of_le_of_ne (by omega) ?_
  intro full
  have bal : mass S f 0 = mass S f 1 := by
    have eq : ∑ i, mass S f i = N := (sum_fiberwise univ f (nu S)).trans ((sum_nu_eq S).trans sq)
    have con : ∑ _i : ZMod p, mass S f 1 = N := by
      rw [sum_const,card_univ,ZMod.card,smul_eq_mul,full]
    rw [← add_sum_erase _ _ (mem_univ (0:ZMod p))] at eq con
    have rest : (∑ i ∈ univ.erase 0, mass S f i) = ∑ _i ∈ (univ : Finset (ZMod p)).erase 0, mass S f 1 :=
      sum_congr rfl fun i hi => (same i (mem_erase.mp hi).1).symm
    rw [rest] at eq
    exact add_right_cancel (eq.trans con.symm)
  have dp : p^(l+1)∣N := ⟨k,e⟩
  let g := ZMod.castHom dp (ZMod (p^(l+1)))
  have moment := reflected hp gt us d dp
  dsimp only at moment
  rw [fe] at moment
  have z : (∑ t ∈ S ×ˢ S with f t.1 - f t.2 = 1, (t.1-t.2))= (0:ZMod N) := by
    rw [sum_filter,sum_product]
    conv => rhs; rw [← first f bal,sum_filter]
    simpa only [map_sub,nsmul_eq_mul,mul_ite,mul_zero] using
      (differences (S:=S) (fun u => if f u=1 then u else 0))
  have v := congrArg g z
  rw [map_sum,map_zero] at v
  simp only [map_sub] at v
  have dv := (ZMod.natCast_eq_zero_iff (mass S f 1) (p^(l+1))).mp (moment.symm.trans v)
  have id : mass S f 1 = p^l*k := Nat.eq_of_mul_eq_mul_left hp.pos
    (full.trans (e.trans (by rw [pow_succ];ring)))
  rw [id,pow_succ] at dv
  exact np (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) dv)

end PrimeStrict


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


namespace PowerLines
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

omit [NeZero N] in
private lemma split (i j : ℕ) : U S (i*j) = U S i ∩ U S j := by
  ext z
  simp only [U,mem_filter,mem_inter,Nat.coprime_mul_iff_right]
  tauto

private lemma size (d : M ∣ N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    (U S M).card = M.totient * freq (ZMod.castHom d (ZMod M)) S 1 := by
  classical
  let f := ZMod.castHom d (ZMod M)
  let A := univ.image fun u : (ZMod M)ˣ => (u:ZMod M)
  have sizeA : A.card = M.totient := by
    unfold A
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  have ok (x : ZMod N) : x.val.Coprime M ↔ f x ∈ A := by
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val]
    exact ⟨fun h => mem_image.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩,fun h => by
      obtain ⟨u,_,e⟩ := mem_image.mp h
      rw [← e]
      exact u.isUnit⟩
  rw [card_eq_sum_card_fiberwise (s:=U S M) (t:=A) (f:=fun z => f (z.1-z.2))
    (fun z hz => (ok _).mp (mem_filter.mp hz).2), ← sizeA, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  rw [← equal d us u u.isUnit]
  unfold freq
  change _=((S ×ˢ S).filter fun z => f (z.1-z.2)=↑u).card
  congr 1
  ext z
  simp only [U,mem_filter,ok]
  have v : (u:ZMod M) ∈ A := mem_image_of_mem _ (mem_univ u)
  grind

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ)*x=(a : ℂ)) : b ∣ a := by
  let q : ℚ := (a:ℚ)/b
  have ne : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q=x := by
    simp only [q,map_div₀,map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm,h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R:=ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b:ℚ) * (z:ℚ) = (a:ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast e.symm⟩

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

private lemma dual_div (d : M ∣ N) (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (a : ZMod M) :
    S.card ∣ M*freq (ZMod.castHom d (ZMod M)) S a := by
  let f := ZMod.castHom d (ZMod M)
  let k := fun t : ZMod M => ((N/M*t.val:ℕ):ZMod N)
  have id (t : ZMod M) :
      (S.card:ℂ)*nu T (k t) = ∑ y : ZMod N, (nu S y:ℂ)*chi M t (f y) := by
    have eq := hd.2.2 (k t)
    rw [← sz,sq (S.card:ℝ),mul_assoc] at eq
    have h := mul_left_cancel₀ (by exact_mod_cast hd.1.card_pos.ne' : (S.card:ℝ) ≠ 0) eq
    have h1 : (S.card:ℂ)*nu T (k t) = ((‖∑ s ∈ S, chi N (k t) s‖:ℝ):ℂ)^2 := by
      exact_mod_cast h.symm
    rw [h1,norm_sq_sum_chi_eq]
    exact sum_congr rfl fun y _ => by rw [show chi N (k t) y=chi M t (f y) from wave d t y]
  apply integer_test hd.1.card_pos (∑ t, (nu T (k t):ℂ)*chi M t (-a))
  · apply IsIntegral.sum
    intro t _
    apply (isIntegral_natCast _).mul
    apply IsIntegral.of_pow (NeZero.pos M)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,id,Finset.sum_mul,mul_assoc,← chi_add_right]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [fibers,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (nu S y:ℂ)*(if f y=a then (M:ℂ) else 0)=
    (M:ℂ)*((if f y=a then nu S y else 0:ℕ):ℂ)
  split <;> simp [mul_comm]


private lemma step {P L k : ℕ} (dm : M∣N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (eq : U S M=U S P) (tot : M.totient=P.totient*L)
    (co : k.Coprime M) (dk : k∣S.card) :
    ∃ b, (U S P).card=P.totient * L * k * b := by
  obtain ⟨b,h⟩ := co.dvd_of_dvd_mul_left (dk.trans (dual_div dm hd sz 1))
  exact ⟨b,by rw [← eq,size dm us,tot,h];ring⟩

omit [NeZero N] in
private lemma strict_pair {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (bad : ¬∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val) :
    (U S (p*q*r)).card < (U S (p*q)).card := by
  rw [split]
  apply card_lt_card
  refine ⟨inter_subset_left,?_⟩
  push Not at bad
  obtain ⟨a,ha,b,hb,dr,dp,dq⟩ := bad
  intro inc
  have mem : (a,b) ∈ U S (p*q) := by
    rw [split]
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(hp.coprime_iff_not_dvd.mpr dp).symm⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(hq.coprime_iff_not_dvd.mpr dq).symm⟩⟩
  exact hr.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp (inc mem)).2).2.symm dr

omit [NeZero N] in
private lemma supp (p l : ℕ) : U S (p^(l+1))= U S p := by
  ext z
  simp only [U,mem_filter,Nat.coprime_pow_right_iff (Nat.succ_pos l)]

private lemma mulcount {p q r l : ℕ} (hp : p.Prime) (hq : q.Prime) (_hr : r.Prime)
    (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r)
    (e : N=p^(l+1)*q^2*r^2) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (hd : IsFormallyDual S T) (sz : S.card=T.card) (dr : r ∣ S.card) :
    ∃ b, (U S (p*q)).card=(p-1)*(q-1)*(p^l*q*r)*b := by
  have : NeZero (p^(l+1)*q^2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have dm : p^(l+1)*q^2∣N := ⟨_,e⟩
  have eq : U S (p^(l+1)*q^2)=U S (p*q) := by
    rw [split,split p q,supp,supp q 1]
  have tot : (p^(l+1)*q^2).totient=(p*q).totient*(p^l*q) := by
    rw [Nat.totient_mul (pq.pow _ _),Nat.totient_mul pq,Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq,Nat.totient_prime hp,Nat.totient_prime hq]
    ring
  obtain ⟨b,hb⟩ := step dm us hd sz eq tot ((pr.pow_left _).mul_left (qr.pow_left _)).symm dr
  exact ⟨b,by
    rw [hb,Nat.totient_mul pq,Nat.totient_prime hp,Nat.totient_prime hq]
    ring⟩



private lemma whole {p l : ℕ} [NeZero p] (hp : p.Prime)
    (pop : ∀ d : ℕ, p^d∣S.card → ∀ i : ℕ, p^d∣(S.filter fun y => y.val%p=i).card)
    (dv : p^l∣S.card*S.card) (dp : p∣N) (hs : S.card≠0) :
    p^l ∣ freq (ZMod.castHom dp (ZMod p)) S 1 := by
  let f := ZMod.castHom dp (ZMod p)
  let d := S.card.factorization p
  have div : p^d ∣ S.card := (hp.pow_dvd_iff_le_factorization hs).mpr le_rfl
  have le : l≤d+d := by
    have e := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hs hs)).mp dv
    rw [Nat.factorization_mul hs hs,Finsupp.add_apply] at e
    exact e
  have pop' (i : ZMod p) : p^d ∣ (S.filter fun y => f y=i).card := by
    have e : (S.filter fun y => f y=i)=(S.filter fun y => y.val%p=i.val) := by
      ext y
      simp only [mem_filter]
      have h : (y.val:ZMod p)=f y := by rw [← map_natCast f,ZMod.natCast_zmod_val]
      rw [← h]
      refine and_congr_right fun _ => ⟨fun g => by rw [← g,ZMod.val_natCast],fun g => ?_⟩
      rw [← ZMod.natCast_mod y.val p,g,ZMod.natCast_zmod_val]
    rw [e]
    exact pop d div i.val
  let A := (S ×ˢ S).filter fun z => f (z.1-z.2)=1
  change p^l∣A.card
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=fun z => f z.1)
    (fun z _ => mem_univ _)]
  refine dvd_sum fun i _ => ?_
  have e : (A.filter fun z => f z.1=i) =
      (S.filter fun x => f x=i) ×ˢ (S.filter fun x => f x=i-1) := by
    ext z
    have j : f z.1=i → (f z.1-f z.2=1 ↔ f z.2=i-1) := by
      intro t
      rw [t]
      constructor <;> intro k <;> linear_combination -k
    simp only [A,mem_filter,mem_product,map_sub]
    grind
  rw [e,card_product]
  apply (pow_dvd_pow p le).trans
  rw [pow_add]
  exact Nat.mul_dvd_mul (pop' i) (pop' _)

omit [NeZero N] in
private lemma lower {p q r H : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (one : ∃ x ∈ S, ∃ y ∈ S, q*r ∣ (x-y).val ∧ ¬ p ∣ (x-y).val)
    (h1 : ¬∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val)
    (full : (U S (p*q*r)).card=(p-1)*(q-1)*(r-1)*H)
    (l : ∃ n, (U S (p*q)).card=(p-1)*(q-1)*H*n)
    (n : ℕ) (un : (U S p).card=(p-1)*H*n) :
    (q-1)*r<n := by
  obtain ⟨x,xe⟩ := l
  have lx := strict_pair hp hq hr h1
  rw [full,xe,mul_right_comm _ (r-1) H] at lx
  have dx := lt_of_mul_lt_mul_left lx (Nat.zero_le _)
  have bd : (U S (p*q)).card < (U S p).card := by
    rw [split p q]
    apply card_lt_card
    refine ⟨inter_subset_left,?_⟩
    obtain ⟨x,hx,y,hy,d,h⟩ := one
    intro inc
    have m : (x,y) ∈ U S p := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
      (hp.coprime_iff_not_dvd.mpr h).symm⟩
    exact hq.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp (inc m)).2).2.symm
      ((dvd_mul_right q r).trans d)
  rw [xe,un] at bd
  have bv := lt_of_le_of_lt (Nat.mul_le_mul_left ((p-1)*(q-1)*H) (show r≤x by omega)) bd
  rw [mul_right_comm (p-1) (q-1) H,mul_assoc ((p-1)*H)] at bv
  exact lt_of_mul_lt_mul_left bv (Nat.zero_le _)

theorem window :
    ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    q*r∣S.card → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ d : ℕ, p^d∣S.card → ∀ i : ℕ, p^d∣(S.filter fun y => y.val%p=i).card) →
    (¬∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    ∃ n : ℕ, (q-1)*r<n ∧ n<q*r ∧ p∣n := by
  intro N p q r l _ hp hq hr pq pr qr odd e S T hd sz card div un us ut pop no
  have a := (Nat.coprime_primes hp hq).mpr pq
  have b := (Nat.coprime_primes hp hr).mpr pr
  have c := (Nat.coprime_primes hq hr).mpr qr
  have one := PowerSingle.power_single N p (q*r) (p^l) hp (a.mul_right b)
    (by rw [e,pow_add];ring) T S (isFormallyDual_symm hd) ut
  have : NeZero p := ⟨hp.ne_zero⟩
  have d : p^(l+2)∣N := ⟨q^2*r^2,e.trans (mul_assoc ..)⟩
  have dp := (dvd_pow_self _ (by omega : l+2≠0)).trans d
  have eq : (p^(l+2)).totient=p.totient*p^(l+1) := by
    rw [Nat.totient_prime_pow_succ hp,Nat.totient_prime hp,mul_comm]
  obtain ⟨n,hn⟩ := step d us hd sz (supp _ _) eq ((a.mul_right b).pow_left _).symm div
  have form : (U S p).card=(p-1)*(p^(l+1)*q*r)*n := by rw [hn,Nat.totient_prime hp];ring

  have E : N=p^(l+1+1)*(q*r)^2 := by rw [e];ring
  have v := PrimeStrict.strict N p (l+1) ((q*r)^2) hp odd
    (hp.coprime_iff_not_dvd.mp ((a.mul_right b).pow_right _)) E S T hd sz card us dp
  have link : freq (ZMod.castHom dp (ZMod p)) S 1=p^(l+1)*q*r*n := by
    rw [size dp us,Nat.totient_prime hp, mul_assoc (p-1)] at form
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) form
  simp only [freq,map_sub] at link
  dsimp only at v
  rw [link] at v
  have z : p*(p^(l+1)*q*r)*n < p*(p^(l+1)*q*r)*(q*r) := by
    rw [mul_assoc p _ n]
    exact v.trans_eq (by rw [E,pow_succ p (l+1)];ring)
  refine ⟨n,?_,lt_of_mul_lt_mul_left z (Nat.zero_le _),?_⟩
  · refine lower (H:=p^(l+1)*q*r) hp hq hr one no ?_
      (mulcount hp hq hr a b c e us hd sz ((dvd_mul_left r q).trans div)) n form
    have eq : U S N=U S (p*q*r) := by
      conv => lhs; arg 2; rw [e]
      rw [split,split,split (p*q) r,split p q,supp,supp q 1,supp r 1]
    have f : freq (ZMod.castHom (dvd_refl N) (ZMod N)) S 1=1 := by rw [fibers];simp [un]
    rw [← eq,size (dvd_refl N) us,f,mul_one]
    conv => lhs; arg 1; rw [e]
    rw [Nat.totient_mul ((b.pow _ _).mul_left (c.pow _ _)),Nat.totient_mul (a.pow _ _),
      Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr]
    ring
  · have dv : p^(l+2)∣S.card*S.card := by rw [← sz] at card; rwa [card]
    have w := whole hp pop dv dp hd.1.card_pos.ne'
    simp only [freq,map_sub] at w
    rw [link,pow_succ p (l+1)] at w
    have m : p^(l+1)*p∣p^(l+1)*(q*r*n) := by simpa only [mul_assoc] using w
    exact (a.mul_right b).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) m)

end PowerLines

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := PowerLines.window
