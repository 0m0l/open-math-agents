import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R3
import Mathlib

/-!
# Large prime squares in logarithmic windows for Erdős 208

For @MBimrose's R3.H2, take L = ceil(log₂ x). Call an integer a hit
if it is divisible by p² for a prime p > L. We give two results.

* Unconditionally, among starts x < N at most 39 N / ceil(log₂ N)
  fail the required strict bound, for N ≥ 2^32. In particular the
  exceptional starts have density zero. A separate odd-divisor bound
  shows that the windows containing at most 1.309 L squarefree values
  also have exceptional starts of density zero.
* To obtain the pointwise conclusion it suffices to bound two families
  of distinct left endpoints of near pairs. Both bounds remain open.

For the second result, round x down to a multiple X of L and put
Y = X + 9L. All L possible original windows fit into (X,Y]. In each
block of eight positions at most one hit has no later hit within seven
steps. For a pair u = a p² < v = b q² at this distance, either
(pq)² ≤ Y, in which case both primes are at most sqrt(Y)/(L+1),
or ab < Y. In the first case reconstruct u from X modulo p².
In the second case reconstruct p as floor(sqrt(X/a)) + 1. The two
image sets count positions only once within each family.

If each family has at most L/3 distinct starts, at most 5L/3 positions
are hit in the original window. This is strictly below 1.691 L.
The density estimates do not assume either of the pointwise hypotheses.
-/

namespace SquarePairs
open Finset Filter Topology

/- Pack the left endpoints that do not have a nearby successor. -/
/-- An 8L-window contains at most L elements of a set with spacing at least eight. -/
theorem spaced_card {x L : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioc x (x + 8*L))
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u < v → u + 8 ≤ v) : S.card ≤ L := by
  let f := fun y : ℕ => (y-x-1)/8
  have mem (y : ℕ) (hy : y ∈ S) : f y ∈ range L := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (hs hy)
    rw [mem_range]
    unfold f
    omega
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro u hu v hv he
    obtain ⟨hu',_⟩ := mem_Ioc.mp (hs hu)
    obtain ⟨hv',_⟩ := mem_Ioc.mp (hs hv)
    unfold f at he
    rcases lt_trichotomy u v with h|h|h
    · have := hsep u hu v hv h
      omega
    · exact h
    · have := hsep v hv u hu h
      omega
  simpa using card_le_card_of_injOn f mem inj

/-- It suffices to count distinct left endpoints of pairs at distance at most seven. -/
theorem paired_cover {x L : ℕ} {A U V : Finset ℕ} (ha : A ⊆ Ioc x (x + 8*L))
    (cover : ∀ u ∈ A, ∀ v ∈ A, u < v → v ≤ u+7 → u ∈ U ∨ u ∈ V) :
    A.card ≤ L + U.card + V.card := by
  have hsmall : (A \ (U ∪ V)).card ≤ L := by
    refine spaced_card (x:=x) (fun _ h => ha (mem_sdiff.mp h).1) ?_
    intro u hu v hv huv
    obtain ⟨hua,hout⟩ := mem_sdiff.mp hu
    by_contra! h
    exact hout (mem_union.mpr (cover u hua v (mem_sdiff.mp hv).1 huv (by omega)))
  have hsub : A ⊆ (A \ (U ∪ V)) ∪ (U ∪ V) := by
    intro u hu
    by_cases h : u ∈ U ∪ V
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (by rw [add_assoc]; exact Nat.add_le_add hsmall (card_union_le _ _)))

/- Uniqueness of either factor when the other is fixed. -/
theorem fixed_square {x L u v p : ℕ} (hL : 8 ≤ L) (hp : L < p)
    (hu : u ∈ Ioc x (x + 8*L)) (hv : v ∈ Ioc x (x + 8*L))
    (hdu : p*p ∣ u) (hdv : p*p ∣ v) : u = v := by
  have hpp : 8*L ≤ p*p := Nat.mul_le_mul (hL.trans hp.le) hp.le
  obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_Ioc.mp hv
  rcases lt_trichotomy u v with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hdv hdu)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hdu hdv)
    omega

theorem next_outside {x L a p q : ℕ} (hx : (4*L)^2 ≤ x)
    (hu : x < a*p^2) (hpq : p < q) : x + 8*L < a*q^2 := by
  have ha : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, zero_mul] at hu
    omega
  have hbig : 4*L < a*p := by
    have h := Nat.mul_le_mul_right (p^2) (show a ≤ a^2 by nlinarith)
    rw [← mul_pow] at h
    by_contra! hle
    exact (hx.trans_lt (hu.trans_le h)).not_ge (Nat.pow_le_pow_left hle 2)
  have hq := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hpq 2)
  nlinarith

theorem fixed_cofactor {x L a p q : ℕ} (hx : (4*L)^2 ≤ x)
    (hu : a*p^2 ∈ Ioc x (x + 8*L)) (hv : a*q^2 ∈ Ioc x (x + 8*L)) : p = q := by
  obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_Ioc.mp hv
  rcases lt_trichotomy p q with h|h|h
  · exact ((next_outside hx hu₁ h).not_ge hv₂).elim
  · exact h
  · exact ((next_outside hx hv₁ h).not_ge hu₂).elim

theorem cofactor_product {Y a b p q : ℕ}
    (hu : a*p^2 ≤ Y) (hv : b*q^2 ≤ Y) (hbig : Y < (p*q)^2) : a*b < Y ∨ Y = 0 := by
  by_cases hy : Y = 0
  · exact Or.inr hy
  left
  have hh : a*b*(p*q)^2 ≤ Y*Y := by
    rw [mul_pow, mul_mul_mul_comm a b]
    exact Nat.mul_le_mul hu hv
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_left hbig (Nat.pos_of_ne_zero hy)).not_ge
    ((Nat.mul_le_mul_right _ h).trans hh)

/- Reconstruct candidates in the padded window. -/
theorem prime_offset {X L u p : ℕ} (hL : 8 ≤ L) (hp : L < p)
    (hu : u ∈ Ioc X (X+9*L)) (hd : p*p ∣ u) :
    X + (p*p - X % (p*p)) = u := by
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hu
  have hw : 9*L < p*p := by nlinarith
  generalize he : p*p = d at *
  obtain ⟨k, rfl⟩ := hd
  have hmod := Nat.mod_add_div X d
  have hm := Nat.mod_lt X (show 0 < d by omega)
  have hk : k = X / d + 1 := by
    by_contra h
    rcases show k ≤ X / d ∨ X / d + 2 ≤ k by omega with h' | h'
    · have := Nat.mul_le_mul_left d h'
      omega
    · have hh := Nat.mul_le_mul_left d h'
      rw [Nat.mul_add] at hh
      omega
  rw [hk, Nat.mul_add, Nat.mul_one]
  omega

theorem cofactor_offset {X L a p : ℕ} (hx : (5*L)^2 ≤ X)
    (hu : a*p^2 ∈ Ioc X (X+9*L)) : Nat.sqrt (X/a) + 1 = p := by
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hu
  have ha : 0 < a := by by_contra! h; simp [show a = 0 by omega] at hl
  cases p with
  | zero => simp at hl
  | succ q =>
    have hi : Nat.sqrt (X/a) < q+1 := by
      apply Nat.sqrt_lt.mpr
      apply (Nat.div_lt_iff_lt_mul ha).mpr
      nlinarith
    have lo : q ≤ Nat.sqrt (X/a) := by
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le ha).mpr
      by_contra! h
      have hs : (5*L)^2 < (a*q)^2 := by
        nlinarith [Nat.mul_le_mul_right (q^2) (show a ≤ a^2 by nlinarith)]
      have hb : 5*L < a*q := by
        by_contra! hle
        exact (not_lt_of_ge (Nat.pow_le_pow_left hle 2)) hs
      nlinarith
    omega

/- The two explicit families of near pairs suffice for any contained window. -/
theorem small_index {L Y p q : ℕ} (hq : L < q) (h : (p*q)^2 ≤ Y) :
    p ≤ Nat.sqrt Y / (L+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  exact (Nat.mul_le_mul_left p hq).trans (Nat.le_sqrt.mpr (by simpa [sq] using h))

theorem recover_cofactor {X L u p : ℕ} (hx : (5*L)^2 ≤ X)
    (hp : L < p) (hpr : p.Prime) (hu : u ∈ Ioc X (X+9*L)) (hd : p*p ∣ u) :
    let Y := X + 9*L
    let s := fun a : ℕ => Nat.sqrt (X/a) + 1
    let t := fun a : ℕ => a * (s a)^2
    let C := (Icc 1 (Y / (L+1)^2)).filter (fun a => L < s a ∧ (s a).Prime ∧ t a ≤ Y)
    ∃ a ∈ C, t a = u ∧ a*p^2 = u ∧ s a = p := by
  intro Y s t C
  obtain ⟨a,ha⟩ := hd
  have hu' : a*p^2 = u := by rw [ha,sq,mul_comm a]
  have hf : s a = p := cofactor_offset hx (hu' ▸ hu : a*p^2 ∈ Ioc X (X+9*L))
  have ht : t a = u := by unfold t; rw [hf,hu']
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hu
  have ha1 : 1 ≤ a := by
    by_contra! hz
    rw [show a = 0 by omega, zero_mul] at hu'
    omega
  have ha2 : a ≤ Y / (L+1)^2 := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (L+1)^2)).mpr
    exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hp 2)).trans (hu'.trans_le hi)
  refine ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1,ha2⟩,?_,?_,?_⟩,ht,hu',hf⟩
  · rwa [hf]
  · rwa [hf]
  · rwa [ht]

theorem transfer {x L X : ℕ} (hl : 8 ≤ L) (hx : (5*L)^2 ≤ X)
    (hx₁ : X ≤ x) (hx₂ : x < X+L) :
    let Y := X + 9*L
    let r := fun p : ℕ => X + (p*p - X % (p*p))
    let D := (Ioc L (Nat.sqrt Y / (L+1))).filter (fun p => p.Prime ∧ r p ≤ Y)
    let U := (D.filter (fun p => ∃ q ∈ D, (p*q)^2 ≤ Y ∧
      r p < r q ∧ r q ≤ r p + 7)).image r
    let s := fun a : ℕ => Nat.sqrt (X/a) + 1
    let t := fun a : ℕ => a * (s a)^2
    let C := (Icc 1 (Y / (L+1)^2)).filter (fun a => L < s a ∧ (s a).Prime ∧ t a ≤ Y)
    let V := (C.filter (fun a => ∃ b ∈ C, a*b < Y ∧ Y < (s a * s b)^2 ∧
      t a < t b ∧ t b ≤ t a + 7)).image t
    ((Ioc x (x + 8*L)).filter (fun y =>
      ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card ≤
      L + U.card + V.card := by
  intro Y r D U s t C V
  apply paired_cover (x:=x) (L:=L) (filter_subset _ _)
  intro u hu v hv huv hg
  obtain ⟨hu,p,hp,hpr,hdu⟩ := mem_filter.mp hu
  obtain ⟨hv,q,hq,hqr,hdv⟩ := mem_filter.mp hv
  have hpl := (mem_Ioc.mp hp).1
  have hql := (mem_Ioc.mp hq).1
  have pad : Ioc x (x+8*L) ⊆ Ioc X Y := by
    intro w hw
    obtain ⟨lw,rw⟩ := mem_Ioc.mp hw
    exact mem_Ioc.mpr ⟨hx₁.trans_lt lw,by unfold Y; omega⟩
  have hup := pad hu
  have hvp := pad hv
  by_cases h : (p*q)^2 ≤ Y
  · left
    have eu : r p = u := prime_offset hl hpl hup hdu
    have ev : r q = v := prime_offset hl hql hvp hdv
    have dp : p ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpl,small_index hql h⟩,
      hpr,eu.trans_le (mem_Ioc.mp hup).2⟩
    have dq : q ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hql,small_index hpl (by rwa [mul_comm])⟩,
      hqr,ev.trans_le (mem_Ioc.mp hvp).2⟩
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨dp,q,dq,h,by rwa [eu,ev],by rwa [eu,ev]⟩,eu⟩
  · right
    obtain ⟨a,ha,ea,ua,sa⟩ := recover_cofactor hx hpl hpr hup hdu
    obtain ⟨b,hb,eb,vb,sb⟩ := recover_cofactor hx hql hqr hvp hdv
    have ab : a*b < Y := (cofactor_product (ua.trans_le (mem_Ioc.mp hup).2)
      (vb.trans_le (mem_Ioc.mp hvp).2) (lt_of_not_ge h)).resolve_right (by unfold Y; omega)
    change t a = u at ea
    change t b = v at eb
    have hbig : Y < (s a * s b)^2 := by
      change s a = p at sa
      change s b = q at sb
      rw [sa,sb]
      exact lt_of_not_ge h
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,b,hb,ab,hbig,
      by rwa [ea,eb],by rwa [ea,eb]⟩,ea⟩

/- An integral telescoping bound for all square divisors above a cutoff. -/
theorem tail_step (N k : ℕ) (hk : 0 < k) :
    N / ((k+1)*(k+1)) + N / (k+1) ≤ N / k := by
  let q := N / ((k+1)*(k+1))
  have h : q * k ≤ N / (k+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left q (Nat.mul_le_mul_right (k+1) (Nat.le_succ k)))
      (Nat.div_mul_le_self _ _)
  apply (Nat.le_div_iff_mul_le hk).2
  rw [Nat.add_mul]
  have hh := Nat.div_mul_le_self N (k+1)
  rw [Nat.mul_add, Nat.mul_one] at hh
  change q * k + _ ≤ N
  omega

theorem tail_sum (N L : ℕ) (hL : 0 < L) (b : ℕ) (hb : L ≤ b) :
    (∑ p ∈ Ioc L b, N / (p*p)) + N / b ≤ N / L := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk, Nat.add_assoc]
    exact le_trans (Nat.add_le_add_left (tail_step N k (by omega)) _) ih

theorem tail_count {L N : ℕ} (hL : 0 < L) :
    L * ((Icc 1 N).filter (fun y => ∃ p ∈ Ioc L N, p*p ∣ y)).card ≤ N := by
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hL]
  let s := fun p : ℕ => (Icc 1 N).filter (fun y => p*p ∣ y)
  calc
    _ ≤ ((Ioc L N).biUnion s).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hy, p, hp, hd⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, hd⟩⟩
    _ ≤ ∑ p ∈ Ioc L N, (s p).card := card_biUnion_le
    _ ≤ ∑ p ∈ Ioc L N, N / (p*p) := by
      apply sum_le_sum
      intro p _hp

      suffices (s p).card ≤ (Icc 1 (N / (p*p))).card by simpa [Nat.card_Icc]
      apply card_le_card_of_injOn (fun y => y / (p*p))
      · intro y hy
        obtain ⟨hy, hd⟩ := mem_filter.mp hy
        obtain ⟨h1, h2⟩ := mem_Icc.mp hy
        apply mem_Icc.mpr
        refine ⟨?_, Nat.div_le_div_right h2⟩
        by_contra! hz
        have he := Nat.div_mul_cancel hd
        rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz), Nat.zero_mul] at he
        omega
      · intro x hx y hy he
        exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
          ((congrArg (fun z => z * (p*p)) he).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
    _ ≤ N / L := by
      by_cases h : L ≤ N
      · exact le_trans (Nat.le_add_right _ _) (tail_sum N L hL N h)
      · simp [Ioc_eq_empty_of_le (le_of_not_ge h)]

/- Interchange the two sums over starts and hits. -/
theorem incidence (N W : ℕ) (S : Finset ℕ) :
    ∑ x ∈ range N, ((Ioc x (x+W)) ∩ S).card ≤ W * S.card := by
  have row (x : ℕ) : ((Ioc x (x+W)) ∩ S).card =
      ∑ y ∈ S, if y ∈ Ioc x (x+W) then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext y
    simp [and_comm]
  simp_rw [row]
  rw [sum_comm, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hsub : ((range N).filter fun x => y ∈ Ioc x (x+W)) ⊆ Ico (y-W) y := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hx).2
    exact mem_Ico.mpr ⟨by omega,h₁⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

theorem exceptional_incidence (N W t : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ range N, f x ≤ ((Ioc x (x+W)) ∩ S).card) :
    t * ((range N).filter (fun x => t ≤ 1000 * f x)).card ≤ 1000 * (W * S.card) := by
  let E := (range N).filter (fun x => t ≤ 1000 * f x)
  calc
    _ = ∑ _x ∈ E, t := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ x ∈ E, 1000 * f x := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ x ∈ range N, 1000 * f x := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum hf).trans (incidence N W S))

/- An unconditional estimate at any fixed length. -/
/-- At fixed scale L, only a fraction O(1/L) of starts can fail the desired bound. -/
theorem exceptional_count {L N : ℕ} (hL : 0 < L) :
    let f := fun x : ℕ => ((Ioc x (x + 8*L)).filter (fun y =>
      ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card
    1691 * L * ((range N).filter (fun x => 1691 * L ≤ 1000 * f x)).card ≤
      8000 * (N + 8*L) := by
  intro f
  let S := (Icc 1 (N+8*L)).filter (fun y => ∃ p ∈ Ioc L (N+8*L), p*p ∣ y)
  have sub : ∀ x ∈ range N, f x ≤ ((Ioc x (x+8*L)) ∩ S).card := by
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨hw,p,hp,_,hd⟩ := mem_filter.mp hy
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hw
    obtain ⟨pl,ph⟩ := mem_Ioc.mp hp
    have h := mem_range.mp hx
    have pp := ph.trans (Nat.sqrt_le_self _)
    exact mem_inter.mpr ⟨hw,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      p,mem_Ioc.mpr ⟨pl,by omega⟩,hd⟩⟩
  refine (exceptional_incidence N (8*L) (1691*L) S f sub).trans ?_
  have h : L * S.card ≤ N + 8*L := tail_count hL
  calc
    _ = 8000 * (L*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

/- Control the initial segment in a dyadic decomposition. -/
theorem half_growth (J : ℕ) (h : 16 ≤ J) : 4 * (2 * J + 1) ≤ 2^J := by
  induction J, h using Nat.le_induction with
  | base => norm_num
  | succ J h ih =>
    rw [pow_succ]
    omega

theorem small_part {K N : ℕ} (hk : 32 ≤ K) (hn : 2^K < N*2) :
    K * (2^(K/2) + 1) ≤ N ∧ 8*K ≤ N := by
  have hg := half_growth (K/2) (by omega)
  have hK : 4*K ≤ 2^(K/2) := by omega
  have hs : 2^(K/2) * 2^(K/2) < N*2 := by
    rw [← pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hn
  have hu : K * (2^(K/2) + 1) ≤ N := by
    nlinarith [Nat.mul_le_mul_right (2^(K/2)) hK,
      Nat.mul_le_mul_left K (show 1 ≤ 2^(K/2) by omega)]
  exact ⟨hu, le_trans (by rw [mul_comm 8]; exact Nat.mul_le_mul_left K (by omega)) hu⟩

/- Allow the length to vary from one starting point to another. -/
theorem scale_growth (L : ℕ) (h : 16 ≤ L) :
    (5 * L)^2 ≤ 2^(L-2) := by
  induction L, h using Nat.le_induction with
  | base => norm_num
  | succ L h ih =>
    rw [show L + 1 - 2 = L - 2 + 1 by omega, pow_succ 2 (L-2)]
    nlinarith [Nat.sub_add_cancel h, Nat.mul_le_mul_left L h]

theorem scale_log (x : ℕ) (hx : 1 ≤ x) :
    let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
    x ≤ 2^L ∧ 2^L < x * 2 := by
  let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0 : ℝ) < x := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : Real.log x / Real.log 2 ≤ (L : ℝ) := by
    rw [show Real.log x / Real.log 2 = (1 / Real.log 2) * Real.log x by ring]
    exact Nat.le_ceil _
  have hhi : (L : ℝ) < Real.log x / Real.log 2 + 1 := by
    rw [show Real.log x / Real.log 2 = (1 / Real.log 2) * Real.log x by ring]
    exact Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hx'))
  have hu : (x : ℝ) ≤ 2^L := by
    apply (Real.log_le_log_iff hp (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h2).mp hlo
  have hd : (2 : ℝ)^L < x * 2 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul hp.ne' (by norm_num)]
    have ht := (lt_div_iff₀ h2).mp (show (L : ℝ) - 1 < Real.log x / Real.log 2 by linarith)
    linarith
  change x ≤ 2^L ∧ 2^L < x * 2
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hd⟩

theorem dyadic_scale (N : ℕ) : ∀ᶠ x : ℕ in atTop,
    let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
    let X := L * (x / L)
    N ≤ L ∧ 8 ≤ L ∧ X ≤ x ∧ x < X + L ∧ 2^(L-2) ≤ X ∧ X ≤ 2^L ∧ (5*L)^2 ≤ X := by
  filter_upwards [eventually_ge_atTop (2^(N+16) : ℕ)] with x hx
  let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
  let X := L * (x / L)
  have hx1 : 1 ≤ x := le_trans (show 0 < (2 : ℕ)^(N+16) by positivity) hx
  obtain ⟨hu, hd⟩ := scale_log x hx1
  change x ≤ 2^L at hu
  change 2^L < x * 2 at hd
  have hL : N + 16 ≤ L := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (hx.trans hu)
  have hg := scale_growth L (by omega)
  have hl : L ≤ 2^(L-2) := by nlinarith
  have hX : X ≤ x := Nat.mul_div_le x L
  have hr : x < X + L := by
    have hm := Nat.mod_lt x (show 0 < L by omega)
    have hdiv := Nat.div_add_mod x L
    change x < L * (x / L) + L
    omega
  have he : 2^L = 2^(L-2) * 4 := by
    calc
      2^L = 2^(L-2+2) := by rw [Nat.sub_add_cancel (show 2 ≤ L by omega)]
      _ = _ := by rw [pow_add]; norm_num
  have hb : 2^(L-2) ≤ X := by omega
  exact ⟨by omega, by omega, hX, hr, hb, hX.trans hu, hg.trans hb⟩

theorem large_start_count {K N : ℕ} (hk : 8*K ≤ N) (hN : N ≤ 2^K) :
    let len := fun x : ℕ => Nat.ceil ((1 / Real.log 2) * Real.log x)
    let f := fun x : ℕ =>
      let L := len x
      ((Ioc x (x + 8*L)).filter (fun y =>
        ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card
    K * ((range N).filter (fun x => 2^(K/2) < x ∧
      1691 * len x ≤ 1000 * f x)).card ≤ 38*N := by
  intro len f
  let D := K/2+1
  let S := (Icc 1 (N+8*K)).filter (fun y => ∃ p ∈ Ioc D (N+8*K), p*p ∣ y)
  let g := fun x : ℕ => ((Ioc x (x+8*K)) ∩ S).card
  have hD : K ≤ 2*D := by unfold D; omega
  have hS : D*S.card ≤ N+8*K := tail_count (Nat.succ_pos _)
  have bound := exceptional_incidence N (8*K) (1691*D) S g (fun _ _ => le_rfl)
  have sub : ((range N).filter (fun x => 2^(K/2) < x ∧ 1691 * len x ≤ 1000 * f x)) ⊆
      ((range N).filter (fun x => 1691 * D ≤ 1000 * g x)) := by
    intro x hx
    obtain ⟨hr,hl,ht⟩ := mem_filter.mp hx
    have hn := mem_range.mp hr
    have hc : x ≤ 2^(len x) ∧ 2^(len x) < x*2 := scale_log x ((Nat.zero_le _).trans_lt hl)
    have hxl : D ≤ len x := by
      by_contra! h
      exact (hl.trans_le hc.1).not_ge
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show len x ≤ K/2 by unfold D at h; omega))
    have hxu : len x ≤ K := by
      by_contra! h
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show K+1 ≤ len x from h)
      rw [pow_succ] at he
      omega
    have hf : f x ≤ g x := by
      apply card_le_card
      intro y hy
      obtain ⟨hw,p,hp,_,hd⟩ := mem_filter.mp hy
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hw
      obtain ⟨pl,ph⟩ := mem_Ioc.mp hp
      have pp := ph.trans (Nat.sqrt_le_self _)
      exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        p,mem_Ioc.mpr ⟨by omega,by omega⟩,hd⟩⟩
    exact mem_filter.mpr ⟨hr,by omega⟩
  refine (Nat.mul_le_mul hD (card_le_card sub)).trans ?_
  have hKS := Nat.mul_le_mul_right S.card hD
  rw [Nat.mul_assoc] at hKS
  rw [Nat.mul_assoc, Nat.mul_assoc] at bound
  rw [Nat.mul_assoc]
  omega

/-- At most 39 N / ceil(log₂ N) exceptional starting points below N. -/
theorem logarithmic_exceptions {N : ℕ} (h : 2^32 ≤ N) :
    let len := fun x : ℕ => Nat.ceil ((1 / Real.log 2) * Real.log x)
    let f := fun x : ℕ =>
      let L := len x
      ((Ioc x (x + 8*L)).filter (fun y =>
        ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card
    len N * ((range N).filter (fun x => 1691 * len x ≤ 1000 * f x)).card ≤ 39*N := by
  intro len f
  let K := len N
  have hc : N ≤ 2^K ∧ 2^K < N*2 := scale_log N (by omega)
  have hk : 32 ≤ K := by
    by_contra! hl
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hl).not_ge (h.trans hc.1)
  obtain ⟨hs,hw⟩ := small_part hk hc.2
  let A := (range N).filter (fun x => 2^(K/2) < x ∧ 1691 * len x ≤ 1000 * f x)
  have ha : K*A.card ≤ 38*N := large_start_count hw hc.1
  have sub : ((range N).filter (fun x => 1691 * len x ≤ 1000 * f x)) ⊆
      range (2^(K/2)+1) ∪ A := by
    intro x hx
    obtain ⟨hr,hb⟩ := mem_filter.mp hx
    by_cases hl : 2^(K/2) < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,hl,hb⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  refine (Nat.mul_le_mul_left K ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [card_range,Nat.mul_add]
  omega

/- Pass from the quantitative estimate to natural density zero. -/
theorem exceptional_density :
    let len := fun x : ℕ => Nat.ceil ((1 / Real.log 2) * Real.log x)
    let f := fun x : ℕ =>
      let L := len x
      ((Ioc x (x + 8*L)).filter (fun y =>
        ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun x => 1691 * len x ≤ 1000 * f x)).card : ℝ) / N)
      atTop (𝓝 0) := by
  intro len f
  have ht : Tendsto len atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [dyadic_scale b] with x hx
    exact hx.1
  have hc : Tendsto (fun N : ℕ => (len N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hzero : Tendsto (fun N : ℕ => (39 : ℝ) / len N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [eventually_ge_atTop (2^32 : ℕ),ht.eventually_ge_atTop 1] with N hN hlen
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hl : (0 : ℝ) < len N := by exact_mod_cast (show 0 < len N from hlen)
    apply (div_le_div_iff₀ hpos hl).mpr
    rw [mul_comm _ (len N : ℝ)]
    exact_mod_cast logarithmic_exceptions hN

/- Separate 2 from the odd potential prime factors, then telescope again. -/
theorem odd_step (L k : ℕ) (hk : 0 < k) :
    8*L / ((2*k+1)*(2*k+1)) + 2*L / (k+1) ≤ 2*L / k := by
  let q := 8*L / ((2*k+1)*(2*k+1))
  have h : q * k ≤ 2*L / (k+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    have he : q * ((2*k+1)*(2*k+1)) ≤ 8*L := Nat.div_mul_le_self _ _
    have hh : 4 * (q*k*(k+1)) + q ≤ 8*L := by
      convert he using 1
      ring
    have h0 := Nat.le_trans (Nat.le_add_right _ q) hh
    clear hh he
    omega
  apply (Nat.le_div_iff_mul_le hk).2
  rw [Nat.add_mul]
  have hh := Nat.div_mul_le_self (2*L) (k+1)
  rw [Nat.mul_add, Nat.mul_one] at hh
  change q * k + _ ≤ 2*L
  omega

theorem odd_sum (L b : ℕ) (hb : 1 ≤ b) :
    (∑ k ∈ Ico 1 b, (8*L / ((2*k+1)*(2*k+1)) + 1)) + 2*L / b ≤ 2*L + (b-1) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have h := odd_step L k hk
    omega

theorem small_square_count (x L : ℕ) (hL : 2 ≤ L) :
    ((Ioc x (x+8*L)).filter (fun y => ∃ p ∈ Icc 2 L, p.Prime ∧ p*p ∣ y)).card ≤ 5*L := by
  let s := fun p : ℕ => (Ioc x (x+8*L)).filter (fun y => p*p ∣ y)
  let t := fun k : ℕ => s (2*k+1)
  calc
    _ ≤ (s 2 ∪ (Ico 1 L).biUnion t).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hy, p, hp, hpr, hd⟩ := mem_filter.mp hy
      apply mem_union.mpr
      rcases hpr.eq_two_or_odd with h | hodd
      · subst p
        exact Or.inl (mem_filter.mpr ⟨hy, hd⟩)
      · obtain ⟨h1,h2⟩ := mem_Icc.mp hp
        have hk : p = 2*(p/2)+1 := by omega
        right
        refine mem_biUnion.mpr ⟨p/2, mem_Ico.mpr (by omega), ?_⟩
        rw [hk] at hd
        exact mem_filter.mpr ⟨hy, hd⟩
    _ ≤ (s 2).card + ((Ico 1 L).biUnion t).card := card_union_le _ _
    _ ≤ (8*L / (2*2) + 1) + ∑ k ∈ Ico 1 L, (8*L / ((2*k+1)*(2*k+1)) + 1) := by
      apply Nat.add_le_add (OMA.R_Erdos208_erdos_208_variants_log_bound_R3.card_multiples_Ioc _ x (8*L) (by decide))
      apply le_trans card_biUnion_le
      apply sum_le_sum
      intro k _
      exact OMA.R_Erdos208_erdos_208_variants_log_bound_R3.card_multiples_Ioc ((2*k+1)*(2*k+1)) x (8*L) (by positivity)
    _ ≤ 5*L := by
      have h := odd_sum L L (by omega)
      exact le_trans (Nat.add_le_add_left (le_trans (Nat.le_add_right _ _) h) _) (by omega)

/- A consequence for squarefree values in the original intervals. -/
theorem supply_inequality (x L : ℕ) (hL : 2 ≤ L) :
    3*L ≤ ((Ioc x (x+8*L)).filter Squarefree).card +
      ((Ioc x (x + 8*L)).filter (fun y =>
      ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card := by
  have hSmall := small_square_count x L hL
  let I := Ioc x (x+8*L)
  let A := I.filter (fun y => ∃ p ∈ Icc 2 L, p.Prime ∧ p*p ∣ y)
  let B := I.filter (fun y => ∃ p ∈ Ioc L (Nat.sqrt (x+8*L)), p.Prime ∧ p*p ∣ y)
  let F := I.filter Squarefree
  have hsub : I ⊆ (F ∪ B) ∪ A := by
    intro y hy
    by_cases hf : Squarefree y
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,hf⟩))
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,hd⟩ := hf
    by_cases hl : L < p
    · obtain ⟨lo,hi⟩ := mem_Ioc.mp hy
      have hle := (Nat.le_of_dvd (by omega : 0 < y) hd).trans hi
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨hy,p,mem_Ioc.mpr ⟨hl,Nat.le_sqrt.mpr hle⟩,hp,hd⟩))
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hy,p,mem_Icc.mpr ⟨hp.two_le,le_of_not_gt hl⟩,hp,hd⟩)
  have h : I.card ≤ F.card+B.card+5*L :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le F B) hSmall))
  have hi : I.card = 8*L := by simp [I]
  change 3*L ≤ F.card+B.card
  omega

/-- Almost all starts have more than 1.309 L squarefree values in their window. -/
theorem sparse_supply :
    let len := fun x : ℕ => Nat.ceil ((1 / Real.log 2) * Real.log x)
    let count := fun x : ℕ => (Ioc x (x+8*len x) |>.filter Squarefree).card
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun x => 1000 * count x ≤ 1309 * len x)).card : ℝ) / N)
      atTop (𝓝 0) := by
  intro len count
  let f := fun x : ℕ =>
    let L := len x
    ((Ioc x (x + 8*L)).filter (fun y =>
      ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card
  have ht : Tendsto (fun N : ℕ =>
      (((range N).filter (fun x => 1691 * len x ≤ 1000 * f x)).card : ℝ) / N)
      atTop (𝓝 0) := exceptional_density
  have hzero : Tendsto (fun N : ℕ => (3 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ht.add hzero
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => by positivity) ?_
  intro N
  have sub : ((range N).filter (fun x => 1000 * count x ≤ 1309 * len x)) ⊆
      ((range N).filter (fun x => 1691 * len x ≤ 1000 * f x)) ∪ range 3 := by
    intro x hx
    obtain ⟨hr,hb⟩ := mem_filter.mp hx
    by_cases hl : 2 ≤ len x
    · have h : 3*len x ≤ count x + f x := supply_inequality x (len x) hl
      exact mem_union_left _ (mem_filter.mpr ⟨hr,by omega⟩)
    · apply mem_union_right
      rw [mem_range]
      by_contra! h
      have hle : x ≤ 2^(len x) := (scale_log x (by omega)).1
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show len x ≤ 1 by omega)
      omega
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at h
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end SquarePairs

open Filter Finset SquarePairs

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R3_H2_R1

/-- Count distinct left endpoints, using two short modular offsets. -/
def H1 : Prop := ∀ᶠ L : ℕ in atTop, ∀ X : ℕ, L ∣ X →
    2^(L-2) ≤ X → X ≤ 2^L →
    let Y := X + 9*L
    let r := fun p : ℕ => X + (p*p - X % (p*p))
    let D := (Ioc L (Nat.sqrt Y / (L+1))).filter (fun p => p.Prime ∧ r p ≤ Y)
    let U := (D.filter (fun p => ∃ q ∈ D, (p*q)^2 ≤ Y ∧
      r p < r q ∧ r q ≤ r p + 7)).image r
    3 * U.card ≤ L

/-- Count distinct left endpoints using cofactors below a hyperbola and integer square roots. -/
def H2 : Prop := ∀ᶠ L : ℕ in atTop, ∀ X : ℕ, L ∣ X →
    2^(L-2) ≤ X → X ≤ 2^L →
    let Y := X + 9*L
    let s := fun a : ℕ => Nat.sqrt (X/a) + 1
    let t := fun a : ℕ => a * (s a)^2
    let C := (Icc 1 (Y / (L+1)^2)).filter (fun a => L < s a ∧ (s a).Prime ∧ t a ≤ Y)
    let V := (C.filter (fun a => ∃ b ∈ C, a*b < Y ∧ Y < (s a * s b)^2 ∧
      t a < t b ∧ t b ≤ t a + 7)).image t
    3 * V.card ≤ L

theorem window_bound (h₁ : H1) (h₂ : H2) : ∀ᶠ x : ℕ in atTop,
    let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
    8 ≤ L ∧ 3 * ((Ioc x (x + 8*L)).filter (fun y =>
      ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card ≤ 5 * L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.and h₂)
  filter_upwards [dyadic_scale N] with x hs
  let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
  let X := L * (x / L)
  obtain ⟨hNL,hL,hlo,hhi,hmin,hmax,hlarge⟩ := hs
  have hdiv : L ∣ X := dvd_mul_right _ _
  have hu := (hN L hNL).1 X hdiv hmin hmax
  have hv := (hN L hNL).2 X hdiv hmin hmax
  have h := transfer (x:=x) (X:=X) (L:=L) hL hlarge hlo hhi
  refine ⟨hL,?_⟩
  have combine {l k u v : ℕ} (hk : k ≤ l + u + v) (hu : 3*u ≤ l) (hv : 3*v ≤ l) :
      3*k ≤ 5*l := by omega
  exact combine h hu hv

/-- The near-pair estimates also imply a linear supply of squarefree integers. -/
theorem eventual_supply (h₁ : H1) (h₂ : H2) : ∀ᶠ x : ℕ in atTop,
    let L := Nat.ceil ((1 / Real.log 2) * Real.log x)
    4*L ≤ 3 * ((Ioc x (x+8*L)).filter Squarefree).card := by
  filter_upwards [window_bound h₁ h₂] with x hx
  intro L
  have hL : 8 ≤ L := hx.1
  have combine {l b f : ℕ} (hs : 3*l ≤ f + b) (hb : 3*b ≤ 5*l) : 4*l ≤ 3*f := by omega
  exact combine (supply_inequality x L (by omega)) hx.2

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R3.H2 := by
  intro h₁ h₂
  refine ⟨1 / Real.log 2,div_pos one_pos (Real.log_pos (by norm_num)),?_⟩
  filter_upwards [window_bound h₁ h₂] with x hx
  intro L
  let B := ((Ioc x (x + 8*L)).filter (fun y =>
      ∃ p ∈ Ioc L (Nat.sqrt (x + 8*L)), p.Prime ∧ p*p ∣ y)).card
  change (B : ℚ) < 1691 * (L : ℚ) / 1000
  have hL : 8 ≤ L := hx.1
  have hB : 3 * B ≤ 5 * L := hx.2
  have hlt : 1000 * B < 1691 * L := by omega
  have hq : (1000 : ℚ) * B < 1691 * L := by exact_mod_cast hlt
  linarith

end OMA.R_Erdos208_erdos_208_variants_log_bound_R3_H2_R1
