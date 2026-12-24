import OMAReductions.R_oeis_a250070_R1_H1_R1_H2_R1
import Mathlib

/-!
# Odd first occurrences of prescribed widths in the symmetric representation of sigma

Credit: @William7743 with OpenAI Codex, building on the statement by
@journeyseeker29-dotcom, the row criterion of @Deldor14, the decomposition
by @MBimrose and the pulse argument of @kimihiro64. The divisor intervals,
normalization and one-deletion example were suggested on the problem board
by @wzwzwz9394 (note 2406922). Source: https://oeis.org/A250070 .

The target concerns odd positions. Such positions above 2 always have a
zero on the second leg. We rule out the entire range of widths 1 through
85 there. The indices in the b-file provide only upper witnesses whose
factorizations and exact maxima are checked below. In particular the
argument never assumes that the table entries are least.

The two residual tasks concern short divisor sets for squarefree numbers
and for numbers with repeated prime factors. Their search space has an
explicit subexponential bound. Every prime coordinate must use both
extremes, yet deleting the full prime power must leave at least two more
divisors than the specified width. The theorem necessary also proves
the converse, so neither task imposes an additional conjecture.

Read peak_iff for the arithmetic interpretation, exact_trim and square_scale
for the general competitors, two_unused for the strict projection estimate,
and no_odd_small for the finite exclusion. All tests are kernel proofs.
-/

/-!
# The divisor-interval formula for an arbitrary argument
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

-- The lemmas through width_eq adapt @kimihiro64's exact pulse proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4a7691cdaf0ed7f8e430076eb81e4352348b897f/reductions/oeis-a250070.R1.H1.R1.H2.R1.lean

lemma even_iff_divisor {a u l : ℕ} (hu : Odd u) (hl : 0 < l) :
    ((2 * (l : ℤ)) ∣ ((2 ^ a * u : ℕ) : ℤ) - l) ↔
      ∃ d ∈ u.divisors, l = 2 ^ a * d := by
  have hu0 : 0 < u := by obtain ⟨q, hq⟩ := hu; omega
  have hv : 0 < (2 : ℕ)^a := by positivity
  constructor
  · rintro ⟨z, hz⟩
    have he : (((2 ^ a * u : ℕ) : ℤ)) = l * (2*z+1) := by linarith only [hz, show (2*(l:ℤ))*z = l*(2*z+1)-l by ring]
    have hop : 0 < l*(2*z+1) := he ▸ (by exact_mod_cast Nat.mul_pos hv hu0)
    have hz0 : 0 ≤ z := by
      have := pos_of_mul_pos_right hop (by exact_mod_cast (le_of_lt hl) : 0 ≤ (l:ℤ))
      omega
    lift z to ℕ using hz0
    have hn : 2^a*u = l*(2*z+1) := by exact_mod_cast he
    have hodd : Odd (2*z+1) := ⟨z, rfl⟩
    have cp : (2^a).Coprime (2*z+1) := (Nat.coprime_two_left.mpr hodd).pow_left a
    have hdiv : 2^a ∣ l*(2*z+1) := ⟨u, hn.symm⟩
    obtain ⟨d, hld⟩ := cp.dvd_of_dvd_mul_right hdiv
    refine ⟨d, Nat.mem_divisors.mpr ⟨⟨2*z+1, ?_⟩, hu0.ne'⟩, hld⟩
    apply Nat.eq_of_mul_eq_mul_left hv
    rw [hn, hld, Nat.mul_assoc]
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨w, hw⟩ := (Nat.mem_divisors.mp hd).1
    have hwodd : Odd w := by
      by_contra h
      have hwEven : Even w := (Nat.not_odd_iff_even.mp h)
      exact (Nat.not_even_iff_odd.mpr hu) (hw ▸ hwEven.mul_left d)
    obtain ⟨q, hq⟩ := hwodd
    refine ⟨(q : ℤ), ?_⟩
    rw [hw, hq]
    push_cast
    ring

lemma sum_point {D : Finset ℕ} {C i : ℕ} (hC : 0 < C) :
    (∑ d ∈ D, (if C*d=i then (1:ℤ) else 0)) =
       if ∃ d ∈ D, C*d=i then 1 else 0 := by
  split_ifs with he
  · obtain ⟨d, hd, hdi⟩ := he
    rw [Finset.sum_eq_single_of_mem d hd]
    · simp [hdi]
    · intro q _ hq
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun hh => hq (Nat.eq_of_mul_eq_mul_left hC (hh.trans hdi.symm))
  · apply Finset.sum_eq_zero
    intro d hd
    exact if_neg (fun hh => he ⟨d, hd, hh⟩)

lemma step_sum {a u i : ℕ} (hu : Odd u) (hi : 0 < i) :
    (-1:ℤ)^(i+1)*t (2^a*u) i =
      ∑ d ∈ u.divisors, ((if d=i then (1:ℤ) else 0) -
        (if 2^(a+1)*d=i then 1 else 0)) := by
  rw [Finset.sum_sub_distrib]
  have hh := @sum_point u.divisors 1 i (by decide)
  simp only [one_mul] at hh
  rw [hh, sum_point (by positivity : 0 < (2:ℕ)^(a+1))]
  have hu0 : 0 < u := by obtain ⟨q,hq⟩ := hu; omega
  rcases Nat.even_or_odd i with he|ho
  · obtain ⟨l,hl⟩ := he
    have heq : i=2*l := by omega
    have hmod : i%2=0 := by omega
    have hs : (-1:ℤ)^(i+1) = -1 := by rw [heq,pow_succ,pow_mul]; norm_num
    have hev : Even i := ⟨l,hl⟩
    have hno : ¬ ∃ d ∈ u.divisors, d=i := by
      rintro ⟨d, hd, rfl⟩
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) (Nat.mem_divisors.mp hd).1))
    have hdi : i/2=l := by omega
    have hc : (((i:ℤ) ∣ ((2^a*u:ℕ):ℤ) - ((i/2:ℕ):ℤ))) ↔
        ∃ d ∈ u.divisors, 2^(a+1)*d=i := by
      rw [hdi,heq,Nat.cast_mul,Nat.cast_ofNat]
      refine (even_iff_divisor hu (by omega)).trans ⟨?_,?_⟩
      · rintro ⟨d,hd,hld⟩
        exact ⟨d,hd,by rw [pow_succ',Nat.mul_assoc,← hld]⟩
      · rintro ⟨d,hd,hld⟩
        rw [pow_succ',Nat.mul_assoc] at hld
        exact ⟨d,hd,(Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)) hld).symm⟩
    simp only [hs, t, hmod, zero_ne_one, if_false, hc, hno, zero_sub, neg_one_mul]
  · have hm : i%2=1 := Nat.odd_iff.mp ho
    have hs : (-1:ℤ)^(i+1)=1 := by
      obtain ⟨l,hl⟩ := ho
      rw [show i+1=2*(l+1) by omega,pow_mul]; norm_num
    have hd : (((i:ℤ) ∣ ((2^a*u:ℕ):ℤ))) ↔ ∃ d ∈ u.divisors, d=i := by
      rw [Int.natCast_dvd_natCast, (ho.coprime_two_right.pow_right a).dvd_mul_left]
      simp [Nat.mem_divisors, hu0.ne']
    have hno : ¬ ∃ d ∈ u.divisors, 2^(a+1)*d=i := by
      rintro ⟨d, _, h⟩
      rw [pow_succ', Nat.mul_assoc] at h
      omega
    simp only [t, hm, if_true, hs, one_mul, hd, hno, if_false, sub_zero]

lemma pulse_step {B d k : ℕ} (hd : 0 < d) (hb : 2 ≤ B) :
    (if d ≤ k+1 ∧ k+1 < B*d then (1:ℤ) else 0) =
      (if d ≤ k ∧ k < B*d then 1 else 0) +
      ((if d=k+1 then (1:ℤ) else 0) - (if B*d=k+1 then 1 else 0)) := by
  have hh : d < B*d := by nlinarith
  split <;> split <;> split <;> split <;> omega

lemma width_eq {a u : ℕ} (hu : Odd u) (k : ℕ) :
    width (2^a*u) k = ∑ d ∈ u.divisors, if d ≤ k ∧ k < 2^(a+1)*d then (1:ℤ) else 0 := by
  have hu0 : 0 < u := by obtain ⟨q, hq⟩ := hu; omega
  have B2 : 2 ≤ (2:ℕ)^(a+1) := by
    have hv : 0 < (2:ℕ)^a := by positivity
    rw [pow_succ']; omega
  induction k with
  | zero =>
    simp only [width, Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1), Finset.sum_empty]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have hd' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu0
    exact if_neg (by omega)
  | succ k ih =>
    have hs : insert (k+1) (Finset.Icc 1 k) = Finset.Icc 1 (k+1) :=
      Finset.insert_Icc_right_eq_Icc_succ (a:=1) (b:=k) (by change 1 ≤ k+1; omega)
    unfold width at *
    rw [← hs, Finset.sum_insert (by simp), ih, step_sum hu (by omega), add_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    exact (pulse_step (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu0) B2).symm

lemma width_count (ho : Odd u) (a k : ℕ) :
    width (2^a*u) k = (((u.divisors.filter (fun d => d ≤ k ∧ k < 2^(a+1)*d)).card : ℕ) : ℤ) := by
  rw [width_eq ho,← Finset.sum_filter]
  simp

lemma odd_count (ho : Odd u) (k : ℕ) :
    width u k = ((u.divisors.filter (fun d => d ≤ k ∧ k < 2*d)).card:ℤ) := by
  simpa using width_count ho 0 k

lemma no_single (ho : Odd u) (big : 2 < u) : ¬SinglePart u := by
  have l : 2 ≤ rowLen u := (WidthUnimodal.row_iff u 2).mpr (by omega)
  intro one
  apply one 2 (mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [fullWidth,min_eq_left (by omega),odd_count ho]
  have emp : u.divisors.filter (fun d => d ≤ 2 ∧ 2 < 2*d) = ∅ := by
    refine filter_eq_empty_iff.mpr ?_
    intro d hd h
    have even : 2 ∣ u := by
      rw [show 2=d by omega]
      exact Nat.dvd_of_mem_divisors hd
    rw [Nat.odd_iff] at ho
    omega
  rw [emp,card_empty,Int.natCast_zero]

end WidthPeak

/-!
# Every short interval of divisors can be counted on the first half of a row
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma fits (mem : x ∈ u.divisors) (small : x < 2^(a+1)*(u/x)) :
    x ∈ Icc 1 (rowLen (2^a*u)) := by
  refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors mem, (WidthUnimodal.row_iff _ _).mpr ?_⟩
  calc
    x*(x+1) ≤ x*(2^(a+1)*(u/x)) := Nat.mul_le_mul_left _ small
    _ = 2*(2^a*u) := by
      rw [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors mem),
        pow_succ',mul_assoc]

lemma flip_close {d s B : ℕ} (ds : d ∈ u.divisors) (ss : s ∈ u.divisors)
    (near : d < B*s) : u/s < B*(u/d) := by
  have div := Nat.dvd_of_mem_divisors ds
  have pos := Nat.div_pos (Nat.divisor_le ds) (Nat.pos_of_mem_divisors ds)
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ss), ← mul_assoc, mul_comm s B]
  exact (Nat.mul_div_cancel' div).symm.trans_lt (Nat.mul_lt_mul_of_pos_right near pos)

/-- If a set fits a multiplicative interval of length factor B, then either
the set itself or its reflected set fits on an allowed leg of the row. -/
theorem realize (ho : Odd u) (a : ℕ) (S : Finset ℕ) (ne : S.Nonempty)
    (sub : S ⊆ u.divisors)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2^(a+1)*e) :
    ∃ k ∈ Icc 1 (rowLen (2^a*u)), (S.card:ℤ) ≤ width (2^a*u) k := by
  let t := S.max' ne
  let s := S.min' ne
  have tm : t ∈ S := S.max'_mem ne
  have sm : s ∈ S := S.min'_mem ne
  have td := sub tm
  have sd := sub sm
  by_cases good : t < 2^(a+1)*(u/t)
  · refine ⟨t,fits td good,?_⟩
    rw [width_count ho]
    apply Int.ofNat_le.mpr
    exact card_le_card fun d md => mem_filter.mpr ⟨sub md,S.le_max' d md,close t tm d md⟩
  have st : u/t ≤ s := by
    have less := lt_of_le_of_lt (le_of_not_gt good) (close t tm s sm)
    exact (Nat.lt_of_mul_lt_mul_left less).le
  have ps := Nat.pos_of_mem_divisors sd
  have lt : u/s < 2^(a+1)*s := by
    apply lt_of_le_of_lt _ (close t tm s sm)
    apply Nat.le_of_mul_le_mul_left _ ps
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors sd)]
    exact (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors td)).symm.trans_le
      (Nat.mul_le_mul_right _ st)
  have nz := (Nat.mem_divisors.mp sd).2
  have inv {d : ℕ} (hd : d ∈ S) : u/(u/d)=d :=
    Nat.div_div_self (Nat.dvd_of_mem_divisors (sub hd)) nz
  have co {d : ℕ} (hd : d ∈ S) : u/d ∈ u.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (sub hd)),nz⟩
  refine ⟨u/s, fits (co sm) (by rwa [inv sm]), ?_⟩
  rw [width_count ho]
  apply Int.ofNat_le.mpr
  apply card_le_card_of_injOn (fun d => u/d)
  · intro d md
    exact mem_filter.mpr ⟨co md,Nat.div_le_div_left (S.min'_le d md) ps,
      flip_close (sub md) sd (close d md s sm)⟩
  intro d md e me h
  exact (inv md).symm.trans ((congrArg (fun z => u/z) h).trans (inv me))

end WidthPeak

/-!
# A purely arithmetic criterion for exact maximum width
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

/-- Both the lower and upper bound refer only to divisors and their ratios. -/
theorem peak_iff (ho : Odd u) (a : ℕ) (pos : 0 < n) :
    HasMaxWidth (2^a*u) n ↔
    (∃ S : Finset ℕ, S ⊆ u.divisors ∧ S.card = n ∧
        ∀ d ∈ S, ∀ e ∈ S, d < 2^(a+1)*e) ∧
    (∀ S : Finset ℕ, S ⊆ u.divisors →
        (∀ d ∈ S, ∀ e ∈ S, d < 2^(a+1)*e) → S.card ≤ n) := by
  have short (k : ℕ) :
      ∀ d ∈ u.divisors.filter (fun d => d ≤ k ∧ k < 2^(a+1)*d),
        ∀ e ∈ u.divisors.filter (fun d => d ≤ k ∧ k < 2^(a+1)*d),
          d < 2^(a+1)*e := by
    intro d dm e em
    exact lt_of_le_of_lt (mem_filter.mp dm).2.1 (mem_filter.mp em).2.2
  constructor
  · rintro ⟨⟨k,_,eq⟩,upper⟩
    rw [width_count ho] at eq
    refine ⟨⟨_,filter_subset _ _,Int.ofNat_inj.mp eq, short k⟩,?_⟩
    intro S sub close
    rcases S.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    obtain ⟨i,hi,le⟩ := realize ho a S ne sub close
    exact Int.ofNat_le.mp (le.trans (upper i hi))
  rintro ⟨⟨S,sub,card,close⟩,upper⟩
  have bound (k : ℕ) : width (2^a*u) k ≤ n := by
    rw [width_count ho]
    exact Int.ofNat_le.mpr (upper _ (filter_subset _ _) (short k))
  have ne : S.Nonempty := card_pos.mp (card.trans_gt pos)
  obtain ⟨i,hi,le⟩ := realize ho a S ne sub close
  rw [card] at le
  exact ⟨⟨i,hi,le_antisymm (bound i) le⟩, fun j _ => bound j⟩

theorem odd_peak (ho : Odd u) (pos : 0 < n) :
    HasMaxWidth u n ↔
    (∃ S : Finset ℕ, S ⊆ u.divisors ∧ S.card=n ∧
        ∀ d ∈ S, ∀ e ∈ S, d < 2*e) ∧
    (∀ S : Finset ℕ, S ⊆ u.divisors →
        (∀ d ∈ S, ∀ e ∈ S, d < 2*e) → S.card ≤ n) := by
  simpa using peak_iff ho 0 pos

lemma odd_of_divides {v : ℕ} (ho : Odd u) (dv : v ∣ u) : Odd v := by
  apply Nat.not_even_iff_odd.mp
  intro even
  exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp even).trans dv))

/-- A maximizing cluster cannot occur in any proper divisor, even after rescaling. -/
theorem cannot_shrink {v : ℕ} (ho : Odd u) (ht : IsTerm n u) (pos : 0 < n)
    (dv : v ∣ u) (lt : v < u)
    (S : Finset ℕ) (sub : S ⊆ v.divisors) (card : S.card=n)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2*e) : False := by
  have vo := odd_of_divides ho dv
  have vp : 1 ≤ v := by obtain ⟨j,hj⟩ := vo; omega
  have un : u ≠ 0 := by omega
  apply lt.not_ge
  apply ht.2
  refine ⟨vp,(odd_peak vo pos).mpr ⟨⟨S,sub,card,close⟩,?_⟩⟩
  intro T inc diam
  apply ((odd_peak ho pos).mp ht.1.2).2 T _ diam
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (inc hd)).trans dv,un⟩

end WidthPeak

namespace WidthPeak
open Finset OMA.S_oeis_a250070

theorem all_divisors {a u : ℕ} (ho : Odd u) (cap : u < 2^(a+1)) :
    HasMaxWidth (2^a*u) u.divisors.card := by
  have up : 0 < u := by obtain ⟨j,hj⟩ := ho; omega
  have one : 1 ∈ u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,up.ne'⟩
  apply (peak_iff ho a (card_pos.mpr ⟨_,one⟩)).mpr
  refine ⟨⟨_,Subset.rfl,rfl,?_⟩,fun _ sub _ => card_le_card sub⟩
  intro d dm e em
  exact ((Nat.divisor_le dm).trans_lt cap).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors em))

end WidthPeak

/-!
# A chain bound for an odd peak and a sharp comparison at each prescribed height
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma incomparable {r s k : ℕ} (rs : k < 2*r)
    (ss : s ≤ k) (le : r ∣ s) (pos : 0 < s) : r=s := by
  obtain ⟨t,rfl⟩ := le
  have nz : t ≠ 0 := by intro e;rw [e,mul_zero] at pos;omega
  have e : t=1 := by
    by_contra bad
    have big := Nat.mul_le_mul_left r (by omega : 2 ≤ t)
    omega
  rw [e,mul_one]

lemma remove_chain (p : ℕ) (pp : p.Prime) (a v k : ℕ) :
    ((p^a*v).divisors.filter (fun d => d ≤ k ∧ k < 2*d)).card ≤ v.divisors.card := by
  let S := (p^a*v).divisors.filter fun d => d ≤ k ∧ k < 2*d
  have repr (d : ℕ) (mem : d ∈ S) : ∃ z ∈ v.divisors, ∃ e ≤ a, d=p^e*z := by
    have g := (mem_filter.mp mem).1
    rw [Nat.divisors_mul] at g
    obtain ⟨r,hr,z,hz,eq⟩ := Finset.mem_mul.mp g
    obtain ⟨e,he,rfl⟩ := (Nat.mem_divisors_prime_pow pp a).mp hr
    exact ⟨z,hz,e,he,eq.symm⟩
  choose! f inside factors using repr
  apply Finset.card_le_card_of_injOn f
  · intro d hd
    exact inside d hd
  intro d hd t ht equal
  obtain ⟨e,_,ed⟩ := factors d hd
  obtain ⟨r,_,et⟩ := factors t ht
  have h1 := (mem_filter.mp hd).2
  have h2 := (mem_filter.mp ht).2
  rcases le_total e r with le|le
  · have dt : d ∣ t := by
      rw [ed,et,equal]
      exact mul_dvd_mul (pow_dvd_pow p le) (dvd_refl _)
    exact incomparable h1.2 h2.1 dt (by omega)
  have td : t ∣ d := by
    rw [ed,et,equal]
    exact mul_dvd_mul (pow_dvd_pow p le) (dvd_refl _)
  exact (incomparable h2.2 h1.1 td (by omega)).symm

lemma odd_capacity {v : ℕ} (ho : Odd u) (ht : IsTerm n u)
    (pp : p.Prime) (e : u=p^a*v) : n ≤ v.divisors.card := by
  obtain ⟨k,_,eq⟩ := ht.1.2.1
  rw [odd_count ho] at eq
  have count := Int.ofNat_inj.mp eq
  rw [← count,e]
  exact remove_chain p pp _ _ _

lemma prime_power_card (pp : p.Prime) (e : ℕ) : (p^e).divisors.card=e+1 := by
  rw [Nat.divisors_prime_pow pp,card_map,card_range]

theorem value_bound (ht : IsTerm (n+1) u) :
    u ≤ 2^(Nat.log 2 (3^n)) * 3^n := by
  let a := Nat.log 2 (3^n)
  have cap : 3^n < 2^(a+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^n)
  have h := all_divisors (show Odd ((3:ℕ)^n) from (by decide : Odd (3:ℕ)).pow) cap
  rw [prime_power_card Nat.prime_three] at h
  exact ht.2 ⟨show 1 ≤ 2^a * 3^n by exact Nat.succ_le_of_lt (by positivity),h⟩

theorem power_bound (ht : IsTerm (n+1) u) (p0 : 0 < n) : u < 9^n := by
  have lo : 0 < 3^n := by positivity
  have le := Nat.pow_log_le_self 2 lo.ne'
  have lt : 2^(Nat.log 2 (3^n)) < 3^n := by
    refine lt_of_le_of_ne le ?_
    intro same
    have hp : Odd ((3:ℕ)^n) := (by decide : Odd (3:ℕ)).pow
    by_cases z : Nat.log 2 (3^n)=0
    · rw [z,pow_zero] at same
      exact (one_lt_pow₀ (by decide : 1 < (3:ℕ)) p0.ne').ne same
    have dv : 2 ∣ 3^n := same ▸ dvd_pow_self 2 z
    exact (Nat.not_even_iff_odd.mpr hp) (even_iff_two_dvd.mpr dv)
  exact (value_bound ht).trans_lt ((Nat.mul_lt_mul_of_pos_right lt lo).trans_eq
    (by rw [show (9:ℕ)=3*3 by decide,mul_pow]))

end WidthPeak

/-!
# Excluding every product of two odd prime powers
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma first_lower (ht : IsTerm n u) (hn : n=1) : u=1 := by
  subst n
  have := value_bound (n:=0) ht
  have lo := ht.1.1
  norm_num at this
  omega

lemma odd_exp (hp : p.Prime) (odd : Odd (p^a*q^m)) (pos : 0 < a) : 3 ≤ p := by
  have := hp.two_le
  by_contra! h
  have e : p=2 := by omega
  have dv : p ∣ p^a*q^m := dvd_mul_of_dvd_left (dvd_pow_self p pos.ne') _
  rw [e] at dv odd
  exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dv)

theorem two_powers (hp : p.Prime) (hq : q.Prime) (ho : Odd (p^a*q^m))
    (hn : 1 ≤ n) (ht : IsTerm n (p^a*q^m)) : p^a*q^m=1 := by
  by_cases one : n=1
  · exact first_lower ht one
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have pos : 0 < d := by omega
  have hm := odd_capacity ho ht hp (show p^a*q^m=p^a*q^m from rfl)
  have ha := odd_capacity ho ht hq (show p^a*q^m=q^m*p^a from mul_comm _ _)
  rw [prime_power_card hq] at hm
  rw [prime_power_card hp] at ha
  have lowp := odd_exp hp ho (by omega : 0 < a)
  have ho' : Odd (q^m*p^a) := by rwa [mul_comm]
  have lowq := odd_exp hq ho' (by omega : 0 < m)
  have left : 3^d ≤ p^a := (Nat.pow_le_pow_left lowp d).trans
    (Nat.pow_le_pow_right hp.pos (by omega))
  have right : 3^d ≤ q^m := (Nat.pow_le_pow_left lowq d).trans
    (Nat.pow_le_pow_right hq.pos (by omega))
  have lower := Nat.mul_le_mul left right
  rw [← mul_pow,show (3:ℕ)*3=9 by decide] at lower
  exact ((power_bound ht pos).not_ge lower).elim

theorem forced_three (ho : Odd u) (ht : IsTerm n u) (hn : 1 ≤ n) (big : 2 < u)
    (hp : p.Prime) (hq : q.Prime) (a m : ℕ) : u ≠ p^a*q^m := by
  rintro rfl
  have := two_powers hp hq ho hn ht
  omega

end WidthPeak

/-!
# Every maximizing cluster uses the full range of prime exponents
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {S : Finset ℕ}

/-- Every divisor-coordinate is needed at both ends. The first assertion
says the elements have no common factor, and the second says their common
multiples have no proper representative among the divisors of u. -/
lemma extremes (ho : Odd u) (ht : IsTerm n u) (pos : 0 < n)
    (sub : S ⊆ u.divisors) (card : S.card=n)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2*e)
    (h : ℕ) (dh : h ∣ u) (big : 1 < h) :
    (∃ d ∈ S, ¬ h ∣ d) ∧ (∃ d ∈ S, ¬ d ∣ u/h) := by
  have up := ht.1.1
  have lt := Nat.div_lt_self up big
  have hp : 0 < h := by omega
  have vp := Nat.div_pos (Nat.le_of_dvd up dh) hp
  have dv := Nat.div_dvd_of_dvd dh
  constructor
  · by_contra! all
    let T := S.image fun d => d/h
    have mult {d : ℕ} (m : d ∈ S) := Nat.mul_div_cancel' (all d m)
    refine cannot_shrink ho ht pos dv lt T ?_ ?_ ?_
    · intro d mem
      obtain ⟨z,zm,rfl⟩ := mem_image.mp mem
      apply Nat.mem_divisors.mpr
      refine ⟨(Nat.dvd_div_iff_mul_dvd dh).mpr ?_,vp.ne'⟩
      rw [mult zm]
      exact Nat.dvd_of_mem_divisors (sub zm)
    · apply Eq.trans _ card
      refine card_image_of_injOn ?_
      intro d md e me eq
      exact (mult md).symm.trans ((congrArg (h*·) eq).trans (mult me))
    · intro d dm e em
      obtain ⟨x,xm,rfl⟩ := mem_image.mp dm
      obtain ⟨y,ym,rfl⟩ := mem_image.mp em
      apply Nat.lt_of_mul_lt_mul_left (a:=h)
      rw [mult xm,mul_left_comm h 2,mult ym]
      exact close x xm y ym
  · by_contra! all
    exact cannot_shrink ho ht pos dv lt S
      (fun d md => Nat.mem_divisors.mpr ⟨all d md,vp.ne'⟩) card close

/-- No prime-power factor of a first odd occurrence can dominate its complement. -/
theorem balance {v : ℕ} (pp : p.Prime) (ho : Odd u) (ht : IsTerm n u) (pos : 0 < n)
    (eq : u=p^a*v) : p^a < 2*v := by
  have up := ht.1.1
  cases a with
  | zero =>
    rw [pow_zero,one_mul] at eq
    rw [pow_zero]
    omega
  | succ a =>
    obtain ⟨S,sub,card,close⟩ := ((odd_peak ho pos).mp ht.1.2).1
    have decomp : u=p*(p^a*v) := by rw [eq,pow_succ',mul_assoc]
    obtain ⟨⟨d,dm,nd⟩,⟨e,em,ne⟩⟩ :=
      extremes ho ht pos sub card close p ⟨_,decomp⟩ pp.one_lt
    have sd : d ∣ v := by
      have dd := Nat.dvd_of_mem_divisors (sub dm)
      rw [eq] at dd
      exact ((pp.coprime_iff_not_dvd.mpr nd).pow_left _).symm.dvd_of_dvd_mul_left dd
    have pe : p^(a+1) ∣ e := by
      obtain ⟨z,ez⟩ := Nat.dvd_of_mem_divisors (sub em)
      have np : ¬p ∣ z := by
        intro div
        apply ne
        apply (Nat.dvd_div_iff_mul_dvd (show p ∣ u from ⟨_,decomp⟩)).mpr
        rw [ez,mul_comm p]
        exact mul_dvd_mul (dvd_refl e) div
      have pow : p^(a+1) ∣ e*z := ⟨v,ez.symm.trans eq⟩
      exact ((pp.coprime_iff_not_dvd.mpr np).pow_left _).dvd_of_dvd_mul_right pow
    have pv : 0 < v := by
      by_contra! h
      rw [show v=0 by omega,mul_zero] at eq
      omega
    have h1 := Nat.le_of_dvd (Nat.pos_of_mem_divisors (sub em)) pe
    have h2 := Nat.le_of_dvd pv sd
    have h3 := close e em d dm
    omega

end WidthPeak

/-!
# A matching of incompatible divisor pairs bounds a multiplicative interval
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {r B C : ℕ}

/-- Select one omitted endpoint from each pair (3^i, C*3^i).
The endpoints at the two sides are separated by the cutoff 3^r. -/
lemma omissions (S : Finset ℕ) (hc : 3^r ≤ C) (big : B ≤ C)
    (low : ∀ i < r, 3^i ∈ u.divisors)
    (high : ∀ i < r, C*3^i ∈ u.divisors)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < B*e) :
    r ≤ (u.divisors \ S).card := by
  have cp : 0 < C := lt_of_lt_of_le (by positivity) hc
  have below {i : ℕ} (hi : i ∈ range r) : 3^i < C :=
    (Nat.pow_lt_pow_right (by decide) (mem_range.mp hi)).trans_le hc
  have above (i : ℕ) : C ≤ C*3^i := Nat.le_mul_of_pos_right C (by positivity)
  have uniq {i j : ℕ} (eq : (3:ℕ)^i=3^j) : i=j := by
    rcases lt_trichotomy i j with lt|e|lt
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) lt).ne eq).elim
    · exact e
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) lt).ne eq.symm).elim
  let f (i : ℕ) := if (3:ℕ)^i ∈ S then C*3^i else 3^i
  have h : (range r).card ≤ (u.divisors \ S).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      unfold f
      split_ifs with h
      · refine mem_sdiff.mpr ⟨high i (mem_range.mp hi),fun he => ?_⟩
        exact (close _ he _ h).not_ge (Nat.mul_le_mul_right _ big)
      · exact mem_sdiff.mpr ⟨low i (mem_range.mp hi),h⟩
    intro i hi j hj eq
    unfold f at eq
    split_ifs at eq
    · exact uniq (Nat.eq_of_mul_eq_mul_left cp eq)
    · exact ((below hj).not_ge ((above i).trans_eq eq)).elim
    · exact ((below hi).not_ge ((above j).trans_eq eq.symm)).elim
    · exact uniq eq
  rwa [card_range] at h

lemma small_divisors {v : ℕ}
    (gap : ∀ z ∈ v.divisors, z ≠ 1 → 3^r ≤ z)
    (mem : x ∈ (3^a*v).divisors) (lt : x < 3^r) :
    ∃ i < r, x=3^i := by
  rw [Nat.divisors_mul] at mem
  obtain ⟨d,dm,z,zm,eq⟩ := Finset.mem_mul.mp mem
  obtain ⟨i,_,rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_three a).mp dm
  have zz : z=1 := by
    by_contra ne
    have le := (gap z zm ne).trans (Nat.le_mul_of_pos_left z (by positivity : 0 < 3^i))
    exact lt.not_ge (le.trans_eq eq)
  rw [zz,mul_one] at eq
  refine ⟨i,?_,eq.symm⟩
  by_contra! h
  exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) h).trans_eq eq)

end WidthPeak

/-!
# Removing exactly r divisors by an explicit power of two
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

/-- For each r up to a, delete the first r divisors of 3^a*v, provided
these are powers of 3 and the complementary factor v is large enough.
The same number of incompatible pairs witnesses sharpness. -/
theorem exact_trim {v r : ℕ} (vo : Odd v) (ra : r ≤ a) (hv : 3^r ≤ v)
    (gap : ∀ z ∈ v.divisors, z ≠ 1 → 3^r ≤ z)
    (num : (3^a*v).divisors.card = n+r) (pn : 0 < n) :
    HasMaxWidth (2^(Nat.log 2 (3^(a-r)*v))*(3^a*v)) n := by
  let w := 3^(a-r)*v
  let b := Nat.log 2 w
  have odd : Odd (3^a*v) := ((by decide : Odd (3:ℕ)).pow).mul vo
  have vp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have up : 0 < 3^a*v := by positivity
  have wp : 0 < w := by unfold w; positivity
  have left : w < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) w
  have right : 2^(b+1) ≤ 3*w := by
    have h : 2^b ≤ w := Nat.pow_log_le_self 2 wp.ne'
    rw [pow_succ']
    omega
  have decomp : 3^a*v=3^r*w := by
    unfold w
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ra]
  have low (i : ℕ) (hi : i < r) : 3^i ∈ (3^a*v).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (pow_dvd_pow 3 (hi.le.trans ra)) _,up.ne'⟩
  have high (i : ℕ) (hi : i < r) : 3*w*3^i ∈ (3^a*v).divisors := by
    rw [mul_right_comm,← pow_succ']
    refine Nat.mem_divisors.mpr ⟨?_,up.ne'⟩
    rw [decomp]
    exact mul_dvd_mul (pow_dvd_pow 3 hi) (dvd_refl _)
  have sep : 3^r ≤ 3*w := hv.trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^(a-r))).trans
      (Nat.le_mul_of_pos_left w (by decide : 0 < (3:ℕ))))
  apply (peak_iff odd b pn).mpr
  constructor
  · let L := (range r).image (fun i => (3:ℕ)^i)
    have sub : L ⊆ (3^a*v).divisors := by
      intro x mx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mx
      exact low i (mem_range.mp hi)
    have len : L.card = r := by
      unfold L
      rw [card_image_of_injOn,card_range]
      intro i _ j _ eq
      exact (strictMono_nat_of_lt_succ (fun k => Nat.pow_lt_pow_right
        (by decide : 1 < (3:ℕ)) (Nat.lt_succ_self k))).injective eq
    refine ⟨(3^a*v).divisors \ L,sdiff_subset,?_,?_⟩
    · rw [card_sdiff_of_subset sub,num,len,Nat.add_sub_cancel]
    intro d dm e em
    have le : 3^r ≤ e := by
      by_contra! lt
      obtain ⟨i,hi,eq⟩ := small_divisors gap (mem_sdiff.mp em).1 lt
      exact (mem_sdiff.mp em).2 (mem_image.mpr ⟨i,mem_range.mpr hi,eq.symm⟩)
    calc
      d ≤ 3^a*v := Nat.divisor_le (mem_sdiff.mp dm).1
      _ = w*3^r := decomp.trans (mul_comm _ _)
      _ < 2^(b+1)*3^r := Nat.mul_lt_mul_of_pos_right left (by positivity)
      _ ≤ 2^(b+1)*e := Nat.mul_le_mul_left _ le
  intro S sub close
  have lost := omissions S sep right low high close
  have count := card_sdiff_add_card_eq_card sub
  omega

end WidthPeak

/-!
# An elementary prime interval
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {h r : ℕ}

lemma far_prime (h : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 3^h < q ∧ q < 3^(h+1) := by
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((3:ℕ)^h) (by positivity)
  refine ⟨q,hq,lo,?_⟩
  rw [pow_succ']
  omega

end WidthPeak

/-!
# An elementary family of odd parts with a controlled least nontrivial divisor
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

/-- Take one prime in each of h disjoint intervals between consecutive
powers of 3. The statement keeps exactly the properties used below. -/
lemma rough_product (h L : ℕ) (lp : 1 ≤ L) :
    ∃ v : ℕ, Odd v ∧ v.divisors.card=2^h ∧ v ≤ 3^(h*(L+h)) ∧
      (0 < h → 3^L ≤ v) ∧ (∀ z ∈ v.divisors, z ≠ 1 → 3^L ≤ z) := by
  induction h generalizing L with
  | zero => exact ⟨1,by decide,by simp,by simp,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨v,vo,num,cap,_,gap⟩ := ih (L+1) (by omega)
    obtain ⟨q,qp,lo,hi⟩ := far_prime L
    have big : 3 < q := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) lo
    have vp : 0 < v := by obtain ⟨j,hj⟩ := vo; omega
    have cp : Nat.Coprime q v := by
      apply qp.coprime_iff_not_dvd.mpr
      intro dv
      exact hi.not_ge (gap q (Nat.mem_divisors.mpr ⟨dv,vp.ne'⟩) (by omega))
    refine ⟨q*v,(qp.odd_of_ne_two (by omega)).mul vo,?_,?_,?_,?_⟩
    · rw [cp.card_divisors_mul,num,qp.divisors,pow_succ']
      simp [show 1 ≠ q by omega]
    · have h1 := hi.le.trans (Nat.pow_le_pow_right (by decide) (show L+1 ≤ L+h.succ by omega))
      have h2 : v ≤ 3^(h*(L+h.succ)) := by
        rwa [show L+h.succ=L+1+h by omega]
      exact (Nat.mul_le_mul h1 h2).trans_eq
        (by rw [← pow_add,add_comm,Nat.succ_mul])
    · intro _
      exact lo.le.trans (Nat.le_mul_of_pos_right q vp)
    intro z zm ne
    rw [Nat.divisors_mul,qp.divisors] at zm
    obtain ⟨b,bm,d,dm,rfl⟩ := Finset.mem_mul.mp zm
    simp only [mem_insert,mem_singleton] at bm
    rcases bm with rfl|rfl
    · rw [one_mul] at ne ⊢
      exact (Nat.pow_le_pow_right (by decide) (Nat.le_succ L)).trans (gap d dm ne)
    exact lo.le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors dm))

/-- A direct bound not using the analytic prime-gap hypothesis. -/
theorem square_scale {h : ℕ} (ht : IsTerm n u) (hh : 1 ≤ h)
    (large : 2*h*(2^h)^2 ≤ n) : u^(2^h) < 81^n := by
  let s := 2^h
  have sp : 0 < s := by unfold s; positivity
  have hs : h ≤ s := le_of_lt (Nat.lt_two_pow_self)
  have nbig : s*s < n := by
    change 2*h*s^2 ≤ n at large
    rw [sq] at large
    exact lt_of_lt_of_le (by
      simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < 2*h) (Nat.mul_pos sp sp)) large
  obtain ⟨v,vo,num,cap,big,gap⟩ := rough_product h s sp
  have vp : 0 < v := by obtain ⟨j,hj⟩ := vo;omega
  let a := (n-1)/s
  let r := s-1-(n-1)%s
  have sa : s ≤ a := (Nat.le_div_iff_mul_le sp).mpr (by omega)
  have rs : r ≤ s := by unfold r; omega
  have gap' := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) rs
  have cop : Nat.Coprime 3 v := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro dv
    have l := gap 3 (Nat.mem_divisors.mpr ⟨dv,vp.ne'⟩) (by decide)
    have two : 2 ≤ s := Nat.le_self_pow (by omega) _
    exact (Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) (by omega : 1 < s)).not_ge
      (by simpa using l)
  have count : (3^a*v).divisors.card=n+r := by
    rw [(cop.pow_left a).card_divisors_mul,prime_power_card Nat.prime_three,num]
    change (a+1)*s=n+r
    rw [add_mul,one_mul]
    have aux := Nat.div_add_mod' (n-1) s
    have lt := Nat.mod_lt (n-1) sp
    unfold a r
    omega
  have peak := exact_trim vo (rs.trans sa) (gap'.trans (big hh))
    (fun d dm ne => gap'.trans (gap d dm ne)) count (by omega)
  let D := 3^a*v
  have earlier := ht.2 ⟨Nat.succ_le_of_lt
    (by positivity : 0 < 2^(Nat.log 2 (3^(a-r)*v))*(3^a*v)),peak⟩
  have le : u ≤ D^2 := by
    rw [sq]
    have pow : 2^(Nat.log 2 (3^(a-r)*v)) ≤ D :=
      (Nat.pow_log_le_self _ (by positivity)).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    exact earlier.trans (Nat.mul_le_mul_right _ pow)
  have sz : D ≤ 3^(a+h*(s+h)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ cap
  have cost : (a+h*(s+h))*(2*s) < 4*n := by
    have l : a*s ≤ n-1 := Nat.div_mul_le_self _ _
    have t : h*(s+h)*s ≤ n := by
      apply le_trans _ large
      calc
        _ ≤ h*(2*s)*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2*h*s^2 := by ring
    rw [mul_left_comm,add_mul]
    omega
  change u^s < 81^n
  apply lt_of_le_of_lt (Nat.pow_le_pow_left le s)
  rw [← pow_mul,show (81:ℕ)=3^4 by decide,← pow_mul]
  exact (Nat.pow_le_pow_left sz _).trans_lt (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) cost)

end WidthPeak

/-!
# What equality in the chain bound would force
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v : ℕ} {S : Finset ℕ}

theorem pick_chains (pp : p.Prime) (sub : S ⊆ (p^a*v).divisors)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2*e) :
    ∃ A : Finset ℕ, A ⊆ v.divisors ∧ A.card=S.card ∧
      ∀ z ∈ A, ∃ i ≤ a, p^i*z ∈ S := by
  have repr (d : ℕ) (mem : d ∈ S) : ∃ z ∈ v.divisors, ∃ e ≤ a, d=p^e*z := by
    have g := sub mem
    rw [Nat.divisors_mul] at g
    obtain ⟨r,hr,z,hz,eq⟩ := Finset.mem_mul.mp g
    obtain ⟨e,he,rfl⟩ := (Nat.mem_divisors_prime_pow pp a).mp hr
    exact ⟨z,hz,e,he,eq.symm⟩
  choose! f inside factors using repr
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro d dm e em eq
    obtain ⟨i,_,di⟩ := factors d dm
    obtain ⟨j,_,ej⟩ := factors e em
    rcases le_total i j with le|le
    · have de : d ∣ e := by
        rw [di,ej,eq]
        exact mul_dvd_mul (pow_dvd_pow p le) (dvd_refl _)
      exact incomparable (close _ em _ dm) le_rfl de (Nat.pos_of_mem_divisors (sub em))
    have ed : e ∣ d := by
      rw [di,ej,eq]
      exact mul_dvd_mul (pow_dvd_pow p le) (dvd_refl _)
    exact (incomparable (close _ dm _ em) le_rfl ed (Nat.pos_of_mem_divisors (sub dm))).symm
  refine ⟨S.image f,?_,card_image_of_injOn inj,?_⟩
  · intro z zm
    obtain ⟨d,dm,rfl⟩ := mem_image.mp zm
    exact inside _ dm
  intro z zm
  obtain ⟨d,dm,rfl⟩ := mem_image.mp zm
  obtain ⟨i,hi,di⟩ := factors d dm
  exact ⟨i,hi,by rw [←di];exact dm⟩

/-- In the equality case every chain above a divisor of v is used. -/
theorem saturated (pp : p.Prime) (sub : S ⊆ (p^a*v).divisors)
    (count : v.divisors.card ≤ S.card)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2*e) :
    ∀ z ∈ v.divisors, ∃ i ≤ a, p^i*z ∈ S := by
  obtain ⟨A,inc,card,appear⟩ := pick_chains pp sub close
  have eq := eq_of_subset_of_card_le inc (count.trans_eq card.symm)
  rwa [eq] at appear

lemma saturation_bounds (pp : p.Prime) (vp : 0 < v)
    (sub : S ⊆ (p^a*v).divisors)
    (count : v.divisors.card ≤ S.card)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2*e) :
    v < 2*p^a ∧ (3 ∣ v → p*v < 6*p^a) := by
  have used := saturated pp sub count close
  obtain ⟨i,hi,ism⟩ := used 1 (Nat.mem_divisors.mpr ⟨one_dvd v,vp.ne'⟩)
  obtain ⟨j,_,jsm⟩ := used v (Nat.mem_divisors.mpr ⟨dvd_refl _,vp.ne'⟩)
  rw [mul_one] at ism
  have cap := Nat.pow_le_pow_right pp.pos hi
  have lo : v ≤ p^j*v := Nat.le_mul_of_pos_left _ (pow_pos pp.pos _)
  have small := lo.trans_lt (close _ jsm _ ism)
  refine ⟨by omega,?_⟩
  intro dv
  obtain ⟨t,_,tsm⟩ := used 3 (Nat.mem_divisors.mpr ⟨dv,vp.ne'⟩)
  have lt : t < i := by
    by_contra! ge
    have h := Nat.pow_le_pow_right pp.pos ge
    have e := close _ tsm _ ism
    omega
  have next : p*p^t ≤ p^a := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right pp.pos (lt.trans_le hi)
  have h := Nat.mul_lt_mul_of_pos_left (lo.trans_lt (close _ jsm _ tsm)) pp.pos
  have eq : p*(2*(p^t*3))=6*(p*p^t) := by ring
  omega

end WidthPeak

/-!
# A prime replacement preserving the divisor count
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v w r : ℕ}

lemma unchanged_count (vo : Odd v) (rp : r.Prime) (ro : Odd r) (qp : q.Prime)
    (lt : r < q) (dv : q ∣ v) (fresh : ¬r ∣ v) :
    ∃ w : ℕ, Odd w ∧ w.divisors.card=v.divisors.card ∧ q*w ≤ r*v := by
  have vp : 0 < v := by obtain ⟨k,hk⟩ := vo;omega
  obtain ⟨e,t,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd vp.ne' q qp.ne_one
  have td : t ∣ v := eq.symm ▸ dvd_mul_left _ _
  have odd := odd_of_divides vo td
  have cp : Nat.Coprime q t := qp.coprime_iff_not_dvd.mpr nd
  have cr : Nat.Coprime r t := rp.coprime_iff_not_dvd.mpr (fun h => fresh (h.trans td))
  refine ⟨r^e*t,ro.pow.mul odd,?_,?_⟩
  · rw [eq,(cp.pow_left e).card_divisors_mul,(cr.pow_left e).card_divisors_mul,
      prime_power_card rp,prime_power_card qp]
  rw [eq]
  cases e with
  | zero =>
    rw [pow_zero,one_mul] at eq
    exact (nd (eq ▸ dv)).elim
  | succ b =>
    rw [pow_succ',pow_succ']
    have le := Nat.pow_le_pow_left lt.le b
    calc
      q*(r*r^b*t) = q*r*t*r^b := by ring
      _ ≤ q*r*t*q^b := Nat.mul_le_mul_left _ le
      _ = r*(q*q^b*t) := by ring

lemma full_competitor (ht : IsTerm n u) (odd : Odd w) (num : w.divisors.card=n) :
    u ≤ w*w := by
  have wp : 0 < w := by obtain ⟨k,hk⟩ := odd;omega
  have h := all_divisors odd (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w)
  rw [num] at h
  have first := ht.2 ⟨Nat.succ_le_of_lt (by positivity : 0 < 2^(Nat.log 2 w)*w),h⟩
  exact first.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 wp.ne'))

lemma ratio_contradiction {P j l : ℕ} (vp : 0 < v)
    (first : P*v ≤ w*w) (shrink : j*w ≤ l*v) (small : l*l*v < j*j*P) : False := by
  have h := Nat.mul_le_mul shrink shrink
  have both : j*j*(P*v) ≤ l*l*v*v := by
    calc
      _ ≤ j*j*(w*w) := Nat.mul_le_mul_left _ first
      _ = j*w*(j*w) := by ring
      _ ≤ l*v*(l*v) := h
      _ = _ := by ring
  rw [← mul_assoc] at both
  exact (Nat.mul_lt_mul_of_pos_right small vp).not_ge both

end WidthPeak

/-!
# A strict bound after deleting any full prime-power factor
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v : ℕ}

theorem strict_full (pp : p.Prime) (ne : ¬p ∣ v) (ho : Odd (p^a*v))
    (big : 2 < p^a*v) (ht : IsTerm n (p^a*v)) (pn : 0 < n) :
    n < v.divisors.card := by
  by_contra! high
  have eq : v.divisors.card=n :=
    le_antisymm high (odd_capacity ho ht pp (show p^a*v=p^a*v from rfl))
  have vo := odd_of_divides ho (dvd_mul_left v (p^a))
  have vp : 0 < v := by obtain ⟨j,hj⟩ := vo;omega
  obtain ⟨S,sub,card,close⟩ := ((odd_peak ho pn).mp ht.1.2).1
  obtain ⟨twice,six⟩ := saturation_bounds pp vp sub (high.trans_eq card.symm) close
  have av : 0 < a := by
    by_contra! z
    rw [show a=0 by omega,pow_zero,one_mul] at big
    rw [show a=0 by omega,pow_zero] at twice
    omega
  have prime_odd := odd_of_divides ho
    (dvd_mul_of_dvd_left (dvd_pow_self p av.ne') v)
  have vn : v ≠ 1 := by
    intro o
    rw [o,Nat.divisors_one,card_singleton] at eq
    have := first_lower ht eq.symm
    omega
  by_cases dv : 3 ∣ v
  · have five : 5 ≤ p := by
      have lp := pp.two_le
      have no : p ≠ 3 := fun e => ne (e.symm ▸ dv)
      rw [Nat.odd_iff] at prime_odd
      omega
    have h := six dv
    have sq := full_competitor ht vo eq
    have highp : p^a ≤ v := Nat.le_of_mul_le_mul_right sq vp
    have ple : p ≤ 5 := by
      have h1 := h.trans_le (Nat.mul_le_mul_left 6 highp)
      have les := Nat.lt_of_mul_lt_mul_right h1
      omega
    have pe : p=5 := by omega
    subst p
    obtain ⟨e,t,nt,et⟩ := Nat.exists_eq_pow_mul_and_not_dvd vp.ne' 3 (by decide)
    have td : t ∣ v := et.symm ▸ dvd_mul_left _ _
    have tn : t ≠ 1 := by
      intro one
      rw [one,mul_one] at et
      have exclude := forced_three ho ht pn big pp Nat.prime_three a e
      exact exclude (congrArg ((5:ℕ)^a*·) et)
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd tn
    have qv := qd.trans td
    have seven : 7 ≤ q := by
      have qo := odd_of_divides vo qv
      have q2 := qp.two_le
      have q3 : q ≠ 3 := fun e => nt (e ▸ qd)
      have q5 : q ≠ 5 := fun e => ne (e ▸ qv)
      rw [Nat.odd_iff] at qo
      omega
    obtain ⟨w,wo,wc,small⟩ := unchanged_count vo Nat.prime_five (by decide) qp
      (by omega) qv ne
    exact ratio_contradiction vp (full_competitor ht wo (wc.trans eq))
      ((Nat.mul_le_mul_right w seven).trans small) (by omega)
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd vn
  have five : 5 ≤ q := by
    have qo := odd_of_divides vo qd
    have h := qp.two_le
    have q3 : q ≠ 3 := fun e => dv (e ▸ qd)
    rw [Nat.odd_iff] at qo
    omega
  obtain ⟨w,wo,wc,small⟩ := unchanged_count vo Nat.prime_three (by decide) qp
    (by omega) qd dv
  exact ratio_contradiction vp (full_competitor ht wo (wc.trans eq))
    ((Nat.mul_le_mul_right w five).trans small) (by omega)

end WidthPeak

/-!
# One missing divisor in a complete row
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v : ℕ} {S : Finset ℕ}

/-- The largest dyadic threshold at most v admits all proper divisors,
but excludes the pair 1,v. This generalizes the one-deletion construction
of @wzwzwz9394, note 2406922. -/
theorem one_less (ht : IsTerm n u) (pn : 0 < n) (vo : Odd v)
    (num : v.divisors.card=n+1) : 2*u ≤ v*v := by
  have vp : 0 < v := by obtain ⟨j,hj⟩ := vo;omega
  have big : 1 < v := by
    by_contra! small
    rw [show v=1 by omega,Nat.divisors_one,card_singleton] at num
    omega
  have nz : Nat.log 2 v ≠ 0 := by
    intro z
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
    rw [z] at h
    norm_num at h
    omega
  obtain ⟨a,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have le := Nat.pow_log_le_self 2 vp.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  rw [eq] at le hi
  rw [pow_succ' (2:ℕ) (a+1)] at hi
  have vm := Nat.mem_divisors.mpr ⟨dvd_refl v,vp.ne'⟩
  have om := Nat.mem_divisors.mpr ⟨one_dvd v,vp.ne'⟩
  have peak : HasMaxWidth (2^a*v) n := by
    apply (peak_iff vo a pn).mpr
    constructor
    · refine ⟨v.divisors.erase v,erase_subset _ _,by rw [card_erase_of_mem vm,num];omega,?_⟩
      intro d dm e em
      have small : d < 2^(a+1) := by
        by_contra! high
        exact (mem_erase.mp dm).1 (incomparable (k:=v) (by omega) le_rfl
          (Nat.dvd_of_mem_divisors (mem_erase.mp dm).2) vp)
      exact small.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors (mem_erase.mp em).2))
    intro T sub close
    by_contra! large
    have same := eq_of_subset_of_card_le sub (by omega)
    rw [same] at close
    exact (close _ vm _ om).not_ge (by simpa using le)
  have h := ht.2 ⟨Nat.succ_le_of_lt (by positivity : 0 < 2^a*v),peak⟩
  exact (Nat.mul_le_mul_left 2 h).trans (by
    rw [← mul_assoc,← pow_succ']; exact Nat.mul_le_mul_right _ le)

end WidthPeak

/-!
# The projection with one missing element and its reciprocal
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v : ℕ} {S : Finset ℕ}

lemma almost_all (pp : p.Prime) (vp : 0 < v)
    (wide : 2*p^a ≤ v) (sub : S ⊆ (p^a*v).divisors)
    (count : v.divisors.card=S.card+1)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < 2*e) :
    ∃ T : Finset ℕ, (∀ d ∈ T, ∀ e ∈ T, d < 2*e) ∧
      (∀ z ∈ v.divisors, z ≠ v → ∃ i ≤ a, p^i*z ∈ T) := by
  obtain ⟨A,inc,card,appear⟩ := pick_chains pp sub close
  have missing {d : ℕ} (dm : d ∈ v.divisors) (absent : d ∉ A) :
      A = v.divisors.erase d := by
    apply eq_of_subset_of_card_le
    · intro z zm
      exact mem_erase.mpr ⟨fun e => absent (e ▸ zm),inc zm⟩
    rw [card_erase_of_mem dm]
    omega
  have vm := Nat.mem_divisors.mpr ⟨dvd_refl v,vp.ne'⟩
  by_cases h : v ∈ A
  · have absent : 1 ∉ A := by
      intro one
      obtain ⟨i,hi,im⟩ := appear 1 one
      obtain ⟨j,_,jm⟩ := appear v h
      rw [mul_one] at im
      have le := Nat.pow_le_pow_right pp.pos hi
      have lo : v ≤ p^j*v := Nat.le_mul_of_pos_left _ (pow_pos pp.pos _)
      have lt := close _ jm _ im
      omega
    have miss := missing (Nat.mem_divisors.mpr ⟨one_dvd v,vp.ne'⟩) absent
    refine ⟨S.image (fun d => (p^a*v)/d),?_,?_⟩
    · intro d dm e em
      obtain ⟨x,xm,rfl⟩ := mem_image.mp dm
      obtain ⟨y,ym,rfl⟩ := mem_image.mp em
      exact flip_close (sub ym) (sub xm) (close y ym x xm)
    intro z zm ne
    have div := Nat.dvd_of_mem_divisors zm
    have inA : v/z ∈ A := by
      rw [miss]
      refine mem_erase.mpr ⟨?_,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd div,vp.ne'⟩⟩
      intro eq
      have h1 := Nat.mul_div_cancel' div
      rw [eq,mul_one] at h1
      exact ne h1
    obtain ⟨i,hi,im⟩ := appear _ inA
    refine ⟨a-i,Nat.sub_le _ _,mem_image.mpr ⟨_,im,?_⟩⟩
    apply Nat.div_eq_of_eq_mul_right (Nat.pos_of_mem_divisors (sub im))
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hi,Nat.div_mul_cancel div]
  refine ⟨S,close,?_⟩
  intro z zm ne
  apply appear
  rw [missing vm h]
  exact mem_erase.mpr ⟨ne,zm⟩

end WidthPeak

/-!
# Two consequences of all proper chains being present
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v : ℕ} {T : Finset ℕ}

lemma two_primes_in_complement (pp : p.Prime) (ho : Odd (p^a*v))
    (big : 2 < p^a*v) (ht : IsTerm n (p^a*v)) (pn : 0 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ∣ v ∧ r ∣ v ∧ 3 ≤ q ∧ q+2 ≤ r := by
  have vo := odd_of_divides ho (dvd_mul_left v (p^a))
  have vp : 0 < v := by obtain ⟨j,hj⟩ := vo;omega
  have exclude {q : ℕ} (pq : q.Prime) := forced_three ho ht pn big pp pq
  have vn : v ≠ 1 := by
    intro one
    exact exclude Nat.prime_three a 0 (by rw [one,pow_zero])
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd vn
  obtain ⟨e,t,nt,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd vp.ne' q qp.ne_one
  have tn : t ≠ 1 := by
    intro one
    rw [one,mul_one] at eq
    exact exclude qp a e (by rw [eq])
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd tn
  have rv : r ∣ v := rd.trans (eq.symm ▸ dvd_mul_left _ _)
  have ne : r ≠ q := fun e => nt (e ▸ rd)
  have qo := odd_of_divides vo qd
  have ro := odd_of_divides vo rv
  rw [Nat.odd_iff] at qo ro
  have a1 := qp.two_le
  have a2 := rp.two_le
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨r,q,rp,qp,rv,qd,by omega,by omega⟩
  exact ⟨q,r,qp,rp,qd,rv,by omega,by omega⟩

lemma cofactor_size (pp : p.Prime) (vb : 1 < v)
    (close : ∀ d ∈ T, ∀ e ∈ T, d < 2*e)
    (appear : ∀ z ∈ v.divisors, z ≠ v → ∃ i ≤ a, p^i*z ∈ T)
    (qd : q ∣ v) (qb : 1 < q) : v < 2*q*p^a := by
  have vp : 0 < v := by omega
  obtain ⟨i,hi,im⟩ := appear 1 (Nat.mem_divisors.mpr ⟨one_dvd v,vp.ne'⟩) vb.ne
  obtain ⟨j,_,jm⟩ := appear (v/q)
    (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd qd,vp.ne'⟩) (Nat.div_lt_self vp qb).ne
  rw [mul_one] at im
  have le := Nat.pow_le_pow_right pp.pos hi
  have lo : v/q ≤ p^j*(v/q) := Nat.le_mul_of_pos_left _ (pow_pos pp.pos _)
  have h := lo.trans_lt (close _ jm _ im)
  have lt := Nat.mul_lt_mul_of_pos_left (by omega : v/q < 2*p^a) (by omega : 0 < q)
  rwa [Nat.mul_div_cancel' qd,← mul_assoc,mul_comm q 2] at lt

lemma three_present (pp : p.Prime) (vb : 3 < v) (dvd : 3 ∣ v)
    (close : ∀ d ∈ T, ∀ e ∈ T, d < 2*e)
    (appear : ∀ z ∈ v.divisors, z ≠ v → ∃ i ≤ a, p^i*z ∈ T) :
    p < 6 ∧ p*v < 18*p^a := by
  have vp : 0 < v := by omega
  obtain ⟨i,ia,im⟩ := appear 1 (Nat.mem_divisors.mpr ⟨one_dvd v,vp.ne'⟩) (by omega)
  obtain ⟨j,_,jm⟩ := appear 3 (Nat.mem_divisors.mpr ⟨dvd,vp.ne'⟩) vb.ne
  obtain ⟨t,_,tm⟩ := appear (v/3)
    (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd,vp.ne'⟩) (Nat.div_lt_self vp (by decide)).ne
  rw [mul_one] at im
  have ji : j < i := by
    by_contra! h
    have le := Nat.pow_le_pow_right pp.pos h
    have hit := close _ jm _ im
    omega
  have le : p*p^j ≤ p^i := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right pp.pos ji
  have hi := close _ im _ jm
  have small : p < 6 := Nat.lt_of_mul_lt_mul_right (by omega : p*p^j < 6*p^j)
  have lo : v/3 ≤ p^t*(v/3) := Nat.le_mul_of_pos_left _ (pow_pos pp.pos _)
  have dis := close _ tm _ jm
  have mult := Nat.mul_div_cancel' dvd
  have rel := Nat.mul_lt_mul_of_pos_left (by omega : v < 18*p^j) pp.pos
  have ge := Nat.pow_le_pow_right pp.pos (show j+1 ≤ a from ji.trans_le ia)
  rw [pow_succ'] at ge
  rw [mul_left_comm p 18] at rel
  exact ⟨small,by omega⟩

end WidthPeak

/-!
# Two unused chains are forced for each prime coordinate
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v : ℕ}

/-- Removing the entire power of any prime from an odd first occurrence
leaves at least two more divisors than the prescribed peak. -/
theorem two_unused (pp : p.Prime) (av : 0 < a) (ne : ¬p ∣ v)
    (ho : Odd (p^a*v)) (big : 2 < p^a*v) (ht : IsTerm n (p^a*v)) (pn : 0 < n) :
    n+2 ≤ v.divisors.card := by
  have strict := strict_full pp ne ho big ht pn
  by_contra! small
  have count : v.divisors.card = n+1 := by omega
  have vo := odd_of_divides ho (dvd_mul_left v (p^a))
  have vp : 0 < v := by obtain ⟨k,hk⟩ := vo;omega
  have po := odd_of_divides ho (dvd_mul_of_dvd_left (dvd_pow_self p av.ne') v)
  have bound := one_less ht pn vo count
  rw [← mul_assoc] at bound
  have large := Nat.le_of_mul_le_mul_right bound vp
  obtain ⟨S,sub,card,close⟩ := ((odd_peak ho pn).mp ht.1.2).1
  obtain ⟨T,short,appear⟩ := almost_all pp vp large sub (by omega) close
  obtain ⟨q,r,qp,rp,qd,rd,ql,rl⟩ := two_primes_in_complement pp ho big ht pn
  have rv := Nat.le_of_dvd vp rd
  have vb : 3 < v := by omega
  have beat {w : ℕ} (wo : Odd w) (cw : w.divisors.card=v.divisors.card) :
      2*p^a*v ≤ w*w := by
    rw [mul_assoc]
    exact one_less ht pn wo (cw.trans count)
  by_cases dv : 3 ∣ v
  · obtain ⟨six,cap⟩ := three_present pp vb dv short appear
    have not3 : p ≠ 3 := fun e => ne (e.symm ▸ dv)
    have five : p=5 := by
      have := pp.two_le
      rw [Nat.odd_iff] at po
      omega
    subst p
    have seven : 7 ≤ r := by
      have ro := odd_of_divides vo rd
      have not5 : r ≠ 5 := fun e => ne (e ▸ rd)
      rw [Nat.odd_iff] at ro
      omega
    obtain ⟨w,wo,cw,cut⟩ := unchanged_count vo Nat.prime_five (by decide) rp (by omega) rd ne
    exact ratio_contradiction vp (beat wo cw) ((Nat.mul_le_mul_right w seven).trans cut)
      (by omega)
  have five : 5 ≤ q := by
    have qo := odd_of_divides vo qd
    have not3 : q ≠ 3 := fun e => dv (e ▸ qd)
    rw [Nat.odd_iff] at qo
    omega
  have l := cofactor_size pp (by omega : 1 < v) short appear qd qp.one_lt
  have ratio : 9*q ≤ r*r := by
    have h := Nat.mul_le_mul rl rl
    nlinarith [Nat.mul_le_mul_left q five]
  obtain ⟨w,wo,cw,cut⟩ := unchanged_count vo Nat.prime_three (by decide) rp (by omega) rd dv
  apply ratio_contradiction vp (beat wo cw) cut
  calc
    3*3*v < 3*3*(2*q*p^a) := Nat.mul_lt_mul_of_pos_left l (by decide)
    _ = 9*q*(2*p^a) := by ring
    _ ≤ r*r*(2*p^a) := Nat.mul_le_mul_right _ ratio

end WidthPeak

/-!
# Certificates for the number of divisors of a rough integer
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma rough_step (P Q K M : ℕ) (L T : List (ℕ × ℕ))
    (pmin : 17 ≤ P) (cap : K ≤ 345945600) (bound : K/P ≤ M)
    (next : ∀ q : ℕ, q.Prime → P < q → Q ≤ q)
    (unit : (1,1) ∈ L)
    (validate : ((List.range 6).all fun j => T.all fun z =>
      decide (K < P^(j+1)*z.1) || L.any (fun c =>
        decide (c.1 ≤ P^(j+1)*z.1) && decide ((j+2)*z.2 ≤ c.2))) = true)
    (ih : ∀ v : ℕ, 0 < v → v ≤ M → (∀ q : ℕ, q.Prime → q ∣ v → Q ≤ q) →
      ∃ t ∈ T, t.1 ≤ v ∧ v.divisors.card ≤ t.2) :
    ∀ u : ℕ, 0 < u → u ≤ K → (∀ q : ℕ, q.Prime → q ∣ u → P ≤ q) →
      ∃ t ∈ L, t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  intro u up uk rough
  by_cases one : u=1
  · exact ⟨(1,1),unit,by simp [one],by simp [one]⟩
  let p := u.minFac
  have pp : p.Prime := Nat.minFac_prime one
  have du : p ∣ u := Nat.minFac_dvd _
  have ge := rough _ pp du
  obtain ⟨e,v,ne,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd up.ne' p pp.ne_one
  have ep : e ≠ 0 := by
    rintro rfl
    rw [pow_zero,one_mul] at eq
    exact ne (eq ▸ du)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep
  have vp : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at eq
    omega
  have pv : P^(j+1)*v ≤ u :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ge _)).trans_eq eq.symm
  have jb : j < 6 := by
    by_contra! large
    have lo : 17^7 ≤ P^(j+1) := (Nat.pow_le_pow_left pmin _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have b := lo.trans (Nat.le_mul_of_pos_right _ vp)
    omega
  have vm : v ≤ M := by
    apply le_trans _ bound
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact (Nat.mul_le_mul_right v (Nat.le_self_pow ep P)).trans (pv.trans uk)
  have hf : ∀ q : ℕ, q.Prime → q ∣ v → Q ≤ q := by
    intro q qp qd
    have dv : v ∣ u := ⟨p^(j+1),eq.trans (mul_comm _ _)⟩
    have pq : p ≤ q := Nat.minFac_le_of_dvd qp.two_le (qd.trans dv)
    have diff : p ≠ q := fun h => ne (h.symm ▸ qd)
    exact next q qp (ge.trans_lt (lt_of_le_of_ne pq diff))
  obtain ⟨z,zm,zv,zd⟩ := ih v vp vm hf
  have h := List.all_eq_true.mp (List.all_eq_true.mp validate j (List.mem_range.mpr jb)) z zm
  have here := (Nat.mul_le_mul_left (P^(j+1)) zv).trans pv
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact ((of_decide_eq_true h).not_ge (here.trans uk)).elim
  obtain ⟨c,cm,good⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at good
  refine ⟨c,cm,(of_decide_eq_true good.1).trans here,?_⟩
  have cp := (pp.coprime_iff_not_dvd.mpr ne).pow_left (j+1)
  rw [eq,cp.card_divisors_mul,prime_power_card pp]
  exact (Nat.mul_le_mul_left _ zd).trans (of_decide_eq_true good.2)

end WidthPeak

/-!
# Successive bounds for primes from seventeen onwards
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma rough_41 :
    ∀ u : ℕ, 0 < u → u ≤ 1 → (∀ q : ℕ, q.Prime → q ∣ u → 41 ≤ q) →
      ∃ t ∈ ([(1,1)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  intro u up ub _
  have e : u=1 := by omega
  exact ⟨(1,1),by simp,by simp [e],by simp [e]⟩

lemma rough_37 :
    ∀ u : ℕ, 0 < u → u ≤ 51 → (∀ q : ℕ, q.Prime → q ∣ u → 37 ≤ q) →
      ∃ t ∈ ([(1,1), (37,2)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  refine rough_step 37 41 51 1 _ _ (by decide) (by decide) (by decide) ?_
    (by simp) (by decide +kernel) rough_41
  intro q prime lo
  by_contra! hi
  interval_cases q <;> norm_num at prime

lemma rough_31 :
    ∀ u : ℕ, 0 < u → u ≤ 1605 → (∀ q : ℕ, q.Prime → q ∣ u → 31 ≤ q) →
      ∃ t ∈ ([(1,1), (31,2), (961,3), (1147,4)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  refine rough_step 31 37 1605 51 _ _ (by decide) (by decide) (by decide) ?_
    (by simp) (by decide +kernel) rough_37
  intro q prime lo
  by_contra! hi
  interval_cases q <;> norm_num at prime

lemma rough_29 :
    ∀ u : ℕ, 0 < u → u ≤ 46566 → (∀ q : ℕ, q.Prime → q ∣ u → 29 ≤ q) →
      ∃ t ∈ ([(1,1), (29,2), (841,3), (899,4), (26071,6), (33263,8)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  refine rough_step 29 31 46566 1605 _ _ (by decide) (by decide) (by decide) ?_
    (by simp) (by decide +kernel) rough_31
  intro q prime lo
  by_contra! hi
  interval_cases q; norm_num at prime

lemma rough_23 :
    ∀ u : ℕ, 0 < u → u ≤ 1071039 → (∀ q : ℕ, q.Prime → q ∣ u → 23 ≤ q) →
      ∃ t ∈ ([(1,1), (23,2), (529,3), (667,4), (15341,6), (20677,8), (444889,9), (475571,12), (765049,16)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  refine rough_step 23 29 1071039 46566 _ _ (by decide) (by decide) (by decide) ?_
    (by simp) (by decide +kernel) rough_29
  intro q prime lo
  by_contra! hi
  interval_cases q <;> norm_num at prime

lemma rough_19 :
    ∀ u : ℕ, 0 < u → u ≤ 20349741 → (∀ q : ℕ, q.Prime → q ∣ u → 19 ≤ q) →
      ∃ t ∈ ([(1,1), (19,2), (361,3), (437,4), (8303,6), (12673,8), (190969,9), (240787,12), (392863,16), (5538101,18), (7464397,24), (14535931,32)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  refine rough_step 19 23 20349741 1071039 _ _ (by decide) (by decide) (by decide) ?_
    (by simp) (by decide +kernel) rough_23
  intro q prime lo
  by_contra! hi
  interval_cases q <;> norm_num at prime

lemma rough_17 :
    ∀ u : ℕ, 0 < u → u ≤ 345945600 → (∀ q : ℕ, q.Prime → q ∣ u → 17 ≤ q) →
      ∃ t ∈ ([(1,1), (17,2), (289,3), (323,4), (5491,6), (7429,8), (104329,9), (126293,12), (215441,16), (2399567,18), (3662497,24), (6678671,32), (69587443,36), (113537407,48), (247110827,64)] : List (ℕ × ℕ)),
        t.1 ≤ u ∧ u.divisors.card ≤ t.2 := by
  refine rough_step 17 19 345945600 20349741 _ _ (by decide) (by decide) (by decide) ?_
    (by simp) (by decide +kernel) rough_19
  intro q prime lo
  by_contra! hi
  interval_cases q; norm_num at prime

end WidthPeak

/-!
# Linear certificates for an exact width from a sorted divisor list
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {B : ℕ}

/-- Adjacent comparisons suffice for strict sorting. -/
lemma sorted_adjacent (ds : List ℕ)
    (ok : (ds.zip ds.tail).all (fun z => decide (z.1 < z.2)) = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      simp only [List.tail_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,
        decide_eq_true_eq] at ok
      have st := ih ok.2
      rw [List.pairwise_cons]
      refine ⟨?_,st⟩
      intro d mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ok.1
      exact ok.1.trans ((List.pairwise_cons.mp st).1 _ m)

lemma upper_sorted (ds : List ℕ) (ord : ds.Pairwise (· < ·))
    (checks : (ds.zip (ds.drop n)).all (fun z => decide (B*z.1 ≤ z.2)) = true)
    (S : Finset ℕ) (sub : ∀ d ∈ S, d ∈ ds)
    (close : ∀ d ∈ S, ∀ e ∈ S, d < B*e) : S.card ≤ n := by
  induction ds with
  | nil =>
    have emp : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d dm => by
      have h := sub d dm
      simp at h
    simp [emp]
  | cons a ds ih =>
    have tl := (List.pairwise_cons.mp ord).2
    by_cases head : a ∈ S
    · have large (d : ℕ) (dm : d ∈ (a::ds).drop n) : B*a ≤ d := by
        have ss := ord.sublist (List.drop_sublist n _)
        cases eq : (a::ds).drop n with
        | nil => rw [eq] at dm; simp at dm
        | cons b l =>
          rw [eq] at dm ss checks
          simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at checks
          rcases List.mem_cons.mp dm with rfl|m
          · exact checks.1
          exact checks.1.trans (List.pairwise_cons.mp ss |>.1 _ m).le
      have small : S ⊆ ((a::ds).take n).toFinset := by
        intro d dm
        apply List.mem_toFinset.mpr
        have mem := sub d dm
        rw [← List.take_append_drop n (a::ds)] at mem
        exact (List.mem_append.mp mem).resolve_right
          (fun h => (close _ dm _ head).not_ge (large d h))
      exact (card_le_card small).trans ((List.toFinset_card_le _).trans (by
        rw [List.length_take]; exact min_le_left _ _))
    apply ih tl _ (fun d dm => (List.mem_cons.mp (sub d dm)).resolve_left
      (fun e => head (e ▸ dm)))
    have eq : ds.drop n = ((a::ds).drop n).drop 1 := by
      rw [List.drop_drop,List.drop_succ_cons]
    rw [eq]
    cases e : (a::ds).drop n with
    | nil => simp
    | cons b t =>
      rw [e] at checks
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at checks
      exact checks.2

lemma factor_count {z d : ℕ} (pp : p.Prime) (e : ℕ) (ne : ¬ p ∣ z)
    (card : z.divisors.card=d) : (p^e*z).divisors.card=(e+1)*d := by
  rw [((pp.coprime_iff_not_dvd.mpr ne).pow_left e).card_divisors_mul,
    prime_power_card pp,card]

lemma certificate (u a n x j c : ℕ) (ds : List ℕ)
    (ho : Odd u) (pn : 0 < n) (count : u.divisors.card=c)
    (data : (decide (ds.length=c) &&
      ds.all (fun d => decide (d ∣ u)) &&
      (ds.zip ds.tail).all (fun z => decide (z.1 < z.2)) &&
      (ds.zip (ds.drop n)).all (fun z => decide (2^(a+1)*z.1 ≤ z.2)) &&
      decide (((ds.drop j).take n).length=n) &&
      ((ds.drop j).take n).all (fun d => decide (x ≤ d) && decide (d < 2^(a+1)*x))) = true) :
    HasMaxWidth (2^a*u) n := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨⟨⟨⟨⟨len,div⟩,sort⟩,check⟩,size⟩,ok⟩ := data
  have ord := sorted_adjacent ds sort
  have up : 0 < u := by obtain ⟨j,hj⟩ := ho;omega
  have eq : ds.toFinset=u.divisors := by
    apply eq_of_subset_of_card_le
    · intro d dm
      exact Nat.mem_divisors.mpr ⟨of_decide_eq_true
        (List.all_eq_true.mp div d (List.mem_toFinset.mp dm)),up.ne'⟩
    rw [List.toFinset_card_of_nodup ord.nodup,len,count]
  apply (peak_iff ho a pn).mpr
  constructor
  · let L := (ds.drop j).take n
    have sub : L.Sublist ds := (List.take_sublist _ _).trans (List.drop_sublist _ _)
    refine ⟨L.toFinset,?_,(List.toFinset_card_of_nodup (ord.sublist sub).nodup).trans size,?_⟩
    · rw [←eq]
      exact fun d dm => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp dm))
    intro d dm e em
    simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have fd := ok d (List.mem_toFinset.mp dm)
    have fe := ok e (List.mem_toFinset.mp em)
    exact fd.2.trans_le (Nat.mul_le_mul_left _ fe.1)
  intro S sub close
  exact upper_sorted ds ord check S
    (fun d dm => List.mem_toFinset.mp (eq.symm ▸ sub dm)) close

end WidthPeak

/-!
# Exact witnesses at prescribed widths
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

theorem witness_1 : HasMaxWidth 1 ((1:ℕ):ℤ) := by
  exact certificate 1 0 1 1 0 1
    [1]
    (by decide +kernel) (by decide +kernel)
    (show (1:ℕ).divisors.card = 1 by simp)
    (by decide +kernel)

theorem witness_2 : HasMaxWidth 6 ((2:ℕ):ℤ) := by
  exact certificate 3 1 2 1 0 2
    [1,3]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))
    (by decide +kernel)

theorem witness_3 : HasMaxWidth 60 ((3:ℕ):ℤ) := by
  exact certificate 15 2 3 1 0 4
    [1,3,5,15]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5) (d:=2) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem witness_4 : HasMaxWidth 120 ((4:ℕ):ℤ) := by
  exact certificate 15 3 4 1 0 4
    [1,3,5,15]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5) (d:=2) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem witness_5 : HasMaxWidth 360 ((5:ℕ):ℤ) := by
  exact certificate 45 3 5 1 0 6
    [1,3,5,9,15,45]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5) (d:=2) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem witness_6 : HasMaxWidth 840 ((6:ℕ):ℤ) := by
  exact certificate 105 3 6 3 1 8
    [1,3,5,7,15,21,35,105]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_7 : HasMaxWidth 3360 ((7:ℕ):ℤ) := by
  exact certificate 105 5 7 1 0 8
    [1,3,5,7,15,21,35,105]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_8 : HasMaxWidth 2520 ((8:ℕ):ℤ) := by
  exact certificate 315 3 8 3 1 12
    [1,3,5,7,9,15,21,35,45,63,105,315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_9 : HasMaxWidth 5040 ((9:ℕ):ℤ) := by
  exact certificate 315 4 9 3 1 12
    [1,3,5,7,9,15,21,35,45,63,105,315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_10 : HasMaxWidth 10080 ((10:ℕ):ℤ) := by
  exact certificate 315 5 10 1 0 12
    [1,3,5,7,9,15,21,35,45,63,105,315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_11 : HasMaxWidth 15120 ((11:ℕ):ℤ) := by
  exact certificate 945 4 11 5 2 16
    [1,3,5,7,9,15,21,27,35,45,63,105,135,189,315,945]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_12 : HasMaxWidth 32760 ((12:ℕ):ℤ) := by
  exact certificate 4095 3 12 7 3 24
    [1,3,5,7,9,13,15,21,35,39,45,63,65,91,105,117,195,273,315,455,585,819,1365,4095]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=455) (d:=8) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=91) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_13 : HasMaxWidth 27720 ((13:ℕ):ℤ) := by
  exact certificate 3465 3 13 7 3 24
    [1,3,5,7,9,11,15,21,33,35,45,55,63,77,99,105,165,231,315,385,495,693,1155,3465]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=385) (d:=8) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_14 : HasMaxWidth 50400 ((14:ℕ):ℤ) := by
  exact certificate 1575 5 14 5 2 18
    [1,3,5,7,9,15,21,25,35,45,63,75,105,175,225,315,525,1575]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=175) (d:=6) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem witness_15 : HasMaxWidth 98280 ((15:ℕ):ℤ) := by
  exact certificate 12285 3 15 13 5 32
    [1,3,5,7,9,13,15,21,27,35,39,45,63,65,91,105,117,135,189,195,273,315,351,455,585,819,945,1365,1755,2457,4095,12285]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=455) (d:=8) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=91) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_16 : HasMaxWidth 83160 ((16:ℕ):ℤ) := by
  exact certificate 10395 3 16 21 7 32
    [1,3,5,7,9,11,15,21,27,33,35,45,55,63,77,99,105,135,165,189,231,297,315,385,495,693,945,1155,1485,2079,3465,10395]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=385) (d:=8) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_17 : HasMaxWidth 110880 ((17:ℕ):ℤ) := by
  exact certificate 3465 5 17 5 2 24
    [1,3,5,7,9,11,15,21,33,35,45,55,63,77,99,105,165,231,315,385,495,693,1155,3465]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=385) (d:=8) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_18 : HasMaxWidth 138600 ((18:ℕ):ℤ) := by
  exact certificate 17325 3 18 33 9 36
    [1,3,5,7,9,11,15,21,25,33,35,45,55,63,75,77,99,105,165,175,225,231,275,315,385,495,525,693,825,1155,1575,1925,2475,3465,5775,17325]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1925) (d:=12) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_19 : HasMaxWidth 221760 ((19:ℕ):ℤ) := by
  exact certificate 3465 6 19 5 2 24
    [1,3,5,7,9,11,15,21,33,35,45,55,63,77,99,105,165,231,315,385,495,693,1155,3465]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=385) (d:=8) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_20 : HasMaxWidth 277200 ((20:ℕ):ℤ) := by
  exact certificate 17325 4 20 21 7 36
    [1,3,5,7,9,11,15,21,25,33,35,45,55,63,75,77,99,105,165,175,225,231,275,315,385,495,525,693,825,1155,1575,1925,2475,3465,5775,17325]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1925) (d:=12) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_21 : HasMaxWidth 332640 ((21:ℕ):ℤ) := by
  exact certificate 10395 5 21 5 2 32
    [1,3,5,7,9,11,15,21,27,33,35,45,55,63,77,99,105,135,165,189,231,297,315,385,495,693,945,1155,1485,2079,3465,10395]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=385) (d:=8) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_22 : HasMaxWidth 360360 ((22:ℕ):ℤ) := by
  exact certificate 45045 3 22 33 9 48
    [1,3,5,7,9,11,13,15,21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365,2145,3003,3465,4095,5005,6435,9009,15015,45045]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_23 : HasMaxWidth 554400 ((23:ℕ):ℤ) := by
  exact certificate 17325 5 23 9 4 36
    [1,3,5,7,9,11,15,21,25,33,35,45,55,63,75,77,99,105,165,175,225,231,275,315,385,495,525,693,825,1155,1575,1925,2475,3465,5775,17325]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1925) (d:=12) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_24 : HasMaxWidth 960960 ((24:ℕ):ℤ) := by
  exact certificate 15015 6 24 11 4 32
    [1,3,5,7,11,13,15,21,33,35,39,55,65,77,91,105,143,165,195,231,273,385,429,455,715,1001,1155,1365,2145,3003,5005,15015]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_25 : HasMaxWidth 831600 ((25:ℕ):ℤ) := by
  exact certificate 51975 4 25 25 8 48
    [1,3,5,7,9,11,15,21,25,27,33,35,45,55,63,75,77,99,105,135,165,175,189,225,231,275,297,315,385,495,525,675,693,825,945,1155,1485,1575,1925,2079,2475,3465,4725,5775,7425,10395,17325,51975]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1925) (d:=12) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_26 : HasMaxWidth 942480 ((26:ℕ):ℤ) := by
  exact certificate 58905 4 26 45 11 48
    [1,3,5,7,9,11,15,17,21,33,35,45,51,55,63,77,85,99,105,119,153,165,187,231,255,315,357,385,495,561,595,693,765,935,1071,1155,1309,1683,1785,2805,3465,3927,5355,6545,8415,11781,19635,58905]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=6545) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1309) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=187) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_27 : HasMaxWidth 720720 ((27:ℕ):ℤ) := by
  exact certificate 45045 4 27 33 9 48
    [1,3,5,7,9,11,13,15,21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365,2145,3003,3465,4095,5005,6435,9009,15015,45045]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_28 : HasMaxWidth 2217600 ((28:ℕ):ℤ) := by
  exact certificate 17325 7 28 5 2 36
    [1,3,5,7,9,11,15,21,25,33,35,45,55,63,75,77,99,105,165,175,225,231,275,315,385,495,525,693,825,1155,1575,1925,2475,3465,5775,17325]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1925) (d:=12) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_29 : HasMaxWidth 1965600 ((29:ℕ):ℤ) := by
  exact certificate 61425 5 29 25 8 48
    [1,3,5,7,9,13,15,21,25,27,35,39,45,63,65,75,91,105,117,135,175,189,195,225,273,315,325,351,455,525,585,675,819,945,975,1365,1575,1755,2275,2457,2925,4095,4725,6825,8775,12285,20475,61425]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=2275) (d:=12) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=91) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_30 : HasMaxWidth 1441440 ((30:ℕ):ℤ) := by
  exact certificate 45045 5 30 21 8 48
    [1,3,5,7,9,11,13,15,21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365,2145,3003,3465,4095,5005,6435,9009,15015,45045]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_31 : HasMaxWidth 3160080 ((31:ℕ):ℤ) := by
  exact certificate 197505 4 31 55 13 64
    [1,3,5,7,9,11,15,19,21,27,33,35,45,55,57,63,77,95,99,105,133,135,165,171,189,209,231,285,297,315,385,399,495,513,627,665,693,855,945,1045,1155,1197,1463,1485,1881,1995,2079,2565,3135,3465,3591,4389,5643,5985,7315,9405,10395,13167,17955,21945,28215,39501,65835,197505]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=7315) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1463) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=209) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_32 : HasMaxWidth 2827440 ((32:ℕ):ℤ) := by
  exact certificate 176715 4 32 77 16 64
    [1,3,5,7,9,11,15,17,21,27,33,35,45,51,55,63,77,85,99,105,119,135,153,165,187,189,231,255,297,315,357,385,459,495,561,595,693,765,935,945,1071,1155,1309,1485,1683,1785,2079,2295,2805,3213,3465,3927,5049,5355,6545,8415,10395,11781,16065,19635,25245,35343,58905,176715]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=6545) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1309) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=187) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_33 : HasMaxWidth 2162160 ((33:ℕ):ℤ) := by
  exact certificate 135135 4 33 55 14 64
    [1,3,5,7,9,11,13,15,21,27,33,35,39,45,55,63,65,77,91,99,105,117,135,143,165,189,195,231,273,297,315,351,385,429,455,495,585,693,715,819,945,1001,1155,1287,1365,1485,1755,2079,2145,2457,3003,3465,3861,4095,5005,6435,9009,10395,12285,15015,19305,27027,45045,135135]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_34 : HasMaxWidth 2882880 ((34:ℕ):ℤ) := by
  exact certificate 45045 6 34 11 5 48
    [1,3,5,7,9,11,13,15,21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365,2145,3003,3465,4095,5005,6435,9009,15015,45045]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_35 : HasMaxWidth 3603600 ((35:ℕ):ℤ) := by
  exact certificate 225225 4 35 33 10 72
    [1,3,5,7,9,11,13,15,21,25,33,35,39,45,55,63,65,75,77,91,99,105,117,143,165,175,195,225,231,273,275,315,325,385,429,455,495,525,585,693,715,819,825,975,1001,1155,1287,1365,1575,1925,2145,2275,2475,2925,3003,3465,3575,4095,5005,5775,6435,6825,9009,10725,15015,17325,20475,25025,32175,45045,75075,225225]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_36 : HasMaxWidth 5765760 ((36:ℕ):ℤ) := by
  exact certificate 45045 7 36 7 3 48
    [1,3,5,7,9,11,13,15,21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365,2145,3003,3465,4095,5005,6435,9009,15015,45045]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_37 : HasMaxWidth 5654880 ((37:ℕ):ℤ) := by
  exact certificate 176715 5 37 33 10 64
    [1,3,5,7,9,11,15,17,21,27,33,35,45,51,55,63,77,85,99,105,119,135,153,165,187,189,231,255,297,315,357,385,459,495,561,595,693,765,935,945,1071,1155,1309,1485,1683,1785,2079,2295,2805,3213,3465,3927,5049,5355,6545,8415,10395,11781,16065,19635,25245,35343,58905,176715]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=6545) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1309) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=187) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_38 : HasMaxWidth 4324320 ((38:ℕ):ℤ) := by
  exact certificate 135135 5 38 33 10 64
    [1,3,5,7,9,11,13,15,21,27,33,35,39,45,55,63,65,77,91,99,105,117,135,143,165,189,195,231,273,297,315,351,385,429,455,495,585,693,715,819,945,1001,1155,1287,1365,1485,1755,2079,2145,2457,3003,3465,3861,4095,5005,6435,9009,10395,12285,15015,19305,27027,45045,135135]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_39 : HasMaxWidth 9979200 ((39:ℕ):ℤ) := by
  exact certificate 155925 6 39 21 7 60
    [1,3,5,7,9,11,15,21,25,27,33,35,45,55,63,75,77,81,99,105,135,165,175,189,225,231,275,297,315,385,405,495,525,567,675,693,825,891,945,1155,1485,1575,1925,2025,2079,2475,2835,3465,4455,4725,5775,6237,7425,10395,14175,17325,22275,31185,51975,155925]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1925) (d:=12) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))
    (by decide +kernel)

theorem witness_40 : HasMaxWidth 10090080 ((40:ℕ):ℤ) := by
  exact certificate 315315 5 40 35 10 72
    [1,3,5,7,9,11,13,15,21,33,35,39,45,49,55,63,65,77,91,99,105,117,143,147,165,195,231,245,273,315,385,429,441,455,495,539,585,637,693,715,735,819,1001,1155,1287,1365,1617,1911,2145,2205,2695,3003,3185,3465,4095,4851,5005,5733,6435,7007,8085,9009,9555,15015,21021,24255,28665,35035,45045,63063,105105,315315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35035) (d:=24) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7007) (d:=12) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_41 : HasMaxWidth 9424800 ((41:ℕ):ℤ) := by
  exact certificate 294525 5 41 63 15 72
    [1,3,5,7,9,11,15,17,21,25,33,35,45,51,55,63,75,77,85,99,105,119,153,165,175,187,225,231,255,275,315,357,385,425,495,525,561,595,693,765,825,935,1071,1155,1275,1309,1575,1683,1785,1925,2475,2805,2975,3465,3825,3927,4675,5355,5775,6545,8415,8925,11781,14025,17325,19635,26775,32725,42075,58905,98175,294525]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=32725) (d:=24) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1309) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=187) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_42 : HasMaxWidth 7207200 ((42:ℕ):ℤ) := by
  exact certificate 225225 5 42 55 14 72
    [1,3,5,7,9,11,13,15,21,25,33,35,39,45,55,63,65,75,77,91,99,105,117,143,165,175,195,225,231,273,275,315,325,385,429,455,495,525,585,693,715,819,825,975,1001,1155,1287,1365,1575,1925,2145,2275,2475,2925,3003,3465,3575,4095,5005,5775,6435,6825,9009,10725,15015,17325,20475,25025,32175,45045,75075,225225]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_43 : HasMaxWidth 16576560 ((43:ℕ):ℤ) := by
  exact certificate 1036035 4 43 143 24 96
    [1,3,5,7,9,11,13,15,21,23,33,35,39,45,55,63,65,69,77,91,99,105,115,117,143,161,165,195,207,231,253,273,299,315,345,385,429,455,483,495,585,693,715,759,805,819,897,1001,1035,1155,1265,1287,1365,1449,1495,1771,2093,2145,2277,2415,2691,3003,3289,3465,3795,4095,4485,5005,5313,6279,6435,7245,8855,9009,9867,10465,11385,13455,15015,15939,16445,18837,23023,26565,29601,31395,45045,49335,69069,79695,94185,115115,148005,207207,345345,1036035]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=115115) (d:=32) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_44 : HasMaxWidth 8648640 ((44:ℕ):ℤ) := by
  exact certificate 135135 6 44 33 10 64
    [1,3,5,7,9,11,13,15,21,27,33,35,39,45,55,63,65,77,91,99,105,117,135,143,165,189,195,231,273,297,315,351,385,429,455,495,585,693,715,819,945,1001,1155,1287,1365,1485,1755,2079,2145,2457,3003,3465,3861,4095,5005,6435,9009,10395,12285,15015,19305,27027,45045,135135]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_45 : HasMaxWidth 14137200 ((45:ℕ):ℤ) := by
  exact certificate 883575 4 45 153 24 96
    [1,3,5,7,9,11,15,17,21,25,27,33,35,45,51,55,63,75,77,85,99,105,119,135,153,165,175,187,189,225,231,255,275,297,315,357,385,425,459,495,525,561,595,675,693,765,825,935,945,1071,1155,1275,1309,1485,1575,1683,1785,1925,2079,2295,2475,2805,2975,3213,3465,3825,3927,4675,4725,5049,5355,5775,6545,7425,8415,8925,10395,11475,11781,14025,16065,17325,19635,25245,26775,32725,35343,42075,51975,58905,80325,98175,126225,176715,294525,883575]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=32725) (d:=24) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1309) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=187) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_46 : HasMaxWidth 10810800 ((46:ℕ):ℤ) := by
  exact certificate 675675 4 46 135 24 96
    [1,3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,77,91,99,105,117,135,143,165,175,189,195,225,231,273,275,297,315,325,351,385,429,455,495,525,585,675,693,715,819,825,945,975,1001,1155,1287,1365,1485,1575,1755,1925,2079,2145,2275,2457,2475,2925,3003,3465,3575,3861,4095,4725,5005,5775,6435,6825,7425,8775,9009,10395,10725,12285,15015,17325,19305,20475,25025,27027,32175,45045,51975,61425,75075,96525,135135,225225,675675]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_47 : HasMaxWidth 17297280 ((47:ℕ):ℤ) := by
  exact certificate 135135 7 47 21 8 64
    [1,3,5,7,9,11,13,15,21,27,33,35,39,45,55,63,65,77,91,99,105,117,135,143,165,189,195,231,273,297,315,351,385,429,455,495,585,693,715,819,945,1001,1155,1287,1365,1485,1755,2079,2145,2457,3003,3465,3861,4095,5005,6435,9009,10395,12285,15015,19305,27027,45045,135135]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_48 : HasMaxWidth 14414400 ((48:ℕ):ℤ) := by
  exact certificate 225225 6 48 33 10 72
    [1,3,5,7,9,11,13,15,21,25,33,35,39,45,55,63,65,75,77,91,99,105,117,143,165,175,195,225,231,273,275,315,325,385,429,455,495,525,585,693,715,819,825,975,1001,1155,1287,1365,1575,1925,2145,2275,2475,2925,3003,3465,3575,4095,5005,5775,6435,6825,9009,10725,15015,17325,20475,25025,32175,45045,75075,225225]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_49 : HasMaxWidth 37920960 ((49:ℕ):ℤ) := by
  exact certificate 592515 6 49 55 13 80
    [1,3,5,7,9,11,15,19,21,27,33,35,45,55,57,63,77,81,95,99,105,133,135,165,171,189,209,231,285,297,315,385,399,405,495,513,567,627,665,693,855,891,945,1045,1155,1197,1463,1485,1539,1881,1995,2079,2565,2835,3135,3465,3591,4389,4455,5643,5985,6237,7315,7695,9405,10395,10773,13167,16929,17955,21945,28215,31185,39501,53865,65835,84645,118503,197505,592515]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=7315) (d:=16) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=1463) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=209) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_50 : HasMaxWidth 25225200 ((50:ℕ):ℤ) := by
  exact certificate 1576575 4 50 225 29 108
    [1,3,5,7,9,11,13,15,21,25,33,35,39,45,49,55,63,65,75,77,91,99,105,117,143,147,165,175,195,225,231,245,273,275,315,325,385,429,441,455,495,525,539,585,637,693,715,735,819,825,975,1001,1155,1225,1287,1365,1575,1617,1911,1925,2145,2205,2275,2475,2695,2925,3003,3185,3465,3575,3675,4095,4851,5005,5733,5775,6435,6825,7007,8085,9009,9555,10725,11025,13475,15015,15925,17325,20475,21021,24255,25025,28665,32175,35035,40425,45045,47775,63063,75075,105105,121275,143325,175175,225225,315315,525525,1576575]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=175175) (d:=36) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7007) (d:=12) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_51 : HasMaxWidth 25945920 ((51:ℕ):ℤ) := by
  exact certificate 405405 6 51 55 14 80
    [1,3,5,7,9,11,13,15,21,27,33,35,39,45,55,63,65,77,81,91,99,105,117,135,143,165,189,195,231,273,297,315,351,385,405,429,455,495,567,585,693,715,819,891,945,1001,1053,1155,1287,1365,1485,1755,2079,2145,2457,2835,3003,3465,3861,4095,4455,5005,5265,6237,6435,7371,9009,10395,11583,12285,15015,19305,27027,31185,36855,45045,57915,81081,135135,405405]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_52 : HasMaxWidth 24504480 ((52:ℕ):ℤ) := by
  exact certificate 765765 5 52 85 19 96
    [1,3,5,7,9,11,13,15,17,21,33,35,39,45,51,55,63,65,77,85,91,99,105,117,119,143,153,165,187,195,221,231,255,273,315,357,385,429,455,495,561,585,595,663,693,715,765,819,935,1001,1071,1105,1155,1287,1309,1365,1547,1683,1785,1989,2145,2431,2805,3003,3315,3465,3927,4095,4641,5005,5355,6435,6545,7293,7735,8415,9009,9945,11781,12155,13923,15015,17017,19635,21879,23205,36465,45045,51051,58905,69615,85085,109395,153153,255255,765765]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_53 : HasMaxWidth 21621600 ((53:ℕ):ℤ) := by
  exact certificate 675675 5 53 63 16 96
    [1,3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,77,91,99,105,117,135,143,165,175,189,195,225,231,273,275,297,315,325,351,385,429,455,495,525,585,675,693,715,819,825,945,975,1001,1155,1287,1365,1485,1575,1755,1925,2079,2145,2275,2457,2475,2925,3003,3465,3575,3861,4095,4725,5005,5775,6435,6825,7425,8775,9009,10395,10725,12285,15015,17325,19305,20475,25025,27027,32175,45045,51975,61425,75075,96525,135135,225225,675675]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_54 : HasMaxWidth 32432400 ((54:ℕ):ℤ) := by
  exact certificate 2027025 4 54 165 27 120
    [1,3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,77,81,91,99,105,117,135,143,165,175,189,195,225,231,273,275,297,315,325,351,385,405,429,455,495,525,567,585,675,693,715,819,825,891,945,975,1001,1053,1155,1287,1365,1485,1575,1755,1925,2025,2079,2145,2275,2457,2475,2835,2925,3003,3465,3575,3861,4095,4455,4725,5005,5265,5775,6237,6435,6825,7371,7425,8775,9009,10395,10725,11583,12285,14175,15015,17325,19305,20475,22275,25025,26325,27027,31185,32175,36855,45045,51975,57915,61425,75075,81081,96525,135135,155925,184275,225225,289575,405405,675675,2027025]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_55 : HasMaxWidth 49729680 ((55:ℕ):ℤ) := by
  exact certificate 3108105 4 55 143 26 128
    [1,3,5,7,9,11,13,15,21,23,27,33,35,39,45,55,63,65,69,77,91,99,105,115,117,135,143,161,165,189,195,207,231,253,273,297,299,315,345,351,385,429,455,483,495,585,621,693,715,759,805,819,897,945,1001,1035,1155,1265,1287,1365,1449,1485,1495,1755,1771,2079,2093,2145,2277,2415,2457,2691,3003,3105,3289,3465,3795,3861,4095,4347,4485,5005,5313,6279,6435,6831,7245,8073,8855,9009,9867,10395,10465,11385,12285,13455,15015,15939,16445,18837,19305,21735,23023,26565,27027,29601,31395,34155,40365,45045,47817,49335,56511,69069,79695,88803,94185,115115,135135,148005,207207,239085,282555,345345,444015,621621,1036035,3108105]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=115115) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_56 : HasMaxWidth 41081040 ((56:ℕ):ℤ) := by
  exact certificate 2567565 4 56 133 25 128
    [1,3,5,7,9,11,13,15,19,21,27,33,35,39,45,55,57,63,65,77,91,95,99,105,117,133,135,143,165,171,189,195,209,231,247,273,285,297,315,351,385,399,429,455,495,513,585,627,665,693,715,741,819,855,945,1001,1045,1155,1197,1235,1287,1365,1463,1485,1729,1755,1881,1995,2079,2145,2223,2457,2565,2717,3003,3135,3465,3591,3705,3861,4095,4389,5005,5187,5643,5985,6435,6669,7315,8151,8645,9009,9405,10395,11115,12285,13167,13585,15015,15561,17955,19019,19305,21945,24453,25935,27027,28215,33345,39501,40755,45045,46683,57057,65835,73359,77805,95095,122265,135135,171171,197505,233415,285285,366795,513513,855855,2567565]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=95095) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=19019) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2717) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=247) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_57 : HasMaxWidth 36756720 ((57:ℕ):ℤ) := by
  exact certificate 2297295 4 57 187 30 128
    [1,3,5,7,9,11,13,15,17,21,27,33,35,39,45,51,55,63,65,77,85,91,99,105,117,119,135,143,153,165,187,189,195,221,231,255,273,297,315,351,357,385,429,455,459,495,561,585,595,663,693,715,765,819,935,945,1001,1071,1105,1155,1287,1309,1365,1485,1547,1683,1755,1785,1989,2079,2145,2295,2431,2457,2805,3003,3213,3315,3465,3861,3927,4095,4641,5005,5049,5355,5967,6435,6545,7293,7735,8415,9009,9945,10395,11781,12155,12285,13923,15015,16065,17017,19305,19635,21879,23205,25245,27027,29835,35343,36465,41769,45045,51051,58905,65637,69615,85085,109395,135135,153153,176715,208845,255255,328185,459459,765765,2297295]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_58 : HasMaxWidth 60540480 ((58:ℕ):ℤ) := by
  exact certificate 945945 6 58 55 15 96
    [1,3,5,7,9,11,13,15,21,27,33,35,39,45,49,55,63,65,77,91,99,105,117,135,143,147,165,189,195,231,245,273,297,315,351,385,429,441,455,495,539,585,637,693,715,735,819,945,1001,1155,1287,1323,1365,1485,1617,1755,1911,2079,2145,2205,2457,2695,3003,3185,3465,3861,4095,4851,5005,5733,6435,6615,7007,8085,9009,9555,10395,12285,14553,15015,17199,19305,21021,24255,27027,28665,35035,45045,63063,72765,85995,105105,135135,189189,315315,945945]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35035) (d:=24) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=7007) (d:=12) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_59 : HasMaxWidth 49008960 ((59:ℕ):ℤ) := by
  exact certificate 765765 6 59 63 16 96
    [1,3,5,7,9,11,13,15,17,21,33,35,39,45,51,55,63,65,77,85,91,99,105,117,119,143,153,165,187,195,221,231,255,273,315,357,385,429,455,495,561,585,595,663,693,715,765,819,935,1001,1071,1105,1155,1287,1309,1365,1547,1683,1785,1989,2145,2431,2805,3003,3315,3465,3927,4095,4641,5005,5355,6435,6545,7293,7735,8415,9009,9945,11781,12155,13923,15015,17017,19635,21879,23205,36465,45045,51051,58905,69615,85085,109395,153153,255255,765765]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_60 : HasMaxWidth 43243200 ((60:ℕ):ℤ) := by
  exact certificate 675675 6 60 55 15 96
    [1,3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,77,91,99,105,117,135,143,165,175,189,195,225,231,273,275,297,315,325,351,385,429,455,495,525,585,675,693,715,819,825,945,975,1001,1155,1287,1365,1485,1575,1755,1925,2079,2145,2275,2457,2475,2925,3003,3465,3575,3861,4095,4725,5005,5775,6435,6825,7425,8775,9009,10395,10725,12285,15015,17325,19305,20475,25025,27027,32175,45045,51975,61425,75075,96525,135135,225225,675675]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_61 : HasMaxWidth 82882800 ((61:ℕ):ℤ) := by
  exact certificate 5180175 4 61 207 31 144
    [1,3,5,7,9,11,13,15,21,23,25,33,35,39,45,55,63,65,69,75,77,91,99,105,115,117,143,161,165,175,195,207,225,231,253,273,275,299,315,325,345,385,429,455,483,495,525,575,585,693,715,759,805,819,825,897,975,1001,1035,1155,1265,1287,1365,1449,1495,1575,1725,1771,1925,2093,2145,2275,2277,2415,2475,2691,2925,3003,3289,3465,3575,3795,4025,4095,4485,5005,5175,5313,5775,6279,6325,6435,6825,7245,7475,8855,9009,9867,10465,10725,11385,12075,13455,15015,15939,16445,17325,18837,18975,20475,22425,23023,25025,26565,29601,31395,32175,36225,44275,45045,49335,52325,56925,67275,69069,75075,79695,82225,94185,115115,132825,148005,156975,207207,225225,246675,345345,398475,470925,575575,740025,1036035,1726725,5180175]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=575575) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_62 : HasMaxWidth 68468400 ((62:ℕ):ℤ) := by
  exact certificate 4279275 4 62 165 28 144
    [1,3,5,7,9,11,13,15,19,21,25,33,35,39,45,55,57,63,65,75,77,91,95,99,105,117,133,143,165,171,175,195,209,225,231,247,273,275,285,315,325,385,399,429,455,475,495,525,585,627,665,693,715,741,819,825,855,975,1001,1045,1155,1197,1235,1287,1365,1425,1463,1575,1729,1881,1925,1995,2145,2223,2275,2475,2717,2925,3003,3135,3325,3465,3575,3705,4095,4275,4389,5005,5187,5225,5775,5985,6175,6435,6825,7315,8151,8645,9009,9405,9975,10725,11115,13167,13585,15015,15561,15675,17325,18525,19019,20475,21945,24453,25025,25935,29925,32175,36575,40755,43225,45045,47025,55575,57057,65835,67925,75075,77805,95095,109725,122265,129675,171171,203775,225225,285285,329175,389025,475475,611325,855855,1426425,4279275]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=475475) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=19019) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=2717) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=247) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_63 : HasMaxWidth 61261200 ((63:ℕ):ℤ) := by
  exact certificate 3828825 4 63 221 33 144
    [1,3,5,7,9,11,13,15,17,21,25,33,35,39,45,51,55,63,65,75,77,85,91,99,105,117,119,143,153,165,175,187,195,221,225,231,255,273,275,315,325,357,385,425,429,455,495,525,561,585,595,663,693,715,765,819,825,935,975,1001,1071,1105,1155,1275,1287,1309,1365,1547,1575,1683,1785,1925,1989,2145,2275,2431,2475,2805,2925,2975,3003,3315,3465,3575,3825,3927,4095,4641,4675,5005,5355,5525,5775,6435,6545,6825,7293,7735,8415,8925,9009,9945,10725,11781,12155,13923,14025,15015,16575,17017,17325,19635,20475,21879,23205,25025,26775,32175,32725,36465,38675,42075,45045,49725,51051,58905,60775,69615,75075,85085,98175,109395,116025,153153,182325,225225,255255,294525,348075,425425,546975,765765,1276275,3828825]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=425425) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_64 : HasMaxWidth 85765680 ((64:ℕ):ℤ) := by
  exact certificate 5360355 4 64 385 39 144
    [1,3,5,7,9,11,13,15,17,21,33,35,39,45,49,51,55,63,65,77,85,91,99,105,117,119,143,147,153,165,187,195,221,231,245,255,273,315,357,385,429,441,455,495,539,561,585,595,637,663,693,715,735,765,819,833,935,1001,1071,1105,1155,1287,1309,1365,1547,1617,1683,1785,1911,1989,2145,2205,2431,2499,2695,2805,3003,3185,3315,3465,3927,4095,4165,4641,4851,5005,5355,5733,6435,6545,7007,7293,7497,7735,8085,8415,9009,9163,9555,9945,10829,11781,12155,12495,13923,15015,17017,19635,21021,21879,23205,24255,27489,28665,32487,35035,36465,37485,45045,45815,51051,54145,58905,63063,69615,82467,85085,97461,105105,109395,119119,137445,153153,162435,255255,315315,357357,412335,487305,595595,765765,1072071,1786785,5360355]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=595595) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=119119) (d:=24) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_65 : HasMaxWidth 99459360 ((65:ℕ):ℤ) := by
  exact certificate 3108105 5 65 165 28 128
    [1,3,5,7,9,11,13,15,21,23,27,33,35,39,45,55,63,65,69,77,91,99,105,115,117,135,143,161,165,189,195,207,231,253,273,297,299,315,345,351,385,429,455,483,495,585,621,693,715,759,805,819,897,945,1001,1035,1155,1265,1287,1365,1449,1485,1495,1755,1771,2079,2093,2145,2277,2415,2457,2691,3003,3105,3289,3465,3795,3861,4095,4347,4485,5005,5313,6279,6435,6831,7245,8073,8855,9009,9867,10395,10465,11385,12285,13455,15015,15939,16445,18837,19305,21735,23023,26565,27027,29601,31395,34155,40365,45045,47817,49335,56511,69069,79695,88803,94185,115115,135135,148005,207207,239085,282555,345345,444015,621621,1036035,3108105]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=115115) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_66 : HasMaxWidth 73513440 ((66:ℕ):ℤ) := by
  exact certificate 2297295 5 66 85 20 128
    [1,3,5,7,9,11,13,15,17,21,27,33,35,39,45,51,55,63,65,77,85,91,99,105,117,119,135,143,153,165,187,189,195,221,231,255,273,297,315,351,357,385,429,455,459,495,561,585,595,663,693,715,765,819,935,945,1001,1071,1105,1155,1287,1309,1365,1485,1547,1683,1755,1785,1989,2079,2145,2295,2431,2457,2805,3003,3213,3315,3465,3861,3927,4095,4641,5005,5049,5355,5967,6435,6545,7293,7735,8415,9009,9945,10395,11781,12155,12285,13923,15015,16065,17017,19305,19635,21879,23205,25245,27027,29835,35343,36465,41769,45045,51051,58905,65637,69615,85085,109395,135135,153153,176715,208845,255255,328185,459459,765765,2297295]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_67 : HasMaxWidth 149189040 ((67:ℕ):ℤ) := by
  exact certificate 9324315 4 67 385 41 160
    [1,3,5,7,9,11,13,15,21,23,27,33,35,39,45,55,63,65,69,77,81,91,99,105,115,117,135,143,161,165,189,195,207,231,253,273,297,299,315,345,351,385,405,429,455,483,495,567,585,621,693,715,759,805,819,891,897,945,1001,1035,1053,1155,1265,1287,1365,1449,1485,1495,1755,1771,1863,2079,2093,2145,2277,2415,2457,2691,2835,3003,3105,3289,3465,3795,3861,4095,4347,4455,4485,5005,5265,5313,6237,6279,6435,6831,7245,7371,8073,8855,9009,9315,9867,10395,10465,11385,11583,12285,13041,13455,15015,15939,16445,18837,19305,20493,21735,23023,24219,26565,27027,29601,31185,31395,34155,36855,40365,45045,47817,49335,56511,57915,65205,69069,79695,81081,88803,94185,102465,115115,121095,135135,143451,148005,169533,207207,239085,266409,282555,345345,405405,444015,621621,717255,847665,1036035,1332045,1864863,3108105,9324315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=115115) (d:=32) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_68 : HasMaxWidth 237504960 ((68:ℕ):ℤ) := by
  exact certificate 3711015 6 68 77 17 120
    [1,3,5,7,9,11,15,17,21,27,33,35,45,49,51,55,63,77,81,85,99,105,119,135,147,153,165,187,189,231,245,255,297,315,357,385,405,441,459,495,539,561,567,595,693,735,765,833,891,935,945,1071,1155,1309,1323,1377,1485,1617,1683,1785,2079,2205,2295,2499,2695,2805,2835,3213,3465,3927,3969,4165,4455,4851,5049,5355,6237,6545,6615,6885,7497,8085,8415,9163,9639,10395,11781,12495,14553,15147,16065,19635,19845,22491,24255,25245,27489,31185,35343,37485,43659,45815,48195,58905,67473,72765,75735,82467,106029,112455,137445,176715,218295,247401,337365,412335,530145,742203,1237005,3711015]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=45815) (d:=24) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=9163) (d:=12) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=187) (d:=4) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_69 : HasMaxWidth 123243120 ((69:ℕ):ℤ) := by
  exact certificate 7702695 4 69 385 41 160
    [1,3,5,7,9,11,13,15,19,21,27,33,35,39,45,55,57,63,65,77,81,91,95,99,105,117,133,135,143,165,171,189,195,209,231,247,273,285,297,315,351,385,399,405,429,455,495,513,567,585,627,665,693,715,741,819,855,891,945,1001,1045,1053,1155,1197,1235,1287,1365,1463,1485,1539,1729,1755,1881,1995,2079,2145,2223,2457,2565,2717,2835,3003,3135,3465,3591,3705,3861,4095,4389,4455,5005,5187,5265,5643,5985,6237,6435,6669,7315,7371,7695,8151,8645,9009,9405,10395,10773,11115,11583,12285,13167,13585,15015,15561,16929,17955,19019,19305,20007,21945,24453,25935,27027,28215,31185,33345,36855,39501,40755,45045,46683,53865,57057,57915,65835,73359,77805,81081,84645,95095,100035,118503,122265,135135,140049,171171,197505,220077,233415,285285,366795,405405,513513,592515,700245,855855,1100385,1540539,2567565,7702695]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=95095) (d:=32) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=19019) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2717) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=247) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_70 : HasMaxWidth 110270160 ((70:ℕ):ℤ) := by
  exact certificate 6891885 4 70 385 42 160
    [1,3,5,7,9,11,13,15,17,21,27,33,35,39,45,51,55,63,65,77,81,85,91,99,105,117,119,135,143,153,165,187,189,195,221,231,255,273,297,315,351,357,385,405,429,455,459,495,561,567,585,595,663,693,715,765,819,891,935,945,1001,1053,1071,1105,1155,1287,1309,1365,1377,1485,1547,1683,1755,1785,1989,2079,2145,2295,2431,2457,2805,2835,3003,3213,3315,3465,3861,3927,4095,4455,4641,5005,5049,5265,5355,5967,6237,6435,6545,6885,7293,7371,7735,8415,9009,9639,9945,10395,11583,11781,12155,12285,13923,15015,15147,16065,17017,17901,19305,19635,21879,23205,25245,27027,29835,31185,35343,36465,36855,41769,45045,48195,51051,57915,58905,65637,69615,75735,81081,85085,89505,106029,109395,125307,135135,153153,176715,196911,208845,255255,328185,405405,459459,530145,626535,765765,984555,1378377,2297295,6891885]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_71 : HasMaxWidth 129729600 ((71:ℕ):ℤ) := by
  exact certificate 2027025 6 71 63 16 120
    [1,3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,77,81,91,99,105,117,135,143,165,175,189,195,225,231,273,275,297,315,325,351,385,405,429,455,495,525,567,585,675,693,715,819,825,891,945,975,1001,1053,1155,1287,1365,1485,1575,1755,1925,2025,2079,2145,2275,2457,2475,2835,2925,3003,3465,3575,3861,4095,4455,4725,5005,5265,5775,6237,6435,6825,7371,7425,8775,9009,10395,10725,11583,12285,14175,15015,17325,19305,20475,22275,25025,26325,27027,31185,32175,36855,45045,51975,57915,61425,75075,81081,96525,135135,155925,184275,225225,289575,405405,675675,2027025]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_72 : HasMaxWidth 165765600 ((72:ℕ):ℤ) := by
  exact certificate 5180175 5 72 195 30 144
    [1,3,5,7,9,11,13,15,21,23,25,33,35,39,45,55,63,65,69,75,77,91,99,105,115,117,143,161,165,175,195,207,225,231,253,273,275,299,315,325,345,385,429,455,483,495,525,575,585,693,715,759,805,819,825,897,975,1001,1035,1155,1265,1287,1365,1449,1495,1575,1725,1771,1925,2093,2145,2275,2277,2415,2475,2691,2925,3003,3289,3465,3575,3795,4025,4095,4485,5005,5175,5313,5775,6279,6325,6435,6825,7245,7475,8855,9009,9867,10465,10725,11385,12075,13455,15015,15939,16445,17325,18837,18975,20475,22425,23023,25025,26565,29601,31395,32175,36225,44275,45045,49335,52325,56925,67275,69069,75075,79695,82225,94185,115115,132825,148005,156975,207207,225225,246675,345345,398475,470925,575575,740025,1036035,1726725,5180175]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=575575) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_73 : HasMaxWidth 136936800 ((73:ℕ):ℤ) := by
  exact certificate 4279275 5 73 165 28 144
    [1,3,5,7,9,11,13,15,19,21,25,33,35,39,45,55,57,63,65,75,77,91,95,99,105,117,133,143,165,171,175,195,209,225,231,247,273,275,285,315,325,385,399,429,455,475,495,525,585,627,665,693,715,741,819,825,855,975,1001,1045,1155,1197,1235,1287,1365,1425,1463,1575,1729,1881,1925,1995,2145,2223,2275,2475,2717,2925,3003,3135,3325,3465,3575,3705,4095,4275,4389,5005,5187,5225,5775,5985,6175,6435,6825,7315,8151,8645,9009,9405,9975,10725,11115,13167,13585,15015,15561,15675,17325,18525,19019,20475,21945,24453,25025,25935,29925,32175,36575,40755,43225,45045,47025,55575,57057,65835,67925,75075,77805,95095,109725,122265,129675,171171,203775,225225,285285,329175,389025,475475,611325,855855,1426425,4279275]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=475475) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=19019) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=2717) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=247) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_74 : HasMaxWidth 122522400 ((74:ℕ):ℤ) := by
  exact certificate 3828825 5 74 143 27 144
    [1,3,5,7,9,11,13,15,17,21,25,33,35,39,45,51,55,63,65,75,77,85,91,99,105,117,119,143,153,165,175,187,195,221,225,231,255,273,275,315,325,357,385,425,429,455,495,525,561,585,595,663,693,715,765,819,825,935,975,1001,1071,1105,1155,1275,1287,1309,1365,1547,1575,1683,1785,1925,1989,2145,2275,2431,2475,2805,2925,2975,3003,3315,3465,3575,3825,3927,4095,4641,4675,5005,5355,5525,5775,6435,6545,6825,7293,7735,8415,8925,9009,9945,10725,11781,12155,13923,14025,15015,16575,17017,17325,19635,20475,21879,23205,25025,26775,32175,32725,36465,38675,42075,45045,49725,51051,58905,60775,69615,75075,85085,98175,109395,116025,153153,182325,225225,255255,294525,348075,425425,546975,765765,1276275,3828825]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=425425) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_75 : HasMaxWidth 164324160 ((75:ℕ):ℤ) := by
  exact certificate 2567565 6 75 91 20 128
    [1,3,5,7,9,11,13,15,19,21,27,33,35,39,45,55,57,63,65,77,91,95,99,105,117,133,135,143,165,171,189,195,209,231,247,273,285,297,315,351,385,399,429,455,495,513,585,627,665,693,715,741,819,855,945,1001,1045,1155,1197,1235,1287,1365,1463,1485,1729,1755,1881,1995,2079,2145,2223,2457,2565,2717,3003,3135,3465,3591,3705,3861,4095,4389,5005,5187,5643,5985,6435,6669,7315,8151,8645,9009,9405,10395,11115,12285,13167,13585,15015,15561,17955,19019,19305,21945,24453,25935,27027,28215,33345,39501,40755,45045,46683,57057,65835,73359,77805,95095,122265,135135,171171,197505,233415,285285,366795,513513,855855,2567565]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=95095) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=19019) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2717) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=247) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_76 : HasMaxWidth 147026880 ((76:ℕ):ℤ) := by
  exact certificate 2297295 6 76 99 22 128
    [1,3,5,7,9,11,13,15,17,21,27,33,35,39,45,51,55,63,65,77,85,91,99,105,117,119,135,143,153,165,187,189,195,221,231,255,273,297,315,351,357,385,429,455,459,495,561,585,595,663,693,715,765,819,935,945,1001,1071,1105,1155,1287,1309,1365,1485,1547,1683,1755,1785,1989,2079,2145,2295,2431,2457,2805,3003,3213,3315,3465,3861,3927,4095,4641,5005,5049,5355,5967,6435,6545,7293,7735,8415,9009,9945,10395,11781,12155,12285,13923,15015,16065,17017,19305,19635,21879,23205,25245,27027,29835,35343,36465,41769,45045,51051,58905,65637,69615,85085,109395,135135,153153,176715,208845,255255,328185,459459,765765,2297295]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_77 : HasMaxWidth 345945600 ((77:ℕ):ℤ) := by
  exact certificate 675675 9 77 21 8 96
    [1,3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,77,91,99,105,117,135,143,165,175,189,195,225,231,273,275,297,315,325,351,385,429,455,495,525,585,675,693,715,819,825,945,975,1001,1155,1287,1365,1485,1575,1755,1925,2079,2145,2275,2457,2475,2925,3003,3465,3575,3861,4095,4725,5005,5775,6435,6825,7425,8775,9009,10395,10725,12285,15015,17325,19305,20475,25025,27027,32175,45045,51975,61425,75075,96525,135135,225225,675675]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25025) (d:=24) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

theorem witness_78 : HasMaxWidth 298378080 ((78:ℕ):ℤ) := by
  exact certificate 9324315 5 78 253 34 160
    [1,3,5,7,9,11,13,15,21,23,27,33,35,39,45,55,63,65,69,77,81,91,99,105,115,117,135,143,161,165,189,195,207,231,253,273,297,299,315,345,351,385,405,429,455,483,495,567,585,621,693,715,759,805,819,891,897,945,1001,1035,1053,1155,1265,1287,1365,1449,1485,1495,1755,1771,1863,2079,2093,2145,2277,2415,2457,2691,2835,3003,3105,3289,3465,3795,3861,4095,4347,4455,4485,5005,5265,5313,6237,6279,6435,6831,7245,7371,8073,8855,9009,9315,9867,10395,10465,11385,11583,12285,13041,13455,15015,15939,16445,18837,19305,20493,21735,23023,24219,26565,27027,29601,31185,31395,34155,36855,40365,45045,47817,49335,56511,57915,65205,69069,79695,81081,88803,94185,102465,115115,121095,135135,143451,148005,169533,207207,239085,266409,282555,345345,405405,444015,621621,717255,847665,1036035,1332045,1864863,3108105,9324315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=115115) (d:=32) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_79 : HasMaxWidth 248648400 ((79:ℕ):ℤ) := by
  exact certificate 15540525 4 79 621 54 192
    [1,3,5,7,9,11,13,15,21,23,25,27,33,35,39,45,55,63,65,69,75,77,91,99,105,115,117,135,143,161,165,175,189,195,207,225,231,253,273,275,297,299,315,325,345,351,385,429,455,483,495,525,575,585,621,675,693,715,759,805,819,825,897,945,975,1001,1035,1155,1265,1287,1365,1449,1485,1495,1575,1725,1755,1771,1925,2079,2093,2145,2275,2277,2415,2457,2475,2691,2925,3003,3105,3289,3465,3575,3795,3861,4025,4095,4347,4485,4725,5005,5175,5313,5775,6279,6325,6435,6825,6831,7245,7425,7475,8073,8775,8855,9009,9867,10395,10465,10725,11385,12075,12285,13455,15015,15525,15939,16445,17325,18837,18975,19305,20475,21735,22425,23023,25025,26565,27027,29601,31395,32175,34155,36225,40365,44275,45045,47817,49335,51975,52325,56511,56925,61425,67275,69069,75075,79695,82225,88803,94185,96525,108675,115115,132825,135135,148005,156975,170775,201825,207207,225225,239085,246675,282555,345345,398475,444015,470925,575575,621621,675675,740025,1036035,1195425,1412775,1726725,2220075,3108105,5180175,15540525]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=575575) (d:=48) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_80 : HasMaxWidth 246486240 ((80:ℕ):ℤ) := by
  exact certificate 7702695 5 80 315 39 160
    [1,3,5,7,9,11,13,15,19,21,27,33,35,39,45,55,57,63,65,77,81,91,95,99,105,117,133,135,143,165,171,189,195,209,231,247,273,285,297,315,351,385,399,405,429,455,495,513,567,585,627,665,693,715,741,819,855,891,945,1001,1045,1053,1155,1197,1235,1287,1365,1463,1485,1539,1729,1755,1881,1995,2079,2145,2223,2457,2565,2717,2835,3003,3135,3465,3591,3705,3861,4095,4389,4455,5005,5187,5265,5643,5985,6237,6435,6669,7315,7371,7695,8151,8645,9009,9405,10395,10773,11115,11583,12285,13167,13585,15015,15561,16929,17955,19019,19305,20007,21945,24453,25935,27027,28215,31185,33345,36855,39501,40755,45045,46683,53865,57057,57915,65835,73359,77805,81081,84645,95095,100035,118503,122265,135135,140049,171171,197505,220077,233415,285285,366795,405405,513513,592515,700245,855855,1100385,1540539,2567565,7702695]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=95095) (d:=32) (by decide +kernel : Nat.Prime 3) 4 (by decide +kernel)
      (factor_count (z:=19019) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2717) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=247) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_81 : HasMaxWidth 183783600 ((81:ℕ):ℤ) := by
  exact certificate 11486475 4 81 385 47 192
    [1,3,5,7,9,11,13,15,17,21,25,27,33,35,39,45,51,55,63,65,75,77,85,91,99,105,117,119,135,143,153,165,175,187,189,195,221,225,231,255,273,275,297,315,325,351,357,385,425,429,455,459,495,525,561,585,595,663,675,693,715,765,819,825,935,945,975,1001,1071,1105,1155,1275,1287,1309,1365,1485,1547,1575,1683,1755,1785,1925,1989,2079,2145,2275,2295,2431,2457,2475,2805,2925,2975,3003,3213,3315,3465,3575,3825,3861,3927,4095,4641,4675,4725,5005,5049,5355,5525,5775,5967,6435,6545,6825,7293,7425,7735,8415,8775,8925,9009,9945,10395,10725,11475,11781,12155,12285,13923,14025,15015,16065,16575,17017,17325,19305,19635,20475,21879,23205,25025,25245,26775,27027,29835,32175,32725,35343,36465,38675,41769,42075,45045,49725,51051,51975,58905,60775,61425,65637,69615,75075,80325,85085,96525,98175,109395,116025,126225,135135,149175,153153,176715,182325,208845,225225,255255,294525,328185,348075,425425,459459,546975,675675,765765,883575,1044225,1276275,1640925,2297295,3828825,11486475]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=425425) (d:=48) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_82 : HasMaxWidth 232792560 ((82:ℕ):ℤ) := by
  exact certificate 14549535 4 82 561 50 192
    [1,3,5,7,9,11,13,15,17,19,21,33,35,39,45,51,55,57,63,65,77,85,91,95,99,105,117,119,133,143,153,165,171,187,195,209,221,231,247,255,273,285,315,323,357,385,399,429,455,495,561,585,595,627,663,665,693,715,741,765,819,855,935,969,1001,1045,1071,1105,1155,1197,1235,1287,1309,1365,1463,1547,1615,1683,1729,1785,1881,1989,1995,2145,2223,2261,2431,2717,2805,2907,3003,3135,3315,3465,3553,3705,3927,4095,4199,4389,4641,4845,5005,5187,5355,5985,6435,6545,6783,7293,7315,7735,8151,8415,8645,9009,9405,9945,10659,11115,11305,11781,12155,12597,13167,13585,13923,14535,15015,15561,17017,17765,19019,19635,20349,20995,21879,21945,23205,24453,24871,25935,29393,31977,33915,36465,37791,40755,45045,46189,51051,53295,57057,58905,62985,65835,69615,74613,77805,85085,88179,95095,101745,109395,122265,124355,138567,146965,153153,159885,171171,188955,223839,230945,255255,264537,285285,323323,373065,415701,440895,692835,765765,855855,969969,1119195,1322685,1616615,2078505,2909907,4849845,14549535]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=1616615) (d:=64) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=323323) (d:=32) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=46189) (d:=16) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=4199) (d:=8) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=323) (d:=4) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=19) (d:=2) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 19) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))))
    (by decide +kernel)

theorem witness_83 : HasMaxWidth 331531200 ((83:ℕ):ℤ) := by
  exact certificate 5180175 6 83 161 27 144
    [1,3,5,7,9,11,13,15,21,23,25,33,35,39,45,55,63,65,69,75,77,91,99,105,115,117,143,161,165,175,195,207,225,231,253,273,275,299,315,325,345,385,429,455,483,495,525,575,585,693,715,759,805,819,825,897,975,1001,1035,1155,1265,1287,1365,1449,1495,1575,1725,1771,1925,2093,2145,2275,2277,2415,2475,2691,2925,3003,3289,3465,3575,3795,4025,4095,4485,5005,5175,5313,5775,6279,6325,6435,6825,7245,7475,8855,9009,9867,10465,10725,11385,12075,13455,15015,15939,16445,17325,18837,18975,20475,22425,23023,25025,26565,29601,31395,32175,36225,44275,45045,49335,52325,56925,67275,69069,75075,79695,82225,94185,115115,132825,148005,156975,207207,225225,246675,345345,398475,470925,575575,740025,1036035,1726725,5180175]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=575575) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=23023) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=3289) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=299) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=23) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 23) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_84 : HasMaxWidth 245044800 ((84:ℕ):ℤ) := by
  exact certificate 3828825 6 84 143 27 144
    [1,3,5,7,9,11,13,15,17,21,25,33,35,39,45,51,55,63,65,75,77,85,91,99,105,117,119,143,153,165,175,187,195,221,225,231,255,273,275,315,325,357,385,425,429,455,495,525,561,585,595,663,693,715,765,819,825,935,975,1001,1071,1105,1155,1275,1287,1309,1365,1547,1575,1683,1785,1925,1989,2145,2275,2431,2475,2805,2925,2975,3003,3315,3465,3575,3825,3927,4095,4641,4675,5005,5355,5525,5775,6435,6545,6825,7293,7735,8415,8925,9009,9945,10725,11781,12155,13923,14025,15015,16575,17017,17325,19635,20475,21879,23205,25025,26775,32175,32725,36465,38675,42075,45045,49725,51051,58905,60775,69615,75075,85085,98175,109395,116025,153153,182325,225225,255255,294525,348075,425425,546975,765765,1276275,3828825]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=425425) (d:=48) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem witness_85 : HasMaxWidth 294053760 ((85:ℕ):ℤ) := by
  exact certificate 2297295 7 85 77 19 128
    [1,3,5,7,9,11,13,15,17,21,27,33,35,39,45,51,55,63,65,77,85,91,99,105,117,119,135,143,153,165,187,189,195,221,231,255,273,297,315,351,357,385,429,455,459,495,561,585,595,663,693,715,765,819,935,945,1001,1071,1105,1155,1287,1309,1365,1485,1547,1683,1755,1785,1989,2079,2145,2295,2431,2457,2805,3003,3213,3315,3465,3861,3927,4095,4641,5005,5049,5355,5967,6435,6545,7293,7735,8415,9009,9945,10395,11781,12155,12285,13923,15015,16065,17017,19305,19635,21879,23205,25245,27027,29835,35343,36465,41769,45045,51051,58905,65637,69615,85085,109395,135135,153153,176715,208845,255255,328185,459459,765765,2297295]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=85085) (d:=32) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=17017) (d:=16) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=2431) (d:=8) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=221) (d:=4) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=17) (d:=2) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 17) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))))))
    (by decide +kernel)

theorem core_21 : HasMaxWidth 21 ((1:ℕ):ℤ) := by
  exact certificate 21 0 1 1 0 4
    [1,3,7,21]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_33 : HasMaxWidth 33 ((1:ℕ):ℤ) := by
  exact certificate 33 0 1 1 0 4
    [1,3,11,33]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_39 : HasMaxWidth 39 ((1:ℕ):ℤ) := by
  exact certificate 39 0 1 1 0 4
    [1,3,13,39]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_55 : HasMaxWidth 55 ((1:ℕ):ℤ) := by
  exact certificate 55 0 1 1 0 4
    [1,5,11,55]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_65 : HasMaxWidth 65 ((1:ℕ):ℤ) := by
  exact certificate 65 0 1 1 0 4
    [1,5,13,65]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_147 : HasMaxWidth 147 ((1:ℕ):ℤ) := by
  exact certificate 147 0 1 1 0 6
    [1,3,7,21,49,147]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=49) (d:=3) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_225 : HasMaxWidth 225 ((2:ℕ):ℤ) := by
  exact certificate 225 0 2 3 1 9
    [1,3,5,9,15,25,45,75,225]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=25) (d:=3) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_275 : HasMaxWidth 275 ((1:ℕ):ℤ) := by
  exact certificate 275 0 1 1 0 6
    [1,5,11,25,55,275]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 5) 2 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_315 : HasMaxWidth 315 ((3:ℕ):ℤ) := by
  exact certificate 315 0 3 5 2 12
    [1,3,5,7,9,15,21,35,45,63,105,315]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem core_363 : HasMaxWidth 363 ((1:ℕ):ℤ) := by
  exact certificate 363 0 1 1 0 6
    [1,3,11,33,121,363]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=121) (d:=3) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_507 : HasMaxWidth 507 ((1:ℕ):ℤ) := by
  exact certificate 507 0 1 1 0 6
    [1,3,13,39,169,507]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=169) (d:=3) (by decide +kernel : Nat.Prime 3) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_605 : HasMaxWidth 605 ((1:ℕ):ℤ) := by
  exact certificate 605 0 1 1 0 6
    [1,5,11,55,121,605]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=121) (d:=3) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_693 : HasMaxWidth 693 ((3:ℕ):ℤ) := by
  exact certificate 693 0 3 7 2 12
    [1,3,7,9,11,21,33,63,77,99,231,693]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=77) (d:=4) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem core_845 : HasMaxWidth 845 ((1:ℕ):ℤ) := by
  exact certificate 845 0 1 1 0 6
    [1,5,13,65,169,845]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=169) (d:=3) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_945 : HasMaxWidth 945 ((3:ℕ):ℤ) := by
  exact certificate 945 0 3 5 2 16
    [1,3,5,7,9,15,21,27,35,45,63,105,135,189,315,945]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=35) (d:=4) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=7) (d:=2) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))
    (by decide +kernel)

theorem core_1323 : HasMaxWidth 1323 ((2:ℕ):ℤ) := by
  exact certificate 1323 0 2 7 2 12
    [1,3,7,9,21,27,49,63,147,189,441,1323]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=49) (d:=3) (by decide +kernel : Nat.Prime 3) 3 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 7) 2 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_1375 : HasMaxWidth 1375 ((1:ℕ):ℤ) := by
  exact certificate 1375 0 1 1 0 8
    [1,5,11,25,55,125,275,1375]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=11) (d:=2) (by decide +kernel : Nat.Prime 5) 3 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp)))
    (by decide +kernel)

theorem core_45045 : HasMaxWidth 45045 ((7:ℕ):ℤ) := by
  exact certificate 45045 0 7 33 9 48
    [1,3,5,7,9,11,13,15,21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365,2145,3003,3465,4095,5005,6435,9009,15015,45045]
    (by decide +kernel) (by decide +kernel)
    (factor_count (z:=5005) (d:=16) (by decide +kernel : Nat.Prime 3) 2 (by decide +kernel)
      (factor_count (z:=1001) (d:=8) (by decide +kernel : Nat.Prime 5) 1 (by decide +kernel)
      (factor_count (z:=143) (d:=4) (by decide +kernel : Nat.Prime 7) 1 (by decide +kernel)
      (factor_count (z:=13) (d:=2) (by decide +kernel : Nat.Prime 11) 1 (by decide +kernel)
      (factor_count (z:=1) (d:=1) (by decide +kernel : Nat.Prime 13) 1 (by decide +kernel)
      (show (1:ℕ).divisors.card = 1 by simp))))))
    (by decide +kernel)

end WidthPeak

/-!
# Combining the exponent and width bounds
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v w : ℕ}

/-- Cover a short divisor set by scaled clusters of a smaller integer. -/
theorem factor_capacity (ho : Odd u) (hm : HasMaxWidth w m) (mp : 0 < m)
    (ht : IsTerm n u) (pn : 0 < n) (eq : u=w*v) :
    n ≤ m*v.divisors.card := by
  have wo := odd_of_divides ho (show w ∣ u from ⟨v,eq⟩)
  obtain ⟨S,sub,card,close⟩ := ((odd_peak ho pn).mp ht.1.2).1
  let D := fun z : ℕ => w.divisors.filter fun d => d*z ∈ S
  let A := fun z : ℕ => (D z).image (·*z)
  have cover : S ⊆ v.divisors.biUnion A := by
    intro b bm
    have mem := sub bm
    rw [eq,Nat.divisors_mul] at mem
    obtain ⟨d,dm,z,zm,h⟩ := Finset.mem_mul.mp mem
    exact mem_biUnion.mpr ⟨z,zm,mem_image.mpr ⟨d,mem_filter.mpr ⟨dm,h.symm ▸ bm⟩,h⟩⟩
  have cap (z : ℕ) (_zm : z ∈ v.divisors) : (A z).card ≤ m := by
    apply card_image_le.trans
    refine ((odd_peak wo mp).mp hm).2 (D z) (filter_subset _ _) ?_
    intro d dm e em
    apply Nat.lt_of_mul_lt_mul_right (a:=z)
    rw [mul_assoc]
    exact close _ (mem_filter.mp dm).2 _ (mem_filter.mp em).2
  rw [← card,mul_comm]
  exact (card_le_card cover).trans (card_biUnion_le.trans
    (by simpa only [smul_eq_mul] using sum_le_card_nsmul _ (fun z => (A z).card) m cap))

lemma exponent_capacity (ho : Odd u) (big : 2 < u) (ht : IsTerm n u) (pn : 0 < n)
    (pp : p.Prime) (dp : p^a ∣ u) (pa : 0 < a) :
    (a+1)*(n+2) ≤ u.divisors.card := by
  obtain ⟨e,v,ne,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : u ≠ 0) p pp.ne_one
  subst u
  have cp := pp.coprime_iff_not_dvd.mpr ne
  have le := (Nat.pow_dvd_pow_iff_le_right pp.one_lt).mp ((cp.pow_left a).dvd_of_dvd_mul_right dp)
  rw [((cp.pow_left e).card_divisors_mul),prime_power_card pp]
  exact Nat.mul_le_mul (Nat.succ_le_succ le)
    (two_unused pp (pa.trans_le le) ne ho big ht pn)

lemma any_exponent (ho : Odd u) (big : 2 < u) (ht : IsTerm n u) (pn : 0 < n)
    (pp : p.Prime) (dp : p^a ∣ u) :
    (a+1)*(n+2) ≤ u.divisors.card := by
  by_cases zero : a=0
  · obtain ⟨q,qp,dq⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
    have upper := exponent_capacity ho big ht pn qp (by simpa using dq : q^1 ∣ u) (by decide)
    rw [zero,zero_add,one_mul]
    omega
  exact exponent_capacity ho big ht pn pp dp (by omega)

lemma divisor_product {d b c e : ℕ} (bound : v.divisors.card ≤ x) :
    (3^a*5^b*7^c*11^d*13^e*v).divisors.card ≤
      (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*x := by
  rw [Nat.divisors_mul,Nat.divisors_mul,Nat.divisors_mul,Nat.divisors_mul,Nat.divisors_mul]
  apply card_mul_le.trans
  apply Nat.mul_le_mul _ bound
  apply card_mul_le.trans
  apply Nat.mul_le_mul _ (prime_power_card (by decide : Nat.Prime 13) _).le
  apply card_mul_le.trans
  apply Nat.mul_le_mul _ (prime_power_card (by decide : Nat.Prime 11) _).le
  apply card_mul_le.trans
  apply Nat.mul_le_mul _ (prime_power_card Nat.prime_seven _).le
  apply card_mul_le.trans
  exact Nat.mul_le_mul (prime_power_card Nat.prime_three _).le (prime_power_card Nat.prime_five _).le

end WidthPeak

/-!
# Splitting off the small primes and applying the recorded bounds
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v b c d e : ℕ}

theorem split_small (ho : Odd u) :
    ∃ a b c d e v : ℕ, 0 < v ∧ u=3^a*5^b*7^c*11^d*13^e*v ∧
      ∀ q : ℕ, q.Prime → q ∣ v → 17 ≤ q := by
  have up : 0 < u := by obtain ⟨j,hj⟩ := ho; omega
  obtain ⟨a,t,ht,et⟩ := Nat.exists_eq_pow_mul_and_not_dvd up.ne' 3 (by decide)
  have tp : t ≠ 0 := by rintro rfl;rw [mul_zero] at et;omega
  obtain ⟨b,w,hw,ew⟩ := Nat.exists_eq_pow_mul_and_not_dvd tp 5 (by decide)
  have wp : w ≠ 0 := by rintro rfl;rw [mul_zero] at ew;omega
  obtain ⟨c,z,hz,ez⟩ := Nat.exists_eq_pow_mul_and_not_dvd wp 7 (by decide)
  have zp : z ≠ 0 := by rintro rfl;rw [mul_zero] at ez;omega
  obtain ⟨d,y,hy,ey⟩ := Nat.exists_eq_pow_mul_and_not_dvd zp 11 (by decide)
  have yp : y ≠ 0 := by rintro rfl;rw [mul_zero] at ey;omega
  obtain ⟨e,v,hv,ev⟩ := Nat.exists_eq_pow_mul_and_not_dvd yp 13 (by decide)
  have vp : v ≠ 0 := by rintro rfl;rw [mul_zero] at ev;omega
  refine ⟨a,b,c,d,e,v,Nat.pos_of_ne_zero vp,by rw [et,ew,ez,ey,ev];simp only [mul_assoc],?_⟩
  intro q qp dv
  have dy := dvd_trans dv (show v ∣ y from ev.symm ▸ dvd_mul_left _ _)
  have dz := dvd_trans dy (show y ∣ z from ey.symm ▸ dvd_mul_left _ _)
  have dw := dvd_trans dz (show z ∣ w from ez.symm ▸ dvd_mul_left _ _)
  have dt := dvd_trans dw (show w ∣ t from ew.symm ▸ dvd_mul_left _ _)
  have du := dvd_trans dt (show t ∣ u from et.symm ▸ dvd_mul_left _ _)
  have odd := odd_of_divides ho du
  by_contra! low
  interval_cases q <;> first
    | exact ht dt
    | exact hw dw
    | exact hz dz
    | exact hy dy
    | exact hv dv
    | exact (by decide : ¬Odd 2) odd
    | norm_num at qp

theorem max_exponent (ho : Odd u) (big : 2 < u) (ht : IsTerm n u) (pn : 0 < n)
    (eq : u=3^a*5^b*7^c*11^d*13^e*v) :
    (max (max (max (max a b) c) d) e+1)*(n+2) ≤ u.divisors.card := by
  have da : 3^a ∣ u := ⟨5^b*7^c*11^d*13^e*v,by rw [eq];ring⟩
  have db : 5^b ∣ u := ⟨3^a*7^c*11^d*13^e*v,by rw [eq];ring⟩
  have dc : 7^c ∣ u := ⟨3^a*5^b*11^d*13^e*v,by rw [eq];ring⟩
  have dd : 11^d ∣ u := ⟨3^a*5^b*7^c*13^e*v,by rw [eq];ring⟩
  have de : 13^e ∣ u := ⟨3^a*5^b*7^c*11^d*v,by rw [eq];ring⟩
  have ma := any_exponent ho big ht pn Nat.prime_three da
  have mb := any_exponent ho big ht pn Nat.prime_five db
  have mc := any_exponent ho big ht pn Nat.prime_seven dc
  have md := any_exponent ho big ht pn (by decide : Nat.Prime 11) dd
  have me := any_exponent ho big ht pn (by decide : Nat.Prime 13) de
  simp only [Nat.max_def]
  split_ifs <;> assumption

theorem core_ceiling (ho : Odd u) (ht : IsTerm n u) (pn : 0 < n)
    (eq : u=3^a*5^b*7^c*11^d*13^e*v) (count : v.divisors.card ≤ y)
    {i j l r s : ℕ} (mp : 0 < m)
    (peak : HasMaxWidth (3^i*5^j*7^l*11^r*13^s) m)
    (ia : i ≤ a) (jb : j ≤ b) (lc : l ≤ c) (rd : r ≤ d) (se : s ≤ e) :
    n ≤ m*((a-i+1)*(b-j+1)*(c-l+1)*(d-r+1)*(e-s+1)*y) := by
  have split : u = (3^i*5^j*7^l*11^r*13^s)*
      (3^(a-i)*5^(b-j)*7^(c-l)*11^(d-r)*13^(e-s)*v) := by
    have ha := pow_add (3:ℕ) i (a-i)
    have hb := pow_add (5:ℕ) j (b-j)
    have hc := pow_add (7:ℕ) l (c-l)
    have hd := pow_add (11:ℕ) r (d-r)
    have he := pow_add (13:ℕ) s (e-s)
    rw [Nat.add_sub_of_le ia] at ha
    rw [Nat.add_sub_of_le jb] at hb
    rw [Nat.add_sub_of_le lc] at hc
    rw [Nat.add_sub_of_le rd] at hd
    rw [Nat.add_sub_of_le se] at he
    rw [eq,ha,hb,hc,hd,he]
    ring
  exact (factor_capacity ho peak mp ht pn split).trans (Nat.mul_le_mul_left _ (divisor_product count))

end WidthPeak

/-!
# The running maximum of the eighty-five exact witnesses
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma exact_upper {w b : ℕ} (ht : IsTerm n u) (pw : 0 < w)
    (peak : HasMaxWidth w n) (le : w ≤ b) : u ≤ b :=
  le_trans (ht.2 ⟨pw,peak⟩) le

/- Base 2^29 digits, least significant first. Digit zero is zero. The
other digits are the successive running maxima of the checked indices.
Each digit is checked below, so no external table is assumed. -/
set_option maxHeartbeats 2200000 in
theorem first_bound (pn : 1 ≤ n) (ub : n ≤ 85) (ht : IsTerm n u) :
    u ≤ (fun z : ℕ => ((3783965114069259800872406028929621060083963381058462400026240131976297615370549435225419436397379505863394781745598004206824583839693372346572757840627980645928704647763595415745842031789120519704695685365789574138002187389848410491216287444363281891160830345582509894516283954186756770622398700191890972632841616050613617210280902677858225328732609416008845816637808369029260174445225553361962688117524771979320092982257527476862586908879481310156984881542452096723395686764895315722205039773672220456881975429575660202774367373285182247330395355832894336059866802994511620304180221951334684933361017704541188397624701388337653964629962268629457987036631046545778646091828261449757482479644984681789939682096318903043723815568837971624434432229769216 : ℕ) >>> (29*z)) % 536870912) n := by
  interval_cases n
  · exact exact_upper ht (by decide : 0 < 1) witness_1 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 6) witness_2 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 60) witness_3 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 120) witness_4 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 360) witness_5 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 840) witness_6 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 3360) witness_7 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 2520) witness_8 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 5040) witness_9 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 10080) witness_10 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 15120) witness_11 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 32760) witness_12 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 27720) witness_13 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 50400) witness_14 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 98280) witness_15 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 83160) witness_16 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 110880) witness_17 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 138600) witness_18 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 221760) witness_19 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 277200) witness_20 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 332640) witness_21 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 360360) witness_22 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 554400) witness_23 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 960960) witness_24 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 831600) witness_25 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 942480) witness_26 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 720720) witness_27 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 2217600) witness_28 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 1965600) witness_29 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 1441440) witness_30 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 3160080) witness_31 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 2827440) witness_32 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 2162160) witness_33 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 2882880) witness_34 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 3603600) witness_35 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 5765760) witness_36 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 5654880) witness_37 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 4324320) witness_38 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 9979200) witness_39 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 10090080) witness_40 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 9424800) witness_41 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 7207200) witness_42 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 16576560) witness_43 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 8648640) witness_44 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 14137200) witness_45 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 10810800) witness_46 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 17297280) witness_47 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 14414400) witness_48 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 37920960) witness_49 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 25225200) witness_50 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 25945920) witness_51 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 24504480) witness_52 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 21621600) witness_53 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 32432400) witness_54 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 49729680) witness_55 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 41081040) witness_56 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 36756720) witness_57 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 60540480) witness_58 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 49008960) witness_59 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 43243200) witness_60 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 82882800) witness_61 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 68468400) witness_62 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 61261200) witness_63 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 85765680) witness_64 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 99459360) witness_65 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 73513440) witness_66 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 149189040) witness_67 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 237504960) witness_68 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 123243120) witness_69 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 110270160) witness_70 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 129729600) witness_71 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 165765600) witness_72 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 136936800) witness_73 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 122522400) witness_74 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 164324160) witness_75 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 147026880) witness_76 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 345945600) witness_77 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 298378080) witness_78 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 248648400) witness_79 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 246486240) witness_80 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 183783600) witness_81 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 232792560) witness_82 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 331531200) witness_83 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 245044800) witness_84 (by decide +kernel)
  · exact exact_upper ht (by decide : 0 < 294053760) witness_85 (by decide +kernel)

lemma digit_le (f : ℕ → ℕ)
    (mon : ((List.range 85).all fun i => decide (f i ≤ f (i+1))) = true)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ 85) : f i ≤ f j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases le : i ≤ j
    · exact (ih le (by omega)).trans (of_decide_eq_true (List.all_eq_true.mp mon j
        (List.mem_range.mpr (by omega))))
    exact le_of_eq (congrArg f (by omega))

end WidthPeak

/-!
# Finite exclusion table
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem grid_certificate :
    let f := (fun z : ℕ => ((3783965114069259800872406028929621060083963381058462400026240131976297615370549435225419436397379505863394781745598004206824583839693372346572757840627980645928704647763595415745842031789120519704695685365789574138002187389848410491216287444363281891160830345582509894516283954186756770622398700191890972632841616050613617210280902677858225328732609416008845816637808369029260174445225553361962688117524771979320092982257527476862586908879481310156984881542452096723395686764895315722205039773672220456881975429575660202774367373285182247330395355832894336059866802994511620304180221951334684933361017704541188397624701388337653964629962268629457987036631046545778646091828261449757482479644984681789939682096318903043723815568837971624434432229769216 : ℕ) >>> (29*z)) % 536870912)
    let L := ([(1,1), (17,2), (289,3), (323,4), (5491,6), (7429,8), (104329,9), (126293,12), (215441,16), (2399567,18), (3662497,24), (6678671,32), (69587443,36), (113537407,48), (247110827,64)] : List (ℕ × ℕ))
    let C := ([(1,0,1,0,0,1), (1,0,0,1,0,1), (1,0,0,0,1,1), (0,1,0,1,0,1), (0,1,0,0,1,1), (1,0,2,0,0,1), (2,2,0,0,0,2), (0,2,0,1,0,1), (2,1,1,0,0,3), (1,0,0,2,0,1), (1,0,0,0,2,1), (0,1,0,2,0,1), (2,0,1,1,0,3), (0,1,0,0,2,1), (3,1,1,0,0,3), (3,0,2,0,0,2), (0,3,0,1,0,1), (2,1,1,1,1,7)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    ((List.range 18).all fun a =>
      (List.range 13).all fun b => decide (345945600 < 3^a*5^b) ||
      (List.range 11).all fun c => decide (345945600 < 3^a*5^b*7^c) ||
      (List.range 9).all fun d => decide (345945600 < 3^a*5^b*7^c*11^d) ||
      (List.range 8).all fun e => decide (345945600 < 3^a*5^b*7^c*11^d*13^e) ||
      L.all fun z =>
        decide (345945600 < 3^a*5^b*7^c*11^d*13^e*z.1) ||
        decide (f (min 85 ((a+1)*(b+1)*(c+1)*(d+1)*(e+1)*z.2/(max (max (max (max a b) c) d) e+1)-2)) < 3^a*5^b*7^c*11^d*13^e*z.1) ||
        C.any fun t =>
          decide (t.1 ≤ a) && decide (t.2.1 ≤ b) && decide (t.2.2.1 ≤ c) &&
          decide (t.2.2.2.1 ≤ d) && decide (t.2.2.2.2.1 ≤ e) &&
          decide (f (min 85 (t.2.2.2.2.2*((a-t.1+1)*(b-t.2.1+1)*(c-t.2.2.1+1)*
              (d-t.2.2.2.1+1)*(e-t.2.2.2.2.1+1)*z.2))) < 3^a*5^b*7^c*11^d*13^e*z.1)) = true := by
  decide +kernel

end WidthPeak

/-!
# Reading the checked grid at the exponents of a proposed odd first occurrence
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

variable {v b c d e : ℕ}

lemma check_cores :
    let C := ([(1,0,1,0,0,1), (1,0,0,1,0,1), (1,0,0,0,1,1), (0,1,0,1,0,1), (0,1,0,0,1,1), (1,0,2,0,0,1), (2,2,0,0,0,2), (0,2,0,1,0,1), (2,1,1,0,0,3), (1,0,0,2,0,1), (1,0,0,0,2,1), (0,1,0,2,0,1), (2,0,1,1,0,3), (0,1,0,0,2,1), (3,1,1,0,0,3), (3,0,2,0,0,2), (0,3,0,1,0,1), (2,1,1,1,1,7)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    ∀ t ∈ C, 0 < t.2.2.2.2.2 ∧
      HasMaxWidth (3^t.1*5^t.2.1*7^t.2.2.1*11^t.2.2.2.1*13^t.2.2.2.2.1) (t.2.2.2.2.2:ℤ) := by
  intro C t h
  simp only [C,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,core_21⟩
  · exact ⟨by decide,core_33⟩
  · exact ⟨by decide,core_39⟩
  · exact ⟨by decide,core_55⟩
  · exact ⟨by decide,core_65⟩
  · exact ⟨by decide,core_147⟩
  · exact ⟨by decide,core_225⟩
  · exact ⟨by decide,core_275⟩
  · exact ⟨by decide,core_315⟩
  · exact ⟨by decide,core_363⟩
  · exact ⟨by decide,core_507⟩
  · exact ⟨by decide,core_605⟩
  · exact ⟨by decide,core_693⟩
  · exact ⟨by decide,core_845⟩
  · exact ⟨by decide,core_945⟩
  · exact ⟨by decide,core_1323⟩
  · exact ⟨by decide,core_1375⟩
  · exact ⟨by decide,core_45045⟩

lemma range_at (p r m : ℕ) (hp : 1 < p)
    (cap : 345945600 < p^r) (here : p^m ≤ 345945600) :
    m ∈ List.range r := by
  rw [List.mem_range]
  by_contra! ge
  exact (here.trans_lt cap).not_ge (Nat.pow_le_pow_right hp.pos ge)

lemma test_index (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (C : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (grid : ((List.range 18).all fun a =>
      (List.range 13).all fun b => decide (345945600 < 3^a*5^b) ||
      (List.range 11).all fun c => decide (345945600 < 3^a*5^b*7^c) ||
      (List.range 9).all fun d => decide (345945600 < 3^a*5^b*7^c*11^d) ||
      (List.range 8).all fun e => decide (345945600 < 3^a*5^b*7^c*11^d*13^e) ||
      L.all fun z =>
        decide (345945600 < 3^a*5^b*7^c*11^d*13^e*z.1) ||
        decide (f (min 85 ((a+1)*(b+1)*(c+1)*(d+1)*(e+1)*z.2/(max (max (max (max a b) c) d) e+1)-2)) < 3^a*5^b*7^c*11^d*13^e*z.1) ||
        C.any fun t =>
          decide (t.1 ≤ a) && decide (t.2.1 ≤ b) && decide (t.2.2.1 ≤ c) &&
          decide (t.2.2.2.1 ≤ d) && decide (t.2.2.2.2.1 ≤ e) &&
          decide (f (min 85 (t.2.2.2.2.2*((a-t.1+1)*(b-t.2.1+1)*(c-t.2.2.1+1)*
              (d-t.2.2.2.1+1)*(e-t.2.2.2.2.1+1)*z.2))) < 3^a*5^b*7^c*11^d*13^e*z.1)) = true)
    (z : ℕ × ℕ) (zm : z ∈ L) (zpos : 0 < z.1)
    (bound : 3^a*5^b*7^c*11^d*13^e*z.1 ≤ 345945600) :
    f (min 85 ((a+1)*(b+1)*(c+1)*(d+1)*(e+1)*z.2/(max (max (max (max a b) c) d) e+1)-2)) < 3^a*5^b*7^c*11^d*13^e*z.1 ∨
    ∃ t ∈ C, t.1 ≤ a ∧ t.2.1 ≤ b ∧ t.2.2.1 ≤ c ∧ t.2.2.2.1 ≤ d ∧ t.2.2.2.2.1 ≤ e ∧
       f (min 85 (t.2.2.2.2.2*((a-t.1+1)*(b-t.2.1+1)*(c-t.2.2.1+1)*
              (d-t.2.2.2.1+1)*(e-t.2.2.2.2.1+1)*z.2))) < 3^a*5^b*7^c*11^d*13^e*z.1 := by
  have he := (Nat.le_mul_of_pos_right _ zpos).trans bound
  have hd := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 13^e)).trans he
  have hc := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 11^d)).trans hd
  have hb := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7^c)).trans hc
  have ha := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5^b)).trans hb
  have ma := range_at 3 18 a (by decide) (by decide) ha
  have mb := range_at 5 13 b (by decide) (by decide)
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hb)
  have mc := range_at 7 11 c (by decide) (by decide)
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hc)
  have md := range_at 11 9 d (by decide) (by decide)
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hd)
  have me := range_at 13 8 e (by decide) (by decide)
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans he)
  have g1 := List.all_eq_true.mp grid a ma
  have h2 := List.all_eq_true.mp g1 b mb
  rw [Bool.or_eq_true] at h2
  have g2 := h2.resolve_left (fun h => hb.not_gt (of_decide_eq_true h))
  have h3 := List.all_eq_true.mp g2 c mc
  rw [Bool.or_eq_true] at h3
  have g3 := h3.resolve_left (fun h => hc.not_gt (of_decide_eq_true h))
  have h4 := List.all_eq_true.mp g3 d md
  rw [Bool.or_eq_true] at h4
  have g4 := h4.resolve_left (fun h => hd.not_gt (of_decide_eq_true h))
  have h5 := List.all_eq_true.mp g4 e me
  rw [Bool.or_eq_true] at h5
  have g5 := h5.resolve_left (fun h => he.not_gt (of_decide_eq_true h))
  have here := List.all_eq_true.mp g5 z zm
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    and_assoc,or_assoc] at here
  exact here.resolve_left bound.not_gt

end WidthPeak

/-!
# Every first occurrence of widths 2 through 85 is even
-/

namespace WidthPeak
open Finset OMA.S_oeis_a250070
open scoped Pointwise

variable {u a k n p q m x y : ℕ}

lemma finish_grid (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (C : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (grid : ((List.range 18).all fun a =>
      (List.range 13).all fun b => decide (345945600 < 3^a*5^b) ||
      (List.range 11).all fun c => decide (345945600 < 3^a*5^b*7^c) ||
      (List.range 9).all fun d => decide (345945600 < 3^a*5^b*7^c*11^d) ||
      (List.range 8).all fun e => decide (345945600 < 3^a*5^b*7^c*11^d*13^e) ||
      L.all fun z =>
        decide (345945600 < 3^a*5^b*7^c*11^d*13^e*z.1) ||
        decide (f (min 85 ((a+1)*(b+1)*(c+1)*(d+1)*(e+1)*z.2/(max (max (max (max a b) c) d) e+1)-2)) < 3^a*5^b*7^c*11^d*13^e*z.1) ||
        C.any fun t =>
          decide (t.1 ≤ a) && decide (t.2.1 ≤ b) && decide (t.2.2.1 ≤ c) &&
          decide (t.2.2.2.1 ≤ d) && decide (t.2.2.2.2.1 ≤ e) &&
          decide (f (min 85 (t.2.2.2.2.2*((a-t.1+1)*(b-t.2.1+1)*(c-t.2.2.1+1)*
              (d-t.2.2.2.1+1)*(e-t.2.2.2.2.1+1)*z.2))) < 3^a*5^b*7^c*11^d*13^e*z.1)) = true)
    (shape : ∀ t ∈ C, 0 < t.2.2.2.2.2 ∧
      HasMaxWidth (3^t.1*5^t.2.1*7^t.2.2.1*11^t.2.2.2.1*13^t.2.2.2.2.1) (t.2.2.2.2.2:ℤ))
    (mon : ((List.range 85).all fun i => decide (f i ≤ f (i+1))) = true)
    (top : f 85 ≤ 345945600)
    (heads : L.all (fun z => decide (0 < z.1)) = true)
    (table : ∀ v : ℕ, 0 < v → v ≤ 345945600 → (∀ q : ℕ, q.Prime → q ∣ v → 17 ≤ q) →
        ∃ z ∈ L, z.1 ≤ v ∧ v.divisors.card ≤ z.2)
    (ho : Odd u) (big : 2 < u) (pn : 1 ≤ n) (ub : n ≤ 85) (ht : IsTerm n u)
    (index : u ≤ f n) : False := by
  have cap := (index.trans (digit_le f mon ub le_rfl)).trans top
  obtain ⟨a,b,c,d,e,v,vp,eq,hf⟩ := split_small ho
  have vh : v ≤ u := (Nat.le_mul_of_pos_left _
    (by positivity : 0 < 3^a*5^b*7^c*11^d*13^e)).trans_eq eq.symm
  obtain ⟨z,zm,vl,vc⟩ := table v vp (vh.trans cap) hf
  have cost : 3^a*5^b*7^c*11^d*13^e*z.1 ≤ u :=
    (Nat.mul_le_mul_left _ vl).trans_eq eq.symm
  have fail (w : ℕ) (le : n ≤ w) : ¬f (min 85 w) < 3^a*5^b*7^c*11^d*13^e*z.1 := by
    have h := digit_le f mon (le_min ub le) (min_le_left _ _)
    exact ((cost.trans index).trans h).not_gt
  have zpos := of_decide_eq_true (List.all_eq_true.mp heads z zm)
  rcases test_index f L C grid z zm zpos (cost.trans cap) with short|trim
  · apply fail _ _ short
    have actual := max_exponent ho big ht pn eq
    have cards : u.divisors.card ≤ (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*z.2 := by
      rw [eq]
      exact divisor_product vc
    have squeeze : n+2 ≤ (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*z.2/(max (max (max (max a b) c) d) e+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm];exact actual.trans cards)
    omega
  obtain ⟨t,tm,ia,jb,lc,rd,se,cut⟩ := trim
  have good := shape t tm
  exact fail _ (core_ceiling ho ht pn eq vc good.1 good.2 ia jb lc rd se) cut

theorem no_odd_small (ho : Odd u) (big : 2 < u)
    (pn : 1 ≤ n) (ub : n ≤ 85) (ht : IsTerm n u) : False := by
  exact finish_grid (fun z : ℕ => ((3783965114069259800872406028929621060083963381058462400026240131976297615370549435225419436397379505863394781745598004206824583839693372346572757840627980645928704647763595415745842031789120519704695685365789574138002187389848410491216287444363281891160830345582509894516283954186756770622398700191890972632841616050613617210280902677858225328732609416008845816637808369029260174445225553361962688117524771979320092982257527476862586908879481310156984881542452096723395686764895315722205039773672220456881975429575660202774367373285182247330395355832894336059866802994511620304180221951334684933361017704541188397624701388337653964629962268629457987036631046545778646091828261449757482479644984681789939682096318903043723815568837971624434432229769216 : ℕ) >>> (29*z)) % 536870912)
    ([(1,1), (17,2), (289,3), (323,4), (5491,6), (7429,8), (104329,9), (126293,12), (215441,16), (2399567,18), (3662497,24), (6678671,32), (69587443,36), (113537407,48), (247110827,64)] : List (ℕ × ℕ))
    ([(1,0,1,0,0,1), (1,0,0,1,0,1), (1,0,0,0,1,1), (0,1,0,1,0,1), (0,1,0,0,1,1), (1,0,2,0,0,1), (2,2,0,0,0,2), (0,2,0,1,0,1), (2,1,1,0,0,3), (1,0,0,2,0,1), (1,0,0,0,2,1), (0,1,0,2,0,1), (2,0,1,1,0,3), (0,1,0,0,2,1), (3,1,1,0,0,3), (3,0,2,0,0,2), (0,3,0,1,0,1), (2,1,1,1,1,7)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) grid_certificate check_cores
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rough_17 ho big pn ub ht (first_bound pn ub ht)

end WidthPeak

namespace OMA.R_oeis_a250070_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a250070 WidthPeak

/-- Distinct prime factors. The divisors form a Boolean lattice.
The last two conditions request a strictly smaller integer with an exact
cluster of the same size, including an upper bound for all its clusters. -/
def H1 : Prop := ∀ n u : ℕ, 86 ≤ n → Odd u → 2 < u → Squarefree u →
    (∀ p q a b : ℕ, p.Prime → q.Prime → u ≠ p^a*q^b) →
    (∀ h : ℕ, 1 ≤ h → 2*h*(2^h)^2 ≤ n → u^(2^h) < 81^n) →
    (∀ p a v : ℕ, p.Prime → 0 < a → ¬p ∣ v → u=p^a*v →
      p^a < 2*v ∧ n+2 ≤ v.divisors.card) →
    (∃ S : Finset ℕ, S ⊆ u.divisors ∧ S.card=n ∧
      (∀ d ∈ S, ∀ e ∈ S, d < 2*e) ∧
      ∀ h : ℕ, h ∣ u → 1 < h → (∃ d ∈ S, ¬h ∣ d) ∧ (∃ d ∈ S, ¬d ∣ u/h)) →
    (∀ S : Finset ℕ, S ⊆ u.divisors → (∀ d ∈ S, ∀ e ∈ S, d < 2*e) → S.card ≤ n) →
    ∃ a v : ℕ, Odd v ∧ 2^a*v < u ∧
      (∃ T : Finset ℕ, T ⊆ v.divisors ∧ T.card=n ∧
        ∀ d ∈ T, ∀ e ∈ T, d < 2^(a+1)*e) ∧
      (∀ T : Finset ℕ, T ⊆ v.divisors →
        (∀ d ∈ T, ∀ e ∈ T, d < 2^(a+1)*e) → T.card ≤ n)

/-- At least one repeated prime factor. Divisors now range over products of chains.
The last two conditions request a strictly smaller integer with an exact
cluster of the same size, including an upper bound for all its clusters. -/
def H2 : Prop := ∀ n u : ℕ, 86 ≤ n → Odd u → 2 < u → ¬ Squarefree u →
    (∀ p q a b : ℕ, p.Prime → q.Prime → u ≠ p^a*q^b) →
    (∀ h : ℕ, 1 ≤ h → 2*h*(2^h)^2 ≤ n → u^(2^h) < 81^n) →
    (∀ p a v : ℕ, p.Prime → 0 < a → ¬p ∣ v → u=p^a*v →
      p^a < 2*v ∧ n+2 ≤ v.divisors.card) →
    (∃ S : Finset ℕ, S ⊆ u.divisors ∧ S.card=n ∧
      (∀ d ∈ S, ∀ e ∈ S, d < 2*e) ∧
      ∀ h : ℕ, h ∣ u → 1 < h → (∃ d ∈ S, ¬h ∣ d) ∧ (∃ d ∈ S, ¬d ∣ u/h)) →
    (∀ S : Finset ℕ, S ⊆ u.divisors → (∀ d ∈ S, ∀ e ∈ S, d < 2*e) → S.card ≤ n) →
    ∃ a v : ℕ, Odd v ∧ 2^a*v < u ∧
      (∃ T : Finset ℕ, T ⊆ v.divisors ∧ T.card=n ∧
        ∀ d ∈ T, ∀ e ∈ T, d < 2^(a+1)*e) ∧
      (∀ T : Finset ℕ, T ⊆ v.divisors →
        (∀ d ∈ T, ∀ e ∈ T, d < 2^(a+1)*e) → T.card ≤ n)

/-- The restricted arithmetic questions add no strength to the target.
If no smaller argument worked, this odd integer itself would be a first
occurrence. Its second leg has width zero. -/
theorem necessary (solved : OMA.R_oeis_a250070_R1_H1_R1_H2_R1.H1) : H1 ∧ H2 := by
  have get (n u : ℕ) (hn : 86 ≤ n) (ho : Odd u) (big : 2 < u)
      (notTwo : ∀ p q a b : ℕ, p.Prime → q.Prime → u ≠ p^a*q^b)
      (width : HasMaxWidth u n) :
      ∃ a v : ℕ, Odd v ∧ 2^a*v < u ∧ HasMaxWidth (2^a*v) n := by
    by_contra miss
    have first : IsTerm n u := by
      refine ⟨⟨by omega,width⟩,?_⟩
      intro y hy
      have low : 0 < y := hy.1
      obtain ⟨a,v,vo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd low.ne'
      exact le_of_not_gt (fun less => miss ⟨a,v,vo,less,hy.2⟩)
    apply no_single ho big (solved n u (by omega) ho big ?_ ?_ first)
    · exact fun m p q _ pp qp _ => by simpa using notTwo p q m 1 pp qp
    · exact fun p a pp => by simpa using notTwo p 2 a 0 pp Nat.prime_two
  constructor <;> intro n u hn ho big _ notTwo _ _ active upper <;>
    obtain ⟨S,sub,card,close,_⟩ := active <;>
    obtain ⟨a,v,vo,lt,hd⟩ := get n u hn ho big notTwo
      ((odd_peak ho (by omega)).mpr ⟨⟨S,sub,card,close⟩,upper⟩) <;>
    exact ⟨a,v,vo,lt,(peak_iff vo a (by omega)).mp hd⟩

theorem main : H1 → H2 → OMA.R_oeis_a250070_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ n u pn ho big _ _ ht
  have hn : 86 ≤ n := by
    by_contra! small
    exact no_odd_small ho big pn (by omega) ht
  have outside (p q a b : ℕ) (pp : p.Prime) (qp : q.Prime) :=
    forced_three ho ht pn big pp qp a b
  have cost (h : ℕ) (hh : 1 ≤ h) (size : 2*h*(2^h)^2 ≤ n) := square_scale ht hh size
  have full (p a v : ℕ) (pp : p.Prime) (av : 0 < a) (nv : ¬p ∣ v) (eq : u=p^a*v) :
      p^a < 2*v ∧ n+2 ≤ v.divisors.card := by
    refine ⟨balance pp ho ht pn eq,?_⟩
    subst u
    exact two_unused pp av nv ho big ht pn
  obtain ⟨⟨S,sub,card,close⟩,upper⟩ := (odd_peak ho pn).mp ht.1.2
  have reach := extremes ho ht pn sub card close
  have smaller : ∃ a v : ℕ, Odd v ∧ 2^a*v < u ∧
      (∃ T : Finset ℕ, T ⊆ v.divisors ∧ T.card=n ∧ ∀ d ∈ T, ∀ e ∈ T, d < 2^(a+1)*e) ∧
      (∀ T : Finset ℕ, T ⊆ v.divisors →
        (∀ d ∈ T, ∀ e ∈ T, d < 2^(a+1)*e) → T.card ≤ n) := by
    by_cases sq : Squarefree u
    · exact h₁ n u hn ho big sq outside cost full ⟨S,sub,card,close,reach⟩ upper
    exact h₂ n u hn ho big sq outside cost full ⟨S,sub,card,close,reach⟩ upper
  obtain ⟨a,v,vo,lt,pair⟩ := smaller
  have vp : 0 < v := by obtain ⟨i,hi⟩ := vo;omega
  exact (lt.not_ge (ht.2 ⟨Nat.succ_le_of_lt (by positivity),(peak_iff vo a pn).mpr pair⟩)).elim

end OMA.R_oeis_a250070_R1_H1_R1_H2_R1_H1_R1
