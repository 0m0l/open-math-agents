import OMAStatements.S_oeis_a372514
import Mathlib

-- Reduction oeis-a372514.R1
-- Credit: @para1lel
/-!
Two predecessor statistics for the cup-of-coffee sequence.

Sample the terms of radical 6. Count how often the preceding term is odd,
and separately how often it is divisible by 3. No joint distribution or
independence assumption is needed. `prefix_test` gives a deterministic
coverage bound for every finite sample, using the ranks in the two ordered
lists 1,5,7,11,... and 3,9,15,.... `grid_growth` is unconditional.
The two asymptotic frequency estimates H1 and H2 remain open.

`extension_gap` gives a separate necessary condition on every prime
extension of any omitted squarefree number. Both the prime and a factor
from the omitted support divide the backward difference, with no exceptions.

Credit for the Coffee namespace below goes to @JohnnyHBomb, board notes
2407560 through 2407581 on oeis-a372514, with unused results removed and
auxiliary definitions made private. See also Sloane on even coverage and
Mapika's note 55866 on the uniqueness of the missing support.
-/
namespace OMA.R_oeis_a372514_R1

namespace Coffee

open OMA.S_oeis_a372514

private def fits (x y z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ y → (p ∣ z ↔ ¬ p ∣ x)

private def req (x y : ℕ) : ℕ := rad y / Nat.gcd (rad y) (rad x)

lemma rad_sf (x : ℕ) : Squarefree (rad x) := by
  rw [rad, ← Nat.radical_eq_prod_primeFactors]
  exact UniqueFactorizationMonoid.squarefree_radical

lemma member {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) : p ∈ x.primeFactors ↔ p ∣ x := by
  simp [Nat.mem_primeFactors,hx,hp]

lemma div_rad {x p : ℕ} (hx : 0 < x) (hp : p.Prime) : p ∣ rad x ↔ p ∣ x := by
  rw [← member (rad_sf x).ne_zero hp, rad, Nat.primeFactors_prod_primeFactors,
    member hx.ne' hp]

lemma need_sf (x y : ℕ) : Squarefree (req x y) :=
  (rad_sf y).squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

lemma div_req {x y p : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : p.Prime) :
    p ∣ req x y ↔ p ∣ y ∧ ¬ p ∣ x := by
  rw [← member (need_sf x y).ne_zero hp, req,
    Nat.primeFactors_div_gcd (rad_sf y) (rad_sf x).ne_zero, Finset.mem_sdiff,
    member (rad_sf y).ne_zero hp,
    member (rad_sf x).ne_zero hp,div_rad hy hp,div_rad hx hp]

lemma divides_iff {x y : ℕ} (hx : Squarefree x) (hy : 0 < y) :
    x ∣ y ↔ ∀ p : ℕ, p.Prime → p ∣ x → p ∣ y := by
  constructor
  · exact fun h _ _ hp => hp.trans h
  intro h
  rw [← Nat.prod_primeFactors_of_squarefree hx, Nat.prod_primeFactors_dvd_iff hy.ne']
  intro p hp
  obtain ⟨hpr,hpx,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpr,h p hpr hpx,hy.ne'⟩

lemma fit_iff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    fits x y z ↔ req x y ∣ z ∧ (Nat.gcd (rad y) (rad x)).Coprime z := by
  rw [divides_iff (need_sf x y) hz]
  constructor
  · intro h
    refine ⟨fun p hp hd => ?_,?_⟩
    · obtain ⟨hpy,hpx⟩ := (div_req hx hy hp).mp hd
      exact (h p hp hpy).mpr hpx
    by_contra hn
    obtain ⟨p,hp,hd,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨hpy,hpx⟩ := Nat.dvd_gcd_iff.mp hd
    exact (h p hp ((div_rad hy hp).mp hpy)).mp hpz ((div_rad hx hp).mp hpx)
  · rintro ⟨h,c⟩ p hp hpy
    refine ⟨fun hpz hpx => ?_,fun hpx => h p hp ((div_req hx hy hp).mpr ⟨hpy,hpx⟩)⟩
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.dvd_gcd ((div_rad hy hp).mpr hpy)
      ((div_rad hx hp).mpr hpx),hpz⟩) c

lemma large_fit {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (B : ℕ) :
    ∃ z, B < z ∧ fits x y z := by
  obtain ⟨q,hq,hpr⟩ := Nat.exists_infinite_primes (B+y+1)
  refine ⟨req x y * q,lt_of_lt_of_le (by omega : B < q)
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (need_sf x y).ne_zero)),?_⟩
  intro p hp hpy
  have hn : ¬ p ∣ q := by
    have := Nat.le_of_dvd hy hpy
    exact fun h => (show p ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq hp hpr).mp h)
  rw [hp.dvd_mul,div_req hx hy hp]
  simp [hpy,hn]

lemma use_rule {x y : ℕ} {l : List ℕ} (hx : 0 < x) (hy : 0 < y) :
    let L := y :: x :: l
    let v := next L
    0 < v ∧ v ∉ L ∧ fits x y v ∧
      ∀ m, 0 < m → fits x y m → m ≤ v → m ∈ L ∨ m = v := by
  let L := y :: x :: l
  let U := {z : ℕ | 0 < z ∧ req x y ∣ z ∧ z ∉ L ∧ (Nat.gcd (rad y) (rad x)).Coprime z}
  have he : next L = sInf U := rfl
  have hne : U.Nonempty := by
    obtain ⟨z,hz,hf⟩ := large_fit hx hy (L.toFinset.sup id)
    have hpos : 0 < z := by omega
    obtain ⟨hd,hc⟩ := (fit_iff hx hy hpos).mp hf
    exact ⟨z,hpos,hd,fun hm => hz.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)),hc⟩
  obtain ⟨hv,hd,hn,hc⟩ := Nat.sInf_mem hne
  dsimp only
  rw [show y :: x :: l = L from rfl, he]
  refine ⟨hv,hn,(fit_iff hx hy hv).mpr ⟨hd,hc⟩,?_⟩
  intro m hm hf hle
  by_cases h : m ∈ L
  · exact Or.inl h
  obtain ⟨hmd,hmc⟩ := (fit_iff hx hy hm).mp hf
  exact Or.inr (le_antisymm hle (Nat.sInf_le (s := U) ⟨hm,hmd,h,hmc⟩))

lemma terms_len (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n h => simp [terms,h]

lemma read_first {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n+2) :
    (terms n).reverse.getD (i-1) 0 = t i := by
  have agree (u : ℕ) (hu : i ≤ u+2) :
      (terms (u+1)).reverse.getD (i-1) 0 = (terms u).reverse.getD (i-1) 0 := by
    rw [terms, List.reverse_cons,List.getD_eq_getElem?_getD, List.getElem?_append_left,
      List.getD_eq_getElem?_getD]
    simp only [List.length_reverse,terms_len]
    omega
  have ext (u v : ℕ) (hu : i ≤ u+2) (hv : u ≤ v) :
      (terms v).reverse.getD (i-1) 0 = (terms u).reverse.getD (i-1) 0 := by
    induction v, hv using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (agree k (by omega)).trans ih
  rcases le_total i n with h|h
  · exact ext i n (by omega) h
  · exact (ext n i hin h).symm

lemma turn (k : ℕ) : t (k+3) = next (terms k) := by
  rw [← read_first (n := k+1) (by omega) (by omega),terms, List.reverse_cons,
    List.getD_eq_getElem?_getD,List.getElem?_append_right] <;>
    simp [terms_len]

lemma prefix_terms (k : ℕ) :
    (∃ l, terms k = t (k+2) :: t (k+1) :: l) ∧
    ∀ v, v ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k+2 ∧ t i = v := by
  induction k with
  | zero =>
    have h1 : t 1 = 1 := (read_first (n:=0) (i:=1) (by decide) (by decide)).symm
    have h2 : t 2 = 2 := (read_first (n:=0) (i:=2) (by decide) (by decide)).symm
    refine ⟨⟨[],by rw [h1,h2];rfl⟩,?_⟩
    intro v
    simp only [terms, List.mem_cons,List.not_mem_nil, or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨2,by decide,le_rfl,h2⟩
      · exact ⟨1,by decide,by decide,h1⟩
    rintro ⟨i,hi,hi',rfl⟩
    interval_cases i <;> simp [h1,h2]
  | succ k ih =>
    have hk : terms (k+1) = t (k+3) :: terms k := by rw [turn]; rfl
    constructor
    · obtain ⟨l,hl⟩ := ih.1
      exact ⟨t (k+1) :: l, by rw [hk,hl]⟩
    intro v
    rw [hk,List.mem_cons,ih.2]
    constructor
    · rintro (rfl|⟨i,h,hh,e⟩)
      · exact ⟨k+3,by omega,le_rfl,rfl⟩
      exact ⟨i,h,by omega,e⟩
    rintro ⟨i,h,hh,rfl⟩
    by_cases h' : i = k+3
    · exact Or.inl (by rw [h'])
    exact Or.inr ⟨i,h,by omega,rfl⟩

lemma one : t 1 = 1 := (read_first (n:=0) (i:=1) (by decide) (by decide)).symm
lemma two : t 2 = 2 := (read_first (n:=0) (i:=2) (by decide) (by decide)).symm

lemma positive {i : ℕ} (hi : 0 < i) : 0 < t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i ≤ 2
    · interval_cases i <;> simp [one,two]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    obtain ⟨l,he⟩ := (prefix_terms k).1
    rw [turn,he]
    exact (use_rule (l:=l) (ih (k+1) (by omega) (by omega)) (ih (k+2) (by omega) (by omega))).1

lemma greedy {i : ℕ} (hi : 3 ≤ i) :
    (∀ j, 0 < j → j < i → t j ≠ t i) ∧ fits (t (i-2)) (t (i-1)) (t i) ∧
    ∀ m, 0 < m → fits (t (i-2)) (t (i-1)) m → m ≤ t i →
      ∃ j, 0 < j ∧ j ≤ i ∧ t j = m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨⟨l,he⟩,mem⟩ := prefix_terms k
  have rule := use_rule (l:=l) (positive (show 0 < k+1 by omega)) (positive (show 0 < k+2 by omega))
  dsimp only at rule
  rw [← he,← turn] at rule
  refine ⟨fun j hj hj' e => rule.2.1 ((mem _).mpr ⟨j,hj,by omega,e⟩),rule.2.2.1,?_⟩
  intro m hm hfit hle
  rcases rule.2.2.2 m hm hfit hle with h|h
  · obtain ⟨j,hj,hj',e⟩ := (mem _).mp h
    exact ⟨j,hj,by omega,e⟩
  exact ⟨k+3,by omega,le_rfl,h.symm⟩

lemma inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : t i = t j) : i = j := by
  have ne (u v : ℕ) (hu : 0 < u) (hv : u < v) : t u ≠ t v := by
    by_cases hc : 3 ≤ v
    · exact (greedy hc).1 u hu hv
    rw [show u=1 by omega,show v=2 by omega,one,two]
    decide
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (ne i j hi h' h).elim
  · exact h'
  · exact (ne j i hj h' h.symm).elim

/-- A turn at which p is the only odd prime, and 2, if present, is shared
with the previous term. All observations are at distinct sequence indices. -/
private def observe (p i : ℕ) : Prop :=
  3 ≤ i ∧ p.Prime ∧ p ≠ 2 ∧ p ∣ t i ∧
    ∀ q : ℕ, q.Prime → q ∣ t i → q = p ∨ (q = 2 ∧ q ∣ t (i-1))

private def race (p j i : ℕ) : Prop :=
  0 < i ∧ (t i = p^j ∨ t i = 2*p^j) ∧
    ∀ h, 0 < h → h < i → t h ≠ p^j ∧ t h ≠ 2*p^j

lemma watch {p j i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 0 < j)
    (hit : race p j i) : observe p i := by
  obtain ⟨hi,h,first⟩ := hit
  have hpd : p ∣ p^j := dvd_pow_self p hj.ne'
  have hpi : p ∣ t i := h.elim (fun he => he.symm ▸ hpd)
    (fun he => he.symm ▸ dvd_mul_of_dvd_right hpd 2)
  have hi3 : 3 ≤ i := by
    have := Nat.le_of_dvd (positive hi) hpi
    have := hp.two_le
    by_contra! hi'
    interval_cases i <;> simp [one,two] at * <;> omega
  refine ⟨hi3,hp,hp2,hpi,?_⟩
  have single (q : ℕ) (hq : q.Prime) (hd : q ∣ p^j) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  intro q hq hqi
  rcases h with h|h
  · exact Or.inl (single _ hq (h ▸ hqi))
  rw [h] at hqi
  rcases hq.dvd_mul.mp hqi with h2|hpow
  · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    subst q
    refine Or.inr ⟨rfl,?_⟩
    by_contra absent
    have hf : fits (t (i-2)) (t (i-1)) (p^j) := by
      intro r hr hr'
      have hn : ¬ r ∣ 2 := fun hd =>
        absent (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd) ▸ hr')
      have hiff := (greedy hi3).2.1 _ hr hr'
      rw [h,hr.dvd_mul,or_iff_right hn] at hiff
      exact hiff
    have hv : 0 < p^j := Nat.pow_pos hp.pos
    obtain ⟨k,hk,hki,e⟩ := (greedy hi3).2.2 _ hv hf (by omega)
    have hlt : k < i := by
      rcases lt_or_eq_of_le hki with hl|rfl
      · exact hl
      omega
    exact (first k hk hlt).1 e
  exact Or.inl (single _ hq hpow)

/-- The observation predicts p divides a missing odd number if and only
if the p-pair ends. A wrong prediction makes the number eligible next. -/
lemma eligible {p i m : ℕ} (h : observe p i) (odd : ¬ 2 ∣ m)
    (wrong : p ∣ t (i+1) ↔ p ∣ m) : fits (t (i-1)) (t i) m := by
  obtain ⟨hi,hp,h2,hp',obs⟩ := h
  have hf : fits (t (i-1)) (t i) (t (i+1)) := by
    have hf := (greedy (show 3 ≤ i+1 by omega)).2.1
    rwa [show i+1-2=i-1 by omega,Nat.add_sub_cancel] at hf
  intro q hq hd
  rcases obs q hq hd with rfl|⟨rfl,hprev⟩
  · exact wrong.symm.trans (hf _ hq hd)
  simp [odd,hprev]

/-! Sloane's parity coverage argument, in the exact recursive model used here.
Source: https://oeis.org/A280864/a280864_5.txt (Theorem 3.1).
-/

lemma escape (B : ℕ) : ∃ N, ∀ i : ℕ, N < i → B < t i := by
  induction B with
  | zero => exact ⟨0,fun _ hi => positive hi⟩
  | succ B ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases ex : ∃ i, 0 < i ∧ t i = B+1
    · obtain ⟨k,hk,e⟩ := ex
      refine ⟨max n k,fun i hi => ?_⟩
      have := hn i (by omega)
      have hn' : t i ≠ B+1 := fun h => (show i ≠ k by omega) (inj (by omega) hk (h.trans e.symm))
      omega
    refine ⟨n, fun i hi => ?_⟩
    have := hn i hi
    have hn' : t i ≠ B+1 := fun h => ex ⟨i,by omega,h⟩
    omega

lemma fresh_fit {x y r : ℕ} (hx : 0 < x) (hy : 0 < y) (hr : r.Prime) (hry : ¬ r ∣ y) :
    fits x y (req x y * r) := by
  intro p hp hpy
  have hpr : ¬ p ∣ r := fun h => hry (((Nat.prime_dvd_prime_iff_eq hp hr).mp h) ▸ hpy)
  rw [hp.dvd_mul,div_req hx hy hp]
  simp [hpr,hpy]

lemma need_dvd {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : fits x y z) :
    req x y ∣ z := ((fit_iff hx hy hz).mp h).1

lemma need_left (x y : ℕ) : req x y ∣ y :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (Nat.prod_primeFactors_dvd y)

/-- Some term contains a prime above any fixed bound. -/
lemma unbounded_prime (B : ℕ) :
    ∃ i, 0 < i ∧ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ t i := by
  by_contra h
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨n,hn⟩ := escape (B.factorial*q)
  let x := t (n+1)
  let y := t (n+2)
  have hx : 0 < x := positive (by omega)
  have hy : 0 < y := positive (by omega)
  have hsmall (p : ℕ) (hp : p.Prime) (hd : p ∣ y) : p ≤ B :=
    le_of_not_gt (fun hl => h ⟨n+2,by omega,p,hp,hl,hd⟩)
  have hmax : req x y ∣ B.factorial := by
    apply (divides_iff (need_sf x y) (Nat.factorial_pos B)).mpr
    intro p hp hd
    exact Nat.dvd_factorial hp.pos (hsmall p hp (hd.trans (need_left x y)))
  have hpos := Nat.pos_of_ne_zero (need_sf x y).ne_zero
  have hb := Nat.le_of_dvd (Nat.factorial_pos B) hmax
  have hf := fresh_fit hx hy hqp (fun hd => (show B < q by omega).not_ge (hsmall q hqp hd))
  have hle := (Nat.mul_le_mul_right q hb).trans (hn (n+3) (by omega)).le
  obtain ⟨j,hj,_,he⟩ := (greedy (show 3 ≤ n+3 by omega)).2.2 _
    (Nat.mul_pos hpos hqp.pos) hf hle
  exact h ⟨j,hj,q,hqp,hq,by rw [he];exact dvd_mul_left _ _⟩

lemma first_time {p i : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hi : 0 < i) (hpi : p ∣ t i)
    (early : ∀ j, 0 < j → j < i → ¬ p ∣ t j) :
    (t i = p ∧ t (i+1) = 2*p) ∨ (t (i+1) = p ∧ p ∣ t i) := by
  have hi3 : 3 ≤ i := by
    have := Nat.le_of_dvd (positive hi) hpi
    by_contra! h
    interval_cases i <;> simp [one,two] at * <;> omega
  let x := t (i-2)
  let y := t (i-1)
  have hx : 0 < x := positive (by omega)
  have hy : 0 < y := positive (by omega)
  have hpy : ¬p ∣ y := early _ (by omega) (by omega)
  have hr := Nat.pos_of_ne_zero (need_sf x y).ne_zero
  have ht : t i = req x y * p := by
    have hneed := need_dvd hx hy (positive hi) (greedy hi3).2.1
    have hc := hp.coprime_iff_not_dvd.mpr (fun h => hpy (h.trans (need_left x y)))
    have hle := Nat.le_of_dvd (positive hi) (hc.symm.mul_dvd_of_dvd_of_dvd hneed hpi)
    obtain ⟨j,hj,hji,e⟩ := (greedy hi3).2.2 _ (Nat.mul_pos hr hp.pos)
      (fresh_fit hx hy hp hpy) hle
    rcases hji.eq_or_lt with h|h
    · rwa [← h]
    exact (early j hj h (by rw [e]; exact dvd_mul_left _ _)).elim
  have f : fits y (t i) (t (i+1)) := by
    have hf := (greedy (show 3 ≤ i+1 by omega)).2.1
    rwa [show i+1-2=i-1 by omega,Nat.add_sub_cancel] at hf
  have hd := (f p hp hpi).mpr hpy
  have select (v : ℕ) (hv : 0 < v) (hdv : p ∣ v) (hne : v ≠ t i)
      (hf : fits y (t i) v) : t (i+1) ≤ v := by
    by_contra! h
    obtain ⟨j,hj,hji,e⟩ := (greedy (show 3 ≤ i+1 by omega)).2.2 _ hv
      (by rwa [show i+1-2=i-1 by omega,Nat.add_sub_cancel]) h.le
    have hl : j < i := by
      have e1 : j ≠ i+1 := fun je => h.ne (e.symm.trans (congrArg t je))
      have e2 : j ≠ i := fun je => hne (e.symm.trans (congrArg t je))
      omega
    exact early j hj hl (e.symm ▸ hdv)
  have hpos := positive (show 0 < i+1 by omega)
  by_cases he : t i = p
  · have hneq : t (i+1) ≠ p := fun h =>
      (show i+1 ≠ i by omega) (inj (by omega) hi (h.trans he.symm))
    have least : 2*p ≤ t (i+1) := by
      obtain ⟨k,hk⟩ := hd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k
        · rw [hk,Nat.mul_zero] at hpos;omega
        · exact hneq (hk.trans (Nat.mul_one _))
      rw [hk, Nat.mul_comm p k]
      exact Nat.mul_le_mul_right _ hk2
    refine Or.inl ⟨he,le_antisymm (select (2*p) (by omega) (dvd_mul_left _ _) (by omega) ?_) least⟩
    intro q hq hqt
    rw [he] at hqt
    have eqq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqt
    subst q
    exact iff_of_true (dvd_mul_left _ _) hpy
  refine Or.inr ⟨le_antisymm (select p hp.pos (dvd_refl _) (Ne.symm he) ?_)
    (Nat.le_of_dvd hpos hd),hpi⟩
  intro q hq hqt
  constructor
  · exact fun h => ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm ▸ hpy
  intro hn
  rw [ht] at hqt
  exact (hq.dvd_mul.mp hqt).resolve_left (fun h => hn (h.trans (need_left x y)))

lemma bigPrefix {p k N : ℕ} (h : (Finset.range (N+1)).sup t < p)
    (hk : p ≤ t k) : N < k := by
  by_contra! h'
  exact h.not_ge (hk.trans (Finset.le_sup (f:=t) (Finset.mem_range.mpr (by omega))))

theorem even_hit {m : ℕ} (hm : 0 < m) (hm2 : 2 ∣ m) : ∃ k, 0 < k ∧ t k = m := by
  classical
  obtain ⟨N,hN⟩ := escape m
  let B := (Finset.range (N+1)).sup t
  obtain ⟨j,hj,p,hp,hp',hpd⟩ := unbounded_prime (B+m+2)
  have ex : ∃ i, 0 < i ∧ p ∣ t i := ⟨j,hj,hpd⟩
  let i := Nat.find ex
  obtain ⟨hi,hip⟩ := Nat.find_spec ex
  change 0 < i at hi
  change p ∣ t i at hip
  have hiN : N < i := bigPrefix (p:=p) (by change B < p; omega) (Nat.le_of_dvd (positive hi) hip)
  have hpm : ¬ p ∣ m := fun hd => (show m < p by omega).not_ge (Nat.le_of_dvd hm hd)
  have fit : fits (t i) (t (i+1)) m := by
    rcases first_time hp (by omega) hi hip (fun k hk hki hd => Nat.find_min ex hki ⟨hk,hd⟩)
      with ⟨h0,h1⟩|⟨h1,h0⟩
    · rw [h0,h1]
      intro q hq hd
      rcases hq.dvd_mul.mp hd with ha|ha
      · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ha
        subst q
        exact iff_of_true hm2 (fun dv => (show 2 ≠ p by omega)
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dv))
      · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp ha
        subst q
        simp [hpm]
    · rw [h1]
      intro q hq hd
      have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      simp [hpm,h0]
  obtain ⟨k,hk,_,he⟩ := (greedy (show 3 ≤ i+2 by omega)).2.2 m hm fit (hN _ (by omega)).le
  exact ⟨k,hk,he⟩

lemma race_exists {p j : ℕ} (hp : p.Prime) : ∃ i, race p j i := by
  classical
  obtain ⟨k,hk,h⟩ := even_hit (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n:=j) hp.pos)) (dvd_mul_right _ _)
  have ex : ∃ i, 0 < i ∧ (t i = p^j ∨ t i = 2*p^j) := ⟨k,hk,Or.inr h⟩
  obtain ⟨hi,he⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,hi,he,fun u hu hui =>
    ⟨fun e => Nat.find_min ex hui ⟨hu,Or.inl e⟩, fun e => Nat.find_min ex hui ⟨hu,Or.inr e⟩⟩⟩

theorem late_observation {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (N : ℕ) :
    ∃ i > N, observe p i := by
  let B := (Finset.range (N+1)).sup t
  let j := B+1
  have hl : B < p^j := lt_trans (Nat.lt_succ_self _) ((Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left hp.two_le j))
  obtain ⟨i,hi⟩ := race_exists (j:=j) hp
  have hv : p^j ≤ t i := by rcases hi.2.1 with h|h <;> omega
  exact ⟨i,bigPrefix hl hv,watch hp h2 (Nat.succ_pos _) hi⟩

theorem odd_missing {m : ℕ} (hm : 0 < m) (hu : ∀ i, 0 < i → t i ≠ m) : ¬ 2 ∣ m := by
  intro h
  obtain ⟨k,hk,e⟩ := even_hit hm h
  exact hu k hk e

/-- For every sufficiently late observation, with one cutoff uniform in p,
the direction of its p-pair determines membership in a missing radical. -/
theorem predict {m : ℕ} (hm : 0 < m) (hu : ∀ i, 0 < i → t i ≠ m) :
    ∃ N, ∀ p i, N < i → observe p i → (p ∣ m ↔ ¬ p ∣ t (i+1)) := by
  classical
  obtain ⟨N,hN⟩ := escape m
  refine ⟨N,fun p i hi ho => ?_⟩
  by_contra hn
  have h := ho.1
  have wrong : p ∣ t (i+1) ↔ p ∣ m := by tauto
  have hf := eligible ho (odd_missing hm hu) wrong
  obtain ⟨j,hj,_,e⟩ := (greedy (show 3 ≤ i+1 by omega)).2.2 m hm
    (by rwa [show i+1-2=i-1 by omega, Nat.add_sub_cancel]) (hN _ (by omega)).le
  exact hu j hj e

/-- The one-radical observation from Mapika (Left to Solve note 55866,
OeisA280864.conjecture), obtained here using the uniform prediction. -/
theorem same_support {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hu : ∀ i, 0 < i → t i ≠ m) (hv : ∀ i, 0 < i → t i ≠ n) :
    m.primeFactors = n.primeFactors := by
  obtain ⟨M,u⟩ := predict hm hu
  obtain ⟨N,v⟩ := predict hn hv
  ext p
  by_cases hp : p.Prime
  · rw [member hm.ne' hp,member hn.ne' hp]
    by_cases h2 : p = 2
    · subst p
      exact iff_of_false (odd_missing hm hu) (odd_missing hn hv)
    obtain ⟨i,hi,ho⟩ := late_observation hp h2 (max M N)
    exact (u p i (by omega) ho).trans (v p i (by omega) ho).symm
  simp [Nat.mem_primeFactors,hp]


end Coffee

open Coffee OMA.S_oeis_a372514 Finset

/-- At an extension of the missing support by one prime, the prime must
be present on the left. Otherwise the missing number fits in its place. -/
lemma extension_left {m q i : ℕ} (hm : 0 < m) (miss : ∀ j, 0 < j → t j ≠ m)
    (hq : q.Prime) (hi : 3 ≤ i) (he : t i = m*q) : q ∣ t (i-1) := by
  by_contra hq0
  have fit : fits (t (i-2)) (t (i-1)) m := by
    intro r hr hd
    have h := (greedy hi).2.1 r hr hd
    have hne : ¬ r ∣ q := fun dv => hq0 (((Nat.prime_dvd_prime_iff_eq hr hq).mp dv) ▸ hd)
    rwa [he,hr.dvd_mul,or_iff_left hne] at h
  have hle : m ≤ t i := he.symm ▸ Nat.le_mul_of_pos_right m hq.pos
  obtain ⟨j,hj,_,hj'⟩ := (greedy hi).2.2 m hm fit hle
  exact miss j hj hj'

/-- For squarefree m there is no small-successor exception. If q is the
only prime shared with the predecessor then every prime of m is required
next. Their product is m, so the successor is already at least m. -/
lemma extension_shared {m q i : ℕ} (hm : 0 < m) (sf : Squarefree m)
    (miss : ∀ j, 0 < j → t j ≠ m) (hq : q.Prime) (out : ¬ q ∣ m)
    (hi : 3 ≤ i) (he : t i = m*q) : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t (i-1) := by
  by_contra! h
  have hq' := extension_left hm miss hq hi he
  have step := greedy (show 3 ≤ i+1 by omega)
  rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel] at step
  have fit : fits (t (i-1)) (t i) m := by
    intro p hp hd
    rw [he,hp.dvd_mul] at hd
    rcases hd with hm'|hq''
    · exact iff_of_true hm' (h p hp hm')
    have ep := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq''
    subst p
    simp [out,hq']
  have pos := positive (Nat.succ_pos i)
  have dvd : m ∣ t (i+1) := by
    apply (divides_iff sf pos).mpr
    intro p hp hd
    exact (step.2.1 p hp (by rw [he]; exact dvd_mul_of_dvd_left hd q)).mpr (h p hp hd)
  obtain ⟨j,hj,_,hj'⟩ := step.2.2 m hm fit (Nat.le_of_dvd pos dvd)
  exact miss j hj hj'

/-- Every outside prime q gives a distinct forced large jump, with
an extra prime factor from m in the displacement. No limiting argument. -/
theorem extension_gap {m : ℕ} (hm : 0 < m) (sf : Squarefree m)
    (miss : ∀ j, 0 < j → t j ≠ m) {q : ℕ} (hq : q.Prime) (out : ¬ q ∣ m) :
    ∃ i : ℕ, 3 ≤ i ∧ t i = m*q ∧ q * m.minFac ≤ Nat.dist (t (i-1)) (t i) ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ q*p ∣ Nat.dist (t (i-1)) (t i) := by
  have hmn : m ≠ 1 := fun e => miss 1 (by decide) (one.trans e.symm)
  have pos := Nat.mul_pos hm hq.pos
  have hit : ∃ i, 0 < i ∧ t i = m*q := by
    by_contra! hu
    have eq := same_support hm pos miss hu
    apply out
    rw [← member hm.ne' hq, eq, member pos.ne' hq]
    exact dvd_mul_left _ _
  obtain ⟨i,hi,he⟩ := hit
  have hi3 : 3 ≤ i := by
    have hl := Nat.mul_le_mul (show 2 ≤ m by omega) hq.two_le
    by_contra! h
    interval_cases i <;> simp [one,two] at he <;> omega
  obtain ⟨p,hp,hpm,hpx⟩ := extension_shared hm sf miss hq out hi3 he
  have hn : q ≠ p := fun e => out (e.symm ▸ hpm)
  have d₁ := Nat.Prime.dvd_mul_of_dvd_ne hn hq hp (extension_left hm miss hq hi3 he) hpx
  have d₂ : q*p ∣ t i := by rw [he,mul_comm m]; exact Nat.mul_dvd_mul_left _ hpm
  have dd : q*p ∣ Nat.dist (t (i-1)) (t i) := by
    rcases le_total (t (i-1)) (t i) with h|h
    · rw [Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub d₂ d₁
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub d₁ d₂
  have ht := (greedy hi3).1 (i-1) (by omega) (by omega)
  exact ⟨i,hi3,he,(Nat.mul_le_mul_left q (Nat.minFac_le_of_dvd hp.two_le hpm)).trans
    (Nat.le_of_dvd (Nat.dist_pos_of_ne ht) dd),p,hp,hpm,dd⟩

/-- The sample size is unbounded independently of both frequency estimates.
Every positive power of 6 occurs, by parity coverage. -/
theorem grid_growth (K : ℕ) : ∃ N, ∀ L : ℕ, N ≤ L →
    K ≤ ((range L).filter fun i => 3 ≤ i ∧ rad (t i) = 6).card := by
  induction K with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨N,hN⟩ := ih
    let b := (range (N+1)).sup t + 1
    have hb : 0 < b := Nat.succ_pos _
    have hd : 2 ∣ 6^b := dvd_trans (by decide : 2 ∣ 6) (dvd_pow_self 6 hb.ne')
    obtain ⟨i,hi,he⟩ := even_hit (by positivity) hd
    have hbi : (range (N+1)).sup t < t i := by
      rw [he]
      exact lt_of_lt_of_le (show (range (N+1)).sup t < 2^b from
        lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) _)
    have hiN : N < i := by
      by_contra! hle
      exact hbi.not_ge (le_sup (f:=t) (mem_range.mpr (by omega)))
    have hi3 : 3 ≤ i := by
      have ht := Nat.le_self_pow hb.ne' 6
      by_contra! h
      interval_cases i <;> simp [one,two] at he <;> omega
    have hr : rad (t i) = 6 := by
      rw [he,rad,Nat.primeFactors_pow _ hb.ne']
      exact Nat.prod_primeFactors_of_squarefree (by decide +kernel)
    refine ⟨i+1,fun L hl => Nat.succ_le_of_lt (lt_of_le_of_lt (hN i hiN.le) (card_lt_card ?_))⟩
    refine (ssubset_iff_of_subset (filter_subset_filter _ (range_mono (by omega)))).mpr ?_
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hl,hi3,hr⟩,fun h =>
      (Nat.lt_irrefl i) (mem_range.mp (mem_filter.mp h).1)⟩

/-- Exact rank, starting at zero, among odd numbers in the same class
with respect to divisibility by three. -/
lemma rank_step {x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (same : 3 ∣ x ↔ 3 ∣ y) (lt : x < y) :
    (if 3 ∣ y then x / 6 else x / 3) < (if 3 ∣ y then y / 6 else y / 3) := by
  by_cases h : 3 ∣ y
  · simp only [if_pos h]
    have := same.mpr h
    omega
  · simp only [if_neg h]
    have : ¬ 3 ∣ x := mt same.mp h
    omega

/-- If the current value has radical 6 and the predecessor is even, the
next term is the least unused odd number from one of two fixed classes. -/
lemma next_class {i : ℕ} (hi : 3 ≤ i) (h6 : rad (t i) = 6) (he : 2 ∣ t (i-1)) :
    (¬ 2 ∣ t (i+1)) ∧ (3 ∣ t (i+1) ↔ ¬ 3 ∣ t (i-1)) ∧
    ∀ m, 0 < m → ¬ 2 ∣ m → (3 ∣ m ↔ ¬ 3 ∣ t (i-1)) → m ≤ t (i+1) →
      ∃ j, 0 < j ∧ j ≤ i+1 ∧ t j = m := by
  have step := greedy (show 3 ≤ i+1 by omega)
  rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel] at step
  have pos := positive (show 0 < i by omega)
  have h (p : ℕ) (hp : p.Prime) : p ∣ t i ↔ p ∣ 6 := by rw [← div_rad pos hp,h6]
  refine ⟨fun hd => (step.2.1 _ Nat.prime_two ((h _ Nat.prime_two).mpr (by decide))).mp hd he,
    step.2.1 _ Nat.prime_three ((h _ Nat.prime_three).mpr (by decide)),?_⟩
  intro m hm ho hc hle
  apply step.2.2 m hm _ hle
  intro p hp hd
  have hd' : p ∣ 2 * 3 := (h _ hp).mp hd
  rcases hp.dvd_mul.mp hd' with h2|h3
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    simp [ho,he]
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    subst p
    exact hc

/-- If m is still absent at L, every eligible successor sampled up to L
has a distinct rank strictly below the rank of m in its own class. -/
theorem class_budget {m L : ℕ} (hm : 0 < m) (ho : ¬ 2 ∣ m)
    (miss : ∀ j, 0 < j → j ≤ L → t j ≠ m) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < L ∧ 3 ≤ i ∧ rad (t i) = 6 ∧ 2 ∣ t (i-1) ∧
      (3 ∣ m ↔ ¬ 3 ∣ t (i-1))) : S.card ≤ (if 3 ∣ m then m / 6 else m / 3) := by
  let f := fun x : ℕ => if 3 ∣ m then x / 6 else x / 3
  have aux (i) (h : i ∈ S) : ¬ 2 ∣ t (i+1) ∧ (3 ∣ t (i+1) ↔ 3 ∣ m) ∧ t (i+1) < m := by
    obtain ⟨hlt,hi,hr,hp,hc⟩ := hs i h
    obtain ⟨h1,h2,h3⟩ := next_class hi hr hp
    refine ⟨h1,h2.trans hc.symm,?_⟩
    by_contra! hge
    obtain ⟨j,hj,hj',he⟩ := h3 m hm ho hc hge
    exact miss j hj (by omega) he
  have strict (i j) (hi : i ∈ S) (hj : j ∈ S) (lt : t (i+1) < t (j+1)) :
      f (t (i+1)) < f (t (j+1)) := by
    obtain ⟨hi',ci,_⟩ := aux i hi
    obtain ⟨hj',cj,_⟩ := aux j hj
    have h := rank_step hi' hj' (ci.trans cj.symm) lt
    simpa only [f,cj] using h
  change S.card ≤ f m
  rw [← card_range (f m)]
  apply card_le_card_of_injOn (fun i => f (t (i+1)))
  · intro i hi
    obtain ⟨ho',hc,hlt⟩ := aux i hi
    exact mem_range.mpr (rank_step ho' ho hc hlt)
  · intro i hi j hj eq
    change f (t (i+1)) = f (t (j+1)) at eq
    rcases lt_trichotomy (t (i+1)) (t (j+1)) with h|h|h
    · exact ((strict i j hi hj h).ne eq).elim
    · exact Nat.succ.inj (inj (Nat.succ_pos i) (Nat.succ_pos j) h)
    · exact ((strict j i hj hi h).ne eq.symm).elim

/-- A finite test using only two separate marginal counts. It does not
need to record their intersection. The smaller of the two counts for 3
pays for all odd predecessors, then each unit left covers another rank
in *both* lists of odd numbers. -/
theorem prefix_test (L m : ℕ) (hm : 0 < m) (ho : ¬ 2 ∣ m)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < L ∧ 3 ≤ i ∧ rad (t i) = 6)
    (hc : (S.filter fun i => ¬ 2 ∣ t (i-1)).card + (if 3 ∣ m then m / 6 else m / 3) <
      min (S.filter fun i => 3 ∣ t (i-1)).card (S.filter fun i => ¬ 3 ∣ t (i-1)).card) :
    ∃ j, 0 < j ∧ j ≤ L ∧ t j = m := by
  by_contra! miss
  let X := S.filter fun i => ¬ 2 ∣ t (i-1)
  let Y := S.filter fun i => (3 ∣ m ↔ ¬ 3 ∣ t (i-1))
  let Z := Y.filter fun i => 2 ∣ t (i-1)
  have small := class_budget hm ho miss Z (by
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨hmem,hc'⟩ := mem_filter.mp hi'
    obtain ⟨hlt,hi3,hr⟩ := hs i hmem
    exact ⟨hlt,hi3,hr,he,hc'⟩)
  have sub : Y ⊆ X ∪ Z := by
    intro i hi
    by_cases e : 2 ∣ t (i-1)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,e⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,e⟩)
  have upper := (card_le_card sub).trans ((card_union_le X Z).trans
    (Nat.add_le_add_left small X.card))
  have lower : X.card + (if 3 ∣ m then m / 6 else m / 3) < Y.card := by
    by_cases h : 3 ∣ m
    · simpa only [Y,X,h,true_iff] using (lt_min_iff.mp hc).2
    · simpa only [Y,X,h,false_iff,not_not] using (lt_min_iff.mp hc).1
  exact lower.not_ge upper

/-- The thresholds leave at least one unit of excess per 24 observations.
In particular all positive odd numbers below one eighth of the sample
size occur by L, with twice this range for odd multiples of three. -/
theorem finite_coverage (L : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < L ∧ 3 ≤ i ∧ rad (t i) = 6)
    (h2 : 8 * (S.filter fun i => ¬ 2 ∣ t (i-1)).card ≤ S.card)
    (h3 : S.card ≤ 6 * min (S.filter fun i => 3 ∣ t (i-1)).card
      (S.filter fun i => ¬ 3 ∣ t (i-1)).card)
    (m : ℕ) (hm : 0 < m) (ho : ¬ 2 ∣ m)
    (size : 8*m < S.card ∨ (3 ∣ m ∧ 4*m < S.card)) :
    ∃ j, 0 < j ∧ j ≤ L ∧ t j = m := by
  apply prefix_test L m hm ho S hs
  split <;> omega

/-- On arbitrarily long prefixes at most an eighth of the radical-six
terms have an odd predecessor. -/
def H1 : Prop := ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
  let S := (Finset.range L).filter fun i => 3 ≤ i ∧ OMA.S_oeis_a372514.rad (OMA.S_oeis_a372514.t i) = 6
  8 * (S.filter fun i => ¬ 2 ∣ OMA.S_oeis_a372514.t (i-1)).card ≤ S.card

/-- In all sufficiently long prefixes neither residue class for divisibility
of the predecessor by three has less than a sixth of the sample. -/
def H2 : Prop := ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
  let S := (Finset.range L).filter fun i => 3 ≤ i ∧ OMA.S_oeis_a372514.rad (OMA.S_oeis_a372514.t i) = 6
  S.card ≤ 6 * min (S.filter fun i => 3 ∣ OMA.S_oeis_a372514.t (i-1)).card
    (S.filter fun i => ¬ 3 ∣ OMA.S_oeis_a372514.t (i-1)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372514.main := by
  intro h1 h2 m hm _
  by_cases he : 2 ∣ m
  · exact even_hit hm he
  obtain ⟨N,hN⟩ := h2
  obtain ⟨M,hM⟩ := grid_growth (8*m+1)
  obtain ⟨L,hL,hb⟩ := h1 (max M N)
  let S := (range L).filter fun i => 3 ≤ i ∧ rad (t i) = 6
  have hs (i) (h : i ∈ S) : i < L ∧ 3 ≤ i ∧ rad (t i) = 6 :=
    ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨j,hj,_,eq⟩ := finite_coverage L S hs hb (hN L (by omega)) m hm he
    (.inl (hM L (by omega)))
  exact ⟨j,hj,eq⟩

end OMA.R_oeis_a372514_R1
