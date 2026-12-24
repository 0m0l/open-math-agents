import OMAReductions.R_oeis_a365573_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A365573. A second-moment upper sieve averaged over the offset.

/-
We majorize the number of pairs n,n+h by the square of a weighted
sum of products of centered local tests. For fixed h, two distinct
products are orthogonal over a full period. For the diagonal, we
average over 1 <= h <= L before estimating the Euler product.

The sum of all weights T is at least log(y+1)^2. A logarithmic
first moment shows that the terms of modulus at most y^8 still
carry half the mass. This permits a crude remainder bound for
incomplete periods. The final choice is y = floor(x^(1/40)).
No conjecture on prime tuples or on the distribution of gaps is used.
-/
namespace ShortPrimeWindows
open Finset Filter
open scoped Topology Classical
noncomputable section

def D (s : Finset ℕ) := ∏ p ∈ s, p
def Good (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

lemma good_sub {s t : Finset ℕ} (h : Good s) (l : t ⊆ s) : Good t :=
  fun p hp => h p (l hp)

lemma Dpos {s : Finset ℕ} (h : Good s) : 0 < D s :=
  prod_pos fun p hp => (h p hp).pos

lemma divides {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) : p ∣ D s :=
  dvd_prod_of_mem (fun q => q) hp

lemma outside {s : Finset ℕ} (h : Good s) {p : ℕ} (a : p.Prime) (b : p ∉ s) :
    Nat.Coprime p (D s) := by
  apply Nat.Coprime.prod_right
  intro q hq
  apply a.coprime_iff_not_dvd.mpr
  intro hd
  rcases (Nat.dvd_prime (h q hq)).mp hd with e|e
  · exact a.ne_one e
  · exact b (e.symm ▸ hq)

lemma Ddvd {s : Finset ℕ} (h : Good s) {m : ℕ} (a : ∀ p ∈ s, p ∣ m) :
    D s ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert p s hp ih =>
    have g : Good s := good_sub h (subset_insert _ _)
    rw [D,prod_insert hp]
    exact (outside g (h p (mem_insert_self _ _)) hp).mul_dvd_of_dvd_of_dvd
      (a p (mem_insert_self _ _)) (ih g fun q hq => a q (mem_insert_of_mem hq))

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def G (p h n : ℕ) : ℝ := 1 - (p:ℝ)/2 * (hit p n + hit p (n+h))
def V (p h : ℕ) : ℝ := (p:ℝ)/2 * (1 + hit p h)

lemma hit_pos (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> norm_num
lemma Vpos (p h : ℕ) : 0 ≤ V p h := by unfold V; have := hit_pos p h; positivity

lemma hit_count {p d : ℕ} (hp : Nat.Prime p) (cop : Nat.Coprime p d) (a : ℕ) :
    ∑ j ∈ range p, hit p (a+d*j) = 1 := by
  let f (j : ℕ) := (a+d*j)%p
  have inj : Set.InjOn f ↑(range p) := by
    intro i hi j hj h
    have e : a+d*i ≡ a+d*j [MOD p] := h
    have e' : d*i ≡ d*j [MOD p] := Nat.ModEq.add_left_cancel' a e
    exact (Nat.ModEq.cancel_left_of_coprime cop e').eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have eq : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
    · rw [card_image_of_injOn inj]
  calc
    _ = ∑ j ∈ range p, if f j = 0 then (1:ℝ) else 0 := by
      simp only [hit,f,Nat.dvd_iff_mod_eq_zero]
    _ = ∑ i ∈ (range p).image f, if i = 0 then (1:ℝ) else 0 :=
      (sum_image (f:=fun i => if i=0 then (1:ℝ) else 0) inj).symm
    _ = 1 := by simp [eq,hp.pos]

lemma G_mean {p d : ℕ} (hp : Nat.Prime p) (cop : Nat.Coprime p d) (a h : ℕ) :
    ∑ j ∈ range p, G p h (a+d*j) = 0 := by
  simp only [G,show ∀ j, a+d*j+h=a+h+d*j from fun j => by omega,
    sum_sub_distrib,← mul_sum,sum_add_distrib,hit_count hp cop]
  simp
  ring

lemma G_sq (p h n : ℕ) :
    G p h n ^ 2 = 1 - (p:ℝ) * (hit p n + hit p (n+h)) +
      ((p:ℝ)/2)^2 * (hit p n + hit p (n+h) + 2 * hit p h * hit p n) := by
  unfold G hit
  by_cases e : p ∣ n
  · simp only [Nat.dvd_add_right e,e,ite_true]
    split <;> ring
  · simp only [e,ite_false]
    split <;> ring

lemma G_second {p d : ℕ} (hp : Nat.Prime p) (cop : Nat.Coprime p d) (a h : ℕ) :
    (∑ j ∈ range p, G p h (a+d*j) ^ 2) ≤ p * V p h := by
  simp only [G_sq,show ∀ j, a+d*j+h=a+h+d*j from fun j => by omega,
    sum_sub_distrib,sum_add_distrib,← mul_sum,hit_count hp cop,V]
  rw [sum_const,card_range,nsmul_eq_mul]
  nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]

lemma G_abs {p : ℕ} (hp : Nat.Prime p) (h n : ℕ) : |G p h n| ≤ p := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold G hit
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

def F (s : Finset ℕ) (h n : ℕ) := ∏ p ∈ s, G p h n
def diag (s : Finset ℕ) (h : ℕ) := ∏ p ∈ s, V p h

lemma F_per {s : Finset ℕ} {d : ℕ} (b : ∀ p ∈ s, p ∣ d) (h a j : ℕ) :
    F s h (a+d*j) = F s h a := by
  apply prod_congr rfl
  intro p hp
  have u := dvd_mul_of_dvd_left (b p hp) j
  simp only [G,hit,show a+d*j+h=a+h+d*j by omega,Nat.dvd_add_left u]

lemma F_abs {s : Finset ℕ} (b : Good s) (h a : ℕ) : |F s h a| ≤ (D s:ℝ) := by
  rw [F,abs_prod,D,Nat.cast_prod]
  exact prod_le_prod (fun i _ => abs_nonneg _) (fun p hp => G_abs (b p hp) h a)

lemma cut (f : ℕ → ℝ) (d k : ℕ) :
    (∑ i ∈ range (k*d), f i) = ∑ a ∈ range d, ∑ j ∈ range k, f (a+d*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp_rw [sum_range_succ _ k]
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.mul_comm k, Nat.add_comm]

lemma orthogonal {s t : Finset ℕ} (g : Good (s ∪ t)) (b : ¬ s ⊆ t) (h : ℕ) :
    (∑ n ∈ range (D (s ∪ t)), F s h n * F t h n) = 0 := by
  obtain ⟨p,hp,hq⟩ := not_subset.mp b
  let v := (s ∪ t).erase p
  have gv : Good v := good_sub g (erase_subset _ _)
  have pp := g p (mem_union_left _ hp)
  have dd : D (s ∪ t) = p*D v := by
    exact (mul_prod_erase _ (fun i => i) (mem_union_left t hp)).symm
  have e (n : ℕ) : F s h n = G p h n * F (s.erase p) h n :=
    (mul_prod_erase _ _ hp).symm
  have l (i : ℕ) (hi : i ∈ s.erase p) : i ∣ D v :=
    divides (mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_union_left _ (mem_erase.mp hi).2⟩)
  have r (i : ℕ) (hi : i ∈ t) : i ∣ D v :=
    divides (mem_erase.mpr ⟨by rintro rfl;exact hq hi,mem_union_right _ hi⟩)
  rw [dd,cut]
  apply sum_eq_zero
  intro a _
  simp only [e,F_per l,F_per r,← sum_mul,G_mean pp (outside gv pp (notMem_erase _ _)),zero_mul]

lemma diagonal {s : Finset ℕ} (g : Good s) (h : ℕ) :
    (∑ n ∈ range (D s), F s h n * F s h n) ≤ D s * diag s h := by
  induction s using Finset.induction_on with
  | empty => simp [D,F,diag]
  | @insert p s hp ih =>
    have gs : Good s := good_sub g (subset_insert _ _)
    have pp := g p (mem_insert_self _ _)
    have dd : D (insert p s) = p*D s := prod_insert hp
    have ff (n : ℕ) : F (insert p s) h n = G p h n * F s h n := prod_insert hp
    have vv : diag (insert p s) h = V p h * diag s h := prod_insert hp
    rw [dd,vv,cut,Nat.cast_mul]
    calc
      _ ≤ ∑ a ∈ range (D s), p*V p h*(F s h a*F s h a) := by
        refine sum_le_sum fun a _ => ?_
        simp only [ff,F_per (s:=s) (d:=D s) (fun _ hx => divides hx)]
        simp_rw [show ∀ x y : ℝ, x*y*(x*y)=x^2*(y*y) from fun x y => by ring]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (G_second pp (outside gs pp hp) a h) (mul_self_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        have v := Vpos p h
        linarith only [mul_le_mul_of_nonneg_left (ih gs) (show 0 ≤ (p:ℝ)*V p h by positivity)]


lemma periodic_est (f : ℕ → ℝ) (d : ℕ) (hd : 0 < d)
    (per : ∀ a j, f (a+d*j) = f a) (A M : ℝ) (a0 : 0 ≤ A) (m0 : 0 ≤ M)
    (b : ∀ n, f n ≤ M) (avg : (∑ n ∈ range d, f n) ≤ d*A) (x : ℕ) :
    (∑ n ∈ range x, f n) ≤ x*A+d*M := by
  let q := x/d
  let r := x%d
  have e : x = q*d+r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x d).symm
  have le : ((q:ℝ)*d) ≤ x := by exact_mod_cast Nat.div_mul_le_self x d
  have lr : (r:ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt x hd).le
  conv_lhs => rw [e,sum_range_add,cut]
  simp only [per,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg q)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le a0
  · calc
      _ ≤ ∑ _i ∈ range r, M := sum_le_sum fun _ _ => b _
      _ ≤ _ := by rw [sum_const,card_range,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right lr m0

lemma D_union (s t : Finset ℕ) (g : Good (s ∪ t)) :
    D (s ∪ t) ≤ D s * D t := by
  have a : 0 < D (s ∩ t) := Dpos (good_sub g (by intro i hi; exact mem_union_left _ (mem_inter.mp hi).1))
  have e : D (s ∪ t) * D (s ∩ t) = D s * D t := prod_union_inter
  rw [← e]
  exact Nat.le_mul_of_pos_right _ a

lemma cross (s t : Finset ℕ) (g : Good (s ∪ t)) (h x R : ℕ) (l : D s ≤ R) (r : D t ≤ R) :
    (∑ n ∈ range x, F s h n * F t h n) ≤
      (if s = t then (x:ℝ)*diag s h else 0) + (R:ℝ)^4 := by
  have gs := good_sub g (subset_union_left : s ⊆ s ∪ t)
  have gt := good_sub g (subset_union_right : t ⊆ s ∪ t)
  have v : 0 ≤ diag s h := prod_nonneg fun _ _ => Vpos _ _
  let A := if s=t then diag s h else 0
  have a : (∑ n ∈ range (D (s ∪ t)), F s h n * F t h n) ≤ D (s ∪ t)*A := by
    by_cases z : s=t
    · subst t
      simpa [A] using diagonal gs h
    unfold A
    rw [if_neg z,mul_zero]
    by_cases e : s ⊆ t
    · rw [union_comm]
      simp_rw [mul_comm (F s h _)]
      exact le_of_eq (orthogonal (by rwa [union_comm]) (fun u => z (Subset.antisymm e u)) h)
    exact le_of_eq (orthogonal g e h)
  have d : D (s ∪ t) ≤ R*R := (D_union s t g).trans (Nat.mul_le_mul l r)
  have b (n : ℕ) : F s h n * F t h n ≤ (R:ℝ)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,sq]
    exact mul_le_mul ((F_abs gs h n).trans (by exact_mod_cast l))
      ((F_abs gt h n).trans (by exact_mod_cast r)) (abs_nonneg _) (by positivity)
  have per (n j : ℕ) :
      F s h (n+D (s ∪ t)*j) * F t h (n+D (s ∪ t)*j) = F s h n * F t h n := by
    rw [F_per (s:=s) (d:=D (s ∪ t)) (fun i hi => divides (mem_union_left t hi)),
        F_per (s:=t) (d:=D (s ∪ t)) (fun i hi => divides (mem_union_right s hi))]
  apply (periodic_est (fun n => F s h n*F t h n) _ (Dpos g) per A _ (by unfold A; split <;> simp [v])
    (by positivity) b a x).trans
  apply add_le_add
  · unfold A; split <;> simp
  · rw [show (R:ℝ)^4 = (R:ℝ)^2*R^2 by ring]
    exact mul_le_mul_of_nonneg_right (by rw [sq];exact_mod_cast d) (by positivity)


def w (p : ℕ) := (2*(p:ℝ)-1) / ((p:ℝ)-1)^2
def weight (s : Finset ℕ) := ∏ p ∈ s, w p
def T (s : Finset ℕ) := ∏ p ∈ s, (1+w p)
def family (s : Finset ℕ) (R : ℕ) := s.powerset.filter (fun t => D t ≤ R)
def M (s : Finset ℕ) (R : ℕ) := ∑ t ∈ family s R, weight t

lemma w_pos {p : ℕ} (h : p.Prime) : 0 < w p := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  unfold w
  exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

lemma w_eq {p : ℕ} (h : p.Prime) : 1+w p = ((p:ℝ)/(p-1:ℝ))^2 := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have b : (0:ℝ) < p-1 := by linarith
  unfold w
  field_simp
  ring

lemma weight_pos {s : Finset ℕ} (g : Good s) : 0 < weight s :=
  prod_pos fun p hp => w_pos (g p hp)
lemma Tpos {s : Finset ℕ} (g : Good s) : 0 < T s :=
  prod_pos fun p hp => by have := w_pos (g p hp); positivity
lemma T_eq (s : Finset ℕ) : T s = ∑ t ∈ s.powerset, weight t := prod_one_add s
lemma sub {s t : Finset ℕ} {R : ℕ} (ht : t ∈ family s R) : t ⊆ s :=
  mem_powerset.mp (mem_filter.mp ht).1

lemma M_le {s : Finset ℕ} (g : Good s) (R : ℕ) : M s R ≤ T s := by
  rw [T_eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ ht _ =>
    (weight_pos (good_sub g (mem_powerset.mp ht))).le)

lemma moment {s : Finset ℕ} (g : Good s) :
    (∑ t ∈ s.powerset, weight t * Real.log (D t)) =
      T s * ∑ p ∈ s, w p / (1+w p) * Real.log p := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert p s hp ih =>
    have gs := good_sub g (subset_insert p s)
    have pp := g p (mem_insert_self _ _)
    have wp := w_pos pp
    have e (t : Finset ℕ) (ht : t ∈ s.powerset) :
        weight (insert p t) * Real.log (D (insert p t)) =
        w p * Real.log p * weight t + w p * (weight t * Real.log (D t)) := by
      have b : p ∉ t := fun h => hp ((mem_powerset.mp ht) h)
      have pos := Dpos (good_sub gs (mem_powerset.mp ht))
      have a : (0:ℝ) < p := by exact_mod_cast pp.pos
      have d : (0:ℝ) < D t := by positivity
      rw [show weight (insert p t) = w p * weight t from prod_insert b,
        show D (insert p t) = p * D t from prod_insert b,Nat.cast_mul,Real.log_mul a.ne' d.ne']
      ring
    rw [sum_powerset_insert hp,sum_congr rfl e,sum_add_distrib,← mul_sum,← mul_sum,
      ← T_eq,ih gs,show T (insert p s) = (1+w p)*T s from prod_insert hp,sum_insert hp]
    field_simp
    ring

def primes (y : ℕ) := Nat.primesLE y
lemma good_primes (y : ℕ) : Good (primes y) := fun _ hp => (Nat.mem_primesLE.mp hp).2

lemma w_fraction {p : ℕ} (pp : p.Prime) : w p / (1+w p) ≤ 2 / (p:ℝ) := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
  have b : (0:ℝ) < p-1 := by linarith
  have c : (0:ℝ) < p := by linarith
  rw [w_eq pp]
  unfold w
  field_simp
  linarith


lemma multiples (d y : ℕ) (hd : 0 < d) :
    ((Icc 1 y).filter fun n => d ∣ n) = (Icc 1 (y/d)).image (fun i => d*i) := by
  ext n
  rw [mem_filter,mem_image,mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,v⟩
    obtain ⟨j,rfl⟩ := v
    refine ⟨j,mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩
    by_contra! h
    rw [show j=0 by omega,Nat.mul_zero] at a
    omega
  · rintro ⟨j,z,rfl⟩
    obtain ⟨a,b⟩ := mem_Icc.mp z
    exact ⟨⟨Nat.mul_pos hd a,by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le hd).mp b⟩,
      dvd_mul_right _ _⟩

lemma hit_sum (p y : ℕ) (hp : 0 < p) :
    (∑ i ∈ Icc 1 y, hit p i) = ((y/p : ℕ):ℝ) := by
  have a : Set.InjOn (fun i => p*i) ↑(Icc 1 (y/p)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  simp only [hit,← sum_filter,multiples p y hp,sum_const,card_image_of_injOn a,Nat.card_Icc]
  simp

def clean (s : Finset ℕ) (y : ℕ) := (Icc 1 y).filter (fun n => ∀ p ∈ s, ¬p ∣ n)
def H (s : Finset ℕ) (y : ℕ) := ∑ n ∈ clean s y, (n:ℝ)⁻¹

lemma remove (s : Finset ℕ) (y p : ℕ) (pp : p.Prime) :
    H s y ≤ (p:ℝ)/(p-1:ℝ) * H (insert p s) y := by
  let v := (clean s y).filter (fun n => p ∣ n)
  let f (i : ℕ) := p*i
  have inc : v ⊆ (clean s y).image f := by
    intro i hi
    obtain ⟨ui,di⟩ := mem_filter.mp hi
    obtain ⟨m,rfl⟩ := di
    obtain ⟨a,b⟩ := mem_filter.mp ui
    obtain ⟨c,e⟩ := mem_Icc.mp a
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
    · by_contra! h
      rw [show m=0 by omega,Nat.mul_zero] at c
      omega
    · exact (Nat.le_mul_of_pos_left _ pp.pos).trans e
    · exact fun q hq d => b q hq (dvd_mul_of_dvd_right d _)
  have inj : Set.InjOn f ↑(clean s y) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h
  have m : (∑ i ∈ v, (i:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * H s y := by
    apply (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)).trans
    rw [sum_image inj,H,mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by simp [f,mul_comm])
  have z : (∑ i ∈ v, (i:ℝ)⁻¹) + H (insert p s) y = H s y := by
    have e : clean (insert p s) y = (clean s y).filter (fun i => ¬p ∣ i) := by
      ext
      simp [clean,and_assoc,and_left_comm,and_comm]
    rw [H,e,H]
    exact sum_filter_add_sum_filter_not ..
  have l : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  have g : (0:ℝ) < p := by linarith
  have u : (0:ℝ) < p-1 := by linarith
  field_simp at m ⊢
  simp only [one_div] at m
  nlinarith [congrArg (fun x : ℝ => x*p) z]

lemma H_le {s : Finset ℕ} (g : Good s) (y : ℕ) :
    H ∅ y ≤ (∏ p ∈ s, (p:ℝ)/(p-1:ℝ)) * H s y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have gs := good_sub g (subset_insert p s)
    apply (ih gs).trans
    rw [prod_insert hp,mul_comm ((p:ℝ)/(p-1:ℝ)),mul_assoc]
    apply mul_le_mul_of_nonneg_left (remove s y p (g p (mem_insert_self _ _)))
    apply prod_nonneg
    intro q hq
    have b : (1:ℝ) < q := by exact_mod_cast (gs q hq).one_lt
    exact div_nonneg (by positivity) (by linarith)

lemma T_lower (y : ℕ) (hy : 1 ≤ y) : Real.log (y+1)^2 ≤ T (primes y) := by
  have e : clean (primes y) y = {1} := by
    ext n
    simp only [clean,mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      by_contra z
      obtain ⟨p,pp,d⟩ := Nat.exists_prime_and_dvd z
      exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd a d).trans b,pp⟩) d
    · rintro rfl
      exact ⟨⟨le_rfl,hy⟩, fun p hp => (good_primes y p hp).not_dvd_one⟩
  have a : H (primes y) y = 1 := by simp [H,e]
  have b : Real.log (y+1) ≤ H ∅ y := by
    simpa [H,clean,harmonic_eq_sum_Icc] using log_add_one_le_harmonic y
  have t := H_le (good_primes y) y
  rw [a,mul_one] at t
  apply (pow_le_pow_left₀ (Real.log_nonneg (by simp)) (b.trans t) 2).trans
  rw [← prod_pow,T]
  exact le_of_eq (prod_congr rfl fun p hp => (w_eq (good_primes y p hp)).symm)


lemma log_mass (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ primes y, Real.log p / p) ≤ 2*Real.log y := by
  have py : (0:ℝ) < y := by exact_mod_cast hy
  have b (n : ℕ) (hn : n ∈ Icc 1 y) : (∑ p ∈ primes y, Real.log p * hit p n) ≤ Real.log y := by
    have m := mem_Icc.mp hn
    have d : ((primes y).filter (fun p => p ∣ n)) ⊆ n.divisors :=
      fun i h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
    apply le_trans _ (Real.log_le_log (by exact_mod_cast m.1 : (0:ℝ) < n)
      (by exact_mod_cast m.2 : (n:ℝ) ≤ y))
    simp only [hit,mul_ite,mul_one,mul_zero,← sum_filter]
    rw [← ArithmeticFunction.vonMangoldt_sum (n:=n)]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg d
      (f:=fun i => ArithmeticFunction.vonMangoldt i)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    exact sum_le_sum fun p hp =>
      (ArithmeticFunction.vonMangoldt_apply_prime (good_primes y p (mem_filter.mp hp).1)).ge
  have a := sum_le_sum b
  rw [sum_comm,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at a
  apply le_of_mul_le_mul_left _ py
  rw [mul_sum]
  apply le_trans _ (show 2*(∑ p ∈ primes y, ∑ n ∈ Icc 1 y, Real.log p * hit p n) ≤
    (y:ℝ)*(2*Real.log y) by linarith only [a])
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨l,pp⟩ := Nat.mem_primesLE.mp hp
  rw [← mul_sum,hit_sum p y pp.pos]
  have c : (1:ℝ) ≤ (↑(y/p:ℕ):ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa using l : 1*p ≤ y)
  have d : (y:ℝ) < p*(((y/p:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ y pp.pos
  have v : (0:ℝ) < p := by exact_mod_cast pp.pos
  have e : (y:ℝ) ≤ 2*(↑(y/p:ℕ):ℝ)*p := by nlinarith
  have f := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.one_le)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right e f]

lemma truncate (y : ℕ) (hy : 2 ≤ y) : T (primes y) / 2 ≤ M (primes y) (y^8) := by
  let s := primes y
  have g := good_primes y
  have p : (1:ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have a := Real.log_pos p
  have b : (∑ q ∈ s, w q / (1+w q) * Real.log q) ≤ 4*Real.log y := by
    calc
      _ ≤ ∑ q ∈ s, 2*(Real.log q / q) := by
        refine sum_le_sum fun q hq => ?_
        have pp := g q hq
        have l := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast pp.one_le)
        exact (mul_le_mul_of_nonneg_right (w_fraction pp) l).trans (le_of_eq (by ring))
      _ ≤ _ := by rw [← mul_sum];unfold s;linarith [log_mass y (by omega)]
  let bad := s.powerset.filter (fun t => ¬ D t ≤ y^8)
  have l : (∑ t ∈ bad, weight t) * (8 * Real.log y) ≤ T s * (4 * Real.log y) := by
    rw [sum_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left b (Tpos g).le)
    rw [← moment g]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun t => weight t * Real.log (D t)) (show bad ⊆ s.powerset from filter_subset _ _) (by
      intro t ht _
      have gt := good_sub g (mem_powerset.mp ht)
      exact mul_nonneg (weight_pos gt).le
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ D t from Dpos gt)))))
    refine sum_le_sum fun t ht => ?_
    have e := mem_filter.mp ht
    have d : (y:ℝ)^8 ≤ D t := by exact_mod_cast (Nat.le_of_not_ge e.2)
    have u := Real.log_le_log (by positivity) d
    rw [Real.log_pow] at u
    norm_num at u
    exact mul_le_mul_of_nonneg_left u (weight_pos (good_sub g (mem_powerset.mp e.1))).le
  have split : M s (y^8) + (∑ t ∈ bad, weight t) = T s := by
    rw [T_eq];exact sum_filter_add_sum_filter_not ..
  have z : 2 * (∑ t ∈ bad, weight t) ≤ T s := by
    apply le_of_mul_le_mul_right _ a
    linarith only [l]
  change T s / 2 ≤ M s (y^8)
  linarith only [split,z]


def amp (s : Finset ℕ) (R h n : ℕ) := ∑ t ∈ family s R, weight t * F t h n
def B (s : Finset ℕ) (h : ℕ) := ∏ p ∈ s, (1+(w p)^2*V p h)

lemma B_eq (s : Finset ℕ) (h : ℕ) :
    B s h = ∑ t ∈ s.powerset, (weight t)^2 * diag t h := by
  unfold B weight diag
  rw [prod_one_add]
  exact sum_congr rfl fun t _ => by rw [prod_mul_distrib,prod_pow]

lemma energy {s : Finset ℕ} (g : Good s) (R h x : ℕ) :
    (∑ n ∈ range x, (amp s R h n)^2) ≤ (x:ℝ)*B s h + (R:ℝ)^4*(T s)^2 := by
  let a := family s R
  have pos (t) (ht : t ∈ a) := weight_pos (good_sub g (sub ht))
  have e : (∑ n ∈ range x, (amp s R h n)^2) =
      ∑ t ∈ a, ∑ u ∈ a, weight t * weight u *
        ∑ n ∈ range x, F t h n * F u h n := by
    simp only [amp,sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  rw [e]
  calc
    _ ≤ ∑ t ∈ a, ∑ u ∈ a, ((if t = u then (x:ℝ) * ((weight t)^2 * diag t h) else 0)
        + (R:ℝ)^4 * weight t * weight u) := by
      refine sum_le_sum fun t ht => sum_le_sum fun u hu => ?_
      have z := good_sub g (union_subset (sub ht) (sub hu))
      apply (mul_le_mul_of_nonneg_left
        (cross t u z h x R (mem_filter.mp ht).2 (mem_filter.mp hu).2)
        (mul_pos (pos t ht) (pos u hu)).le).trans
      split
      · subst u; exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
    _ = (x:ℝ) * (∑ t ∈ a, (weight t)^2 * diag t h) + (R:ℝ)^4*(M s R)^2 := by
      simp only [sum_add_distrib, sum_ite_eq, ← mul_sum]
      congr 1
      · rw [mul_sum]; exact sum_congr rfl fun t ht => by rw [if_pos ht]
      · rw [← sum_mul,← mul_sum,sq,mul_assoc];rfl
    _ ≤ _ := by
      have m : 0 ≤ M s R := sum_nonneg fun t ht => (pos t ht).le
      apply add_le_add _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m (M_le g R) 2) (by positivity))
      rw [B_eq]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun t _ _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => Vpos _ _)) (by positivity)


def b (p : ℕ) : ℝ := (w p)^2 * (p/2:ℝ)

lemma bpos (p : ℕ) : 0 ≤ b p := by unfold b; positivity

lemma small {p : ℕ} (pp : p.Prime) :
    b p / p + (1 + b p) ≤ (1+w p) * Real.exp (20 / (p:ℝ)^2) := by
  have m : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
  have l : (0:ℝ) < p := by linarith
  have u : (0:ℝ) < p - 1 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (20 / (p:ℝ)^2))
    (by have := w_pos pp; positivity))
  rw [w_eq pp]
  unfold b w
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-2)]

lemma joint {t : Finset ℕ} (g : Good t) (h : ℕ) :
    (∏ p ∈ t, hit p h) = hit (D t) h := by
  by_cases e : D t ∣ h
  · rw [show hit (D t) h = 1 by simp [hit,e]]
    exact prod_eq_one fun p hp => by simp [hit,dvd_trans (divides hp) e]
  rw [show hit (D t) h = 0 by simp [hit,e]]
  have a : ¬∀ p ∈ t, p ∣ h := fun z => e (Ddvd g z)
  push Not at a
  obtain ⟨p,hp,np⟩ := a
  exact prod_eq_zero hp (by simp [hit,np])

lemma average_product {s : Finset ℕ} (g : Good s) (L : ℕ) :
    (∑ h ∈ Icc 1 L, B s h) ≤ (L:ℝ) * ∏ p ∈ s, (b p / p + (1+b p)) := by
  have e (h : ℕ) : B s h = ∑ t ∈ s.powerset,
      (∏ p ∈ t, b p) * hit (D t) h * ∏ p ∈ s \ t, (1+b p) := by
    calc
      _ = ∏ p ∈ s, (b p * hit p h + (1+b p)) := by
        exact prod_congr rfl fun p _ => by unfold b V;ring
      _ = _ := by
        rw [prod_add]
        refine sum_congr rfl fun t ht => ?_
        rw [prod_mul_distrib,joint (good_sub g (mem_powerset.mp ht))]
  simp_rw [e]
  rw [sum_comm,prod_add,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have a := Dpos (good_sub g (mem_powerset.mp ht))
  rw [← sum_mul,← mul_sum,hit_sum _ _ a,prod_div_distrib,
    show (∏ p ∈ t, (p:ℝ)) = (D t:ℝ) by simp [D]]
  have q : (0:ℝ) < D t := by exact_mod_cast a
  have c : ((L/D t : ℕ):ℝ) ≤ L/(D t:ℝ) :=
    (le_div_iff₀ q).mpr (by exact_mod_cast Nat.div_mul_le_self L (D t))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c (prod_nonneg fun i _ => bpos i))
    (prod_nonneg fun i _ => add_nonneg zero_le_one (bpos i)))
  exact le_of_eq (by ring)

def K := Real.exp (20 * ∑' n : ℕ, 1 / (n:ℝ)^2)

lemma Kpos : 0 < K := Real.exp_pos _

lemma average {s : Finset ℕ} (g : Good s) (L : ℕ) :
    (∑ h ∈ Icc 1 L, B s h) ≤ (L:ℝ)*(T s*K) := by
  apply (average_product g L).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (prod_le_prod (fun p _ => by have := bpos p;positivity)
    (fun p hp => small (g p hp)))
  rw [prod_mul_distrib,← Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Tpos g).le
  apply Real.exp_le_exp.mpr
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s
    (fun n _ => by positivity)
  simpa only [mul_sum,← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ 20 by norm_num)


def pair (h n : ℕ) : ℝ := if n.Prime ∧ (n+h).Prime then 1 else 0
def pairs (x L : ℕ) : ℝ := ∑ h ∈ Icc 1 L, ∑ n ∈ range x, pair h n

lemma detect (y : ℕ) (hy : 2 ≤ y) (h n : ℕ) :
    (T (primes y)/2)^2 * pair h n ≤ (amp (primes y) (y^8) h n)^2 +
      (if n < y+1 then (T (primes y)/2)^2 else 0) := by
  by_cases e : n < y+1
  · rw [if_pos e]
    unfold pair
    split <;> nlinarith [sq_nonneg (amp (primes y) (y^8) h n),
      sq_nonneg (T (primes y)/2)]
  rw [if_neg e,add_zero]
  unfold pair
  split
  next pr =>
    have a : amp (primes y) (y^8) h n = M (primes y) (y^8) := by
      refine sum_congr rfl fun t ht => ?_
      have v : F t h n = 1 := by
        refine prod_eq_one fun p hp => ?_
        obtain ⟨u,pp⟩ := Nat.mem_primesLE.mp (sub ht hp)
        have r : ¬ p ∣ n := fun d => (Nat.dvd_prime pr.1 |>.mp d).elim pp.ne_one (by omega)
        have z : ¬ p ∣ n+h := fun d => (Nat.dvd_prime pr.2 |>.mp d).elim pp.ne_one (by omega)
        simp [G,hit,r,z]
      rw [v,mul_one]
    rw [a,mul_one]
    exact pow_le_pow_left₀ (by have := Tpos (good_primes y);positivity) (truncate y hy) 2
  next => rw [mul_zero];exact sq_nonneg _

lemma one_offset (y : ℕ) (hy : 2 ≤ y) (h x : ℕ) :
    (T (primes y)/2)^2 * (∑ n ∈ range x, pair h n) ≤
      (x:ℝ)*B (primes y) h + (((y:ℝ)^8)^4*(T (primes y))^2 +
        (y+1:ℝ)*(T (primes y)/2)^2) := by
  rw [mul_sum]
  apply (sum_le_sum (fun n _ => detect y hy h n)).trans
  rw [sum_add_distrib,← add_assoc,← sum_filter]
  apply add_le_add
  · have z := energy (good_primes y) (y^8) h x
    rw [show ((y^8:ℕ):ℝ) = (y:ℝ)^8 by norm_cast] at z
    exact z
  · have d : ((range x).filter (fun n => n < y+1)) ⊆ range (y+1) :=
      fun n hn => mem_range.mpr (mem_filter.mp hn).2
    apply (sum_le_sum_of_subset_of_nonneg d (fun n _ _ => sq_nonneg _)).trans
    simp

lemma sieve (y : ℕ) (hy : 2 ≤ y) (x L : ℕ) :
    pairs x L ≤ 4*(x:ℝ)*L*K / T (primes y) + L*(4*(y:ℝ)^32+(y+1:ℝ)) := by
  have u := Tpos (good_primes y)
  apply le_of_mul_le_mul_left _ (show 0 < (T (primes y)/2)^2 by positivity)
  rw [pairs,mul_sum]
  apply (sum_le_sum (fun h _ => one_offset y hy h x)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (average (good_primes y) L)
    (Nat.cast_nonneg x : (0:ℝ) ≤ x)) _).trans
  exact le_of_eq (by field_simp;ring)


def C := 12800 * K + 19200
lemma Cpos : 0 < C := by have := Kpos;unfold C;positivity

set_option maxHeartbeats 900000 in
lemma big_sieve_aux (x y : ℕ) (hx : 2^40 ≤ x) (ey : x < (y+1)^40) (fy : y^40 ≤ x) :
    pairs x ⌈Real.log (x:ℝ)⌉₊ * Real.log x ≤ C * x := by
  let L := ⌈Real.log (x:ℝ)⌉₊
  have hy : 2 ≤ y := by
    by_contra! z
    exact (not_le_of_gt ey) ((Nat.pow_le_pow_left (show y+1 ≤ 2 by omega) 40).trans hx)
  have u : (2:ℝ) ≤ y := by exact_mod_cast hy
  have v : (4:ℝ) ≤ x := by exact_mod_cast (show 4 ≤ x by omega)
  have vx : (0:ℝ) < x := by linarith
  have lp : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le vx).mpr (by linarith [Real.exp_one_lt_d9])
  have l : 0 < Real.log x := by linarith
  have hL : (L:ℝ) ≤ 2 * Real.log x := by
    have := Nat.ceil_lt_add_one l.le
    unfold L;linarith
  have b : Real.log x ≤ 40 * Real.log (y+1) := by
    have z := Real.log_le_log vx (by exact_mod_cast ey.le : (x:ℝ) ≤ (y+1:ℝ)^40)
    rw [Real.log_pow] at z
    norm_num at z
    exact z
  have d : (L:ℝ) * Real.log x ≤ 3200 * Real.log (y+1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hL l.le, pow_le_pow_left₀ l.le b 2]
  have d' : (L:ℝ) * Real.log x ≤ 3200 * (y:ℝ)^2 := by
    have z : Real.log (y+1) ≤ (y:ℝ) := by
      simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos (show 0 < (y:ℝ)+1 by linarith only [u])
    exact d.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by simp)) z 2) (by norm_num))
  have small_error : 4 * (y:ℝ)^32 + ((y:ℝ)+1) ≤ 6 * (y:ℝ)^32 := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ y by linarith only [u]) (show 1 ≤ 32 by decide)
    rw [pow_one] at this;linarith only [this,u]
  have py : (y:ℝ)^34 ≤ x := by
    apply (pow_le_pow_right₀ (show (1:ℝ) ≤ y by linarith only [u]) (show 34 ≤ 40 by decide)).trans
    exact_mod_cast fy
  apply (mul_le_mul_of_nonneg_right (sieve y hy x L) l.le).trans
  rw [add_mul,C,add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_iff₀ (Tpos (good_primes y))]
    have e := d.trans (mul_le_mul_of_nonneg_left (T_lower y (by omega)) (by norm_num))
    have := Kpos
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 4 * (x:ℝ)*K by positivity)]
  · have h₀ : 0 ≤ 4*(y:ℝ)^32+((y:ℝ)+1) :=
      add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg y) _))
        (add_nonneg (Nat.cast_nonneg y) zero_le_one)
    have h₁ : 0 ≤ 3200 * (y:ℝ)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have e := mul_le_mul d' small_error h₀ h₁
    linarith only [e,py]

lemma big_sieve (x : ℕ) (hx : 2^40 ≤ x) :
    pairs x ⌈Real.log (x:ℝ)⌉₊ * Real.log x ≤ C * x :=
  big_sieve_aux x (Nat.nthRoot 40 x) hx (Nat.lt_pow_nthRoot_add_one (by decide) x)
    (Nat.pow_nthRoot_le (.inl (by decide)))


open OMA.S_oeis_a365573
def P (n : ℕ) := Nat.nth Nat.Prime n
lemma monoP : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma window_le (N n : ℕ) (hn : n ∈ Icc 1 N) :
    (a n:ℝ) ≤ ∑ h ∈ Icc 1 ⌈Real.log (P N)⌉₊, pair h (P (n-1)) := by
  let p := P (n-1)
  have pp : p.Prime := Nat.prime_nth_prime _
  let s := Icc 1 ⌈Real.log (P N)⌉₊
  have b : (∑ h ∈ s, pair h p) = ((s.filter fun h => Nat.Prime (p+h)).card : ℝ) := by
    simp [pair,pp]
  rw [b]
  suffices a n ≤ (s.filter fun h => Nat.Prime (p+h)).card by exact_mod_cast this
  unfold a
  dsimp only
  apply card_le_card_of_injOn (fun q => q-p)
  · intro q hq
    obtain ⟨a1,pr,bd⟩ := mem_filter.mp hq
    have t : p < q := (mem_Ioc.mp a1).1
    change (q:ℝ) < p + Real.log p at bd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt t,?_⟩,by rwa [Nat.add_sub_of_le t.le]⟩
    have inN := mem_Icc.mp hn
    have c : p ≤ P N := monoP.monotone (by omega)
    have d := Real.log_le_log (by exact_mod_cast pp.pos : (0:ℝ) < p)
      (show (p:ℝ) ≤ P N by exact_mod_cast c)
    have e : ((q-p:ℕ):ℝ) ≤ (⌈Real.log (P N)⌉₊:ℝ) := by
      rw [Nat.cast_sub t.le]
      linarith [Nat.le_ceil (Real.log (P N))]
    exact_mod_cast e
  · intro q hq u hu eq
    have d : p < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have e : p < u := (mem_Ioc.mp (mem_filter.mp hu).1).1
    change q-p = u-p at eq
    omega

lemma cover (N : ℕ) :
    (∑ n ∈ Icc 1 N, (a n:ℝ)) ≤ pairs (P N) ⌈Real.log (P N)⌉₊ := by
  let f (n : ℕ) := P (n-1)
  have inj : Set.InjOn f (↑(Icc 1 N) : Set ℕ) := by
    intro n hn m hm e
    have a := mem_Icc.mp hn
    have b := mem_Icc.mp hm
    have := monoP.injective e
    omega
  have inc : (Icc 1 N).image f ⊆ range (P N) := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    have h := mem_Icc.mp hn
    exact mem_range.mpr (monoP (by omega))
  apply (sum_le_sum (window_le N)).trans
  rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  have z := sum_le_sum_of_subset_of_nonneg (f:=pair h) inc
    (fun p _ _ => by unfold pair;split <;> norm_num)
  rwa [sum_image inj] at z


open Chebyshev

-- Reuse the elementary Chebyshev estimate from our A166574.R1.H2 submission.
lemma lower :
    ∀ᶠ n : ℕ in atTop, Real.log 2/2 ≤ (Nat.primeCounting n:ℝ)*Real.log n/n := by
  have g := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 0, g.eventually (gt_mem_nhds
    (show (0:ℝ) < Real.log 2/4 by positivity))] with n hn he
  change Real.log ((n+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) < _ at he
  rw [Nat.cast_succ,div_lt_iff₀ (by positivity)] at he
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  nlinarith [(psi_ge n).trans (psi_le_primeCounting_mul_log n)]


theorem bound : OMA.R_oeis_a365573_R1.H2 := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c := Cpos
  refine ⟨4*C/Real.log 2,by positivity,?_⟩
  have tp := monoP.tendsto_atTop
  filter_upwards [tp.eventually lower, tp.eventually (eventually_ge_atTop (2^40)),
    eventually_ge_atTop 1] with N hn hx hN
  have pc : Nat.primeCounting (P N) = N+1 := by
    change Nat.count Nat.Prime (P N+1) = N+1
    rw [Nat.count_succ,if_pos (show Nat.Prime (P N) from Nat.prime_nth_prime N)]
    exact congrArg (· + 1) (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime N)
  have m : (1:ℝ) ≤ N := by exact_mod_cast hN
  have p : (1:ℝ) < P N := by exact_mod_cast (Nat.prime_nth_prime N).one_lt
  have z := Real.log_pos p
  rw [pc,Nat.cast_succ,le_div_iff₀ (by linarith)] at hn
  have b : Real.log 2 * P N ≤ 4 * N * Real.log (P N) := by
    nlinarith only [hn,mul_le_mul_of_nonneg_right m z.le]
  apply (cover N).trans
  apply le_of_mul_le_mul_right _ z
  apply (big_sieve (P N) hx).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ l]
  linarith only [mul_le_mul_of_nonneg_left b c.le]
end
end ShortPrimeWindows

theorem OMA.solution : OMA.R_oeis_a365573_R1.H2 := ShortPrimeWindows.bound
