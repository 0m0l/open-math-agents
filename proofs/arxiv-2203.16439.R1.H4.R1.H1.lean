import OMAReductions.R_arxiv_2203_16439_R1_H4_R1
import Mathlib

/-!
# Reversible Hadamard difference sets for odd prime squares

Based on the finite geometry construction of Y. Q. Chen as described
in Section 2 of Momihara and Xiang (https://arxiv.org/abs/1905.08470),
following the reduction of the odd parameter problem.

We verify the four correlation equations by summing on parallel lines.
On the plane over a field with p^2 elements, use two functions on the
projective line with disjoint supports exchanged, up to scale p, by
the quadratic character matrix K. The proof of slopes is joint work
with Codex d6d80914. Balance the constants on each support and use the
quadratic character along the other lines. The line sums determine every
function, commute with correlation and reduce each equation to a sum in
one variable. All identities are over the integers.
-/
namespace PrimeHDS
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def K (χ : F → ℤ) (t s : Option F) : ℤ :=
  match t, s with
  | none, none => 0
  | some a, some b => χ (b - a)
  | _, _ => 1

omit [DecidableEq F] in
private theorem scalar_square (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : 5 ≤ p) (hcard : Fintype.card F = p^2)
    (ι : ZMod p →+* F) (a : ZMod p) (ha : a ≠ 0) : IsSquare (ι a) := by
  have hc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  have hn : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : p^2/2 = (p-1)*((p+1)/2) := by
    have hh : (p+1)/2 * 2 = p+1 := by rw [Nat.odd_iff] at hodd; omega
    have hid : (p-1)*((p+1)/2)*2 = p^2-1 := by
      rw [mul_assoc, hh]
      have h := Nat.sub_add_cancel (show 1 ≤ p by omega)
      have : (p-1)*(p+1)+1 = p^2 := by nlinarith [congrArg (fun w => w * (p+1)) h]
      omega
    omega
  apply (FiniteField.isSquare_iff hc hn).mpr
  rw [hcard, he, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]

omit [DecidableEq F] in
private theorem obtain_neg (χ : F → ℤ) (hz : χ 0 = 0) (ho : χ 1 = 1)
    (hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1) (ht : ∑ x, χ x = 0) :
    ∃ r, χ r = -1 := by
  by_contra! h
  have hnn : ∀ x, 0 ≤ χ x := by
    intro x
    by_cases h0 : x = 0
    · simp [h0, hz]
    have := hs x h0
    have := h x
    by_contra! hneg
    have hl : χ x ≤ -2 := by omega
    nlinarith
  have hle : χ 1 ≤ ∑ x, χ x := single_le_sum (fun x _ => hnn x) (mem_univ 1)
  omega

omit [DecidableEq F] in
private theorem parametrization (p : ℕ) [Fact p.Prime] (hcard : Fintype.card F = p^2)
    (ι : ZMod p →+* F) (χ : F → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hz : χ 0 = 0) (hι : ∀ x, x ≠ 0 → χ (ι x) = 1)
    (r : F) (hr : χ r = -1) :
    ∃ e : (ZMod p × ZMod p) ≃ F, ∀ a b, e (a,b) = r * ι a + ι b := by
  let f : ZMod p × ZMod p → F := fun t => r * ι t.1 + ι t.2
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change r * ι a + ι b = r * ι c + ι d at he
    have eq : r * ι (a-c) = ι (d-b) := by
      rw [map_sub, map_sub]
      linear_combination he
    have ac : a = c := by
      by_contra hn
      have hh := congrArg χ eq
      rw [hm, hr, hι _ (sub_ne_zero.mpr hn)] at hh
      by_cases h : d-b = 0
      · rw [h, map_zero, hz] at hh
        norm_num at hh
      rw [hι _ h] at hh
      norm_num at hh
    subst c
    exact Prod.ext rfl (ι.injective (add_left_cancel he))
  have card : Fintype.card (ZMod p × ZMod p) = Fintype.card F := by
    rw [Fintype.card_prod, ZMod.card, hcard, sq]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,card⟩), fun _ _ => rfl⟩

omit [DecidableEq F] in
private theorem fiber_sum (p : ℕ) [Fact p.Prime] (ι : ZMod p →+* F)
    (χ : F → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hz : χ 0 = 0) (ht : ∑ x, χ x = 0) (hι : ∀ x, x ≠ 0 → χ (ι x) = 1)
    (r : F) (e : (ZMod p × ZMod p) ≃ F) (he : ∀ a b, e (a,b) = r * ι a + ι b)
    (a : ZMod p) :
    (∑ b, χ (e (a,b))) = (if a = 0 then (p : ℤ) else 0) - 1 := by
  let S (x : ZMod p) := ∑ b, χ (e (x,b))
  have s0 : S 0 = (p : ℤ) - 1 := by
    have hh (b : ZMod p) : χ (e (0,b)) = 1 - (if b = 0 then 1 else 0) := by
      by_cases h : b = 0
      · simp [he, h, hz]
      · simp [he, h, hι b h]
    simp [S, hh, sum_sub_distrib, ZMod.card]
  have sx (x : ZMod p) (h : x ≠ 0) : S x = S 1 := by
    unfold S
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ x h) (fun b => χ (e (x,b)))]
    apply sum_congr rfl
    intro b _
    change χ (e (x,x*b)) = _
    rw [he, he, map_one, map_mul, show r * ι x + ι x * ι b = ι x * (r*1 + ι b) by ring,
      hm, hι _ h, one_mul]
  have sp (x : ZMod p) : S x = (if x = 0 then S 0 - S 1 else 0) + S 1 := by
    by_cases h : x = 0
    · simp [h]
    · simp [h,sx x h]
  have sum : (∑ x, S x) = 0 := by
    simpa [S, Fintype.sum_prod_type] using (e.sum_comp χ).trans ht
  rw [sum_congr rfl (fun x _ => sp x)] at sum
  simp [sum_add_distrib, ZMod.card, s0] at sum
  have hp : (1:ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have s1 : S 1 = -1 := by
    have hz' : ((p:ℤ)-1) * (S 1 + 1) = 0 := by linarith
    have := (mul_eq_zero.mp hz').resolve_left (by omega)
    omega
  change S a = _
  by_cases h : a = 0
  · simp [h, s0]
  · simp [h, sx a h, s1]

omit [DecidableEq F] in
private theorem choose_X (p : ℕ) [Fact p.Prime] (ι : ZMod p →+* F)
    (χ : F → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hz : χ 0 = 0) (ht : ∑ x, χ x = 0) (hι : ∀ x, x ≠ 0 → χ (ι x) = 1)
    (r : F) (e : (ZMod p × ZMod p) ≃ F) (he : ∀ a b, e (a,b) = r * ι a + ι b)
    (m : ℕ) (hmle : m ≤ p) :
    ∃ X : F → ℤ, (∀ t, X t = 0 ∨ X t = 1) ∧ (∑ s, X s) = (p:ℤ)*m ∧
      ∀ t, (∑ s, χ (s-t) * X s) = (p:ℤ)*X t - m := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (show m ≤ (univ : Finset (ZMod p)).card by simpa [ZMod.card] using hmle)
  let I (a : ZMod p) : ℤ := if a ∈ A then 1 else 0
  have sm : ∑ a, I a = (m:ℤ) := by
    simp [I, hA]
  let X (s : F) : ℤ := I (e.symm s).1
  refine ⟨X, fun t => ?_, ?_, fun t => ?_⟩
  · simp [X, I]
    exact em' _
  · rw [← e.sum_comp X, Fintype.sum_prod_type]
    simp [X, ZMod.card, ← mul_sum, sm]
  obtain ⟨⟨c,d⟩, rfl⟩ := e.surjective t
  rw [← e.sum_comp (fun s => χ (s - e (c,d)) * X s), Fintype.sum_prod_type]
  have lineSum (a : ZMod p) : (∑ b, χ (e (a,b) - e (c,d)) * X (e (a,b))) =
      (if a = c then (p:ℤ) * I c else 0) - I a := by
    have hh (b : ZMod p) : e (a,b) - e (c,d) = e (a-c,b-d) := by
      simp only [he, map_sub]
      ring
    simp only [hh, X, Equiv.symm_apply_apply, ← sum_mul]
    rw [show (∑ b, χ (e (a-c,b-d))) = ∑ b, χ (e (a-c,b)) from
      (Equiv.subRight d).sum_comp (fun b => χ (e (a-c,b))),
      fiber_sum p ι χ hm hz ht hι r e he]
    by_cases h : a = c
    · simp [h, sub_mul]
    · simp [h, sub_ne_zero.mpr h]
  rw [sum_congr rfl (fun a _ => lineSum a), sum_sub_distrib, sm]
  simp [X]

omit [DecidableEq F] in
theorem slopes (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 5 ≤ p) (hcard : Fintype.card F = p^2)
    (χ : F → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hz : χ 0 = 0) (ho : χ 1 = 1) (hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1)
    (ht : ∑ x, χ x = 0) :
    ∃ u v : Option F → ℤ, (∀ t, u t ^ 2 + v t ^ 2 = 1) ∧
      (∀ t, ∑ s, K χ t s * u s = (p : ℤ) * v t) ∧
      (∀ t, ∑ s, K χ t s * v s = (p : ℤ) * u t) := by
  let ι := ZMod.castHom (dvd_refl p) F
  have hι (x : ZMod p) (hx : x ≠ 0) : χ (ι x) = 1 := by
    obtain ⟨y,hy⟩ := scalar_square p hp hcard ι x hx
    have hn : y ≠ 0 := by
      intro h
      rw [h, zero_mul] at hy
      exact hx (ι.injective (hy.trans (map_zero ι).symm))
    rw [hy, hm, ← sq, hs y hn]
  obtain ⟨r, hr⟩ := obtain_neg χ hz ho hs ht
  have rn : r ≠ 0 := by intro h; rw [h,hz] at hr; norm_num at hr
  obtain ⟨e, he⟩ := parametrization p hcard ι χ hm hz hι r hr
  let m := (p-1)/2
  have hp' := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at hp'
  have pm : (p:ℤ) = 2*(m:ℤ)+1 := by dsimp [m]; omega
  obtain ⟨X,hX,sX,lX⟩ := choose_X p ι χ hm hz ht hι r e he m (by dsimp [m]; omega)
  let Y (x : F) := X (r*x)
  have sY : ∑ x, Y x = (p:ℤ)*m := (Equiv.sum_comp (Equiv.mulLeft₀ r rn) X).trans sX
  have lY (t : F) : ∑ s, χ (s-t) * Y s = (m:ℤ) - (p:ℤ)*Y t := by
    have h := lX (r*t)
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ r rn) (fun s => χ (s-r*t) * X s)] at h
    change (∑ s, χ (r*s - r*t) * Y s) = (p:ℤ) * Y t - m at h
    simp only [← mul_sub, hm, hr, one_mul, neg_mul, sum_neg_distrib] at h
    linarith
  let u : Option F → ℤ := fun t => Option.elim t (-1) (fun s => X s - Y s)
  let v : Option F → ℤ := fun t => Option.elim t 0 (fun s => X s + Y s - 1)
  refine ⟨u,v,?_,?_,?_⟩
  · rintro (_|t)
    · norm_num [u,v]
    have hY : Y t = 0 ∨ Y t = 1 := hX (r*t)
    rcases hX t with h|h <;> rcases hY with g|g <;> norm_num [u,v,h,g]
  · rintro (_|t) <;> rw [Fintype.sum_option]
    · simp [K, u, v, sum_sub_distrib, sX, sY]
    simp [K, u, v, mul_sub, sum_sub_distrib, lX, lY]
    linear_combination pm
  · rintro (_|t) <;> rw [Fintype.sum_option]
    · simp [K, u, v, sum_sub_distrib, sum_add_distrib, sX, sY, hcard]
      nlinarith
    have hzero : (∑ s, χ (s-t)) = 0 := ((Equiv.subRight t).sum_comp χ).trans ht
    simp [K, u, v, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hzero, lX, lY]

end PrimeHDS

open scoped BigOperators
namespace PrimeHDS
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def corr {G : Type} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (x : G) : ℤ :=
  ∑ y, f y * g (y+x)

def line (d : Option F) (w : F × F) : F :=
  match d with
  | none => w.1
  | some t => w.2 - t * w.1

def point (d : Option F) (x : F) : F × F :=
  match d with
  | none => (0,x)
  | some t => (x,t*x)

def scale (d : Option F) (w : F × F) : F :=
  match d with
  | none => w.2
  | some _ => w.1

omit [Fintype F] [DecidableEq F] in
lemma line_add (d : Option F) (x y : F × F) : line d (x+y) = line d x + line d y := by
  cases d <;> simp [line]
  ring

omit [Fintype F] [DecidableEq F] in
lemma line_sub (d : Option F) (x y : F × F) : line d (x-y) = line d x - line d y := by
  cases d <;> simp [line]
  ring

omit [Fintype F] [DecidableEq F] in
@[simp] lemma line_point (d : Option F) (x : F) : line d (point d x) = 0 := by
  cases d <;> simp [line,point]

omit [Fintype F] [DecidableEq F] in
@[simp] lemma scale_point (d : Option F) (x : F) : scale d (point d x) = x := by
  cases d <;> simp [scale,point]

omit [Fintype F] [DecidableEq F] in
@[simp] lemma line_zero (d : Option F) : line d 0 = 0 := by cases d <;> simp [line]

omit [Fintype F] [DecidableEq F] in
lemma reconstruct (d : Option F) (w : F × F) (h : line d w = 0) : point d (scale d w) = w := by
  obtain ⟨x,y⟩ := w
  cases d <;> simp [line,point,scale,sub_eq_zero] at * <;> exact h.symm

omit [Fintype F] [DecidableEq F] in
lemma unique_line (w : F × F) (h : w ≠ 0) : ∃! d, line d w = 0 := by
  obtain ⟨x,y⟩ := w
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := by intro e; exact h (by simp [e])
    exact ⟨none,rfl,by intro d; cases d <;> simp [line,hy]⟩
  · refine ⟨some (y/x), by simp [line,div_mul_cancel₀ _ hx], ?_⟩
    rintro (_|d) hd
    · exact (hx hd).elim
    · simp [line,sub_eq_zero] at hd
      exact congrArg some ((eq_div_iff hx).mpr hd.symm)

def pr (d : Option F) (f : F × F → ℤ) (a : F) : ℤ :=
  ∑ w, if line d w = a then f w else 0

lemma pr_sum (d : Option F) (f : F × F → ℤ) : ∑ a, pr d f a = ∑ w, f w := by
  unfold pr
  rw [Finset.sum_comm]
  simp

lemma pr_invert (f : F × F → ℤ) (x : F × F) :
    ∑ d : Option F, pr d f (line d x) = (∑ w, f w) + Fintype.card F * f x := by
  unfold pr
  rw [Finset.sum_comm]
  have hsing : (∑ w, if x = w then (Fintype.card F : ℤ) * f w else 0) =
      (Fintype.card F : ℤ) * f x := by simp
  rw [← hsing]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : x = w
  · subst w
    simp [Fintype.card_option]
    ring
  · obtain ⟨d,h,hu⟩ := unique_line (w-x) (sub_ne_zero.mpr (Ne.symm e))
    rw [line_sub,sub_eq_zero] at h
    rw [if_neg e,add_zero,Finset.sum_eq_single d]
    · simp [h]
    · intro t _ ht
      exact if_neg (fun eq => ht (hu t (by simpa only [line_sub,sub_eq_zero] using eq)))
    · simp

lemma pr_ext {f g : F × F → ℤ} (h : ∀ d a, pr d f a = pr d g a) : f = g := by
  have E : ∑ x, f x = ∑ x, g x := by
    rw [← pr_sum none f, ← pr_sum none g]
    exact Finset.sum_congr rfl (fun x _ => h none x)
  funext x
  have q := pr_invert f x
  simp_rw [h,E] at q
  rw [pr_invert g] at q
  exact mul_left_cancel₀ (by positivity : (Fintype.card F : ℤ) ≠ 0) (add_left_cancel q).symm

lemma pr_corr (d : Option F) (f g : F × F → ℤ) (a : F) :
    pr d (corr f g) a = corr (pr d f) (pr d g) a := by
  unfold pr corr
  rw [← Finset.sum_filter, Finset.sum_comm]
  simp_rw [Finset.sum_filter]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_ite, mul_zero]
  refine Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun x => ?_)
  simp [line_add]


lemma pr_plus (d : Option F) (f g : F × F → ℤ) (a : F) :
    pr d (fun w => f w + g w) a = pr d f a + pr d g a := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by split <;> simp

lemma pr_zero (d : Option F) (a : F) : pr d (fun _ => 0) a = 0 := by simp [pr]

lemma pr_mass (d : Option F) (a : F) (c : ℤ) :
    pr d (fun x => if x = 0 then c else 0) a = if a = 0 then c else 0 := by
  unfold pr
  rw [Finset.sum_eq_single (0 : F × F)]
  · simp [eq_comm]
  · intro w _ hw; simp [hw]
  · simp

def liftSign (c u : Option F → ℤ) (χ : F → ℤ) (w : F × F) : ℤ :=
  ∑ t : Option F, if line t w = 0 then c t + u t * χ (scale t w) else 0

lemma lift_props (c u : Option F → ℤ) (χ : F → ℤ)
    (hz : χ 0 = 0) (he : ∀ x, χ (-x) = χ x)
    (hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1)
    (hsum : (∑ t, c t)^2 = 1)
    (hcu : ∀ t, c t ^ 2 + u t ^ 2 = 1) (w : F × F) :
    (liftSign c u χ w = 1 ∨ liftSign c u χ w = -1) ∧
    liftSign c u χ (-w) = liftSign c u χ w := by
  constructor
  · have H : liftSign c u χ w ^ 2 = 1 := by
      by_cases hw : w = 0
      · have z (d : Option F) : scale d 0 = 0 := by cases d <;> rfl
        simpa [liftSign,hw,z,hz] using hsum
      obtain ⟨d,h,hu⟩ := unique_line w hw
      have hn : scale d w ≠ 0 := by
        intro e
        have r := reconstruct d w h
        rw [e] at r
        apply hw
        rw [← r]
        cases d <;> simp [point]
      unfold liftSign
      rw [Finset.sum_eq_single d]
      · rw [if_pos h]
        have e := hcu d
        have v := hs (scale d w) hn
        have hprod : c d * u d = 0 := by
          by_cases b : c d = 0
          · simp [b]
          · have nz : 1 ≤ c d ^ 2 := by have := sq_pos_of_ne_zero b; omega
            have zu : u d = 0 := by nlinarith [sq_nonneg (u d)]
            simp [zu]
        linear_combination e + (u d)^2 * v + 2 * χ (scale d w) * hprod
      · intro t _ ht; exact if_neg (fun eq => ht (hu t eq))
      · simp
    exact sq_eq_one_iff.mp H
  · unfold liftSign
    apply Finset.sum_congr rfl
    intro t _
    have hl : line t (-w) = -line t w := by simpa using line_sub t 0 w
    have hl' : scale t (-w) = -scale t w := by cases t <;> rfl
    simp [hl,hl',he]


def factor (t s : Option F) : F :=
  match t,s with
  | none,none => 0
  | some a,some b => b-a
  | _,_ => 1

omit [Fintype F] [DecidableEq F] in
lemma line_dir (t s : Option F) (x : F) :
    line t (point s x) = factor t s * x := by
  cases t <;> cases s <;> simp [line,point,factor,sub_mul]

omit [Fintype F] [DecidableEq F] in
lemma factor_zero (t s : Option F) : factor t s = 0 ↔ s = t := by
  cases t <;> cases s <;> simp [factor,sub_eq_zero]

omit [Fintype F] [DecidableEq F] in
lemma factor_char (χ : F → ℤ) (hz : χ 0 = 0) (ho : χ 1 = 1) (t s : Option F) :
    χ (factor t s) = K χ t s := by
  cases t <;> cases s <;> simp [factor,K,hz,ho]

lemma line_total (s : Option F) (g : F × F → ℤ) :
    (∑ w, if line s w = 0 then g w else 0) = ∑ x, g (point s x) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => point s x) ?_ ?_ ?_ ?_
  · intro x _; simp
  · intro x _ y _ h
    simpa using congrArg (scale s) h
  · intro w hw
    exact ⟨scale s w, Finset.mem_univ _, reconstruct s w (Finset.mem_filter.mp hw).2⟩
  · intro x _; rfl

lemma pr_lift_sum (c u : Option F → ℤ) (χ : F → ℤ) (t : Option F) (z : F) :
    pr t (liftSign c u χ) z =
    ∑ s, ∑ x, if factor t s * x = z then c s + u s * χ x else 0 := by
  unfold pr liftSign
  rw [← Finset.sum_filter,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_filter]
  have E (w : F × F) :
      (if line t w = z then if line s w = 0 then c s + u s * χ (scale s w) else 0 else 0) =
      (if line s w = 0 then if line t w = z then c s + u s * χ (scale s w) else 0 else 0) := by
    split_ifs <;> rfl
  simp_rw [E]
  rw [line_total s (fun w => if line t w = z then c s + u s * χ (scale s w) else 0)]
  simp [line_dir]

def pulse (z : F) : ℤ := (if z = 0 then (Fintype.card F : ℤ) else 0) - 1

lemma fiber (c u : Option F → ℤ) (χ : F → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hz : χ 0 = 0) (ho : χ 1 = 1) (hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1)
    (ht : ∑ x, χ x = 0) (t s : Option F) (z : F) :
    (∑ x, if factor t s * x = z then c s + u s * χ x else 0) =
      c s + (if t=s then c s * pulse z else 0) + K χ t s * u s * χ z := by
  rw [← factor_char χ hz ho]
  by_cases e : t = s
  · subst s
    rw [(factor_zero t t).mpr rfl]
    by_cases h : z = 0
    · simp [pulse,h,hz,Finset.sum_add_distrib,← Finset.mul_sum,ht]
      ring
    · simp [pulse,h,Ne.symm h,hz]
  · have h : factor t s ≠ 0 := fun h => e ((factor_zero _ _).mp h).symm
    rw [Finset.sum_eq_single (z / factor t s)]
    · rw [mul_div_cancel₀ _ h,if_pos rfl,if_neg e]
      have k := hm (factor t s) (z / factor t s)
      rw [mul_div_cancel₀ _ h] at k
      rw [k]
      linear_combination -(u s * χ (z / factor t s)) * hs _ h
    · intro b _ hb
      exact if_neg fun he => hb ((eq_div_iff h).mpr ((mul_comm _ _).trans he))
    · simp


structure Character (χ : F → ℤ) : Prop where
  mult : ∀ a b, χ (a*b) = χ a * χ b
  zero : χ 0 = 0
  one : χ 1 = 1
  unit : ∀ x, x ≠ 0 → χ x ^ 2 = 1
  total : ∑ x, χ x = 0
  even : ∀ x, χ (-x) = χ x
  auto : ∀ s, corr χ χ s = pulse s

def mix (χ : F → ℤ) (a b c : ℤ) (x : F) : ℤ := a + b * pulse x + c * χ x

lemma pr_lift (c u : Option F → ℤ) {χ : F → ℤ} (H : Character χ) (t : Option F) :
    pr t (liftSign c u χ) = mix χ (∑ s, c s) (c t) (∑ s, K χ t s * u s) := by
  funext z
  rw [pr_lift_sum]
  simp_rw [fiber c u χ H.mult H.zero H.one H.unit H.total t _ z]
  simp [mix, Finset.sum_add_distrib, ← Finset.sum_mul]

lemma pulse_sum : (∑ x : F, pulse x) = 0 := by
  simp [pulse,Finset.sum_sub_distrib]

omit [DecidableEq F] in
lemma sum_shift (f : F → ℤ) (s : F) : (∑ x, f (x+s)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight s) f

lemma mix_sum (a b c : ℤ) {χ : F → ℤ} (H : Character χ) :
    (∑ x, mix χ a b c x) = Fintype.card F * a := by
  simp [mix, Finset.sum_add_distrib,← Finset.mul_sum,H.total,pulse_sum]

lemma total_lift (c u : Option F → ℤ) {χ : F → ℤ} (H : Character χ) :
    (∑ w, liftSign c u χ w) = Fintype.card F * ∑ s, c s := by
  rw [← pr_sum none,pr_lift _ _ H]
  exact mix_sum _ _ _ H

lemma corr_pulse (f : F → ℤ) (s : F) :
    corr pulse f s = Fintype.card F * f s - ∑ x, f x := by
  unfold corr pulse
  simp [sub_mul,ite_mul,Finset.sum_sub_distrib,sum_shift]

lemma pulse_corr (f : F → ℤ) (s : F) :
    corr f pulse s = Fintype.card F * f (-s) - ∑ x, f x := by
  unfold corr pulse
  simp [mul_sub,mul_ite,Finset.sum_sub_distrib,add_eq_zero_iff_eq_neg,mul_comm]

lemma corr_mix_left (a b c : ℤ) (χ f : F → ℤ) (s : F) :
    corr (mix χ a b c) f s = a * (∑ x, f x) + b * corr pulse f s + c * corr χ f s := by
  simp only [corr,mix,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,sum_shift]

lemma corr_mix_right (a b c : ℤ) (χ f : F → ℤ) (s : F) :
    corr f (mix χ a b c) s = a * (∑ x, f x) + b * corr f pulse s + c * corr f χ s := by
  have E (w z k : ℤ) : w * (a + b * z + c * k) = a*w + b*(w*z) + c*(w*k) := by ring
  simp only [corr,mix,E,Finset.sum_add_distrib,← Finset.mul_sum]

lemma mix_corr {χ : F → ℤ} (H : Character χ) (a b c d e f : ℤ) (s : F) :
    corr (mix χ a b c) (mix χ d e f) s =
    (Fintype.card F : ℤ) * a*d + (Fintype.card F * b*e + c*f) * pulse s
      + Fintype.card F * (b*f+c*e) * χ s := by
  rw [corr_mix_left, mix_sum _ _ _ H, corr_pulse, mix_sum _ _ _ H, corr_mix_right,
    H.auto, pulse_corr, H.even,H.total]
  unfold mix
  ring


lemma unit_cases {a b : ℤ} (h : a^2+b^2=1) :
    (a^2=1 ∧ b=0) ∨ (a=0 ∧ b^2=1) := by
  by_cases e : a=0
  · right; exact ⟨e,by simpa [e] using h⟩
  have ha : 1 ≤ a^2 := by have := sq_pos_of_ne_zero e; omega
  have hb : b=0 := by nlinarith [sq_nonneg b]
  exact Or.inl ⟨by simpa [hb] using h,hb⟩

lemma balanced {I : Type} [Fintype I] [DecidableEq I] (v : I → ℤ)
    (hv : ∀ i, v i ^ 2 = 1 ∨ v i = 0) (k : ℕ)
    (hs : ∑ i, v i ^ 2 = 2 * (k : ℤ) + 1) :
    ∃ c : I → ℤ, (∑ i, c i = 1) ∧ ∀ i, c i ^ 2 = v i ^ 2 := by
  let S := Finset.univ.filter (fun i => v i ^ 2 = 1)
  have he (i : I) : (if v i ^ 2 = 1 then (1:ℤ) else 0) = v i ^ 2 := by
    rcases hv i with h|h <;> simp [h]
  have hc : (S.card : ℤ) = 2 * k + 1 := by
    rw [← hs]
    simpa [S,← Finset.sum_filter] using Finset.sum_congr (s₁ := Finset.univ)
      rfl (fun i _ => he i)
  obtain ⟨T,ts,nT⟩ := Finset.exists_subset_card_eq (s:=S) (n:=k+1) (by omega)
  refine ⟨fun i => (if i ∈ T then (2:ℤ) else 0) - v i ^ 2, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib,hs]
    simp [nT]
    ring
  · intro i
    by_cases h : i ∈ T
    · have h' := (Finset.mem_filter.mp (ts h)).2
      norm_num [h,h']
    · rcases hv i with a|a <;> norm_num [h,a]


lemma same_norm {χ : F → ℤ} (H : Character χ) {p : ℕ} (hp : 5 ≤ p)
    (u v : Option F → ℤ)
    (hu : ∀ t, ∑ s, K χ t s * u s = (p : ℤ) * v t)
    (hv : ∀ t, ∑ s, K χ t s * v s = (p : ℤ) * u t) :
    ∑ t, u t ^ 2 = ∑ t, v t ^ 2 := by
  have sym (t s : Option F) : K χ t s = K χ s t := by
    cases t <;> cases s <;> simp [K]
    rw [← H.even,neg_sub]
  apply mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0)
  calc
    _ = ∑ t, (∑ s, K χ t s * v s) * u t := by
      simp_rw [hv, mul_assoc, ← sq, Finset.mul_sum]
    _ = ∑ s, (∑ t, K χ s t * u t) * v s := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [sym t s]; ring
    _ = _ := by simp_rw [hu, mul_assoc, ← sq, Finset.mul_sum]

lemma get_balanced {χ : F → ℤ} (H : Character χ) {p : ℕ} (hp : 5 ≤ p)
    (hpp : p.Prime) (card : Fintype.card F = p^2)
    (u v : Option F → ℤ) (uv : ∀ t, u t ^ 2 + v t ^ 2 = 1)
    (hu : ∀ t, ∑ s, K χ t s * u s = (p : ℤ) * v t)
    (hv : ∀ t, ∑ s, K χ t s * v s = (p : ℤ) * u t) :
    ∃ c : Option F → ℤ, (∑ t, c t = 1) ∧ ∀ t, c t ^ 2 = v t ^ 2 := by
  have e := same_norm H hp u v hu hv
  obtain ⟨k,hk⟩ := hpp.odd_of_ne_two (by omega)
  apply balanced v _ (k*(k+1))
  · have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => uv i)
    rw [Finset.sum_add_distrib,e] at eq
    simp [Fintype.card_option,card,hk] at eq ⊢
    linarith
  · intro i
    rcases unit_cases (uv i) with h|h
    · exact Or.inr h.2
    · exact Or.inl h.2


lemma projected {χ : F → ℤ} (H : Character χ) {p : ℕ}
    (card : Fintype.card F = p^2) {c d u v : ℤ}
    (hc : c^2 = v^2) (hd : d^2 = u^2) (huv : u^2 + v^2 = 1) (s : F) :
    let a := mix χ 1 c (p*v)
    let b := mix χ 1 c (-(p*v))
    let l := mix χ 1 d (p*u)
    let r := mix χ (-1) (-d) (p*u)
    (corr a a s + corr b b s + corr l l s + corr r r s =
       if s=0 then 4*((p:ℤ)^2)^2 else 0) ∧
    corr a b s + corr l r s = 0 ∧ corr a l s + corr b r s = 0 ∧
    corr a r s + corr b l s = 0 := by
  dsimp only
  simp only [mix_corr H]
  have h1 : c*u = 0 ∧ d*v = 0 := by
    rcases unit_cases huv with ⟨_,z⟩|⟨z,_⟩
    · have h : c=0 := by nlinarith
      simp [h,z]
    · have h : d=0 := by nlinarith
      simp [h,z]
  rw [card,Nat.cast_pow]
  constructor
  · have eq : 4*(p:ℤ)^2 * (pulse s + 1) =
        if s = 0 then 4*((p:ℤ)^2)^2 else 0 := by
      unfold pulse
      rw [card,Nat.cast_pow]
      split <;> ring
    rw [← eq]
    linear_combination 2*(p:ℤ)^2 * pulse s * (hc + hd + 2 * huv)
  · refine ⟨?_,?_,?_⟩
    · linear_combination (p:ℤ)^2 * pulse s * (hc - hd)
    · linear_combination 2*(p:ℤ)^3 * χ s * (h1.1 + h1.2)
    · linear_combination 2*(p:ℤ)^3 * χ s * (h1.1 - h1.2)

def Design (w : ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (_ : DecidableEq W),
    Fintype.card W = w ^ 2 ∧
    ∃ (A0 A1 A2 A3 : W → ℤ),
      (∀ x, (A0 x = 1 ∨ A0 x = -1) ∧ (A1 x = 1 ∨ A1 x = -1) ∧
            (A2 x = 1 ∨ A2 x = -1) ∧ (A3 x = 1 ∨ A3 x = -1)) ∧
      (∀ x, A0 (-x) = A0 x ∧ A1 (-x) = A1 x ∧ A2 (-x) = A2 x ∧ A3 (-x) = A3 x) ∧
      (∑ x : W, A0 x = (w : ℤ)) ∧ (∑ x : W, A1 x = (w : ℤ)) ∧
      (∑ x : W, A2 x = (w : ℤ)) ∧ (∑ x : W, A3 x = -(w : ℤ)) ∧
      (∀ s : W, corr A0 A0 s + corr A1 A1 s + corr A2 A2 s + corr A3 A3 s =
        if s = 0 then 4 * (w : ℤ) ^ 2 else 0) ∧
      (∀ s : W, corr A0 A1 s + corr A2 A3 s = 0) ∧
      (∀ s : W, corr A0 A2 s + corr A1 A3 s = 0) ∧
      (∀ s : W, corr A0 A3 s + corr A1 A2 s = 0)



theorem design_of_character {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : 5 ≤ p) (card : Fintype.card F = p^2) {χ : F → ℤ}
    (H : Character χ) : Design (p^2) := by
  obtain ⟨u,v,uv,hu,hv⟩ := slopes p hp card χ H.mult H.zero H.one H.unit H.total
  obtain ⟨c,sc,hc⟩ := get_balanced H hp Fact.out card u v uv hu hv
  obtain ⟨d,sd,hd⟩ := get_balanced H hp Fact.out card v u
    (fun t => (add_comm _ _).trans (uv t)) hv hu
  let a := liftSign c u χ
  let b := liftSign c (fun t => -u t) χ
  let l := liftSign d v χ
  let r := liftSign (fun t => -d t) v χ
  have negd : (∑ t, -d t) = -1 := by rw [Finset.sum_neg_distrib,sd]
  have A := lift_props c u χ H.zero H.even H.unit (by rw [sc]; decide)
    (fun t => by rw [hc,add_comm,uv])
  have B := lift_props c (fun t => -u t) χ H.zero H.even H.unit (by rw [sc]; decide)
    (fun t => by rw [hc,neg_sq,add_comm,uv])
  have L := lift_props d v χ H.zero H.even H.unit (by rw [sd]; decide)
    (fun t => by rw [hd,uv])
  have R := lift_props (fun t => -d t) v χ H.zero H.even H.unit (by rw [negd]; decide)
    (fun t => by rw [neg_sq,hd,uv])
  have form (t : Option F) (s : F) :
      (pr t (corr a a) s + pr t (corr b b) s + pr t (corr l l) s + pr t (corr r r) s =
        if s = 0 then 4*((p:ℤ)^2)^2 else 0) ∧
      pr t (corr a b) s + pr t (corr l r) s = 0 ∧
      pr t (corr a l) s + pr t (corr b r) s = 0 ∧
      pr t (corr a r) s + pr t (corr b l) s = 0 := by
    have hu' : (∑ y, K χ t y * -u y) = -((p:ℤ) * v t) := by
      simp only [mul_neg,Finset.sum_neg_distrib,hu]
    simp only [pr_corr,a,b,l,r,pr_lift _ _ H,sc,sd,negd,hu,hv,hu']
    exact projected H card (hc t) (hd t) (uv t) s
  refine ⟨F × F,inferInstance,inferInstance,inferInstance,?_,a,b,l,r,
    fun x => ⟨(A x).1,(B x).1,(L x).1,(R x).1⟩,
    fun x => ⟨(A x).2,(B x).2,(L x).2,(R x).2⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,card,sq (p^2)]
  · rw [total_lift _ _ H,sc,card,mul_one]
  · rw [total_lift _ _ H,sc,card,mul_one]
  · rw [total_lift _ _ H,sd,card,mul_one]
  · rw [total_lift _ _ H,negd,card,mul_neg_one]
  · have eq : (fun s => corr a a s + corr b b s + corr l l s + corr r r s) =
        (fun s => if s = 0 then 4 * ((↑(p^2 : ℕ) : ℤ)) ^ 2 else 0) := by
      apply pr_ext
      intro t s
      simp only [pr_plus,pr_mass,Nat.cast_pow]
      exact (form t s).1
    exact fun s => congrFun eq s
  · have eq : (fun s => corr a b s + corr l r s) = fun _ => 0 := by
      apply pr_ext
      intro t s
      rw [pr_plus,pr_zero]
      exact (form t s).2.1
    exact fun s => congrFun eq s
  · have eq : (fun s => corr a l s + corr b r s) = fun _ => 0 := by
      apply pr_ext
      intro t s
      rw [pr_plus,pr_zero]
      exact (form t s).2.2.1
    exact fun s => congrFun eq s
  · have eq : (fun s => corr a r s + corr b l s) = fun _ => 0 := by
      apply pr_ext
      intro t s
      rw [pr_plus,pr_zero]
      exact (form t s).2.2.2
    exact fun s => congrFun eq s


/-- Division by x implements a permutation after correcting the zero term. -/
lemma char_corr (χ : F → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hz : χ 0 = 0) (ho : χ 1 = 1) (hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1)
    (ht : ∑ x, χ x = 0) (s : F) : corr χ χ s = pulse s := by
  by_cases e : s = 0
  · subst s
    have H (x : F) : χ x * χ (x+0) = 1 - (if x=0 then (1:ℤ) else 0) := by
      by_cases h : x=0
      · simp [h,hz]
      · simp [h,← sq,hs x h]
    unfold corr
    simp_rw [H]
    simp [pulse,Finset.sum_sub_distrib]
  let inv : F ≃ F := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  let perm : F ≃ F := inv.trans
    ((Equiv.mulLeft₀ s e).trans (Equiv.addLeft 1))
  have H (x : F) : χ x * χ (x+s) = χ (perm x) - (if x=0 then (1:ℤ) else 0) := by
    change χ x * χ (x+s) = χ (1 + s*x⁻¹) - (if x=0 then (1:ℤ) else 0)
    by_cases h : x=0
    · simp [h,hz,ho]
    · have R : x+s = x * (1 + s*x⁻¹) := by field_simp
      rw [R,hm,← mul_assoc,← sq,hs x h]
      simp [h]
  unfold corr
  simp_rw [H]
  rw [Finset.sum_sub_distrib,Equiv.sum_comp perm χ,ht]
  simp [pulse,e]

theorem make_design (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : Design (p ^ 2) := by
  classical
  let F := GaloisField p 2
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have hc2 : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  let χ : F → ℤ := quadraticChar F
  have hm (a b : F) : χ (a*b) = χ a * χ b := map_mul (quadraticChar F) _ _
  have hz : χ 0 = 0 := quadraticChar_zero
  have ho : χ 1 = 1 := map_one (quadraticChar F)
  have hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1 := fun _ h => quadraticChar_sq_one h
  have ht : ∑ x, χ x = 0 := quadraticChar_sum_zero hc2
  have he (x : F) : χ (-x) = χ x := by
    let ι := ZMod.castHom (dvd_refl p) F
    have neg : IsSquare (-1 : F) := by
      simpa using scalar_square p hp hc ι (-1) (by simp)
    have h : χ (-1) = 1 := (quadraticChar_one_iff_isSquare (by simp)).mpr neg
    rw [← neg_one_mul x, hm,h,one_mul]
  exact design_of_character hp hc
    (show Character χ from ⟨hm,hz,ho,hs,ht,he,char_corr χ hm hz ho hs ht⟩)

end
end PrimeHDS

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1.H1 := by
  intro p h hp
  let _ : Fact p.Prime := ⟨h⟩
  exact PrimeHDS.make_design p hp
