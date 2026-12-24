import OMAStatements.S_oeis_a072178
import Mathlib

-- Reduction oeis-a072178.R1
-- Credit: @para1lel
/-!
The unconditional theorem `few_fours` gives at most 31000 · 98^t indices
in [100^t, 100^(t+1)) with at most nine fours in the factorial. In fact
we need only inspect the leading t+1 digits for this bound. Put H = 10^t.
If two factorials with nearby indices have the same leading digits, their
ratio is within a factor (H+1)/H of a power of ten. At distance h ≤ H
there are just 2h+1 exponents to check. For each exponent we bound the
diameter of possible starting indices by 300H/h via rising factorials.
Cauchy–Schwarz and a generating function for digit counts give the saving.

H1 and H2 are open estimates over the surviving indices. Read two successive
blocks of 1024t digits after this leading part, giving each block weight
2^(-number of fours). H1 bounds the first mean. H2 bounds the second mean
with the first weight included. Their product and the leading-digit bound
force the total weight below 2^(-9). Separately `initial` checks all indices
through 32768 by exact factorial windows with a verified lookup table.
-/
namespace OMA.R_oeis_a072178_R1
open Finset

def H1 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    let lead := fun x : ℕ => x.factorial / 10^(Nat.log 10 x.factorial - t)
    let A := (Ico ((10^t)^2) (100*(10^t)^2)).filter fun x => (Nat.digits 10 (lead x)).count 4 ≤ 9
    let tail := fun x : ℕ => (Nat.digits 10 x.factorial).reverse.drop (t+1)
    let w := fun x : ℕ => (1/2:ℝ)^(((tail x).take (1024*t)).count 4)
    4096 * (49/5:ℝ)^t * (∑ x ∈ A, w x) ≤ A.card

def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    let lead := fun x : ℕ => x.factorial / 10^(Nat.log 10 x.factorial - t)
    let A := (Ico ((10^t)^2) (100*(10^t)^2)).filter fun x => (Nat.digits 10 (lead x)).count 4 ≤ 9
    let tail := fun x : ℕ => (Nat.digits 10 x.factorial).reverse.drop (t+1)
    let w := fun x : ℕ => (1/2:ℝ)^(((tail x).take (1024*t)).count 4)
    let v := fun x : ℕ => (1/2:ℝ)^((((tail x).drop (1024*t)).take (1024*t)).count 4)
    4096 * (10:ℝ)^t * (∑ x ∈ A, w x * v x) ≤ ∑ x ∈ A, w x

private def rise (x h : ℕ) := (x+1).ascFactorial h

theorem slope {x y B : ℕ} (h : ℕ) (hx : x+h ≤ B) (hxy : x ≤ y) :
    (B+h*(y-x))*rise x h ≤ B*rise y h := by
  induction h with
  | zero => simp [rise]
  | succ h ih =>
    have hi := ih (by omega)
    have ht : (y-x)*(x+1+h) ≤ (y-x)*B := Nat.mul_le_mul_left _ (by omega)
    have hu : (y-x)*B ≤ (y-x)*(B+h*(y-x)) := Nat.mul_le_mul_left _ (by omega)
    have hv : (B+(h+1)*(y-x))*(x+1+h) ≤ (y+1+h)*(B+h*(y-x)) := by
      generalize hz : y-x = z at *
      have he : y = x+z := by omega
      rw [he]
      nlinarith [ht.trans hu]
    change (B+_)*((x+1).ascFactorial (h+1)) ≤ B*(y+1).ascFactorial (h+1)
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
    calc
      _ = (B+(h+1)*(y-x))*(x+1+h)*rise x h := by rw [mul_assoc]; rfl
      _ ≤ (y+1+h)*(B+h*(y-x))*rise x h := Nat.mul_le_mul_right _ hv
      _ ≤ B*((y+1+h)*rise y h) := by
        rw [mul_assoc, mul_left_comm B]
        exact Nat.mul_le_mul_left _ hi

private def closeTo (H h e x : ℕ) : Prop :=
  H*rise x h ≤ (H+1)*10^e ∧ H*10^e ≤ (H+1)*rise x h

private lemma spread {x y H h e : ℕ} (hp : 0 < H) (hx : x+h ≤ 100*H^2) (hxy : x ≤ y)
    (u : closeTo H h e x) (v : closeTo H h e y) : h*(y-x) ≤ 300*H := by
  have hc : H^2*rise y h ≤ (H+1)^2*rise x h := by
    rw [sq,sq,mul_assoc,mul_assoc]
    refine (Nat.mul_le_mul_left H v.1).trans ?_
    rw [mul_left_comm H]
    exact Nat.mul_le_mul_left _ u.2
  have hq := slope h hx hxy
  have h' : (100*H^2+h*(y-x))*rise x h ≤ 100*(H+1)^2*rise x h := by
    refine hq.trans ?_
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  have hs := Nat.le_of_mul_le_mul_right h' (show 0 < rise x h from Nat.ascFactorial_pos _ _)
  nlinarith

private def shift (t x : ℕ) := Nat.log 10 x.factorial - t
private def front (t x : ℕ) := x.factorial / 10^shift t x

private lemma front_range {t x : ℕ} (lo : 10^t ≤ x) :
    10^t ≤ front t x ∧ front t x < 10^(t+1) := by
  have h : t ≤ Nat.log 10 x.factorial := by
    simpa only [Nat.log_pow (show 1 < 10 by decide)] using
      Nat.log_mono_right (b:=10) (lo.trans (Nat.self_le_factorial x))
  unfold front shift
  rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
    ← pow_add, ← pow_add, Nat.add_sub_of_le h,
    show t+1+(Nat.log 10 x.factorial-t) = (Nat.log 10 x.factorial).succ by omega]
  exact ⟨Nat.pow_log_le_self _ (Nat.factorial_pos x).ne',Nat.lt_pow_succ_log_self (by decide) _⟩

private lemma match_ratio {a b m H : ℕ} (ha : 0 < m) (hb : H ≤ m)
    (h : m*a ≤ (m+1)*b) : H*a ≤ (H+1)*b := by
  rcases le_total a b with h'|h'
  · exact Nat.mul_le_mul (by omega) h'
  · nlinarith [Nat.mul_le_mul_right (a-b) hb, Nat.mul_le_mul hb h']

private lemma matched {t x h : ℕ} (lo : 10^t ≤ x) (same : front t x = front t (x+h)) :
    closeTo (10^t) h (shift t (x+h)-shift t x) x := by
  let m := front t x
  have hm : 10^t ≤ m := (front_range lo).1
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h0 : m*10^shift t x ≤ x.factorial := Nat.div_mul_le_self _ _
  have h1 : x.factorial < (m+1)*10^shift t x :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have h2 : m*10^shift t (x+h) ≤ x.factorial * rise x h := by
    unfold rise m
    rw [same,Nat.factorial_mul_ascFactorial]
    exact Nat.div_mul_le_self _ _
  have h3 : x.factorial * rise x h < (m+1)*10^shift t (x+h) := by
    unfold rise m
    rw [same,Nat.factorial_mul_ascFactorial]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have he : shift t x ≤ shift t (x+h) :=
    Nat.sub_le_sub_right (Nat.log_mono_right (Nat.factorial_le (by omega))) _
  have ht : 10^shift t (x+h) = 10^(shift t (x+h)-shift t x)*10^shift t x := by
    rw [← pow_add, Nat.sub_add_cancel he]
  rw [ht] at h2 h3
  constructor
  · apply match_ratio hp hm
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10^shift t x by positivity)
    rw [mul_right_comm m, mul_assoc (m+1)]
    exact (Nat.mul_le_mul_right _ h0).trans h3.le
  · apply match_ratio hp hm
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10^shift t x by positivity)
    rw [mul_assoc m, mul_right_comm (m+1)]
    exact h2.trans (Nat.mul_le_mul_right _ h1.le)

private lemma rise_lo (x h : ℕ) : x^h ≤ rise x h := by
  induction h with
  | zero => simp [rise]
  | succ h ih =>
    rw [pow_succ',rise,Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma log_shift (x k : ℕ) (hx : 0 < x) : Nat.log 10 (x*10^k) = Nat.log 10 x+k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih,add_assoc]

private lemma exponents {t x h : ℕ} (hx : (10^t)^2 ≤ x) (hy : x+h ≤ 100*(10^t)^2) :
    shift t (x+h) - shift t x ∈ Icc (2*t*h) ((2*t+2)*h) := by
  have he : (10^t)^2 = 10^(2*t) := by rw [←pow_mul,mul_comm t]
  have hf : 100*(10^t)^2 = 10^(2*t+2) := by rw [he,pow_add,mul_comm]; rfl
  have h0 : 10^(2*t*h) ≤ rise x h := by
    rw [pow_mul,← he]
    exact (Nat.pow_le_pow_left hx h).trans (rise_lo _ _)
  have h1 : rise x h ≤ 10^((2*t+2)*h) := by
    rw [pow_mul,← hf]
    exact (Nat.ascFactorial_le_pow_add _ _).trans (Nat.pow_le_pow_left hy _)
  have hu := Nat.log_mono_right (b:=10) (Nat.mul_le_mul_left x.factorial h0)
  have hv := Nat.log_mono_right (b:=10) (Nat.mul_le_mul_left x.factorial h1)
  unfold rise at hu hv
  rw [Nat.factorial_mul_ascFactorial,log_shift _ _ (Nat.factorial_pos x)] at hu hv
  have ha := Nat.log_mono_right (b:=10) (hx.trans (Nat.self_le_factorial x))
  rw [he,Nat.log_pow (by decide)] at ha
  rw [mem_Icc]
  unfold shift
  omega

private lemma close_card {H h e : ℕ} (hp : 0 < H) (hh : h ≤ H) (A : Finset ℕ)
    (hs : ∀ x ∈ A, x+h ≤ 100*H^2 ∧ closeTo H h e x) : h*A.card ≤ 301*H := by
  rcases A.eq_empty_or_nonempty with he|hne
  · simp [he]
  let l := A.min' hne
  let u := A.max' hne
  have hl := hs l (min'_mem A hne)
  have hu := hs u (max'_mem A hne)
  have hac : A ⊆ Icc l u := fun x hx => mem_Icc.mpr ⟨min'_le _ x hx,le_max' _ x hx⟩
  have hlu : l ≤ u := min'_le _ u (max'_mem _ hne)
  have hd := spread hp hl.1 hlu hl.2 hu.2
  have hb : A.card ≤ u-l+1 := by
    have := card_le_card hac
    rw [Nat.card_Icc] at this
    omega
  calc
    _ ≤ h*(u-l+1) := Nat.mul_le_mul_left _ hb
    _ ≤ _ := by rw [mul_add,mul_one]; omega

private lemma short_matches (t h : ℕ) (hp : 0 < h) (hh : h ≤ 10^t) (A : Finset ℕ)
    (ha : ∀ x ∈ A, (10^t)^2 ≤ x ∧ x+h ≤ 100*(10^t)^2 ∧ front t x = front t (x+h)) :
    A.card ≤ 903*10^t := by
  let B := Icc (2*t*h) ((2*t+2)*h)
  let f := fun x => shift t (x+h) - shift t x
  have hm : Set.MapsTo f A B := by
    intro x hx
    exact exponents (ha x hx).1 (ha x hx).2.1
  have hs (e : ℕ) (_ : e ∈ B) : h*(A.filter fun x => f x = e).card ≤ 301*10^t := by
    apply close_card (e:=e) (by positivity) hh
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨lo,hi,heq⟩ := ha x hx
    rw [← he]
    exact ⟨hi,matched ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans lo) heq⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [card_eq_sum_card_fiberwise hm,mul_sum]
  refine (sum_le_card_nsmul B _ (301*10^t) hs).trans ?_
  have hc : B.card ≤ 3*h := by
    unfold B
    rw [Nat.card_Icc,add_mul]
    omega
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hc).trans (by apply le_of_eq; ring)

private def key (t x : ℕ) := (x / 10^t, front t x)

private lemma pair_count {t : ℕ} (A : Finset ℕ)
    (ha : ∀ x ∈ A, (10^t)^2 ≤ x ∧ x < 100*(10^t)^2) :
    ((A ×ˢ A).filter fun p => key t p.1 = key t p.2).card ≤ 1906*(10^t)^2 := by
  let H := 10^t
  have hp : 0 < H := by unfold H; positivity
  let P := (A ×ˢ A).filter fun p => key t p.1 = key t p.2
  let F := P.filter fun p => p.1 < p.2
  let f := fun p : ℕ × ℕ => p.2 - p.1
  have hm : Set.MapsTo f F (Icc 1 H) := by
    rintro ⟨x,y⟩ h
    obtain ⟨h,hxy⟩ := mem_filter.mp h
    have he : x/H = y/H := congrArg Prod.fst (mem_filter.mp h).2
    have hx := Nat.mul_div_le x H
    have hy := Nat.mod_add_div y H
    rw [← he] at hy
    have := Nat.mod_lt y hp
    exact mem_Icc.mpr (show 1 ≤ y-x ∧ y-x ≤ H by dsimp at hxy; omega)
  have hf (h : ℕ) (hh : h ∈ Icc 1 H) : (F.filter fun p => f p = h).card ≤ 903*H := by
    let U := F.filter fun p => f p = h
    have hi : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑U := by
      rintro ⟨x,y⟩ h1 ⟨z,w⟩ h2 he
      simp only [U,F,mem_coe,mem_filter,f] at h1 h2
      dsimp at he
      exact Prod.ext he (show y = w by omega)
    change U.card ≤ _
    rw [← card_image_iff.mpr hi]
    apply short_matches t h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2
    intro x hx
    obtain ⟨⟨z,w⟩,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨hF,hsub⟩ := mem_filter.mp hw
    obtain ⟨hP,hlt⟩ := mem_filter.mp hF
    obtain ⟨hp',he⟩ := mem_filter.mp hP
    obtain ⟨hz,hw⟩ := mem_product.mp hp'
    have he' : z+h = w := by dsimp [f] at hsub; dsimp at hlt; omega
    change _ ≤ z ∧ z+h ≤ _ ∧ front t z = front t (z+h)
    rw [he']
    exact ⟨(ha z hz).1,(ha w hw).2.le,congrArg Prod.snd he⟩
  have hF : F.card ≤ 903*H^2 := by
    rw [card_eq_sum_card_fiberwise hm]
    refine (sum_le_card_nsmul _ _ _ hf).trans ?_
    rw [Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel]
    apply le_of_eq; ring
  have hA : A.card ≤ 100*H^2 := by
    simpa using card_le_card (show A ⊆ range (100*H^2) from fun x hx => mem_range.mpr (ha x hx).2)
  have hu : P ⊆ F ∪ F.image Prod.swap ∪ A.image (fun x => (x,x)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    rcases lt_trichotomy x y with hlt|heq|hlt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hlt⟩))
    · subst y; exact mem_union_right _ (mem_image_of_mem _ hx)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(y,x),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,he.symm⟩,hlt⟩,rfl⟩))
  refine (card_le_card hu).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hF (card_image_le.trans hF)))
    (card_image_le.trans hA)).trans ?_
  change 903*H^2+903*H^2+100*H^2 ≤ 1906*H^2
  omega
-- Adapted from @bigdegenenergy, sum_sq_fiber_eq_card_pairs (LTS Wiki #2317552).
-- https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/proofs/Erdos604.erdos_604.variants.average.R3.H1.lean#L50-L66
private lemma sum_sq_fiber_eq_card_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∑ r ∈ s.image f, #{y ∈ s | f y = r} ^ 2 =
      #((s ×ˢ s).filter fun p => f p.1 = f p.2) := by
  let E := (s ×ˢ s).filter fun p => f p.1 = f p.2
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1)
    (s := E) (t := s.image f) (fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).1
      exact Finset.mem_image_of_mem f (Finset.mem_product.mp hp').1)
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hprod : {p ∈ E | f p.1 = r} = {y ∈ s | f y = r} ×ˢ {z ∈ s | f z = r} := by
    ext ⟨y, z⟩
    simp only [E, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨hy, hz⟩, hfz⟩, hfy⟩ => ⟨⟨hy, hfy⟩, ⟨hz, hfz.symm.trans hfy⟩⟩,
      fun ⟨⟨hy, hfy⟩, ⟨hz, hfz⟩⟩ => ⟨⟨⟨hy, hz⟩, hfy.trans hfz.symm⟩, hfy⟩⟩
  rw [hprod, Finset.card_product, sq]

private def fours (n : ℕ) := (Nat.digits 10 n).count 4

private lemma more (q i : ℕ) (hi : i < 10) :
    fours (i + 10*q) = fours q + if i = 4 then 1 else 0 := by
  by_cases h : i+10*q = 0
  · have : i = 0 := by omega
    have : q = 0 := by omega
    simp_all
  unfold fours
  rw [Nat.digits_eq_cons_digits_div (by decide) h,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hi,zero_add]
  simp [List.count_cons]

private lemma fewer (n k : ℕ) : fours (n/10^k) ≤ fours n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    have hc := more ((n/10^k)/10) ((n/10^k)%10) (Nat.mod_lt _ (by decide))
    rw [Nat.mod_add_div] at hc
    omega

private noncomputable def wt (m : ℕ) : ℝ := (1/2:ℝ)^fours m

private theorem polynomial (d : ℕ) : ∑ m ∈ range (10^d), wt m = (19/2:ℝ)^d := by
  induction d with
  | zero => simp [wt,fours]
  | succ d ih =>
    let P := range (10^d) ×ˢ range 10
    let f := fun z : ℕ × ℕ => z.2 + 10*z.1
    have he : (∑ z ∈ P, wt (f z)) = ∑ m ∈ range (10^(d+1)), wt m := by
      refine sum_bij (fun z _ => f z) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨q,i⟩ h
        simp only [P,mem_product,mem_range] at h
        rw [mem_range,pow_succ]
        dsimp [f]; omega
      · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
        simp only [P,mem_product,mem_range] at hx hy
        dsimp [f] at h
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · intro n hn
        rw [mem_range,pow_succ] at hn
        exact ⟨(n/10,n%10),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
          mem_range.mpr (Nat.mod_lt _ (by decide))⟩,Nat.mod_add_div n 10⟩
    rw [← he,show P = range (10^d) ×ˢ range 10 from rfl,sum_product,pow_succ,← ih,sum_mul]
    refine sum_congr rfl fun q _ => ?_
    have hs : (∑ i ∈ range 10, (1/2:ℝ)^(if i = 4 then 1 else 0 : ℕ)) = 19/2 := by
      norm_num [sum_range_succ]
    rw [← hs,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [f,wt,more q i (mem_range.mp hi),pow_add]

private def scarce (d : ℕ) := (range (10^d)).filter fun m => fours m ≤ 9

private lemma scarce_bound (d : ℕ) : ((scarce d).card : ℝ) ≤ 512*(19/2:ℝ)^d := by
  rw [← polynomial,mul_sum]
  calc
    _ = ∑ _m ∈ scarce d, (1:ℝ) := by simp
    _ ≤ ∑ m ∈ scarce d, (512:ℝ)*wt m := by
      refine sum_le_sum fun m hm => ?_
      have h0 := (mem_filter.mp hm).2
      have h : (1/2:ℝ)^9 ≤ wt m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h0
      norm_num at h
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; unfold wt; positivity)

private def pool (t : ℕ) :=
  (Ico ((10^t)^2) (100*(10^t)^2)).filter fun x => fours (front t x) ≤ 9

private lemma pool_range (t x : ℕ) (hx : x ∈ pool t) :
    (10^t)^2 ≤ x ∧ x < 100*(10^t)^2 := mem_Ico.mp (mem_filter.mp hx).1

private lemma cauchy (A : Finset ℕ) (f : ℕ → ℕ × ℕ) :
    A.card^2 ≤ (A.image f).card * ((A ×ˢ A).filter fun p => f p.1 = f p.2).card := by
  rw [← sum_sq_fiber_eq_card_pairs]
  have hc := sum_mul_sq_le_sq_mul_sq (A.image f) (fun _ => (1:ℕ))
    (fun r => (A.filter fun y => f y = r).card)
  have hm : Set.MapsTo f ↑A ↑(A.image f) := fun _ h => mem_image_of_mem f h
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    ← card_eq_sum_card_fiberwise hm] using hc

-- The scale runs through all powers of 100. This estimate does not assume H1 or H2.
theorem scarcity (t : ℕ) : ((pool t).card : ℝ) ≤ 31000 * 98^t := by
  have hs : (pool t).image (key t) ⊆ range (100*10^t) ×ˢ scarce (t+1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hh := pool_range t x hx
    have h0 := front_range ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hh.1)
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^t)).mpr (by
        rw [mul_assoc,← sq]; exact hh.2))
    · exact mem_filter.mpr ⟨mem_range.mpr h0.2,(mem_filter.mp hx).2⟩
  have hi := card_le_card hs
  rw [card_product,card_range] at hi
  have h := (cauchy (pool t) (key t)).trans (Nat.mul_le_mul hi (pair_count _ (pool_range t)))
  have hc : ((pool t).card : ℝ)^2 ≤
      100*10^t*((scarce (t+1)).card:ℝ) * (1906*(10^t)^2) := by exact_mod_cast h
  have he : ((pool t).card : ℝ)^2 ≤ (31000 * 98^t)^2 := by
    calc
      _ ≤ _ := hc
      _ ≤ 100*10^t*(512*(19/2:ℝ)^(t+1)) * (1906*(10^t)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scarce_bound _) (by positivity))
          (by positivity)
      _ = 927078400 * (9500:ℝ)^t := by
        rw [pow_succ,show (9500:ℝ) = 10^3*(19/2) by norm_num,mul_pow,
          ← pow_mul (10:ℝ) 3 t,mul_comm 3 t,pow_mul (10:ℝ) t 3]
        ring
      _ ≤ (31000 * 98^t)^2 := by
        rw [mul_pow,← pow_mul,mul_comm t 2,pow_mul]
        exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
  nlinarith [show (0:ℝ) ≤ 31000 * 98^t by positivity]

/-- A geometric bound for the exceptional fraction, with no moment assumptions. -/
theorem few_fours (t : ℕ) :
    ((Ico (100^t) (100^(t+1))).filter fun k => (Nat.digits 10 k.factorial).count 4 ≤ 9).card ≤
      31000 * 98^t := by
  have e : (10^t)^2 = 100^t := by rw [←pow_mul,mul_comm t,pow_mul]; rfl
  refine le_trans (card_le_card (t:=pool t) ?_) (by exact_mod_cast scarcity t)
  intro k hk
  obtain ⟨hl,hu⟩ := mem_filter.mp hk
  rw [pow_succ',← e] at hl
  exact mem_filter.mpr ⟨hl,(fewer k.factorial _).trans hu⟩

private def rest (t x : ℕ) := (Nat.digits 10 x.factorial).reverse.drop (t+1)
private noncomputable def w (t x : ℕ) := (1/2:ℝ)^(((rest t x).take (1024*t)).count 4)
private noncomputable def v (t x : ℕ) := (1/2:ℝ)^((((rest t x).drop (1024*t)).take (1024*t)).count 4)

private lemma split_count (l : List ℕ) (r : ℕ) :
    (l.take r).count 4 + (l.drop r).count 4 = l.count 4 := by
  rw [← List.count_append,List.take_append_drop]

private lemma heavy {x : ℕ} (hx : fours x.factorial ≤ 9) (t : ℕ) :
    (1/512:ℝ) ≤ w t x * v t x := by
  have h := split_count (Nat.digits 10 x.factorial).reverse (t+1)
  rw [List.count_reverse] at h
  have h' : (rest t x).count 4 ≤ 9 := by unfold fours at hx; unfold rest; omega
  have h1 := split_count (rest t x) (1024*t)
  have h2 := split_count ((rest t x).drop (1024*t)) (1024*t)
  unfold w v
  rw [← pow_add,show (1/512:ℝ) = (1/2:ℝ)^9 by norm_num]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma moments (h1 : H1) (h2 : H2) {t : ℕ} (ht : 2 ≤ t) :
    (∑ x ∈ pool t, w t x * v t x) < 1/512 := by
  have ha : 4096 * (49/5:ℝ)^t * (∑ x ∈ pool t, w t x) ≤ (pool t).card := h1 t ht
  have hb : 4096 * (10:ℝ)^t * (∑ x ∈ pool t, w t x*v t x) ≤ ∑ x ∈ pool t, w t x := h2 t ht
  have hu := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4096*(49/5:ℝ)^t)).trans
    (ha.trans (scarcity t))
  rw [← mul_assoc,mul_mul_mul_comm,← mul_pow,show (49/5:ℝ)*10 = 98 by norm_num] at hu
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (4096:ℝ)*4096*98^t)
  exact hu.trans_lt (by nlinarith [show (0:ℝ) < 98^t by positivity])

private lemma no_large (h1 : H1) (h2 : H2) {x : ℕ} (hx : 10000 ≤ x) :
    9 < fours x.factorial := by
  by_contra! h
  let t := Nat.log 100 x
  have ht : 2 ≤ t := Nat.le_log_of_pow_le (by decide) hx
  have hs : (10^t)^2 = 100^t := by rw [←pow_mul,mul_comm t,pow_mul]; rfl
  have hx' : x ∈ pool t := by
    apply mem_filter.mpr
    constructor
    · rw [mem_Ico,hs,mul_comm 100,← pow_succ]
      exact ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩
    · exact (fewer _ _).trans h
  have hu := single_le_sum (f:=fun y => w t y * v t y)
    (fun _ _ => by unfold w v; positivity) hx'
  exact (moments h1 h2 ht).not_ge ((heavy h t).trans hu)
private def table : ℕ := 28030561284620476189457625808173613526517924950091915477320070222418736336876698444508574838289333636979679049272941088128921405152953387679762202626471909914875718235798008489767816969817092441191886192917104476902448910346458223671724417150102454608024349380878350865351823307865831978932892487337979226155852022728558084645024744251929449005253721486245344833086493822085239282734018357628129902338869048484912096931585545375652754534417145042184197586784064346073308651539315440821762666445550154935693798115548067392157242344272464169342392294304581117885510023759920567719926835004800807993600

private lemma peel (x : ℕ) : fours x = fours (x/10) + if x%10 = 4 then 1 else 0 := by
  have h := more (x/10) (x%10) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_add_div] at h
  exact h

private def hit (n : ℕ) := if n%10 = 4 then 1 else 0
private def triple (n : ℕ) := hit (n/100) + hit (n/10) + hit n
private def read3 (n : ℕ) := (table >>> (2*(n%1000))) % 4

set_option maxRecDepth 4000 in
private lemma read3_ok (n : ℕ) : read3 n = triple n := by
  have h : ∀ i : Fin 1000, (table >>> (2*i.val))%4 = triple i.val := by decide +kernel
  refine (h ⟨n%1000,Nat.mod_lt _ (by decide)⟩).trans ?_
  change triple (n%1000) = triple n
  unfold triple hit
  have e1 : n%1000/100%10 = n/100%10 := by omega
  have e2 : n%1000/10%10 = n/10%10 := by omega
  have e3 : n%1000%10 = n%10 := by omega
  rw [e1,e2,e3]

private lemma group3 (n : ℕ) : fours n = fours (n/1000) + read3 n := by
  rw [read3_ok,peel,peel (n/10),peel (n/10/10)]
  simp only [triple,hit,Nat.div_div_eq_div_mul,add_assoc]

private def scan : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else read3 n + scan k (n/1000)

private lemma scan_eq {k n : ℕ} (h : n < 1000^k) : scan k n = fours n := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at h; simp [show n=0 by omega,scan,fours]
  | succ k ih =>
    rw [pow_succ] at h
    rw [scan]
    split
    · subst n; simp [fours]
    · rw [ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr h),add_comm,← group3]

set_option maxRecDepth 6000 in
private theorem first_cases (x : ℕ) (hx : x < 117) : fours x.factorial ≠ 9 := by
  have h : ∀ i : Fin 117, scan 65 i.val.factorial ≠ 9 := by decide +kernel
  have hs : x.factorial < 1000^65 := (Nat.factorial_le (show x ≤ 116 by omega)).trans_lt (by decide +kernel)
  rw [← scan_eq hs]
  exact h ⟨x,hx⟩

private def enough : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, b, x =>
    let a := read3 x
    if b ≤ a then true else enough k (b-a) (x/1000)

private lemma enough_ok {k b x : ℕ} (h : enough k b x) : b ≤ fours x := by
  induction k generalizing b x with
  | zero => simp [enough] at h
  | succ k ih =>
    rw [group3]
    simp only [enough] at h
    split at h
    · omega
    · have := ih h
      omega

private lemma mod_fours (k x : ℕ) : fours (x%10^k) ≤ fours x := by
  induction k generalizing x with
  | zero => rw [pow_zero,Nat.mod_one]; simp [fours]
  | succ k ih =>
    rw [pow_succ',peel,peel x,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    exact Nat.add_le_add_right (ih _) _

-- The window position is just a search heuristic. The inequality holds
-- for every choice of starting position, regardless of the trailing zeros.
private def inspect (n m : ℕ) := enough 100 10 ((m / 10^(n/4)) % 10^300)

private def verify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, m => inspect n m && verify k (n+1) ((n+1)*m)

private def Zone (a b : ℕ) := ∀ n, a ≤ n → n < b → 10 ≤ fours n.factorial

private lemma verify_ok (k n : ℕ) (h : verify k n n.factorial) : Zone n (n+k) := by
  induction k generalizing n with
  | zero => intro i hl hu; omega
  | succ k ih =>
    rw [verify,Bool.and_eq_true,← Nat.factorial_succ] at h
    intro i hi hu
    rcases eq_or_lt_of_le hi with rfl|hl
    · exact (enough_ok h.1).trans ((mod_fours _ _).trans (fewer _ _))
    · exact ih _ h.2 _ hl (by omega)

private lemma combine {a b c : ℕ} (u : Zone a b) (v : Zone b c) : Zone a c := by
  intro n hl hu
  rcases lt_or_ge n b with h|h
  · exact u n hl h
  · exact v n h hu

private def block : ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x.ascFactorial n
  | k+1, x, n => block k x (n/2) * block k (x+n/2) (n-n/2)

private lemma block_eq (k x n : ℕ) : block k x n = x.ascFactorial n := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rw [block,ih,ih,Nat.ascFactorial_mul_ascFactorial,Nat.add_sub_of_le (by omega)]

private lemma checked {a b : ℕ} (h : verify (b-a) a (block 8 1 a)) : Zone a b := by
  rw [block_eq,Nat.one_ascFactorial] at h
  intro i hi hu
  exact verify_ok _ _ h i hi (by omega)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem through : Zone 117 32769 := by
  have u0 : Zone 117 309 := checked (by decide +kernel)
  have u1 : Zone 309 501 := checked (by decide +kernel)
  have u2 : Zone 501 693 := checked (by decide +kernel)
  have u3 : Zone 693 885 := checked (by decide +kernel)
  have u4 : Zone 885 1077 := checked (by decide +kernel)
  have u5 : Zone 1077 1269 := checked (by decide +kernel)
  have u6 : Zone 1269 1461 := checked (by decide +kernel)
  have u7 : Zone 1461 1653 := checked (by decide +kernel)
  have u8 : Zone 1653 1845 := checked (by decide +kernel)
  have u9 : Zone 1845 2037 := checked (by decide +kernel)
  have u10 : Zone 2037 2229 := checked (by decide +kernel)
  have u11 : Zone 2229 2421 := checked (by decide +kernel)
  have u12 : Zone 2421 2613 := checked (by decide +kernel)
  have u13 : Zone 2613 2805 := checked (by decide +kernel)
  have u14 : Zone 2805 2997 := checked (by decide +kernel)
  have u15 : Zone 2997 3189 := checked (by decide +kernel)
  have u16 : Zone 3189 3381 := checked (by decide +kernel)
  have u17 : Zone 3381 3573 := checked (by decide +kernel)
  have u18 : Zone 3573 3765 := checked (by decide +kernel)
  have u19 : Zone 3765 3957 := checked (by decide +kernel)
  have u20 : Zone 3957 4149 := checked (by decide +kernel)
  have u21 : Zone 4149 4341 := checked (by decide +kernel)
  have u22 : Zone 4341 4533 := checked (by decide +kernel)
  have u23 : Zone 4533 4725 := checked (by decide +kernel)
  have u24 : Zone 4725 4917 := checked (by decide +kernel)
  have u25 : Zone 4917 5109 := checked (by decide +kernel)
  have u26 : Zone 5109 5301 := checked (by decide +kernel)
  have u27 : Zone 5301 5493 := checked (by decide +kernel)
  have u28 : Zone 5493 5685 := checked (by decide +kernel)
  have u29 : Zone 5685 5877 := checked (by decide +kernel)
  have u30 : Zone 5877 6069 := checked (by decide +kernel)
  have u31 : Zone 6069 6261 := checked (by decide +kernel)
  have u32 : Zone 6261 6453 := checked (by decide +kernel)
  have u33 : Zone 6453 6645 := checked (by decide +kernel)
  have u34 : Zone 6645 6837 := checked (by decide +kernel)
  have u35 : Zone 6837 7029 := checked (by decide +kernel)
  have u36 : Zone 7029 7221 := checked (by decide +kernel)
  have u37 : Zone 7221 7413 := checked (by decide +kernel)
  have u38 : Zone 7413 7605 := checked (by decide +kernel)
  have u39 : Zone 7605 7797 := checked (by decide +kernel)
  have u40 : Zone 7797 7989 := checked (by decide +kernel)
  have u41 : Zone 7989 8181 := checked (by decide +kernel)
  have u42 : Zone 8181 8373 := checked (by decide +kernel)
  have u43 : Zone 8373 8565 := checked (by decide +kernel)
  have u44 : Zone 8565 8757 := checked (by decide +kernel)
  have u45 : Zone 8757 8949 := checked (by decide +kernel)
  have u46 : Zone 8949 9141 := checked (by decide +kernel)
  have u47 : Zone 9141 9333 := checked (by decide +kernel)
  have u48 : Zone 9333 9525 := checked (by decide +kernel)
  have u49 : Zone 9525 9717 := checked (by decide +kernel)
  have u50 : Zone 9717 9909 := checked (by decide +kernel)
  have u51 : Zone 9909 10101 := checked (by decide +kernel)
  have u52 : Zone 10101 10293 := checked (by decide +kernel)
  have u53 : Zone 10293 10485 := checked (by decide +kernel)
  have u54 : Zone 10485 10677 := checked (by decide +kernel)
  have u55 : Zone 10677 10869 := checked (by decide +kernel)
  have u56 : Zone 10869 11061 := checked (by decide +kernel)
  have u57 : Zone 11061 11253 := checked (by decide +kernel)
  have u58 : Zone 11253 11445 := checked (by decide +kernel)
  have u59 : Zone 11445 11637 := checked (by decide +kernel)
  have u60 : Zone 11637 11829 := checked (by decide +kernel)
  have u61 : Zone 11829 12021 := checked (by decide +kernel)
  have u62 : Zone 12021 12213 := checked (by decide +kernel)
  have u63 : Zone 12213 12405 := checked (by decide +kernel)
  have u64 : Zone 12405 12597 := checked (by decide +kernel)
  have u65 : Zone 12597 12789 := checked (by decide +kernel)
  have u66 : Zone 12789 12981 := checked (by decide +kernel)
  have u67 : Zone 12981 13173 := checked (by decide +kernel)
  have u68 : Zone 13173 13365 := checked (by decide +kernel)
  have u69 : Zone 13365 13557 := checked (by decide +kernel)
  have u70 : Zone 13557 13749 := checked (by decide +kernel)
  have u71 : Zone 13749 13941 := checked (by decide +kernel)
  have u72 : Zone 13941 14133 := checked (by decide +kernel)
  have u73 : Zone 14133 14325 := checked (by decide +kernel)
  have u74 : Zone 14325 14517 := checked (by decide +kernel)
  have u75 : Zone 14517 14709 := checked (by decide +kernel)
  have u76 : Zone 14709 14901 := checked (by decide +kernel)
  have u77 : Zone 14901 15093 := checked (by decide +kernel)
  have u78 : Zone 15093 15285 := checked (by decide +kernel)
  have u79 : Zone 15285 15477 := checked (by decide +kernel)
  have u80 : Zone 15477 15669 := checked (by decide +kernel)
  have u81 : Zone 15669 15861 := checked (by decide +kernel)
  have u82 : Zone 15861 16053 := checked (by decide +kernel)
  have u83 : Zone 16053 16245 := checked (by decide +kernel)
  have u84 : Zone 16245 16437 := checked (by decide +kernel)
  have u85 : Zone 16437 16629 := checked (by decide +kernel)
  have u86 : Zone 16629 16821 := checked (by decide +kernel)
  have u87 : Zone 16821 17013 := checked (by decide +kernel)
  have u88 : Zone 17013 17205 := checked (by decide +kernel)
  have u89 : Zone 17205 17397 := checked (by decide +kernel)
  have u90 : Zone 17397 17589 := checked (by decide +kernel)
  have u91 : Zone 17589 17781 := checked (by decide +kernel)
  have u92 : Zone 17781 17973 := checked (by decide +kernel)
  have u93 : Zone 17973 18165 := checked (by decide +kernel)
  have u94 : Zone 18165 18357 := checked (by decide +kernel)
  have u95 : Zone 18357 18549 := checked (by decide +kernel)
  have u96 : Zone 18549 18741 := checked (by decide +kernel)
  have u97 : Zone 18741 18933 := checked (by decide +kernel)
  have u98 : Zone 18933 19125 := checked (by decide +kernel)
  have u99 : Zone 19125 19317 := checked (by decide +kernel)
  have u100 : Zone 19317 19509 := checked (by decide +kernel)
  have u101 : Zone 19509 19701 := checked (by decide +kernel)
  have u102 : Zone 19701 19893 := checked (by decide +kernel)
  have u103 : Zone 19893 20085 := checked (by decide +kernel)
  have u104 : Zone 20085 20277 := checked (by decide +kernel)
  have u105 : Zone 20277 20469 := checked (by decide +kernel)
  have u106 : Zone 20469 20661 := checked (by decide +kernel)
  have u107 : Zone 20661 20853 := checked (by decide +kernel)
  have u108 : Zone 20853 21045 := checked (by decide +kernel)
  have u109 : Zone 21045 21237 := checked (by decide +kernel)
  have u110 : Zone 21237 21429 := checked (by decide +kernel)
  have u111 : Zone 21429 21621 := checked (by decide +kernel)
  have u112 : Zone 21621 21813 := checked (by decide +kernel)
  have u113 : Zone 21813 22005 := checked (by decide +kernel)
  have u114 : Zone 22005 22197 := checked (by decide +kernel)
  have u115 : Zone 22197 22389 := checked (by decide +kernel)
  have u116 : Zone 22389 22581 := checked (by decide +kernel)
  have u117 : Zone 22581 22773 := checked (by decide +kernel)
  have u118 : Zone 22773 22965 := checked (by decide +kernel)
  have u119 : Zone 22965 23157 := checked (by decide +kernel)
  have u120 : Zone 23157 23349 := checked (by decide +kernel)
  have u121 : Zone 23349 23541 := checked (by decide +kernel)
  have u122 : Zone 23541 23733 := checked (by decide +kernel)
  have u123 : Zone 23733 23925 := checked (by decide +kernel)
  have u124 : Zone 23925 24117 := checked (by decide +kernel)
  have u125 : Zone 24117 24309 := checked (by decide +kernel)
  have u126 : Zone 24309 24501 := checked (by decide +kernel)
  have u127 : Zone 24501 24693 := checked (by decide +kernel)
  have u128 : Zone 24693 24885 := checked (by decide +kernel)
  have u129 : Zone 24885 25077 := checked (by decide +kernel)
  have u130 : Zone 25077 25269 := checked (by decide +kernel)
  have u131 : Zone 25269 25461 := checked (by decide +kernel)
  have u132 : Zone 25461 25653 := checked (by decide +kernel)
  have u133 : Zone 25653 25845 := checked (by decide +kernel)
  have u134 : Zone 25845 26037 := checked (by decide +kernel)
  have u135 : Zone 26037 26229 := checked (by decide +kernel)
  have u136 : Zone 26229 26421 := checked (by decide +kernel)
  have u137 : Zone 26421 26613 := checked (by decide +kernel)
  have u138 : Zone 26613 26805 := checked (by decide +kernel)
  have u139 : Zone 26805 26997 := checked (by decide +kernel)
  have u140 : Zone 26997 27189 := checked (by decide +kernel)
  have u141 : Zone 27189 27381 := checked (by decide +kernel)
  have u142 : Zone 27381 27573 := checked (by decide +kernel)
  have u143 : Zone 27573 27765 := checked (by decide +kernel)
  have u144 : Zone 27765 27957 := checked (by decide +kernel)
  have u145 : Zone 27957 28149 := checked (by decide +kernel)
  have u146 : Zone 28149 28341 := checked (by decide +kernel)
  have u147 : Zone 28341 28533 := checked (by decide +kernel)
  have u148 : Zone 28533 28725 := checked (by decide +kernel)
  have u149 : Zone 28725 28917 := checked (by decide +kernel)
  have u150 : Zone 28917 29109 := checked (by decide +kernel)
  have u151 : Zone 29109 29301 := checked (by decide +kernel)
  have u152 : Zone 29301 29493 := checked (by decide +kernel)
  have u153 : Zone 29493 29685 := checked (by decide +kernel)
  have u154 : Zone 29685 29877 := checked (by decide +kernel)
  have u155 : Zone 29877 30069 := checked (by decide +kernel)
  have u156 : Zone 30069 30261 := checked (by decide +kernel)
  have u157 : Zone 30261 30453 := checked (by decide +kernel)
  have u158 : Zone 30453 30645 := checked (by decide +kernel)
  have u159 : Zone 30645 30837 := checked (by decide +kernel)
  have u160 : Zone 30837 31029 := checked (by decide +kernel)
  have u161 : Zone 31029 31221 := checked (by decide +kernel)
  have u162 : Zone 31221 31413 := checked (by decide +kernel)
  have u163 : Zone 31413 31605 := checked (by decide +kernel)
  have u164 : Zone 31605 31797 := checked (by decide +kernel)
  have u165 : Zone 31797 31989 := checked (by decide +kernel)
  have u166 : Zone 31989 32181 := checked (by decide +kernel)
  have u167 : Zone 32181 32373 := checked (by decide +kernel)
  have u168 : Zone 32373 32565 := checked (by decide +kernel)
  have u169 : Zone 32565 32757 := checked (by decide +kernel)
  have u170 : Zone 32757 32769 := checked (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine u0 u1) (combine u2 (combine u3 u4))) (combine (combine u5 u6) (combine u7 (combine u8 u9)))) (combine (combine (combine u10 u11) (combine u12 (combine u13 u14))) (combine (combine u15 (combine u16 u17)) (combine u18 (combine u19 u20))))) (combine (combine (combine (combine u21 u22) (combine u23 (combine u24 u25))) (combine (combine u26 u27) (combine u28 (combine u29 u30)))) (combine (combine (combine u31 u32) (combine u33 (combine u34 u35))) (combine (combine u36 (combine u37 u38)) (combine u39 (combine u40 u41)))))) (combine (combine (combine (combine (combine u42 u43) (combine u44 (combine u45 u46))) (combine (combine u47 u48) (combine u49 (combine u50 u51)))) (combine (combine (combine u52 u53) (combine u54 (combine u55 u56))) (combine (combine u57 (combine u58 u59)) (combine u60 (combine u61 u62))))) (combine (combine (combine (combine u63 u64) (combine u65 (combine u66 u67))) (combine (combine u68 (combine u69 u70)) (combine u71 (combine u72 u73)))) (combine (combine (combine u74 u75) (combine u76 (combine u77 u78))) (combine (combine u79 (combine u80 u81)) (combine u82 (combine u83 u84))))))) (combine (combine (combine (combine (combine (combine u85 u86) (combine u87 (combine u88 u89))) (combine (combine u90 u91) (combine u92 (combine u93 u94)))) (combine (combine (combine u95 u96) (combine u97 (combine u98 u99))) (combine (combine u100 (combine u101 u102)) (combine u103 (combine u104 u105))))) (combine (combine (combine (combine u106 u107) (combine u108 (combine u109 u110))) (combine (combine u111 (combine u112 u113)) (combine u114 (combine u115 u116)))) (combine (combine (combine u117 u118) (combine u119 (combine u120 u121))) (combine (combine u122 (combine u123 u124)) (combine u125 (combine u126 u127)))))) (combine (combine (combine (combine (combine u128 u129) (combine u130 (combine u131 u132))) (combine (combine u133 u134) (combine u135 (combine u136 u137)))) (combine (combine (combine u138 u139) (combine u140 (combine u141 u142))) (combine (combine u143 (combine u144 u145)) (combine u146 (combine u147 u148))))) (combine (combine (combine (combine u149 u150) (combine u151 (combine u152 u153))) (combine (combine u154 (combine u155 u156)) (combine u157 (combine u158 u159)))) (combine (combine (combine u160 u161) (combine u162 (combine u163 u164))) (combine (combine u165 (combine u166 u167)) (combine u168 (combine u169 u170))))))))

theorem initial (k : ℕ) (hk : k ≤ 32768) : (Nat.digits 10 k.factorial).count 4 ≠ 9 := by
  rcases lt_or_ge k 117 with h|h
  · exact first_cases k h
  · have hh := through k h (by omega)
    exact (show 9 < fours k.factorial from hh).ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072178.main := by
  intro h1 h2 k
  rcases le_or_gt k 32768 with h|h
  · exact initial k h
  · exact (no_large h1 h2 (x:=k) (by omega)).ne'

end OMA.R_oeis_a072178_R1
