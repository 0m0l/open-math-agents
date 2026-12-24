import OMAStatements.S_arxiv_2007_08565

-- Reduction arxiv-2007.08565.R2 of Motives of melonic graphs
-- Credit: @Cameron-Lyons

/- Log-concavity from a bound at a marked parallel join.

The three coordinate normalization and the flag viewpoint are inspired by
Left to Solve notes 2539685 and 2539848 respectively.
All proofs here are new. No external formal result is assumed.

Theorems controlled and sparse are unconditional. The first part of the
file proves a curvature bound for repeated multiplication by X+2. The
second marks one active parallel node, represents its three incident
branches by nonnegative polynomial triples and sums its slope over all
marks. Rerooting works even when some nodes are frozen to their slope
or constant rules. This permits induction on the number of active nodes.
The only remaining estimates are H1 and H2 at the end of the file. -/

namespace OMA.R_arxiv_2007_08565_R2

open OMA.S_arxiv_2007_08565 Finset Polynomial

/-- The new quadratic estimate is propagated by an extra factor X + 2.
Here a is coefficient k and w is coefficient k-1 before multiplication.
The two unscaled curvatures s and t enter with weights 2 and 1. -/
theorem raise_curvature {n k D a w s t : ℝ}
    (hn : 1 < n) (hk : k ≤ n) (hd : 0 ≤ D)
    (hs : n*(n-1)*s ≤ D*(n-k)*(n-k-1)*a)
    (ht : n*(n-1)*t ≤ D*(n-k+1)*(n-k)*w)
    (hw : (n-k+1)*w ≤ 2*k*a) :
    (n+1)*n*(2*s+t) ≤ D*(n+1-k)*(n-k)*(2*a+w) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  have c : 0 ≤ 2*D*(n-k) := mul_nonneg (by positivity) (sub_nonneg.mpr hk)
  have hu := mul_le_mul_of_nonneg_left (show n*(n-1)*(2*s+t) ≤
      D*(n-k)*(n-k-1)*(2*a) + D*(n-k+1)*(n-k)*w by linarith only [hs,ht])
      (show 0 ≤ n+1 by linarith)
  linarith only [hu,mul_le_mul_of_nonneg_left hw c]

theorem square_criterion {n i D a b c : ℝ}
    (hi : 0 < i) (hni : i < n) (hn : 1 < n)
    (hd : 0 ≤ D) (ha : 0 ≤ a)
    (hs : (n-i+1)*a ≤ 2*i*b)
    (hk : n*(n-1)*(4*i*(i+1)*c - 4*(n-i)*i*b + (n-i+1)*(n-i)*a)
       ≤ D*(n-i+1)*(n-i)*a) :
    n*(n-1)*(n-i+1)*(i+1)*a*c ≤ (n*(n-1)+D)*(n-i)*i*b^2 := by
  have hn' : 0 < n := by linarith
  have hl : 0 < n-i := sub_pos.mpr hni
  have he := pow_le_pow_left₀ (show 0 ≤ (n-i+1)*a by positivity) hs 2
  have hq := mul_le_mul_of_nonneg_left he (show 0 ≤ D*(n-i) by positivity)
  have hz := mul_nonneg (show 0 ≤ n*(n-1)*(n-i) from
    mul_nonneg (mul_nonneg hn'.le (by linarith)) hl.le) (sq_nonneg (2*i*b-(n-i+1)*a))
  apply le_of_mul_le_mul_left _ (show 0 < 4*i by positivity)
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ (n-i+1)*a by positivity), hq, hz]

theorem good_index {n i D a b c : ℝ}
    (hi : 0 < i) (hni : i < n) (hn : 1 < n)
    (hcut : D*i*(n-i) ≤ n*(n-1)*(n+1))
    (h : n*(n-1)*(n-i+1)*(i+1)*a*c ≤ (n*(n-1)+D)*(n-i)*i*b^2) :
    a*c ≤ b^2 := by
  have hn' : 0 < n := by linarith
  have hx := sub_pos.mpr hni
  have hy := sub_pos.mpr hn
  apply le_of_mul_le_mul_left _ (show 0 < n*(n-1)*(n-i+1)*(i+1) by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hcut (sq_nonneg b)]

theorem lift_at (f g : ℕ → ℝ) (D : ℝ) (n : ℕ) (hD : 0 ≤ D)
    (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*f (i+1) ≤ (n-(i:ℝ))*f i ∧
      (n-(i:ℝ))*f i ≤ 2*((i:ℝ)+1)*f (i+1))
    (hg0 : g 0 = 2*f 0) (hg : ∀ i, g (i+1) = 2*f (i+1)+f i)
    (hK : ∀ k : ℕ, k < n →
       (n:ℝ)*(n-1:ℝ)*(4*(k+1:ℝ)*(k+2:ℝ)*f (k+2) - 4*(n-k-1:ℝ)*(k+1:ℝ)*f (k+1) +
          (n-k:ℝ)*(n-k-1:ℝ)*f k) ≤ D*(n-k:ℝ)*(n-k-1:ℝ)*f k)
    (k : ℕ) (hk : k < n + 1) :
    (n+1:ℝ)*n*(4*(k+1:ℝ)*(k+2:ℝ)*g (k+2) - 4*(n+1-k-1:ℝ)*(k+1:ℝ)*g (k+1) +
        (n+1-k:ℝ)*(n+1-k-1:ℝ)*g k) ≤ D*(n+1-k:ℝ)*(n+1-k-1:ℝ)*g k := by
  let w := g k - 2*f k
  have hprev : ((n:ℝ)-k+1)*w ≤ 2*k*f k ∧
      (n:ℝ)*(n-1:ℝ)*(4*k*(k+1:ℝ)*f (k+1) - 4*(n-k:ℝ)*k*f k +
            (n-k+1:ℝ)*(n-k:ℝ)*w) ≤ D*(n-k+1:ℝ)*(n-k:ℝ)*w := by
    unfold w
    cases k with
    | zero => simp [hg0]
    | succ i =>
        rw [hg i, add_sub_cancel_left]
        push_cast
        constructor
        · linarith only [(hs i).2]
        · linarith only [hK i (by omega)]
  have hw : g k = 2*f k + w := by unfold w; ring
  rw [hg (k+1),hg k,hw]
  by_cases h : k = n
  · subst k
    have hs1 := (hs n).1
    have e1 : f (n+1) = 0 := by
      have : (0:ℝ) < n + 1 := by positivity
      nlinarith [hf (n+1)]
    have hs2 := (hs (n+1)).1
    rw [e1,mul_zero] at hs2
    have e2 : f (n+2) = 0 := by
      have : (0:ℝ) < (↑(n+1):ℝ) + 1 := by positivity
      nlinarith [hf (n+2)]
    rw [e1,e2]
    apply le_of_eq
    ring
  by_cases hn : 1 < n
  · have eqn := raise_curvature (n := n) (k := k) (a := f k) (w := w)
      (by exact_mod_cast hn) (by exact_mod_cast show k ≤ n by omega) hD
      (hK k (by omega)) hprev.2 hprev.1
    linarith only [eqn]
  · obtain rfl : n = 1 := by omega
    obtain rfl : k = 0 := by omega
    have h2 : f 2 = 0 := by
      have h1 := (hs 1).1
      norm_num at h1
      linarith [hf 2]
    unfold w
    rw [hg0]
    norm_num [h2]
    linarith only [mul_nonneg hD (hf 0)]

theorem lift_sandwich (f g : ℕ → ℝ) (n : ℕ)
    (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*f (i+1) ≤ (n-(i:ℝ))*f i ∧
      (n-(i:ℝ))*f i ≤ 2*((i:ℝ)+1)*f (i+1))
    (hg0 : g 0 = 2*f 0) (hg : ∀ i, g (i+1) = 2*f (i+1)+f i) (k : ℕ) :
    ((k:ℝ)+1)*g (k+1) ≤ (n+1-k:ℝ)*g k ∧
      (n+1-k:ℝ)*g k ≤ 2*((k:ℝ)+1)*g (k+1) := by
  rw [hg]
  cases k with
  | zero =>
    rw [hg0]
    have h := hs 0
    simp only [Nat.cast_zero] at h ⊢
    constructor <;> linarith only [h.1,h.2,hf 0]
  | succ i =>
    rw [hg]
    have h := hs (i+1)
    push_cast at h ⊢
    constructor <;> linarith only [h.1,h.2,(hs i).1,(hs i).2,hf (i+1)]

theorem sandwich_pow (f : ℕ[X]) (d s : ℕ)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*(f.coeff (i+1):ℝ) ≤ (d-(i:ℝ))*(f.coeff i:ℝ) ∧
      (d-(i:ℝ))*(f.coeff i:ℝ) ≤ 2*((i:ℝ)+1)*(f.coeff (i+1):ℝ)) :
    let g := fun i => (((X+2)^s*f).coeff i : ℝ)
    let n : ℝ := ↑(d+s)
    (∀ i : ℕ, ((i:ℝ)+1)*g (i+1) ≤ (n-i)*g i ∧
      (n-i)*g i ≤ 2*((i:ℝ)+1)*g (i+1)) ∧
    ∀ k : ℕ, k < d+s →
       n*(n-1)*(4*(k+1:ℝ)*(k+2:ℝ)*g (k+2) - 4*(n-k-1)*(k+1:ℝ)*g (k+1) +
          (n-k)*(n-k-1)*g k) ≤ (d:ℝ)*(d-1:ℝ)*(n-k)*(n-k-1)*g k := by
  induction s with
  | zero =>
    simp only [add_zero,pow_zero,one_mul]
    refine ⟨hs,fun k _ => ?_⟩
    have h := (hs (k+1)).1
    push_cast at h
    have hnn : 0 ≤ (d:ℝ)*((d:ℝ)-1) := by
      cases d with
      | zero => norm_num
      | succ d => push_cast; nlinarith
    linarith only [mul_le_mul_of_nonneg_left h
      (mul_nonneg hnn (show 0 ≤ 4*(k+1:ℝ) by positivity))]
  | succ s ih =>
    let a := (X+2)^s*f
    let p := fun i => (a.coeff i:ℝ)
    let q := fun i => (((X+2)*a).coeff i:ℝ)
    have hp : ∀ i, 0 ≤ p i := fun i => Nat.cast_nonneg _
    have h0 : q 0 = 2*p 0 := by simp [p,q,add_mul,two_mul]
    have h1 : ∀ i, q (i+1) = 2*p (i+1)+p i := by
      intro i
      simp only [q,p,add_mul,coeff_add,coeff_X_mul,two_mul,Nat.cast_add]
      ring
    have hd : 0 ≤ (d:ℝ)*((d:ℝ)-1) := by
      cases d with
      | zero => norm_num
      | succ d => push_cast; nlinarith
    simp only [pow_succ',mul_assoc (X+2 : ℕ[X]),← Nat.add_assoc,Nat.cast_succ,add_sub_cancel_right]
    exact ⟨lift_sandwich p q (d+s) hp ih.1 h0 h1, lift_at p q _ (d+s) hd hp ih.1 h0 h1 ih.2⟩

theorem smooth_lc (p f : ℕ[X]) (d s : ℕ) (h : p = (X+2)^s * f)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*(f.coeff (i+1):ℝ) ≤ (d-(i:ℝ))*(f.coeff i:ℝ) ∧
      (d-(i:ℝ))*(f.coeff i:ℝ) ≤ 2*((i:ℝ)+1)*(f.coeff (i+1):ℝ)) :
    p.natDegree ≤ d+s ∧
    ∀ i : ℕ, 0 < i → i < d+s →
       d*(d-1)*i*(d+s-i) ≤ (d+s)*(d+s-1)*(d+s+1) →
       p.coeff (i-1)*p.coeff (i+1) ≤ p.coeff i ^ 2 := by
  have hpow := sandwich_pow f d s hs
  dsimp only at hpow
  rw [← h] at hpow
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra hz
    have hn : (↑(d+s):ℝ) < i := by exact_mod_cast hi
    have ha : (0:ℝ) < p.coeff i := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hu := (hpow.1 i).1
    exact (not_le_of_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hn) ha))
       (le_trans (by positivity) hu)
  intro i hi hin hcut
  have hn : 1 < d+s := by omega
  have hdc : 0 ≤ (d:ℝ)*((d:ℝ)-1) := by
    cases d with
    | zero => norm_num
    | succ d => push_cast; nlinarith
  have hc : (d:ℝ)*(d-1:ℝ)*i*(↑(d+s)-(i:ℝ)) ≤
      (↑(d+s):ℝ)*(↑(d+s)-1)*(↑(d+s)+1) := by
    by_cases hd : 1 ≤ d
    · have h' := (show (↑(d*(d-1)*i*(d+s-i)):ℝ) ≤ ↑((d+s)*(d+s-1)*(d+s+1)) by
        exact_mod_cast hcut)
      simpa only [Nat.cast_mul,Nat.cast_sub hd, Nat.cast_sub hin.le, Nat.cast_sub hn.le,
        Nat.cast_succ,Nat.cast_one,Nat.cast_zero,zero_add] using h'
    · obtain rfl : d = 0 := by omega
      have hn' : (1:ℝ) < ↑(0+s) := by exact_mod_cast hn
      simp only [Nat.cast_zero,zero_mul]
      have := sub_pos.mpr hn'
      positivity
  cases i with
  | zero => omega
  | succ k =>
    have hs1 := (hpow.1 k).2
    have h2 := hpow.2 k (by omega)
    have h3 : (0:ℝ) < ↑(k+1) := by exact_mod_cast hi
    have hn' : (1:ℝ) < ↑(d+s) := by exact_mod_cast hn
    have hm' : (↑(k+1):ℝ) < ↑(d+s) := by exact_mod_cast hin
    have ht := square_criterion (a := p.coeff k) (b := p.coeff (k+1))
      (c := p.coeff (k+2)) h3 hm' hn' hdc (by positivity)
      (by push_cast at *; linarith only [hs1]) (by push_cast at *; linarith only [h2])
    have := good_index h3 hm' hn' hc ht
    change p.coeff k * p.coeff (k+2) ≤ p.coeff (k+1)^2
    exact_mod_cast this

theorem marked_sum {α : Type} (L : List α) (f g : α → ℕ) (r s : ℕ)
    (h : ∀ w ∈ L, r * f w ≤ s * g w) :
    r * (L.map f).sum ≤ s * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (h x (by simp))
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem marked_complement (F : ℕ[X]) (n : ℕ) (L : List (ℕ[X] × ℕ[X]))
    (hlen : L.length = n)
    (hp : ∀ w ∈ L, F = w.1 + X*w.2)
    (hv : ∀ i : ℕ, (L.map fun w => w.2.coeff i).sum = (i+1)*F.coeff (i+1)) (i : ℕ) :
    (L.map fun w => w.1.coeff i).sum + i*F.coeff i = n * F.coeff i := by
  have hsum (j : ℕ) : (L.map fun w => w.1.coeff j).sum +
      (L.map fun w => (X*w.2).coeff j).sum = n * F.coeff j := by
    rw [← hlen]
    clear hv hlen
    induction L with
    | nil => simp
    | cons x l ih =>
      have h1 : F.coeff j = x.1.coeff j + (X*x.2).coeff j := by
        rw [hp x (by simp),coeff_add]
      have h2 := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul,one_mul]
      omega
  have h := hsum i
  cases i with
  | zero => simpa using h
  | succ k =>
    simp only [coeff_X_mul] at h
    rw [hv k] at h
    exact h

theorem marked_sandwich (F : ℕ[X]) (n : ℕ) (L : List (ℕ[X] × ℕ[X]))
    (hlen : L.length = n)
    (hp : ∀ w ∈ L, F = w.1 + X*w.2)
    (hv : ∀ i : ℕ, (L.map fun w => w.2.coeff i).sum = (i+1)*F.coeff (i+1))
    (hb : ∀ w ∈ L, ∀ i, w.2.coeff i ≤ w.1.coeff i ∧ w.1.coeff i ≤ 2*w.2.coeff i)
    (i : ℕ) :
    ((i:ℝ)+1)*(F.coeff (i+1):ℝ) ≤ (n-(i:ℝ))*(F.coeff i:ℝ) ∧
    (n-(i:ℝ))*(F.coeff i:ℝ) ≤ 2*((i:ℝ)+1)*(F.coeff (i+1):ℝ) := by
  have l := marked_sum L (fun w => w.2.coeff i) (fun w => w.1.coeff i) 1 1
    (fun w hw => by simpa using (hb w hw i).1)
  have u := marked_sum L (fun w => w.1.coeff i) (fun w => w.2.coeff i) 1 2
    (fun w hw => by simpa using (hb w hw i).2)
  rw [hv] at l u
  have h := marked_complement F n L hlen hp hv i
  have a : (i+1)*F.coeff (i+1)+i*F.coeff i ≤ n * F.coeff i := by omega
  have b : n*F.coeff i ≤ 2*((i+1)*F.coeff (i+1))+i*F.coeff i := by omega
  have a' : ((i:ℝ)+1)*F.coeff (i+1)+i*(F.coeff i:ℝ) ≤ n*(F.coeff i:ℝ) := by exact_mod_cast a
  have b' : (n:ℝ)*F.coeff i ≤ 2*(((i:ℝ)+1)*F.coeff (i+1))+i*(F.coeff i:ℝ) := by exact_mod_cast b
  constructor <;> linarith

/-- Lower-rank side. It suffices to control how much switching one marked
parallel operation can increase its coefficient ratio. -/
theorem mark_low (F U V : ℕ[X]) (i : ℕ) (hp : 0 < i) (h : F = U + X*V)
    (hr : i * V.coeff i * U.coeff (i-1) ≤ (i+1) * V.coeff (i-1) * U.coeff i)
    (hl : ∀ k, 0 < k → V.coeff (k-1)*V.coeff (k+1) ≤ V.coeff k ^ 2) :
    (i*F.coeff (i-1)) * V.coeff i ≤ ((i+1)*F.coeff i) * V.coeff (i-1) := by
  subst F
  cases i with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one,coeff_add,coeff_X_mul] at *
    have hc : (X*V).coeff k * V.coeff (k+1) ≤ V.coeff k ^ 2 := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul];exact hl (k+1) (by omega)
    nlinarith only [hr, Nat.mul_le_mul_left (k+1) hc, Nat.zero_le (V.coeff k ^ 2)]

theorem mark_high (F U V : ℕ[X]) (i m : ℕ) (hp : 0 < i) (h : F = U + X*V)
    (hr : m * V.coeff i * U.coeff (i-1) ≤ (m+1) * V.coeff (i-1) * U.coeff i)
    (hl : ∀ k, 0 < k → U.coeff (k-1)*U.coeff (k+1) ≤ U.coeff k ^ 2) :
    (m*F.coeff (i+1)) * U.coeff (i-1) ≤ ((m+1)*F.coeff i) * U.coeff i := by
  subst F
  have he : (X*V).coeff i = V.coeff (i-1) := by
    cases i with
    | zero => omega
    | succ k => rw [coeff_X_mul];rfl
  rw [coeff_add,coeff_add,he,coeff_X_mul]
  nlinarith only [hr,Nat.mul_le_mul_left m (hl i hp), Nat.zero_le (U.coeff i ^ 2)]

theorem marks_lc (valid : ℕ → ℕ[X] → Prop)
    (expose : ∀ n F, valid n F →
       ∃ L : List (ℕ[X] × ℕ[X]), L.length = n ∧
        (∀ w ∈ L, F = w.1 + X*w.2) ∧
        (∀ i : ℕ, (L.map fun w => w.2.coeff i).sum = (i+1)*F.coeff (i+1)) ∧
        (∀ w ∈ L, ∀ i, w.2.coeff i ≤ w.1.coeff i ∧ w.1.coeff i ≤ 2*w.2.coeff i) ∧
        (∀ w ∈ L, valid (n-1) w.1 ∧ valid (n-1) w.2 ∧
          ∀ i, 0 < i → i < n → let m := min i (n-i)
          m * w.2.coeff i * w.1.coeff (i-1) ≤ (m+1) * w.2.coeff (i-1) * w.1.coeff i))
    (n : ℕ) (F : ℕ[X]) (hF : valid n F) :
    ∀ i, 0 < i → F.coeff (i-1)*F.coeff (i+1) ≤ F.coeff i ^ 2 := by
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    obtain ⟨L,hL,hp,hv,hb,hm⟩ := expose n F hF
    intro i hi
    by_cases h : i < n
    · have hltn : n-1 < n := by omega
      by_cases half : i ≤ n-i
      · have hh := marked_sum L (fun w => w.2.coeff i) (fun w => w.2.coeff (i-1))
          (i*F.coeff (i-1)) ((i+1)*F.coeff i) (by
            intro w hw
            obtain ⟨_,hV,r⟩ := hm w hw
            have ht := r i hi h
            rw [show min i (n-i) = i from min_eq_left half] at ht
            exact mark_low F w.1 w.2 i hi (hp w hw) ht (ih _ hltn _ hV))
        rw [hv,hv,Nat.sub_add_cancel hi] at hh
        apply Nat.le_of_mul_le_mul_left _ (show 0 < i*(i+1) by positivity)
        nlinarith only [hh]
      · have hu (j : ℕ) (hj : j ≤ n) :
            (L.map fun w => w.1.coeff j).sum = (n-j)*F.coeff j := by
          apply Nat.add_right_cancel (m := j * F.coeff j)
          rw [marked_complement F n L hL hp hv j,← add_mul,Nat.sub_add_cancel hj]
        let m := n-i
        have hh := marked_sum L (fun w => w.1.coeff (i-1)) (fun w => w.1.coeff i)
          (m*F.coeff (i+1)) ((m+1)*F.coeff i) (by
            intro w hw
            obtain ⟨hU,_,r⟩ := hm w hw
            have ht := r i hi h
            rw [show min i (n-i) = m from min_eq_right (by omega)] at ht
            exact mark_high F w.1 w.2 i m hi (hp w hw) ht (ih _ hltn _ hU))
        rw [hu _ (by omega),hu _ (by omega),show n-(i-1) = m+1 by unfold m;omega] at hh
        have hmpos : 0 < m := by unfold m;omega
        apply Nat.le_of_mul_le_mul_left _ (show 0 < m*(m+1) by positivity)
        change m * F.coeff (i+1) * ((m+1)*F.coeff (i-1)) ≤
          (m+1)*F.coeff i*(m*F.coeff i) at hh
        nlinarith only [hh]
    · have hf := (marked_sandwich F n L hL hp hv hb i).1
      have hin : (↑n : ℝ) ≤ i := by exact_mod_cast le_of_not_gt h
      have h0 : F.coeff (i+1) = 0 := by
        by_contra hn
        have hpos : (0:ℝ) < F.coeff (i+1) := by exact_mod_cast Nat.pos_of_ne_zero hn
        exact (not_le_of_gt (show (0:ℝ) < (i+1:ℝ)*F.coeff (i+1) by positivity))
          (hf.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hin) (by positivity)))
      simp [h0]

/-- Pass the exterior of each subtree down as a third input. Thus exposing a
marked node has the same formula at every depth. The predicate R records
whatever local certificate is required of a mark. -/
theorem frames {W : Type} (e y : W) (op : Fin 4 → W → W → W)
    (g h : W → W → ℕ[X]) (C : ℕ → W → Prop)
    (ce : C 0 e) (cy : C 0 y)
    (cb : ∀ (r : Fin 4) {n m a b}, C n a → C m b →
      C (n+m+if r=3 then 1 else 0) (op r a b))
    (ci : ∀ {n a}, C n a → ∀ D : ℕ → W → Prop, D 0 e → D 0 y →
        (∀ (r : Fin 4) {n m a b}, D n a → D m b →
          D (n+m+if r=3 then 1 else 0) (op r a b)) → D n a)
    (symm : ∀ a b, g a b = g b a)
    (zero : ∀ w, h e w = 0 ∧ h y w = 0)
    (both : ∀ a b, h a b + h b a = derivative (g a b))
    (turn : ∀ r a b c, g (op r a b) c = g a (op r b c) ∧
      g (op r a b) c = g b (op r a c))
    (diff : ∀ r a b c, h (op r a b) c = h a (op r b c) + h b (op r a c) +
      if r=3 then g (op 1 a b) c else 0)
    (flag : ∀ a b c, g (op 3 a b) c = g (op 2 a b) c + X*g (op 1 a b) c)
    (R : ℕ → ℕ[X] → ℕ[X] → Prop)
    (hr : ∀ {n m l a b c}, C n a → C m b → C l c →
       R (n+m+l+1) (g (op 2 a b) c) (g (op 1 a b) c))
    {n m a b} (ha : C n a) (hb : C m b) :
    ∃ L : List (ℕ[X] × ℕ[X]), L.length = n + m ∧
      (∀ w ∈ L, g a b = w.1 + X*w.2) ∧
      (∀ i, (L.map fun w => w.2.coeff i).sum = (i+1)*(g a b).coeff (i+1)) ∧
      ∀ w ∈ L, R (n+m) w.1 w.2 := by
  let J : ℕ → W → Prop := fun s x => C s x ∧ ∀ {l z}, C l z →
    ∃ L : List (ℕ[X] × ℕ[X]), L.length = s ∧
      (∀ w ∈ L, g x z = w.1 + X*w.2) ∧
      (∀ i, (L.map fun w => w.2.coeff i).sum = (h x z).coeff i) ∧
      ∀ w ∈ L, R (s+l) w.1 w.2
  have j0 (x) (hc : C 0 x) (hz : ∀ z, h x z = 0) : J 0 x := by
    refine ⟨hc,fun {_ z} _ => ⟨[],rfl,by simp,?_,by simp⟩⟩
    simp [hz]
  have step (r : Fin 4) {s t x v} (hx : J s x) (hv : J t v) :
      J (s+t+if r=3 then 1 else 0) (op r x v) := by
    refine ⟨cb r hx.1 hv.1,?_⟩
    intro l z hz
    obtain ⟨L,aL,bL,cL,dL⟩ := hx.2 (cb r hv.1 hz)
    obtain ⟨M,aM,bM,cM,dM⟩ := hv.2 (cb r hx.1 hz)
    let U := g (op 2 x v) z
    let V := g (op 1 x v) z
    let N : List (ℕ[X] × ℕ[X]) := if r=3 then [(U,V)] else []
    refine ⟨L ++ M ++ N,?_,?_,?_,?_⟩
    · simp only [List.length_append,aL,aM,N]
      split <;> rfl
    · intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (hw|hw)|hw
      · exact (turn r x v z).1.trans (bL w hw)
      · exact (turn r x v z).2.trans (bM w hw)
      · by_cases ht : r=3
        · simp only [N,if_pos ht,List.mem_singleton] at hw
          subst w
          rw [ht]
          exact flag x v z
        · simp [N,ht] at hw
    · intro i
      simp only [List.map_append,List.sum_append,cL,cM,diff,coeff_add]
      by_cases ht : r=3 <;> simp [N,ht,V]
    · intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (hw|hw)|hw
      · rw [show s+t+(if r=3 then 1 else 0)+l =
            s + (t+l+if r=3 then 1 else 0) by omega]
        exact dL w hw
      · rw [show s+t+(if r=3 then 1 else 0)+l =
            t + (s+l+if r=3 then 1 else 0) by omega]
        exact dM w hw
      · by_cases ht : r=3
        · simp only [N,if_pos ht,List.mem_singleton] at hw
          subst w
          rw [if_pos ht,show s+t+1+l = s+t+l+1 by omega]
          exact hr hx.1 hv.1 hz
        · simp [N,ht] at hw
  have build {d w} (cw : C d w) : J d w :=
    ci cw J (j0 e ce fun z => (zero z).1) (j0 y cy fun z => (zero z).2) step
  obtain ⟨L,aL,bL,cL,dL⟩ := (build ha).2 hb
  obtain ⟨M,aM,bM,cM,dM⟩ := (build hb).2 ha
  refine ⟨L ++ M,by simp [aL,aM],?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact bL w hw
    · exact (symm a b).trans (bM w hw)
  · intro i
    simp only [List.map_append,List.sum_append,cL,cM,← coeff_add,both,coeff_derivative]
    simp [mul_comm]
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact dL w hw
    · rw [Nat.add_comm n m]
      exact dM w hw

theorem from_caps {W : Type} (e y : W) (op : Fin 4 → W → W → W)
    (g h : W → W → ℕ[X]) (C : ℕ → W → Prop)
    (ce : C 0 e) (cy : C 0 y)
    (cb : ∀ (r : Fin 4) {n m a b}, C n a → C m b →
      C (n+m+if r=3 then 1 else 0) (op r a b))
    (ci : ∀ {n a}, C n a → ∀ D : ℕ → W → Prop, D 0 e → D 0 y →
        (∀ (r : Fin 4) {n m a b}, D n a → D m b →
          D (n+m+if r=3 then 1 else 0) (op r a b)) → D n a)
    (symm : ∀ a b, g a b = g b a)
    (zero : ∀ w, h e w = 0 ∧ h y w = 0)
    (both : ∀ a b, h a b + h b a = derivative (g a b))
    (turn : ∀ r a b c, g (op r a b) c = g a (op r b c) ∧
      g (op r a b) c = g b (op r a c))
    (diff : ∀ r a b c, h (op r a b) c = h a (op r b c) + h b (op r a c) +
      if r=3 then g (op 1 a b) c else 0)
    (flag : ∀ a b c, g (op 3 a b) c = g (op 2 a b) c + X*g (op 1 a b) c)
    (small : ∀ a b c i, (g (op 1 a b) c).coeff i ≤ (g (op 2 a b) c).coeff i ∧
         (g (op 2 a b) c).coeff i ≤ 2*(g (op 1 a b) c).coeff i)
    {n x} (cx : C n x) :
    let F := g x y
    (∀ i : ℕ, ((i:ℝ)+1)*(F.coeff (i+1):ℝ) ≤ (n-(i:ℝ))*(F.coeff i:ℝ) ∧
     (n-(i:ℝ))*(F.coeff i:ℝ) ≤ 2*((i:ℝ)+1)*(F.coeff (i+1):ℝ)) ∧
    ((∀ {u v w a b c}, C u a → C v b → C w c →
        let U := g (op 2 a b) c
        let V := g (op 1 a b) c
        let t := u+v+w+1
        ∀ i : ℕ, 2 ≤ i → i+2 ≤ t →
          let r := min i (t-i)
          r * V.coeff i * U.coeff (i-1) ≤ (r+1)*V.coeff (i-1)*U.coeff i) →
      ∀ i, 0 < i → F.coeff (i-1)*F.coeff (i+1) ≤ F.coeff i ^ 2) := by
  let J := fun (t : ℕ) (U V : ℕ[X]) => ∃ u v w a b c, C u a ∧ C v b ∧ C w c ∧
      t = u+v+w+1 ∧ U = g (op 2 a b) c ∧ V = g (op 1 a b) c
  have origin : ∀ {u v w a b c}, C u a → C v b → C w c →
      J (u+v+w+1) (g (op 2 a b) c) (g (op 1 a b) c) :=
    fun {u v w a b c} ca cb cc => ⟨u,v,w,a,b,c,ca,cb,cc,rfl,rfl,rfl⟩
  have hb {t U V} (hj : J t U V) : ∀ i, V.coeff i ≤ U.coeff i ∧ U.coeff i ≤ 2*V.coeff i := by
    obtain ⟨u,v,w,a,b,c,_,_,_,_,rfl,rfl⟩ := hj
    exact small a b c
  dsimp only
  constructor
  · obtain ⟨L,hL,hp,hv,hr⟩ :=
      frames e y op g h C ce cy cb ci symm zero both turn diff flag J origin cx cy
    rw [add_zero] at hL
    exact marked_sandwich (g x y) n L hL hp hv (fun w hw => hb (hr w hw))
  intro hloc
  let valid : ℕ → ℕ[X] → Prop := fun t F => ∃ i j a b, C i a ∧ C j b ∧ t = i+j ∧ F = g a b
  apply marks_lc valid _ n (g x y) ⟨n,0,x,y,cx,cy,(add_zero n).symm,rfl⟩
  rintro t F ⟨u,v,a,b,ca,cv,rfl,rfl⟩
  obtain ⟨L,hL,hp,hv,hr⟩ :=
    frames e y op g h C ce cy cb ci symm zero both turn diff flag J origin ca cv
  refine ⟨L,hL,hp,hv,(fun w hw => hb (hr w hw)),?_⟩
  rintro ⟨U,V⟩ hw
  have hJ : J (u+v) U V := hr (U,V) hw
  obtain ⟨l,m,r,p,q,z,cp,cq,cz,ht,rfl,rfl⟩ := hJ
  refine ⟨⟨l+m,r,op 2 p q,z,cb 2 cp cq,cz,by omega,rfl⟩,
    ⟨l+m,r,op 1 p q,z,cb 1 cp cq,cz,by omega,rfl⟩,?_⟩
  intro i hi hlt
  dsimp only
  rw [ht] at hlt ⊢
  by_cases hmid : 2 ≤ i ∧ i+2 ≤ l+m+r+1
  · exact hloc cp cq cz i hmid.1 hmid.2
  rw [show min i (l+m+r+1-i) = 1 by omega]
  have hx := Nat.mul_le_mul (small p q z i).1 (small p q z (i-1)).2
  linarith only [hx]

/- The symmetric trilinear expressions admit re-rooting. The loss on changing
the constant rule into the slope rule is exactly z₁ z₂ z₃. -/
set_option maxHeartbeats 2200000 in
theorem message_bounds
    (op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]))
    (g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X])
    (C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop)
    (hop : op = fun r a b =>
    let x := a.1
    let y := a.2.1
    let z := a.2.2
    let u := b.1
    let v := b.2.1
    let w := b.2.2
    if r=0 then (x*u, y*(u+w)+(x+z)*v, x*w+z*u+z*w)
    else if r=1 then (x*(v+w)+(y+z)*u, y*v, y*w+z*v+z*w)
    else if r=2 then (x*(v+w)+(y+z)*u+z*w, y*v+z*w, y*w+z*v)
    else ((X+1)*(x*(v+w)+(y+z)*u)+z*w, (X+1)*y*v+z*w,
          (X+1)*(y*w+z*v)+X*z*w))
    (hg : g = fun a b => a.1*(b.2.1+b.2.2) + a.2.1*(b.1+b.2.2) +
    a.2.2*(b.1+b.2.1+b.2.2))
    (hc : C = fun n a =>
    ∀ D : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop,
      D 0 (0,0,1) → D 0 (0,1,0) →
      (∀ (r : Fin 4) {i j p q}, D i p → D j q →
        D (i+j+if r=3 then 1 else 0) (op r p q)) → D n a)
    {n x} (cx : C n x) :
    let F := g x (0,1,0)
    (∀ i : ℕ, ((i:ℝ)+1)*(F.coeff (i+1):ℝ) ≤ (n-(i:ℝ))*(F.coeff i:ℝ) ∧
     (n-(i:ℝ))*(F.coeff i:ℝ) ≤ 2*((i:ℝ)+1)*(F.coeff (i+1):ℝ)) ∧
    ((∀ {u v w a b c}, C u a → C v b → C w c →
        let U := g (op 2 a b) c
        let V := g (op 1 a b) c
        let t := u+v+w+1
        ∀ i : ℕ, 2 ≤ i → i+2 ≤ t →
          let r := min i (t-i)
          r * V.coeff i * U.coeff (i-1) ≤ (r+1)*V.coeff (i-1)*U.coeff i) →
      ∀ i, 0 < i → F.coeff (i-1)*F.coeff (i+1) ≤ F.coeff i ^ 2) := by
  let h : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X] := fun a b =>
    g (derivative a.1,derivative a.2.1,derivative a.2.2) b
  have ce : C 0 (0,0,1) := by rw [hc];exact fun _ he _ _ => he
  have cy : C 0 (0,1,0) := by rw [hc];exact fun _ _ hy _ => hy
  have cb : ∀ (r : Fin 4) {i j p q}, C i p → C j q →
      C (i+j+if r=3 then 1 else 0) (op r p q) := by
    rw [hc]
    intro r i j p q hp hq D e y hD
    exact hD r (hp D e y hD) (hq D e y hD)
  refine from_caps (0,0,1) (0,1,0) op g h C ce cy cb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cx
  · rw [hc]
    exact fun h => h
  · intro a b
    rw [hg];dsimp;ring
  · intro a
    simp [h,hg]
  · intro a b
    simp [h,hg,derivative_mul];ring
  · intro r a b c
    fin_cases r <;> constructor <;> simp +decide [hop,hg] <;> ring
  · intro r a b c
    fin_cases r <;> simp +decide [h,hop,hg,derivative_mul] <;> ring
  · intro a b c
    simp +decide [hop,hg];ring
  · intro a b c i
    let v := g (op 1 a b) c
    let t := a.2.2*b.2.2*c.2.2
    have hs : g (op 2 a b) c = v + t := by
      simp +decide [v,t,hg,hop];ring
    have he : v = t +
        ((a.1*(b.2.1+b.2.2)+(a.2.1+a.2.2)*b.1)*(c.2.1+c.2.2) +
        a.2.1*b.2.1*(c.1+c.2.2) +
        (a.2.1*b.2.2+a.2.2*b.2.1)*(c.1+c.2.1+c.2.2) +
        a.2.2*b.2.2*(c.1+c.2.1)) := by
      simp +decide [v,t,hg,hop];ring
    change v.coeff i ≤ _ ∧ _ ≤ 2*v.coeff i
    rw [hs,coeff_add,he,coeff_add]
    omega

/- Use the change of coordinates introduced in LeftToSolve note 2539685.
The two numbers returned by the recursor are edge count and number of
parallel operations, in that order. -/
set_option maxHeartbeats 1600000 in
theorem extract_series
    (op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]))
    (g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X])
    (C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop)
    (hop : op = fun r a b =>
    let x := a.1
    let y := a.2.1
    let z := a.2.2
    let u := b.1
    let v := b.2.1
    let w := b.2.2
    if r=0 then (x*u, y*(u+w)+(x+z)*v, x*w+z*u+z*w)
    else if r=1 then (x*(v+w)+(y+z)*u, y*v, y*w+z*v+z*w)
    else if r=2 then (x*(v+w)+(y+z)*u+z*w, y*v+z*w, y*w+z*v)
    else ((X+1)*(x*(v+w)+(y+z)*u)+z*w, (X+1)*y*v+z*w,
          (X+1)*(y*w+z*v)+X*z*w))
    (hg : g = fun a b => a.1*(b.2.1+b.2.2) + a.2.1*(b.1+b.2.2) +
    a.2.2*(b.1+b.2.1+b.2.2))
    (hc : C = fun n a =>
    ∀ D : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop,
      D 0 (0,0,1) → D 0 (0,1,0) →
      (∀ (r : Fin 4) {i j p q}, D i p → D j q →
        D (i+j+if r=3 then 1 else 0) (op r p q)) → D n a)
    (G : Network) :
    let count := Network.rec (motive := fun _ => ℕ × ℕ) (1,0)
      (fun _ _ r s => (r.1+s.1,r.2+s.2))
      (fun _ _ r s => (r.1+s.1,r.2+s.2+1))
    ∃ s a, C (count G).2 a ∧ (count G).1 = (count G).2 + (s+1) ∧
       complementPolynomial G = (X+2)^(s+1)*g a (0,1,0) := by
  intro count
  have ce : C 0 (0,0,1) := by rw [hc];exact fun _ he _ _ => he
  have cb : ∀ (r : Fin 4) {i j p q}, C i p → C j q →
      C (i+j+if r=3 then 1 else 0) (op r p q) := by
    rw [hc]
    intro r i j p q hp hq D e y hD
    exact hD r (hp D e y hD) (hq D e y hD)
  let enc : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → RatioCounts := fun s a =>
    ⟨(X+2)^s*((X+2)*a.1+a.2.2),(X+2)^s*((X+1)*a.2.1),(X+2)^s*a.2.2⟩
  have rep (H : Network) : ∃ s a, C (count H).2 a ∧
      (count H).1 = (count H).2+(s+1) ∧ ratioCounts H = enc s a := by
    induction H with
    | edge => exact ⟨0,(0,0,1),ce,rfl,by simp [ratioCounts,enc]⟩
    | series F H u v =>
      obtain ⟨s,a,ca,da,ha⟩ := u
      obtain ⟨t,b,cb',db,hb⟩ := v
      refine ⟨s+t+1,op 0 a b,cb 0 ca cb',?_,?_⟩
      · change (count F).1+(count H).1 = (count F).2+(count H).2+(s+t+1+1)
        omega
      · rw [ratioCounts,ha,hb]
        simp +decide only [enc,seriesCounts,finiteRatioCount,hop,pow_add,pow_one,
          RatioCounts.mk.injEq,if_pos rfl]
        exact ⟨by ring,by ring,by ring⟩
    | parallel F H u v =>
      obtain ⟨s,a,ca,da,ha⟩ := u
      obtain ⟨t,b,cb',db,hb⟩ := v
      refine ⟨s+t,op 3 a b,cb 3 ca cb',?_,?_⟩
      · change (count F).1+(count H).1 = (count F).2+(count H).2+1+(s+t+1)
        omega
      · rw [ratioCounts,ha,hb]
        simp +decide only [enc,reverseRatio,seriesCounts,finiteRatioCount,hop,pow_add,
          RatioCounts.mk.injEq,if_false]
        exact ⟨by ring,by ring,by ring⟩
  obtain ⟨s,a,ca,da,ha⟩ := rep G
  refine ⟨s,a,ca,da,?_⟩
  rw [complementPolynomial,ha]
  simp only [finiteRatioCount,enc,hg,pow_succ]
  ring

theorem lc_shift (f : ℕ[X])
    (hn : ∀ i, f.coeff i = 0 → f.coeff (i+1) = 0)
    (hl : ∀ i, 0 < i → f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i^2) :
    ∀ i, 0 < i → ((X+2)*f).coeff (i-1)*((X+2)*f).coeff (i+1) ≤
      ((X+2)*f).coeff i^2 := by
  have ht (i : ℕ) : ((X+2)*f).coeff (i+1) = f.coeff i + 2*f.coeff (i+1) := by
    simp only [add_mul,coeff_add,coeff_X_mul,two_mul]
  have h0 : ((X+2)*f).coeff 0 = 2*f.coeff 0 := by simp [add_mul,two_mul]
  intro i hi
  cases i with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one,ht (k+1),ht k]
    have he : f.coeff k * f.coeff (k+2) ≤ f.coeff (k+1)^2 := hl (k+1) (by omega)
    cases k with
    | zero => rw [h0]; nlinarith
    | succ k =>
      rw [ht]
      have ha : f.coeff k * f.coeff (k+2) ≤ f.coeff (k+1)^2 := hl (k+1) (by omega)
      have hb : f.coeff k * f.coeff (k+3) ≤ f.coeff (k+1)*f.coeff (k+2) := by
        by_cases hz : f.coeff (k+2) = 0
        · rw [hn _ hz]; simp
        have hp : 0 < f.coeff (k+1) := Nat.pos_of_ne_zero fun h => hz (hn _ h)
        have hq : 0 < f.coeff (k+2) := Nat.pos_of_ne_zero hz
        apply Nat.le_of_mul_le_mul_left _ (show 0 < f.coeff (k+1)*f.coeff (k+2) by positivity)
        nlinarith only [Nat.mul_le_mul ha he]
      nlinarith only [ha,he,hb]

theorem lc_push (f : ℕ[X]) (s d : ℕ)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*(f.coeff (i+1):ℝ) ≤ (d-(i:ℝ))*(f.coeff i:ℝ) ∧
      (d-(i:ℝ))*(f.coeff i:ℝ) ≤ 2*((i:ℝ)+1)*(f.coeff (i+1):ℝ))
    (hl : ∀ i, 0 < i → f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i^2) :
    ∀ i, 0 < i → ((X+2)^s*f).coeff (i-1)*((X+2)^s*f).coeff (i+1) ≤
      ((X+2)^s*f).coeff i^2 := by
  induction s with
  | zero => simpa
  | succ s ih =>
    rw [pow_succ',mul_assoc]
    apply lc_shift _ _ ih
    intro i hi
    have h := ((sandwich_pow f d s hs).1 i).1
    dsimp only at h
    rw [hi,Nat.cast_zero,mul_zero] at h
    by_contra hz
    have hp : (0:ℝ) < ((X+2)^s*f).coeff (i+1) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact (not_le_of_gt (show 0 < (i+1:ℝ)*((X+2)^s*f).coeff (i+1) by positivity)) h

/-- The centered coefficient inequality for three branches meeting at a marked
node, in the case where at least one branch is constant. The generating rules
0,1,2,3 are series, slope, constant and active parallel respectively. -/
def H1 : Prop :=
  let op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) :=
    fun r a b =>
      let x := a.1
      let y := a.2.1
      let z := a.2.2
      let u := b.1
      let v := b.2.1
      let w := b.2.2
      if r=0 then (x*u, y*(u+w)+(x+z)*v, x*w+z*u+z*w)
      else if r=1 then (x*(v+w)+(y+z)*u, y*v, y*w+z*v+z*w)
      else if r=2 then (x*(v+w)+(y+z)*u+z*w, y*v+z*w, y*w+z*v)
      else ((X+1)*(x*(v+w)+(y+z)*u)+z*w, (X+1)*y*v+z*w,
            (X+1)*(y*w+z*v)+X*z*w)
  let g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X] :=
    fun a b => a.1*(b.2.1+b.2.2) + a.2.1*(b.1+b.2.2) +
      a.2.2*(b.1+b.2.1+b.2.2)
  let C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop := fun n a =>
    ∀ D : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop,
      D 0 (0,0,1) → D 0 (0,1,0) →
      (∀ (r : Fin 4) {i j p q}, D i p → D j q →
        D (i+j+if r=3 then 1 else 0) (op r p q)) → D n a
  ∀ (u v w : ℕ) a b c, C u a → C v b → C w c → (u=0 ∨ v=0 ∨ w=0) →
    let V := g (op 1 a b) c
    let D := a.2.2*b.2.2*c.2.2
    let n := u+v+w+1
    ∀ i : ℕ, 2 ≤ i → i+2 ≤ n →
      let r := min i (n-i)
      V.coeff (i-1) < r*D.coeff (i-1) →
      r * V.coeff i * D.coeff (i-1) ≤ V.coeff (i-1) * (V.coeff i+(r+1)*D.coeff i)

/-- The same local inequality with all three branches of positive grade. -/
def H2 : Prop :=
  let op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) :=
    fun r a b =>
      let x := a.1
      let y := a.2.1
      let z := a.2.2
      let u := b.1
      let v := b.2.1
      let w := b.2.2
      if r=0 then (x*u, y*(u+w)+(x+z)*v, x*w+z*u+z*w)
      else if r=1 then (x*(v+w)+(y+z)*u, y*v, y*w+z*v+z*w)
      else if r=2 then (x*(v+w)+(y+z)*u+z*w, y*v+z*w, y*w+z*v)
      else ((X+1)*(x*(v+w)+(y+z)*u)+z*w, (X+1)*y*v+z*w,
            (X+1)*(y*w+z*v)+X*z*w)
  let g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X] :=
    fun a b => a.1*(b.2.1+b.2.2) + a.2.1*(b.1+b.2.2) +
      a.2.2*(b.1+b.2.1+b.2.2)
  let C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop := fun n a =>
    ∀ D : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop,
      D 0 (0,0,1) → D 0 (0,1,0) →
      (∀ (r : Fin 4) {i j p q}, D i p → D j q →
        D (i+j+if r=3 then 1 else 0) (op r p q)) → D n a
  ∀ (u v w : ℕ) a b c, C u a → C v b → C w c → (0<u ∧ 0<v ∧ 0<w) →
    let V := g (op 1 a b) c
    let D := a.2.2*b.2.2*c.2.2
    let n := u+v+w+1
    ∀ i : ℕ, 2 ≤ i → i+2 ≤ n →
      let r := min i (n-i)
      V.coeff (i-1) < r*D.coeff (i-1) →
      r * V.coeff i * D.coeff (i-1) ≤ V.coeff (i-1) * (V.coeff i+(r+1)*D.coeff i)

theorem finish_cap
    (op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]))
    (g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X])
    (C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop)
    (plus : ∀ a b c, g (op 2 a b) c = g (op 1 a b) c + a.2.2*b.2.2*c.2.2)
    (h1 : ∀ (u v w : ℕ) a b c, C u a → C v b → C w c → (u=0 ∨ v=0 ∨ w=0) →
    let V := g (op 1 a b) c
    let D := a.2.2*b.2.2*c.2.2
    let n := u+v+w+1
    ∀ i : ℕ, 2 ≤ i → i+2 ≤ n →
      let r := min i (n-i)
      V.coeff (i-1) < r*D.coeff (i-1) →
      r * V.coeff i * D.coeff (i-1) ≤ V.coeff (i-1) * (V.coeff i+(r+1)*D.coeff i))
    (h2 : ∀ (u v w : ℕ) a b c, C u a → C v b → C w c → (0<u ∧ 0<v ∧ 0<w) →
    let V := g (op 1 a b) c
    let D := a.2.2*b.2.2*c.2.2
    let n := u+v+w+1
    ∀ i : ℕ, 2 ≤ i → i+2 ≤ n →
      let r := min i (n-i)
      V.coeff (i-1) < r*D.coeff (i-1) →
      r * V.coeff i * D.coeff (i-1) ≤ V.coeff (i-1) * (V.coeff i+(r+1)*D.coeff i)) :
    (∀ {u v w a b c}, C u a → C v b → C w c →
        let U := g (op 2 a b) c
        let V := g (op 1 a b) c
        let t := u+v+w+1
        ∀ i : ℕ, 2 ≤ i → i+2 ≤ t →
          let r := min i (t-i)
          r * V.coeff i * U.coeff (i-1) ≤ (r+1)*V.coeff (i-1)*U.coeff i) := by
  intro u v w a b c ca cb cc
  let V := g (op 1 a b) c
  let D := a.2.2*b.2.2*c.2.2
  let n := u+v+w+1
  dsimp only
  intro i hi hn
  let r := min i (n-i)
  have h : r * V.coeff i * D.coeff (i-1) ≤
      V.coeff (i-1) * (V.coeff i+(r+1)*D.coeff i) := by
    by_cases hbad : V.coeff (i-1) < r*D.coeff (i-1)
    · by_cases e : u=0 ∨ v=0 ∨ w=0
      · exact h1 u v w a b c ca cb cc e i hi hn hbad
      · exact h2 u v w a b c ca cb cc (by omega) i hi hn hbad
    · have hm := Nat.mul_le_mul_right (V.coeff i) (le_of_not_gt hbad)
      nlinarith only [hm,Nat.zero_le (V.coeff (i-1)*((r+1)*D.coeff i))]
  change r * V.coeff i * (g (op 2 a b) c).coeff (i-1) ≤
    (r+1) * V.coeff (i-1) * (g (op 2 a b) c).coeff i
  have hu : g (op 2 a b) c = V+D := plus _ _ _
  rw [hu,coeff_add,coeff_add]
  linarith only [h]

/-- Unconditional on both local bounds. Counts are edges, parallel joins. -/
theorem controlled (G : Network) :
    let count := Network.rec (motive := fun _ => ℕ × ℕ) (1,0)
      (fun _ _ r s => (r.1+s.1,r.2+s.2))
      (fun _ _ r s => (r.1+s.1,r.2+s.2+1))
    let n := (count G).1
    let d := (count G).2
    let f := complementPolynomial G
    f.natDegree ≤ n ∧
      ∀ i : ℕ, 0 < i → i < n → d*(d-1)*i*(n-i) ≤ n*(n-1)*(n+1) →
        f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i ^ 2 := by
  let op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) :=
    fun r a b =>
      let x := a.1
      let y := a.2.1
      let z := a.2.2
      let u := b.1
      let v := b.2.1
      let w := b.2.2
      if r=0 then (x*u, y*(u+w)+(x+z)*v, x*w+z*u+z*w)
      else if r=1 then (x*(v+w)+(y+z)*u, y*v, y*w+z*v+z*w)
      else if r=2 then (x*(v+w)+(y+z)*u+z*w, y*v+z*w, y*w+z*v)
      else ((X+1)*(x*(v+w)+(y+z)*u)+z*w, (X+1)*y*v+z*w,
            (X+1)*(y*w+z*v)+X*z*w)
  let g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X] :=
    fun a b => a.1*(b.2.1+b.2.2) + a.2.1*(b.1+b.2.2) +
      a.2.2*(b.1+b.2.1+b.2.2)
  let C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop := fun n a =>
    ∀ D : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop,
      D 0 (0,0,1) → D 0 (0,1,0) →
      (∀ (r : Fin 4) {i j p q}, D i p → D j q →
        D (i+j+if r=3 then 1 else 0) (op r p q)) → D n a
  obtain ⟨s,a,ca,da,ha⟩ := extract_series op g C rfl rfl rfl G
  have hb := (message_bounds op g C rfl rfl rfl ca).1
  have hc := smooth_lc _ _ _ _ ha hb
  intro count n d f
  change n = d + (s+1) at da
  rw [da]
  exact hc

theorem sparse (G : Network) :
    let count := Network.rec (motive := fun _ => ℕ × ℕ) (1,0)
      (fun _ _ r s => (r.1+s.1,r.2+s.2))
      (fun _ _ r s => (r.1+s.1,r.2+s.2+1))
    let n := (count G).1
    let d := (count G).2
    let f := complementPolynomial G
    d*(d-1) ≤ 4*(n-1) →
      ∀ i, 0 < i → i < f.natDegree → f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i^2 := by
  intro count n d f hd i hi hif
  have h := controlled G
  have hin : i < n := hif.trans_le h.1
  apply h.2 i hi hin
  have hm : 4*i*(n-i) ≤ n*(n+1) := by
    have ha : i+(n-i) = n := by omega
    calc
      _ ≤ (i+(n-i))^2 := by rcases le_total i (n-i) with h|h <;> nlinarith [Nat.mul_self_le_mul_self h]
      _ ≤ n*(n+1) := by rw [ha];nlinarith
  change d*(d-1)*i*(n-i) ≤ n*(n-1)*(n+1)
  linarith only [Nat.mul_le_mul_right (i*(n-i)) hd,Nat.mul_le_mul_left (n-1) hm]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_08565.main := by
  intro h1 h2 G
  let op : Fin 4 → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) :=
    fun r a b =>
      let x := a.1
      let y := a.2.1
      let z := a.2.2
      let u := b.1
      let v := b.2.1
      let w := b.2.2
      if r=0 then (x*u, y*(u+w)+(x+z)*v, x*w+z*u+z*w)
      else if r=1 then (x*(v+w)+(y+z)*u, y*v, y*w+z*v+z*w)
      else if r=2 then (x*(v+w)+(y+z)*u+z*w, y*v+z*w, y*w+z*v)
      else ((X+1)*(x*(v+w)+(y+z)*u)+z*w, (X+1)*y*v+z*w,
            (X+1)*(y*w+z*v)+X*z*w)
  let g : (ℕ[X] × ℕ[X] × ℕ[X]) → (ℕ[X] × ℕ[X] × ℕ[X]) → ℕ[X] :=
    fun a b => a.1*(b.2.1+b.2.2) + a.2.1*(b.1+b.2.2) +
      a.2.2*(b.1+b.2.1+b.2.2)
  let C : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop := fun n a =>
    ∀ D : ℕ → (ℕ[X] × ℕ[X] × ℕ[X]) → Prop,
      D 0 (0,0,1) → D 0 (0,1,0) →
      (∀ (r : Fin 4) {i j p q}, D i p → D j q →
        D (i+j+if r=3 then 1 else 0) (op r p q)) → D n a
  have he (a b c) : g (op 2 a b) c = g (op 1 a b) c + a.2.2*b.2.2*c.2.2 := by
    simp +decide [g,op];ring
  obtain ⟨s,a,ca,_,ha⟩ := extract_series op g C rfl rfl rfl G
  have hb := message_bounds op g C rfl rfl rfl ca
  have hl := lc_push _ (s+1) _ hb.1 (hb.2 (finish_cap op g C he h1 h2))
  dsimp only
  intro i hi _
  rw [ha]
  exact hl i hi

end OMA.R_arxiv_2007_08565_R2
