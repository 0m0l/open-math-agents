import OMAReductions.R_oeis_a300012_R1

-- Reduction oeis-a300012.R1.H2.R2 of the finite inverse comparison
-- Credit: @NIGHTPURI
-- Uses and modifies path, prime interchange, extension and indexing lemmas
-- by @Aranduil in #269827 at c3b222801af567d9b55362c82ae43b6daf2c0976.
-- Parent reduction by @Air-crypto in #175004.

/-!
The tests use only the arrival times in the unrestricted inverse minimum.
Labels start at one, positions at zero. Jump x y means that x was the
last label covered among the first y-1 and y sets a new record. D is the
prime-factor distance. Inside refers to strict interior visits in time.

A record transition adds at most two extra steps. A prime absent from
both ends costs two extra steps by itself. Thus an ordered pair of
interior visits forcing a detour by the triangle inequality rules out
any prime larger than all four labels. A single witness also works.
For coprime endpoints the ability to visit a new prime via the scaled
path through one forces an interior visit without a timing hypothesis.
For comparable endpoints every interior visit forces a detour.

No assumption asks for a repair, any prime restriction on a path, or
equality of the bounded and unrestricted minima.
-/

namespace OMA.R_oeis_a300012_R1_H2_R2

/-- In a noncoprime record jump with two extra steps, a label below
twice the new record is visited in the interior. -/
def H1 : Prop :=
  let Adj (x y : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ (y = x*p ∨ x = y*p)

  let Path (L : List ℕ) : Prop :=
    L.head? = some 1 ∧ L.Nodup ∧ L.IsChain Adj ∧ 0 ∉ L

  let Covers (L : List ℕ) (k : ℕ) : Prop := ∀ n : ℕ, 0 < n → n ≤ k → n ∈ L

  let Earlier (L M : List ℕ) (k : ℕ) : Prop :=
    ∀ n : ℕ, 0 < n → n ≤ k → (∀ j, 0 < j → j < n → L.idxOf j = M.idxOf j) →
      L.idxOf n ≤ M.idxOf n

  let Optimal (L : List ℕ) (k : ℕ) : Prop :=
    Path L ∧ Covers L k ∧ ∀ M, Path M → Covers M k → Earlier L M k

  let wt (x : ℕ) := x.primeFactorsList.length
  let D (x y : ℕ) := wt (x / x.gcd y) + wt (y / x.gcd y)
  let Jump (L : List ℕ) (x y : ℕ) : Prop := 0 < x ∧ x < y ∧
      (∀ j, 0 < j → j < y → L.idxOf j ≤ L.idxOf x) ∧ L.idxOf x < L.idxOf y

  let Inside (L : List ℕ) (x y n : ℕ) : Prop :=
      0 < n ∧ L.idxOf x < L.idxOf n ∧ L.idxOf n < L.idxOf y
  ∀ (L : List ℕ) (x y : ℕ), Optimal L (2*y-1) → Jump L x y → ¬x.Coprime y →
    L.idxOf y = L.idxOf x + D x y + 2 →
    ∃ n ≤ 2*y-1, Inside L x y n

/-- For incomparable record endpoints, if an interior visit has
occurred by the specified priority, two such labels in time order
already force positive excess. They may coincide. -/
def H2 : Prop :=
  let Adj (x y : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ (y = x*p ∨ x = y*p)

  let Path (L : List ℕ) : Prop :=
    L.head? = some 1 ∧ L.Nodup ∧ L.IsChain Adj ∧ 0 ∉ L

  let Covers (L : List ℕ) (k : ℕ) : Prop := ∀ n : ℕ, 0 < n → n ≤ k → n ∈ L

  let Earlier (L M : List ℕ) (k : ℕ) : Prop :=
    ∀ n : ℕ, 0 < n → n ≤ k → (∀ j, 0 < j → j < n → L.idxOf j = M.idxOf j) →
      L.idxOf n ≤ M.idxOf n

  let Optimal (L : List ℕ) (k : ℕ) : Prop :=
    Path L ∧ Covers L k ∧ ∀ M, Path M → Covers M k → Earlier L M k

  let wt (x : ℕ) := x.primeFactorsList.length
  let D (x y : ℕ) := wt (x / x.gcd y) + wt (y / x.gcd y)
  let Jump (L : List ℕ) (x y : ℕ) : Prop := 0 < x ∧ x < y ∧
      (∀ j, 0 < j → j < y → L.idxOf j ≤ L.idxOf x) ∧ L.idxOf x < L.idxOf y

  let Inside (L : List ℕ) (x y n : ℕ) : Prop :=
      0 < n ∧ L.idxOf x < L.idxOf n ∧ L.idxOf n < L.idxOf y
  ∀ (L : List ℕ) (x y : ℕ),
    let q := Nat.nth Nat.Prime (L.idxOf x + 1)
    Optimal L q → y < q → Jump L x y → ¬x ∣ y →
    L.idxOf y = L.idxOf x + D x y + 2 →
    (∃ n ≤ q, Inside L x y n) →
    ∃ w ≤ q, ∃ u ≤ q, Inside L x y w ∧ Inside L x y u ∧
      L.idxOf w ≤ L.idxOf u ∧ D x y < D x w + D w u + D u y

section Comparison

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a300012_R1.H2 := by
  let Adj (x y : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ (y = x*p ∨ x = y*p)

  let Path (L : List ℕ) : Prop :=
    L.head? = some 1 ∧ L.Nodup ∧ L.IsChain Adj ∧ 0 ∉ L

  let Covers (L : List ℕ) (k : ℕ) : Prop := ∀ n : ℕ, 0 < n → n ≤ k → n ∈ L

  let Earlier (L M : List ℕ) (k : ℕ) : Prop :=
    ∀ n : ℕ, 0 < n → n ≤ k → (∀ j, 0 < j → j < n → L.idxOf j = M.idxOf j) →
      L.idxOf n ≤ M.idxOf n

  let Optimal (L : List ℕ) (k : ℕ) : Prop :=
    Path L ∧ Covers L k ∧ ∀ M, Path M → Covers M k → Earlier L M k

  let wt (x : ℕ) := x.primeFactorsList.length

  have wt_value (x : ℕ) : wt x = (x.primeFactorsList.length) := rfl

  have adj_rev {x y : ℕ} (h : Adj x y) : Adj y x := by
    obtain ⟨p,hp,h⟩ := h
    exact ⟨p,hp,h.symm⟩

  have adj_pos {x y : ℕ} (h : Adj x y) (hx : x ≠ 0) : y ≠ 0 := by
    obtain ⟨p,hp,h|h⟩ := h
    · rw [h];exact mul_ne_zero hx hp.ne_zero
    · intro hy;simp [hy] at h;contradiction

  have wt_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : wt (x*y) = wt x + wt y := by
    simpa only [wt,List.length_append] using (Nat.perm_primeFactorsList_mul hx hy).length_eq

  have factor_sum {f : ℕ → ℤ} {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) :
      ((x*p).primeFactorsList.map f).sum = (x.primeFactorsList.map f).sum + f p := by
    rw [((Nat.perm_primeFactorsList_mul hx hp.ne_zero).map f).sum_eq,
      Nat.primeFactorsList_prime hp,List.map_append,List.sum_append]
    simp

  have weight_step (f : ℕ → ℤ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) {x y : ℕ}
      (h : Adj x y) (hx : x ≠ 0) :
      (x.primeFactorsList.map f).sum ≤ (y.primeFactorsList.map f).sum + 1 := by
    have hy := adj_pos h hx
    obtain ⟨p,hp,h|h⟩ := h <;> have := hf p
    · rw [h,factor_sum hx hp];omega
    · rw [h,factor_sum hy hp];omega

  have sum_eq_const {f : ℕ → ℤ} {l : List ℕ} {a : ℤ} (h : ∀ p ∈ l, f p = a) :
      (l.map f).sum = l.length * a := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨ha,h⟩ := List.forall_mem_cons.mp h
      rw [List.map_cons,List.sum_cons,ha,ih h,List.length_cons,Nat.cast_succ]
      ring
  have idx_map {f : ℕ → ℕ} (hf : Function.Injective f) (L : List ℕ) (x : ℕ) :
      (L.map f).idxOf (f x) = L.idxOf x := by
    induction L with
    | nil => simp
    | cons y L ih =>
      by_cases h : y = x
      · simp [h]
      · have h' : f y ≠ f x := hf.ne h
        simp [h,h',ih]

  let flip (p q x : ℕ) :=
    if x = 0 then 0 else (x.primeFactorsList.map (Equiv.swap p q)).prod

  have flip_value (p q x : ℕ) : flip p q x = (if x = 0 then 0 else (x.primeFactorsList.map (Equiv.swap p q)).prod) := rfl

  have swap_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℕ} (hx : x.Prime) : (Equiv.swap p q x).Prime := by
    by_cases a : x = p
    · simp [a,hq]
    by_cases b : x = q
    · simp [b,hp]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact hx

  have flip_prod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) (hx : x ≠ 0) :
      List.Perm (x.primeFactorsList.map (Equiv.swap p q)) (flip p q x).primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · rw [flip_value,if_neg hx]
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      exact swap_prime hp hq (Nat.prime_of_mem_primeFactorsList hi)

  have flip_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) : flip p q (flip p q x) = x := by
    by_cases hx : x = 0
    · simp [hx,flip]
    have h := ((flip_prod hp hq x hx).map (Equiv.swap p q)).prod_eq
    have he : x = ((flip p q x).primeFactorsList.map (Equiv.swap p q)).prod := by
      simpa [List.map_map,Function.comp_def,Nat.prod_primeFactorsList hx] using h
    have hn : flip p q x ≠ 0 := by
      intro hz
      rw [hz,Nat.primeFactorsList_zero,List.map_nil,List.prod_nil] at he
      simp [he,flip] at hz
    rw [flip_value,if_neg hn]
    exact he.symm

  have flip_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Function.Injective (flip p q) :=
    Function.LeftInverse.injective (f := flip p q) (g := flip p q) (flip_inv hp hq)

  have flip_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℕ} (hx : x ≠ 0) : flip p q x ≠ 0 := by
    have h := (flip_inj hp hq).ne hx
    simpa only [show flip p q 0 = 0 by simp [flip]] using h

  have flip_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℕ} (hx : ¬ q ∣ x) : ¬ p ∣ flip p q x := by
    have hn : x ≠ 0 := fun h => hx (by simp [h])
    intro hd
    have h := (Nat.mem_primeFactorsList_iff_dvd (flip_ne hp hq hn) hp).mpr hd
    obtain ⟨i,hi,he⟩ := List.mem_map.mp ((flip_prod hp hq x hn).mem_iff.mpr h)
    have heq : i = q := (Equiv.swap p q).injective (by simpa using he)
    subst i
    exact hx (Nat.dvd_of_mem_primeFactorsList hi)

  have flip_adj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x y : ℕ} (h : Adj x y) : Adj (flip p q x) (flip p q y) := by
    have go (x r : ℕ) (hr : r.Prime) : flip p q (x*r) = flip p q x * Equiv.swap p q r := by
      by_cases hx : x = 0
      · simp [hx,flip]
      rw [flip_value,if_neg (mul_ne_zero hx hr.ne_zero),flip_value,if_neg hx,
        ((Nat.perm_primeFactorsList_mul hx hr.ne_zero).map (Equiv.swap p q)).prod_eq,
        Nat.primeFactorsList_prime hr,List.map_append,List.prod_append,List.map_singleton,
        List.prod_singleton]
    obtain ⟨r,hr,h⟩ := h
    refine ⟨_,swap_prime hp hq hr,?_⟩
    rcases h with rfl|rfl
    · exact Or.inl (go _ _ hr)
    · exact Or.inr (go _ _ hr)

  have flip_path {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {L : List ℕ} (h : Path L) : Path (L.map (flip p q)) := by
    refine ⟨by simp [List.head?_map,h.1,flip],h.2.1.map (flip_inj hp hq),?_,?_⟩
    · rw [List.isChain_map]
      exact h.2.2.1.imp (fun _ _ => flip_adj hp hq)
    · intro hh
      obtain ⟨x,hx,h0⟩ := List.mem_map.mp hh
      exact flip_ne hp hq (fun e => h.2.2.2 (e ▸ hx)) h0

  have flip_fix {p q x : ℕ} (hp : ¬ p ∣ x) (hq : ¬ q ∣ x) : flip p q x = x := by
    have hn : x ≠ 0 := fun h => hp (by simp [h])
    have he : x.primeFactorsList.map (Equiv.swap p q) = x.primeFactorsList.map id := by
      apply List.map_congr_left
      intro i hi
      have := Nat.dvd_of_mem_primeFactorsList hi
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)
    rw [flip_value,if_neg hn,he,List.map_id,Nat.prod_primeFactorsList hn]

  have flip_small {p q x : ℕ} (hx : 0 < x) (h : x < p) (h' : x < q) : flip p q x = x :=
    flip_fix (fun hd => (Nat.le_of_dvd hx hd).not_gt h)
      (fun hd => (Nat.le_of_dvd hx hd).not_gt h')

  have down (x : ℕ) (hx : x ≠ 0) :
      ∃ U : List ℕ, (U ++ [1]).head? = some x ∧
        (U ++ [1]).IsChain Adj ∧ (U ++ [1]).Nodup ∧ U.length = wt x ∧
        ∀ a ∈ U, a ∣ x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases he : x = 1
      · exact ⟨[],by simp [he],by simp,by simp,by simp [wt,he],by simp⟩
      let p := x.minFac
      have hp : p.Prime := Nat.minFac_prime he
      let y := x/p
      have hy : y*p = x := Nat.div_mul_cancel (Nat.minFac_dvd x)
      have hy0 : y ≠ 0 := by intro h; rw [h,zero_mul] at hy;exact hx hy.symm
      have hlt : y < x := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨U,hu,hc,hn,hl,hd⟩ := ih y hlt hy0
      refine ⟨x :: U,rfl,?_,?_,?_,?_⟩
      · obtain ⟨V,hv⟩ := List.head?_eq_some_iff.mp hu
        rw [List.cons_append,hv,List.isChain_cons_cons]
        rw [hv] at hc
        exact ⟨⟨p,hp,Or.inr hy.symm⟩,hc⟩
      · rw [List.cons_append,List.nodup_cons]
        refine ⟨?_,hn⟩
        intro h
        rcases List.mem_append.mp h with h|h
        · exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) (hd _ h))
        exact he (List.mem_singleton.mp h)
      · have h := wt_mul hy0 hp.ne_zero
        rw [hy,show wt p = 1 by rw [wt_value,Nat.primeFactorsList_prime hp];rfl] at h
        rw [List.length_cons,hl,h]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact dvd_refl _
        exact dvd_trans (hd _ ha) ⟨p,hy.symm⟩

  have through_one {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : Nat.Coprime x y) :
      ∃ W : List ℕ, W.head? = some x ∧ W.getLast? = some y ∧
        W.IsChain Adj ∧ W.Nodup ∧ 0 ∉ W ∧ W.length = wt x + wt y + 1 ∧
        1 ∈ W ∧ W.idxOf 1 = wt x := by
    obtain ⟨U,hu,cu,nu,lu,du⟩ := down x hx
    obtain ⟨V,hv,cv,nv,lv,dv⟩ := down y hy
    have a : 1 ∉ U := fun h => (List.nodup_append.mp nu).2.2 _ h _ (by simp) rfl
    have b : 1 ∉ V := fun h => (List.nodup_append.mp nv).2.2 _ h _ (by simp) rfl
    have cr : (1 :: V.reverse).IsChain Adj := by
      have h : (V ++ [1]).reverse.IsChain Adj :=
        List.isChain_reverse.mpr (cv.imp (fun _ _ h => adj_rev h))
      simpa using h
    have hn : (U ++ (1 :: V.reverse)).Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_append.mp nu).1,?_,?_⟩
      · exact List.nodup_cons.mpr ⟨by simpa using b,List.nodup_reverse.mpr (List.nodup_append.mp nv).1⟩
      · rintro z hz w h rfl
        rcases List.mem_cons.mp h with rfl|h
        · contradiction
        have hh := Nat.dvd_gcd (du _ hz) (dv _ (List.mem_reverse.mp h))
        rw [hc.gcd_eq_one] at hh
        exact a ((Nat.eq_one_of_dvd_one hh) ▸ hz)
    refine ⟨U ++ (1 :: V.reverse),?_,?_,?_,hn,?_,?_,by simp,?_⟩
    · rw [show U ++ (1 :: V.reverse) = (U ++ [1]) ++ V.reverse by simp]
      rw [List.head?_append,hu];rfl
    · have hh := congrArg List.getLast? (show (V ++ [1]).reverse = 1 :: V.reverse by simp)
      rw [List.getLast?_reverse,hv] at hh
      simp [List.getLast?_append,hh.symm]
    · have h := List.isChain_append.mp cu
      apply h.1.append cr
      simpa using h.2.2
    · simp only [List.mem_append,List.mem_cons,List.mem_reverse]
      rintro (h|h|h)
      · exact hx (zero_dvd_iff.mp (du _ h))
      · contradiction
      · exact hy (zero_dvd_iff.mp (dv _ h))
    · simp [lu,lv,Nat.add_assoc]
    · rw [List.idxOf_append_of_notMem a,lu]; simp

  have scale_chain {L : List ℕ} (h : L.IsChain Adj) (c : ℕ) :
      (L.map (c*·)).IsChain Adj := by
    rw [List.isChain_map]
    apply h.imp
    intro x y he
    obtain ⟨p,hp,h|h⟩ := he
    · exact ⟨p,hp,Or.inl (by simp [h,mul_assoc])⟩
    · exact ⟨p,hp,Or.inr (by simp [h,mul_assoc])⟩

  have scale_nonzero {L : List ℕ} {c : ℕ} (hc : c ≠ 0) (h : 0 ∉ L) :
      0 ∉ L.map (c*·) := by
    intro hh
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hh
    exact (mul_ne_zero hc (show z ≠ 0 by rintro rfl;contradiction)) he

  have route {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃ W : List ℕ, W.head? = some x ∧ W.getLast? = some y ∧
        W.IsChain Adj ∧ W.Nodup ∧ 0 ∉ W ∧ W.length = wt (x / Nat.gcd x y) + wt (y / Nat.gcd x y) + 1 := by
    let g := Nat.gcd x y
    have hg : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
    have h1 : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hx' : x/g ≠ 0 := by intro h;simp [h] at h1;exact hx h1.symm
    have hy' : y/g ≠ 0 := by intro h;simp [h] at h2;exact hy h2.symm
    obtain ⟨W,a,b,c,d,e,l,_⟩ := through_one hx' hy' (Nat.coprime_div_gcd_div_gcd hg)
    refine ⟨W.map (g*·),by simp [List.head?_map,a,h1],by simp [List.getLast?_map,b,h2],
      scale_chain c _,d.map (mul_right_injective₀ hg.ne'),scale_nonzero hg.ne' e,?_⟩
    rw [List.length_map,l]

  have last_some {L : List ℕ} (h : Path L) : ∃ x, L.getLast? = some x ∧ x ≠ 0 := by
    have hn : L ≠ [] := by intro hl;have := h.1;simp [hl] at this
    refine ⟨L.getLast hn,by simp [List.getLast?_eq_some_getLast hn],?_⟩
    intro hi
    exact h.2.2.2 (hi ▸ List.getLast_mem hn)

  have prime_avoid (L : List ℕ) (u : ℕ) :
      ∃ r : ℕ, r.Prime ∧ u < r ∧ ∀ x ∈ L, 0 < x → ¬ r ∣ x := by
    obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (max u L.sum+1)
    refine ⟨p,h,by omega,?_⟩
    intro x hx hx0 hd
    have h1 := Nat.le_of_dvd hx0 hd
    have h2 : x ≤ L.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    omega

  have attach {P S W : List ℕ} {x y q : ℕ} (hp : Path P) (hl : P.getLast? = some x)
      (hs : S.head? = some y) (sc : S.IsChain Adj) (sn : S.Nodup) (sz : 0 ∉ S)
      (hd : ∀ a ∈ P, a ∉ S) (hq : q.Prime)
      (hf : ∀ a ∈ P ++ S, ¬ q ∣ a)
      (wa : W.head? = some x) (wb : W.getLast? = some y) (wc : W.IsChain Adj)
      (wn : W.Nodup) (wz : 0 ∉ W) :
      Path (P ++ (W.map (q*·) ++ S)) := by
    have he : (W.map (q*·)).head? = some (q*x) := by simp [List.head?_map,wa]
    have hv : (W.map (q*·)).getLast? = some (q*y) := by simp [List.getLast?_map,wb]
    have hw (a : ℕ) (ha : a ∈ W.map (q*·)) : q ∣ a := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha;exact dvd_mul_right _ _
    refine ⟨by rw [List.head?_append,hp.1];rfl,?_,?_,?_⟩
    · have hh : (W.map (q*·) ++ S).Nodup := by
        refine List.nodup_append.mpr ⟨wn.map (mul_right_injective₀ hq.ne_zero),sn,?_⟩
        rintro a ha b hb rfl
        exact hf _ (List.mem_append.mpr (Or.inr hb)) (hw _ ha)
      refine List.nodup_append.mpr ⟨hp.2.1,hh,?_⟩
      rintro a ha b hb rfl
      rcases List.mem_append.mp hb with hb|hb
      · exact hf _ (List.mem_append.mpr (Or.inl ha)) (hw _ hb)
      · exact hd _ ha hb
    · have hws : (W.map (q*·) ++ S).IsChain Adj := by
        apply (scale_chain wc q).append sc
        rw [hv,hs]
        simpa using
          (show Adj (q*y) y from ⟨q,hq,Or.inr (Nat.mul_comm _ _)⟩)
      apply hp.2.2.1.append hws
      rw [hl,List.head?_append,he]
      simpa using (show Adj x (q*x) from ⟨q,hq,Or.inl (Nat.mul_comm _ _)⟩)
    · have := hp.2.2.2
      have := scale_nonzero hq.ne_zero wz
      simp_all only [List.mem_append,not_false_eq_true,or_self]

  have extend_one {L : List ℕ} (h : Path L) (y : ℕ) (hy : y ≠ 0) :
      ∃ B, Path (L ++ B) ∧ y ∈ L ++ B := by
    by_cases he : y ∈ L
    · exact ⟨[],by simpa,by simpa⟩
    obtain ⟨x,hx,hx0⟩ := last_some h
    obtain ⟨r,hr,_,hf⟩ := prime_avoid (L ++ [y]) 0
    obtain ⟨W,a,b,c,d,e,_⟩ := route hx0 hy
    have hz : 0 ∉ L ++ [y] := by simp [h.2.2.2,Ne.symm hy]
    refine ⟨W.map (r*·) ++ [y],?_,by simp⟩
    apply attach h hx (by simp : [y].head? = some y) (by simp) (by simp)
      (by simp [Ne.symm hy]) (by intro a ha; simp; rintro rfl;contradiction) hr _ a b c d e
    intro z h
    exact hf z h (Nat.pos_of_ne_zero (by rintro rfl;contradiction))

  have extend_path {L : List ℕ} (h : Path L) (k : ℕ) :
      ∃ B, Path (L ++ B) ∧ Covers (L ++ B) k := by
    induction k with
    | zero => exact ⟨[],by simpa,fun n hn hu => by omega⟩
    | succ k ih =>
      obtain ⟨A,ha,hc⟩ := ih
      obtain ⟨B,hb,hm⟩ := extend_one ha (k+1) (by omega)
      refine ⟨A ++ B,by rwa [← List.append_assoc],?_⟩
      intro n hn hu
      rw [← List.append_assoc]
      by_cases h : n = k+1
      · rwa [h]
      · exact List.mem_append.mpr (Or.inl (hc n hn (by omega)))

  have optimal_compare {L N : List ℕ} {k q : ℕ} (h : Optimal L k) (hn : Path N)
      (hq : q ≤ k) (hu : 0 < q)
      (hc : ∀ i, 0 < i → i < q → i ∈ N ∧ N.idxOf i ≤ L.idxOf i) (hm : q ∈ N) :
      L.idxOf q ≤ N.idxOf q := by
    obtain ⟨B,hb,hk⟩ := extend_path hn k
    have he := h.2.2 _ hb hk
    have hprev : ∀ j, 0 < j → j < q → L.idxOf j = (N ++ B).idxOf j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj hlt
        obtain ⟨hjN,hjl⟩ := hc j hj hlt
        exact le_antisymm (he j hj (by omega) (fun i hi h => ih i h hi (by omega)))
          (by rwa [List.idxOf_append_of_mem hjN])
    have := he q hu hq hprev
    rwa [List.idxOf_append_of_mem hm] at this

  have prefix_path {A B : List ℕ} (h : Path (A ++ B)) (hn : A ≠ []) : Path A := by
    obtain ⟨u,T,rfl⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨h.1,(List.nodup_append.mp h.2.1).1,(List.isChain_append.mp h.2.2.1).1,
      fun hz => h.2.2.2 (List.mem_append.mpr (Or.inl hz))⟩

  have splice_parts {P M S : List ℕ} (h : Path (P ++ (M ++ S))) (hn : P ≠ []) :
      Path P ∧ S.IsChain Adj ∧ S.Nodup ∧ 0 ∉ S ∧ ∀ a ∈ P, a ∉ S := by
    have h1 := List.nodup_append.mp h.2.1
    have h2 := List.isChain_append.mp h.2.2.1
    refine ⟨prefix_path h hn,(List.isChain_append.mp h2.2.1).2.1,
      (List.nodup_append.mp h1.2.1).2.1,?_,?_⟩
    · intro hs
      exact h.2.2.2 (by simp [hs])
    · intro a ha hs
      exact h1.2.2 a ha a (List.mem_append.mpr (Or.inr hs)) rfl

  have idx_during {x q : ℕ} {W : List ℕ} (hq : q.Prime)
      (hm : 1 ∈ W) (hw : W.idxOf 1 = wt x) :
      q ∈ W.map (q*·) ∧ (W.map (q*·)).idxOf q = wt x := by
    have he := idx_map (f := (q*·)) (mul_right_injective₀ hq.ne_zero) W 1
    rw [mul_one,hw] at he
    exact ⟨List.mem_map.mpr ⟨1,hm,mul_one _⟩,he⟩
  have rename_index {q r j : ℕ} (hq : q.Prime) (hr : r.Prime) (hj : 0 < j) (hu : j < q)
      (hv : q < r) (S : List ℕ) :
      (S.map (flip q r)).idxOf j = S.idxOf j := by
    have h := idx_map (flip_inj hq hr) S j
    rwa [flip_small hj hu (hu.trans hv)] at h

  have replace_middle {P M S W : List ℕ} {x y q k : ℕ}
      (ho : Optimal (P ++ (M ++ S)) k)
      (hx : x ≠ 0) (hxq : x < q) (hl : P.getLast? = some x) (hy : S.head? = some y)
      (hy0 : y ≠ 0) (hyq : y < q) (hq : q.Prime) (hk : q ≤ k)
      (hm : ∀ a ∈ M, q ≤ a)
      (hcost : P.length + wt x < (P ++ (M ++ S)).idxOf q)
      (wa : W.head? = some x) (wb : W.getLast? = some y) (wc : W.IsChain Adj)
      (wn : W.Nodup) (wz : 0 ∉ W) (wi : 1 ∈ W) (wj : W.idxOf 1 = wt x)
      (wlen : W.length ≤ M.length) : False := by
    obtain ⟨r,hr,hrq,hfree⟩ := prime_avoid (P ++ (M ++ S)) q
    let f := flip q r
    have hpath : Path (P.map f ++ (M.map f ++ S.map f)) := by
      simpa only [List.map_append] using flip_path hq hr ho.1
    have hne : P.map f ≠ [] := by simp;intro h;simp [h] at hl
    obtain ⟨hP,hS,hN,hZ,hD⟩ := splice_parts hpath hne
    have hu : ∀ a ∈ P.map f ++ S.map f, ¬ q ∣ a := by
      intro a ha
      rw [← List.map_append] at ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hi' : i ∈ P ++ (M ++ S) := by
        rcases List.mem_append.mp hi with h|h <;> simp [h]
      have hn : i ≠ 0 := by rintro rfl;exact ho.1.2.2.2 hi'
      exact flip_free hq hr (hfree i hi' (Nat.pos_of_ne_zero hn))
    have hl' : (P.map f).getLast? = some x := by
      have hxp : x ∈ P := by obtain ⟨U,h⟩ := List.getLast?_eq_some_iff.mp hl;simp [h]
      have hnxq : ¬ q ∣ x := by
        intro hd
        have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
        omega
      simp [List.getLast?_map,hl,f,flip_fix hnxq (hfree _ (by simp [hxp]) (Nat.pos_of_ne_zero hx))]
    have hy' : (S.map f).head? = some y := by
      simp [List.head?_map,hy,f,flip_small (Nat.pos_of_ne_zero hy0) hyq (hyq.trans hrq)]
    let Q := W.map (q*·)
    have hnew := attach hP hl' hy' hS hN hZ hD hq hu wa wb wc wn wz
    have hcmp : ∀ j, 0 < j → j < q → j ∈ P.map f ++ (Q ++ S.map f) ∧
        (P.map f ++ (Q ++ S.map f)).idxOf j ≤ (P ++ (M ++ S)).idxOf j := by
      intro j hj hjq
      have hfix : f j = j := flip_small hj hjq (hjq.trans hrq)
      have hT (U : List ℕ) : j ∈ U.map f ↔ j ∈ U := by
        have h := List.mem_map_of_injective (flip_inj hq hr) (a := j) (l := U)
        rwa [show flip q r j = j from hfix] at h
      have he : j ∈ P ∨ j ∈ S := by
        have hh := ho.2.1 j hj (by omega)
        have hn : j ∉ M := fun h => hjq.not_ge (hm _ h)
        simpa [hn] using hh
      refine ⟨by simp only [List.mem_append,hT];tauto,?_⟩
      by_cases h : j ∈ P
      · rw [List.idxOf_append_of_mem ((hT P).mpr h),List.idxOf_append_of_mem h]
        exact le_of_eq (rename_index hq hr hj hjq hrq _)
      · have hq' : j ∉ Q := by
          intro h
          obtain ⟨i,_,hi⟩ := List.mem_map.mp h
          exact hjq.not_ge (Nat.le_of_dvd hj ⟨i,hi.symm⟩)
        rw [List.idxOf_append_of_notMem (mt (hT P).mp h),List.idxOf_append_of_notMem h,
          List.idxOf_append_of_notMem hq',List.idxOf_append_of_notMem
            (show j ∉ M from fun h => hjq.not_ge (hm _ h)),List.length_map]
        have hlen : Q.length ≤ M.length := by simpa [Q] using wlen
        unfold f
        rw [rename_index hq hr hj hjq hrq S]
        omega
    have hw := idx_during hq wi wj
    have he := optimal_compare ho hnew hk hq.pos hcmp
      (List.mem_append.mpr <| Or.inr <| List.mem_append.mpr <| Or.inl hw.1)
    have hnp : q ∉ P.map f := fun h => hu _ (List.mem_append.mpr <| Or.inl h) (dvd_refl _)
    rw [List.idxOf_append_of_notMem hnp,List.idxOf_append_of_mem hw.1,hw.2,List.length_map] at he
    omega
  have prefix_at {L : List ℕ} {x : ℕ} (h : x ∈ L) :
      ∃ P S : List ℕ, L = P ++ S ∧ P.getLast? = some x ∧ P.length = L.idxOf x + 1 := by
    have he := List.idxOf_lt_length_of_mem h
    refine ⟨L.take (L.idxOf x+1),L.drop (L.idxOf x+1),(List.take_append_drop _ _).symm,?_,?_⟩
    · rw [List.take_succ_eq_append_getElem he,List.getElem_idxOf he]
      simp
    · rw [List.length_take,min_eq_left he]
  have maximum_prior (L : List ℕ) {n : ℕ} (hn : 0 < n) :
      ∃ x : ℕ, 0 < x ∧ x ≤ n ∧ ∀ j, 0 < j → j ≤ n → L.idxOf j ≤ L.idxOf x := by
    obtain ⟨x,hx,hg⟩ := Finset.exists_max_image (Finset.Icc 1 n) (fun j => L.idxOf j)
      ⟨n,Finset.mem_Icc.mpr ⟨hn,le_rfl⟩⟩
    exact ⟨x,(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,
      fun j hj hu => hg j (Finset.mem_Icc.mpr ⟨hj,hu⟩)⟩
  have lex_choice (C : List ℕ → Prop) (h : ∃ L, C L) (f : List ℕ → ℕ → ℕ) (n : ℕ) :
      ∃ L, C L ∧ ∀ M, C M → ∀ i < n, (∀ j < i, f L j = f M j) → f L i ≤ f M i := by
    classical
    induction n with
    | zero =>
      obtain ⟨L,hL⟩ := h
      exact ⟨L,hL,by simp⟩
    | succ n ih =>
      obtain ⟨X,hx,hmin⟩ := ih
      let P := fun t => ∃ L, C L ∧ (∀ j < n, f X j = f L j) ∧ f L n = t
      have hex : ∃ t, P t := ⟨f X n,X,hx,fun _ _ => rfl,rfl⟩
      obtain ⟨L,hL,hprev,ht⟩ := Nat.find_spec hex
      refine ⟨L,hL,?_⟩
      intro M hM i hi hp
      by_cases hn : i = n
      · subst i
        rw [ht]
        exact Nat.find_min' hex ⟨M,hM,fun j hj => (hprev j hj).trans (hp j hj),rfl⟩
      · have hlt : i < n := by omega
        rw [← hprev i hlt]
        exact hmin M hM i hlt (fun j hj => (hprev j (by omega)).trans (hp j hj))

  let Controlled (L : List ℕ) (m : ℕ) : Prop :=
    ∀ i, ∀ h : i < L.length, i < m → ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime i
  have to_shifted {k : ℕ} (h : ∃ M, Optimal M (k+1) ∧ Controlled M M.length)
      (L : List ℕ) (hh : L.head? = some 0) (hn : L.Nodup)
      (hc : L.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧ (v+1 = (u+1)*p ∨ u+1 = (v+1)*p)))
      (hk : ∀ j ≤ k, j ∈ L) :
      ∃ B : List ℕ, B.head? = some 0 ∧ B.Nodup ∧
        B.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧ (v+1 = (u+1)*p ∨ u+1 = (v+1)*p)) ∧
        (∀ i (hi : i < B.length) p, p.Prime → p ∣ B[i]+1 → p ≤ Nat.nth Nat.Prime i) ∧
        (∀ j ≤ k, j ∈ B) ∧
        ∀ j ≤ k, (∀ r < j, B.idxOf r = L.idxOf r) → B.idxOf j ≤ L.idxOf j := by
    obtain ⟨M,hm,hb⟩ := h
    have hL : Path (L.map Nat.succ) := by
      refine ⟨by simp [List.head?_map,hh],hn.map Nat.succ_injective,?_,by simp⟩
      rw [List.isChain_map]
      exact hc
    have hcov : Covers (L.map Nat.succ) (k+1) := by
      rintro (_|j) hj hu
      · omega
      exact List.mem_map.mpr ⟨j,hk j (by omega),rfl⟩
    let B := M.map Nat.pred
    have he : B.map Nat.succ = M := by
      unfold B
      rw [List.map_map]
      calc
        _ = M.map id := by
          apply List.map_congr_left
          intro u hu
          have h0 : u ≠ 0 := by rintro rfl;exact hm.1.2.2.2 hu
          exact Nat.succ_pred h0
        _ = M := List.map_id _
    have hB : Path (B.map Nat.succ) := by rw [he];exact hm.1
    refine ⟨B,by simp [B,List.head?_map,hm.1.1],List.Nodup.of_map _ hB.2.1,?_,?_,?_,?_⟩
    · exact (List.isChain_map _).mp hB.2.2.1
    · intro i hi p hp hd
      rw [← he] at hb
      apply hb i (by simpa using hi) (by simpa using hi) p hp
      rwa [List.getElem_map]
    · intro j hj
      apply (List.mem_map_of_injective Nat.succ_injective).mp
      rw [he]
      exact hm.2.1 _ (by omega) (by omega)
    · intro j hj hs
      have hu := hm.2.2 _ hL hcov (j+1) (by omega) (by omega)
      rw [← he] at hu
      simp only [idx_map Nat.succ_injective] at hu
      apply hu
      rintro (_|r) hr ha
      · omega
      rw [idx_map Nat.succ_injective,idx_map Nat.succ_injective]
      exact hs _ (by omega)

  let D (x y : ℕ) := wt (x / x.gcd y) + wt (y / x.gcd y)
  let V (f : ℕ → ℤ) (x : ℕ) := (x.primeFactorsList.map f).sum
  let pos (x y : ℕ) (r : ℕ) : ℤ := if r ∣ x / x.gcd y then 1 else -1

  have v_product (f : ℕ → ℤ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      V f (a * b) = V f a + V f b := by
    unfold V
    rw [((Nat.perm_primeFactorsList_mul ha hb).map f).sum_eq,List.map_append,List.sum_append]

  have measured {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      V (pos x y) x = V (pos x y) y + D x y := by
    let g := x.gcd y
    have hg : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
    have h1 : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h3 : x/g ≠ 0 := by intro h;simp [h] at h1;exact hx h1.symm
    have h4 : y/g ≠ 0 := by intro h;simp [h] at h2;exact hy h2.symm
    have ha : V (pos x y) (x/g) = wt (x/g) * (1:ℤ) := by
      apply sum_eq_const
      intro p hp
      exact if_pos (Nat.dvd_of_mem_primeFactorsList hp)
    have hb : V (pos x y) (y/g) = wt (y/g) * (-1:ℤ) := by
      apply sum_eq_const
      intro p hp
      have hu : Nat.Coprime (x/g) (y/g) := Nat.coprime_div_gcd_div_gcd hg
      have hne := Nat.prime_of_mem_primeFactorsList hp
      apply if_neg
      intro hd
      exact hne.not_dvd_one (by rw [← hu.gcd_eq_one]
                                exact Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactorsList hp))
    have he := v_product (pos x y) hg.ne' h3
    have hu := v_product (pos x y) hg.ne' h4
    rw [h1,ha] at he
    rw [h2,hb] at hu
    change V (pos x y) x = V (pos x y) y + ↑(wt (x/g)+wt (y/g))
    omega

  have travel {L : List ℕ} (hl : Path L) (f : ℕ → ℤ)
      (h : ∀ r, -1 ≤ f r ∧ f r ≤ 1) {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L)
      (hxy : L.idxOf x ≤ L.idxOf y) :
      V f x + L.idxOf x ≤ V f y + L.idxOf y := by
    have aux (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (he : i ≤ j) :
        V f L[i] + i ≤ V f L[j] + j := by
      induction j,he using Nat.le_induction with
      | base => exact le_rfl
      | succ j hh ih =>
        have hj' : j < L.length := by omega
        have ha : L[j] ≠ 0 := by
          intro hz
          exact hl.2.2.2 (hz ▸ List.getElem_mem hj')
        have hb : V f L[j] ≤ V f L[j+1] + 1 :=
          weight_step f h (List.isChain_iff_getElem.mp hl.2.2.1 j hj) ha
        have := ih hj'
        omega
    have ht := aux _ _ (List.idxOf_lt_length_of_mem hx) (List.idxOf_lt_length_of_mem hy) hxy
    rwa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hx),List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)] at ht

  have separation {L : List ℕ} (hl : Path L) {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L)
      (hxy : L.idxOf x ≤ L.idxOf y) : L.idxOf x + D x y ≤ L.idxOf y := by
    have h := travel hl (pos x y) (fun i => by unfold pos;split <;> decide) hx hy hxy
    rw [measured (fun e => hl.2.2.2 (e ▸ hx)) (fun e => hl.2.2.2 (e ▸ hy))] at h
    omega

  /- Crossing any prime coordinate unused at both endpoints consumes at
  least two steps, even if the two endpoints share other prime factors. -/
  have surcharge {L : List ℕ} (hl : Path L) {x y z p : ℕ}
      (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
      (hs : L.idxOf x ≤ L.idxOf z) (he : L.idxOf z ≤ L.idxOf y)
      (hp : p.Prime) (hzp : p ∣ z) (hxp : ¬p ∣ x) (hyp : ¬p ∣ y) :
      L.idxOf x + D x y + 2 ≤ L.idxOf y := by
    let f := pos x y
    let a := fun i => if i = p then (1:ℤ) else f i
    have hm (u : ℕ) (hu : ¬p ∣ u) : V a u = V f u := by
      unfold V
      congr 1
      apply List.map_congr_left
      intro i hi
      exact if_neg (show i ≠ p from fun h => hu (h ▸ Nat.dvd_of_mem_primeFactorsList hi))
    have hmin (t : List ℕ) : (t.map f).sum ≤ (t.map a).sum := by
      induction t with
      | nil => simp
      | cons i t ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        apply add_le_add _ ih
        dsimp only [a,f,pos]
        split_ifs <;> omega
    have hz0 : z ≠ 0 := fun h => hl.2.2.2 (h ▸ hz)
    have hcost : V f z + 2 ≤ V a z := by
      obtain ⟨b,hb⟩ := hzp
      rw [Nat.mul_comm] at hb
      have hb0 : b ≠ 0 := by intro h;rw [h,zero_mul] at hb;exact hz0 hb
      have hfp : f p = -1 := if_neg (fun h => hxp (dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))
      have hap : a p = 1 := if_pos rfl
      have := hmin b.primeFactorsList
      unfold V
      rw [hb,factor_sum hb0 hp,factor_sum hb0 hp,hfp,hap]
      omega
    have h1 := travel hl f (fun i => by unfold f pos;split <;> decide) hx hz hs
    have h2 := travel hl a (fun i => by dsimp only [a,f,pos];split_ifs <;> decide) hz hy he
    rw [hm y hyp] at h2
    have hd : V f x = V f y + D x y :=
      measured (fun h => hl.2.2.2 (h ▸ hx)) (fun h => hl.2.2.2 (h ▸ hy))
    omega

  let Jump (L : List ℕ) (x y : ℕ) : Prop := 0 < x ∧ x < y ∧
      (∀ j, 0 < j → j < y → L.idxOf j ≤ L.idxOf x) ∧ L.idxOf x < L.idxOf y

  let Inside (L : List ℕ) (x y n : ℕ) : Prop :=
      0 < n ∧ L.idxOf x < L.idxOf n ∧ L.idxOf n < L.idxOf y

  /- Once the first k visit times are fixed they stay fixed, and the
  path realizing them can be judged without any later priorities. -/
  have lower_opt {L : List ℕ} {n k : ℕ} (hl : Optimal L n) (hkn : k ≤ n) :
      Optimal L k := by
    refine ⟨hl.1,fun j hj h => hl.2.1 j hj (h.trans hkn),?_⟩
    intro M hm hc i hi hu hs
    exact optimal_compare hl hm (hu.trans hkn) hi
      (fun j a b => ⟨hc j a (by omega),(hs j a b).symm.le⟩) (hc i hi hu)

  have same_times {L M : List ℕ} {n : ℕ} (hl : Optimal L n) (hm : Optimal M n) :
      ∀ j, 0 < j → j ≤ n → L.idxOf j = M.idxOf j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hu
      exact le_antisymm
        (hl.2.2 _ hm.1 hm.2.1 _ hj hu (fun i a b => ih i b a (by omega)))
        (hm.2.2 _ hl.1 hl.2.1 _ hj hu (fun i a b => (ih i b a (by omega)).symm))

  have min_path (k : ℕ) : ∃ L, Optimal L k := by
    obtain ⟨A,ha,hk⟩ := extend_path (show Path [1] by simp [Path]) k
    obtain ⟨L,⟨hl,hc⟩,he⟩ := lex_choice (fun L => Path L ∧ Covers L k)
      ⟨_,ha,hk⟩ (fun L i => L.idxOf (i+1)) k
    refine ⟨L,hl,hc,?_⟩
    intro M hp hm i hi hu hs
    cases i with
    | zero => omega
    | succ i => exact he M ⟨hp,hm⟩ i hu (fun j hj => hs _ (by omega) (by omega))

  have jump_upper {L : List ℕ} {k x y : ℕ} (ho : Optimal L k) (hy : y ≤ k)
      (hj : Jump L x y) : L.idxOf y ≤ L.idxOf x + D x y + 2 := by
    obtain ⟨hx,hxy,hh,hpos⟩ := hj
    have ht0 : y ≠ 0 := by omega
    obtain ⟨P,S,rfl,hp,hl⟩ := prefix_at (ho.2.1 x hx (by omega))
    have hpn : P ≠ [] := by intro he;simp [he] at hp
    have hP := prefix_path ho.1 hpn
    have hm : y ∉ P := by
      intro hm
      have hi := List.idxOf_lt_length_of_mem hm
      rw [List.idxOf_append_of_mem hm] at hpos
      omega
    obtain ⟨W,a,b,c,d,e,l⟩ := route hx.ne' ht0
    obtain ⟨q,hq,_,hf⟩ := prime_avoid (P ++ [y]) 0
    have hz : 0 ∉ P ++ [y] := by simp [hP.2.2.2,Ne.symm ht0]
    have hr : Path (P ++ (W.map (q*·) ++ [y])) := by
      refine attach hP hp (by simp : [y].head? = some y) (by simp) (by simp)
        (by simp [Ne.symm ht0]) (by intro i hi;simp;rintro rfl;contradiction) hq ?_ a b c d e
      intro i hi
      exact hf i hi (Nat.pos_of_ne_zero (fun he => hz (he ▸ hi)))
    have ht' : y ∈ P ++ (W.map (q*·) ++ [y]) := by simp
    have hn := optimal_compare ho hr hy (by omega) (by
      intro j hj hjt
      have hu := hh j hj hjt
      have hjp : j ∈ P := by
        by_contra h
        rw [List.idxOf_append_of_notMem h] at hu
        omega
      exact ⟨List.mem_append.mpr (Or.inl hjp),by rw [List.idxOf_append_of_mem hjp,
        List.idxOf_append_of_mem hjp]⟩) ht'
    have hu := List.idxOf_lt_length_of_mem ht'
    simp only [List.length_append,List.length_map,List.length_singleton] at hu
    unfold D
    omega

  have jump_start {L : List ℕ} {k x y : ℕ} (hc : Covers L k) (hk : y ≤ k)
      (hj : Jump L x y) : y ≤ L.idxOf x + 2 := by
    let P := L.take (L.idxOf x + 1)
    have hsub : Finset.Icc 1 (y-1) ⊆ P.toFinset := by
      intro a ha
      obtain ⟨hv,hu⟩ := Finset.mem_Icc.mp ha
      have he := hj.2.2.1 a hv (by omega)
      have hx := List.idxOf_lt_length_of_mem (hc x hj.1 (by have := hj.2.1; omega))
      rw [List.mem_toFinset]
      apply ((L.take_prefix _).mem_iff_idxOf_lt_length a).mpr
      rw [List.length_take]
      omega
    have h := (Finset.card_le_card hsub).trans P.toFinset_card_le
    simp only [Nat.card_Icc,P,List.length_take] at h
    omega

  have prime_margin (n : ℕ) : 2*n + 1 ≤ Nat.nth Nat.Prime n := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases h : n = 0
      · have := Nat.add_two_le_nth_prime (n+1);omega
      have hu := Nat.add_two_le_nth_prime n
      have hv := Nat.add_two_le_nth_prime (n+1)
      have hd := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
      change Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) at hd
      obtain ⟨a,ha⟩ := (Nat.prime_nth_prime n).odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := (Nat.prime_nth_prime (n+1)).odd_of_ne_two (by omega)
      omega

  /- In a coprime jump with excess two, q cannot be skipped by the
  entire interval if no earlier vertex uses primes as large as q.
  The q-scaled descent through one wins priority q. -/
  have must_insert {L : List ℕ} {q x y : ℕ} (ho : Optimal L q)
      (hj : Jump L x y) (hcop : x.Coprime y) (hq : q.Prime) (hyq : y < q)
      (hfree : L.idxOf x < L.idxOf q)
      (hex : L.idxOf x + D x y + 2 ≤ L.idxOf y) :
      ∃ n ≤ q, Inside L x y n := by
    by_contra hn
    obtain ⟨hx,hxy,_,hs⟩ := hj
    have hy : 0 < y := by omega
    obtain ⟨P,T,rfl,hl,hp⟩ := prefix_at (ho.2.1 x hx (by omega))
    have hny : y ∉ P := by
      intro a
      have h := List.idxOf_lt_length_of_mem a
      rw [List.idxOf_append_of_mem a] at hs
      omega
    have hyT := (List.mem_append.mp (ho.2.1 y hy hyq.le)).resolve_left hny
    obtain ⟨M,R,rfl⟩ := List.append_of_mem hyT
    let U := P ++ (M ++ y::R)
    have hnodup := List.nodup_append.mp ho.1.2.1
    have hmid : y ∉ M := fun h =>
      (List.nodup_append.mp hnodup.2.1).2.2 _ h _ (by simp) rfl
    have hiy : U.idxOf y = P.length + M.length := by
      unfold U
      rw [List.idxOf_append_of_notMem hny,List.idxOf_append_of_notMem hmid]
      simp
    have hout : U.idxOf y ≤ U.idxOf q := by
      by_contra! h
      exact hn ⟨q,le_rfl,hq.pos,hfree,h⟩
    have hm : ∀ a ∈ M, q ≤ a := by
      intro a ha
      have hnP : a ∉ P := fun h => hnodup.2.2 _ h _ (List.mem_append.mpr (Or.inl ha)) rfl
      have ha0 : a ≠ 0 := by rintro rfl;exact ho.1.2.2.2 (by simp [ha])
      have hi : U.idxOf a = P.length + M.idxOf a := by
        unfold U
        rw [List.idxOf_append_of_notMem hnP,List.idxOf_append_of_mem ha]
      have hu := List.idxOf_lt_length_of_mem ha
      change P.length = U.idxOf x + 1 at hp
      by_contra! h
      exact hn ⟨a,h.le,Nat.pos_of_ne_zero ha0,show U.idxOf x < U.idxOf a by omega,
        show U.idxOf a < U.idxOf y by omega⟩
    have hw : D x y = wt x + wt y := by simp [D,hcop.gcd_eq_one]
    change U.idxOf x + D x y + 2 ≤ U.idxOf y at hex
    change P.length = U.idxOf x + 1 at hp
    obtain ⟨W,a,b,c,d,e,l,i,j⟩ := through_one hx.ne' hy.ne' hcop
    exact replace_middle ho hx.ne' (by omega) hl (by simp : (y::R).head? = some y)
      hy.ne' hyq hq le_rfl hm (show P.length + wt x < U.idxOf q by omega)
      a b c d e i j (by omega)

  /- The potential wt is sharp in the increasing direction precisely
  on comparable labels. -/
  have slope {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      wt y ≤ wt x + D x y ∧ (wt y = wt x + D x y ↔ x ∣ y) := by
    let g := x.gcd y
    have hg : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
    have h1 : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h3 : x/g ≠ 0 := by intro h;simp [h] at h1;exact hx h1.symm
    have h4 : y/g ≠ 0 := by intro h;simp [h] at h2;exact hy h2.symm
    have m := wt_mul hg.ne' h3
    have n := wt_mul hg.ne' h4
    rw [h1] at m
    rw [h2] at n
    have hd : D x y = wt (x/g) + wt (y/g) := rfl
    refine ⟨by omega,?_,?_⟩
    · intro he
      have hu : wt (x/g) = 0 := by omega
      have hp : (x/g).primeFactorsList = [] := List.length_eq_zero_iff.mp hu
      have hr := Nat.prod_primeFactorsList h3
      rw [hp,List.prod_nil] at hr
      have hf : g = x := by rw [← hr,mul_one] at h1;exact h1
      exact hf ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)
    · intro hdv
      have hxg : g = x := Nat.gcd_eq_left hdv
      have hv : wt (x/g) = 0 := by simp [hxg,Nat.div_self (Nat.pos_of_ne_zero hx),wt]
      omega

  have ordered_climb {L : List ℕ} {x y w : ℕ} (hj : Jump L x y) (hdiv : x ∣ y)
      (hi : Inside L x y w) : D x y < D x w + D w y := by
    have hy := lt_trans hj.1 hj.2.1
    have hw : y < w := by
      rcases lt_trichotomy w y with h|h|h
      · exact False.elim (hi.2.1.not_ge (hj.2.2.1 w hi.1 h))
      · subst w;exact False.elim ((lt_irrefl _) hi.2.2)
      · exact h
    have hxy := (slope hj.1.ne' hy.ne').2.mpr hdiv
    have hxw := (slope hj.1.ne' hi.1.ne').1
    have hwy := slope hi.1.ne' hy.ne'
    have hne : wt y ≠ wt w + D w y := fun h => hw.not_ge (Nat.le_of_dvd hy (hwy.2.mp h))
    omega

  /- Ordered pairs detect forced detours even if each individual
  label lies on some shortest route. The witnesses may coincide. -/
  have pair_bound {L : List ℕ} {k q x y w u : ℕ} (ho : Optimal L k) (hqk : q ≤ k)
      (hj : Jump L x y) (hyq : y ≤ q)
      (hwq : w ≤ q) (hw : Inside L x y w)
      (huq : u ≤ q) (hu : Inside L x y u) (hwu : L.idxOf w ≤ L.idxOf u)
      (hoff : D x y < D x w + D w u + D u y) :
      ∀ z, z ∈ L → Inside L x y z → ∀ p, Nat.Prime p → p ∣ z → p ≤ q := by
    rintro z hz ⟨_,ha,hb⟩ p hprime hd
    by_contra! hp
    have hxq := hj.2.1.le.trans hyq
    have hx := ho.2.1 x hj.1 (hxq.trans hqk)
    have hy := ho.2.1 y (lt_trans hj.1 hj.2.1) (hyq.trans hqk)
    have ht := ho.2.1 w hw.1 (hwq.trans hqk)
    have hs := ho.2.1 u hu.1 (huq.trans hqk)
    have ax : ¬ p ∣ x := fun h => hp.not_ge ((Nat.le_of_dvd hj.1 h).trans hxq)
    have ay : ¬ p ∣ y := fun h => hp.not_ge ((Nat.le_of_dvd (lt_trans hj.1 hj.2.1) h).trans hyq)
    have aw : ¬ p ∣ w := fun h => hp.not_ge ((Nat.le_of_dvd hw.1 h).trans hwq)
    have au : ¬ p ∣ u := fun h => hp.not_ge ((Nat.le_of_dvd hu.1 h).trans huq)
    have := jump_upper ho (hyq.trans hqk) hj
    have := separation ho.1 hx ht hw.2.1.le
    have := separation ho.1 ht hs hwu
    have := separation ho.1 hs hy hu.2.2.le
    rcases le_total (L.idxOf z) (L.idxOf w) with h|h
    · have := surcharge ho.1 hx ht hz ha.le h hprime hd ax aw
      omega
    rcases le_total (L.idxOf z) (L.idxOf u) with v|v
    · have := surcharge ho.1 ht hs hz h v hprime hd aw au
      omega
    · have := surcharge ho.1 hs hy hz v hb.le hprime hd au ay
      omega

  let FirstTest : Prop :=
    ∀ (L : List ℕ) (x y : ℕ), Optimal L (2*y-1) → Jump L x y → ¬x.Coprime y →
      L.idxOf y = L.idxOf x + D x y + 2 →
      ∃ n ≤ 2*y-1, Inside L x y n

  let SecondTest : Prop :=
    ∀ (L : List ℕ) (x y : ℕ),
      let q := Nat.nth Nat.Prime (L.idxOf x + 1)
      Optimal L q → y < q → Jump L x y → ¬x ∣ y →
      L.idxOf y = L.idxOf x + D x y + 2 →
      (∃ n ≤ q, Inside L x y n) →
      ∃ w ≤ q, ∃ u ≤ q, Inside L x y w ∧ Inside L x y u ∧
        L.idxOf w ≤ L.idxOf u ∧ D x y < D x w + D w u + D u y

  /- A record jump uses no prime beyond the bound at the first new
  position. The earlier prefix is needed only in the coprime case. -/
  have jump_control (h1 : FirstTest) (h2 : SecondTest)
      {L : List ℕ} {N x y : ℕ} (ho : Optimal L N) (hj : Jump L x y)
      (hy : y ≤ N) (hn : Nat.nth Nat.Prime (L.idxOf x + 1) ≤ N)
      (prior : Controlled L (L.idxOf x+1)) : Controlled L (L.idxOf y+1) := by
    let q := Nat.nth Nat.Prime (L.idxOf x + 1)
    have hm := jump_start ho.2.1 hy hj
    have hyq : y < q := by
      have h := Nat.add_two_le_nth_prime (L.idxOf x + 1)
      unfold q
      omega
    have hthreshold : 2*y-1 ≤ q := by
      have h := prime_margin (L.idxOf x + 1)
      unfold q
      omega
    have hq : q.Prime := Nat.prime_nth_prime _
    have opt := lower_opt ho hn
    have hx := hj.1
    have hxy := hj.2.1
    have mx := ho.2.1 x hx (hxy.le.trans hy)
    have my := ho.2.1 y (by omega) hy
    have mq := ho.2.1 q hq.pos hn
    have unused : L.idxOf x < L.idxOf q := by
      by_contra! h
      have he := List.idxOf_lt_length_of_mem mq
      have hd : q ∣ L[L.idxOf q] := by rw [List.getElem_idxOf he]
      have hb := prior _ he (by omega) q hq hd
      exact hb.not_gt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : L.idxOf q < L.idxOf x + 1))
    intro i hi hle p hp hd
    by_cases hi' : i < L.idxOf x+1
    · exact prior i hi hi' p hp hd
    have hb : q ≤ Nat.nth Nat.Prime i :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_of_not_gt hi')
    by_contra! hbad
    have hpq : q < p := lt_of_le_of_lt hb hbad
    let z := L[i]
    have mz : z ∈ L := List.getElem_mem hi
    have hz : 0 < z := Nat.pos_of_ne_zero (fun h => ho.1.2.2.2 (h ▸ mz))
    have iz : L.idxOf z = i := List.get_idxOf ho.1.2.1 ⟨i,hi⟩
    have hzy : z ≠ y := by
      have : p ≤ z := Nat.le_of_dvd hz hd
      omega
    have hiy : L.idxOf z < L.idxOf y := by
      by_contra! h
      have ht : L.idxOf z = L.idxOf y := by omega
      exact hzy ((List.idxOf_inj mz).mp ht)
    have hxz : L.idxOf x < L.idxOf z := by omega
    have hcost := surcharge ho.1 mx my mz hxz.le hiy.le hp hd
      (fun h => (Nat.le_of_dvd hx h).not_gt (by omega))
      (fun h => (Nat.le_of_dvd (lt_trans hx hxy) h).not_gt (by omega))
    have heq := le_antisymm (jump_upper ho hy hj) hcost
    have inside : ∃ n ≤ q, Inside L x y n := by
      by_cases cop : Nat.Coprime x y
      · exact must_insert opt hj cop hq hyq unused hcost
      obtain ⟨n,hu,hi⟩ := h1 L x y (lower_opt opt hthreshold) hj cop heq
      exact ⟨n,hu.trans hthreshold,hi⟩
    have pair : ∃ w ≤ q, ∃ u ≤ q, Inside L x y w ∧ Inside L x y u ∧
        L.idxOf w ≤ L.idxOf u ∧ D x y < D x w + D w u + D u y := by
      by_cases hdiv : x ∣ y
      · obtain ⟨w,hw,hi⟩ := inside
        have := ordered_climb hj hdiv hi
        exact ⟨w,hw,w,hw,hi,hi,le_rfl,by omega⟩
      exact h2 L x y opt hyq hj hdiv heq inside
    obtain ⟨w,hw,u,hu,iw,iu,hwu,hoff⟩ := pair
    exact hpq.not_ge (pair_bound ho hn hj hyq.le hw iw hu iu hwu hoff z mz ⟨hz,hxz,hiy⟩ p hp hd)

  have at_records (h1 : FirstTest) (h2 : SecondTest)
      {L : List ℕ} {k N : ℕ} (ho : Optimal L N) (hk : k ≤ N)
      (large : ∀ x, 0 < x → x ≤ k → Nat.nth Nat.Prime (L.idxOf x + 1) ≤ N) :
      ∀ y, 0 < y → y ≤ k → Controlled L (L.idxOf y+1) := by
    intro y
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro hy hyk
      by_cases he : y = 1
      · obtain ⟨R,hr⟩ := List.head?_eq_some_iff.mp ho.1.1
        subst y
        rw [hr]
        intro i hi hu p hp hd
        have : i = 0 := by simp at hu;omega
        subst i
        simp at hd
        exact (hp.ne_one hd).elim
      obtain ⟨x,hx,hu,hall⟩ := maximum_prior L (by omega : 0 < y-1)
      have prior := ih x (by omega) hx (by omega)
      by_cases hs : L.idxOf y ≤ L.idxOf x
      · exact fun i hi h => prior i hi (by omega)
      have hJ : Jump L x y := ⟨hx,by omega,fun j hj h => hall j hj (by omega),by omega⟩
      exact jump_control h1 h2 ho hJ (hyk.trans hk) (large x hx (by omega)) prior

  /- Look ahead far enough to include each required prime priority.
  The positions being optimized do not change in the longer problem. -/
  have obtain_bounded (h1 : FirstTest) (h2 : SecondTest) (k : ℕ) (hk : 0 < k) :
      ∃ M, Optimal M k ∧ Controlled M M.length := by
    obtain ⟨A,ha⟩ := min_path k
    let N := max k (Nat.nth Nat.Prime A.length)
    obtain ⟨L,ho⟩ := min_path N
    have hkN : k ≤ N := le_max_left _ _
    have hl := lower_opt ho hkN
    have he := same_times hl ha
    have large : ∀ x, 0 < x → x ≤ k → Nat.nth Nat.Prime (L.idxOf x + 1) ≤ N := by
      intro x hx hu
      rw [he x hx hu]
      exact le_trans
        (Nat.nth_monotone Nat.infinite_setOfPred_prime (List.idxOf_lt_length_of_mem (ha.2.1 x hx hu)))
        (le_max_right _ _)
    obtain ⟨x,hx,hu,hall⟩ := maximum_prior L hk
    have hb := at_records h1 h2 ho hkN large x hx hu
    obtain ⟨P,S,rfl,hend,len⟩ := prefix_at (hl.2.1 x hx hu)
    have hP := prefix_path hl.1 (A := P) (by intro h;simp [h] at hend)
    have hc : Covers P k := by
      intro n hn h
      have hi := hall n hn h
      by_contra hh
      rw [List.idxOf_append_of_notMem hh] at hi
      omega
    refine ⟨P,⟨hP,hc,?_⟩,?_⟩
    · intro M hm hm' n hn h hprev
      rw [← List.idxOf_append_of_mem (l₂ := S) (hc n hn h)]
      apply hl.2.2 _ hm hm' n hn h
      intro j hj hjn
      rw [List.idxOf_append_of_mem (hc j hj (by omega))]
      exact hprev j hj hjn
    · intro i hi _ p hp hd
      have ht : i < (P ++ S).length := by simp;omega
      apply hb i ht (by omega) p hp
      rwa [List.getElem_append_left hi]

  intro h1 h2 L k
  exact to_shifted (obtain_bounded h1 h2 (k+1) (by omega)) L

end Comparison

end OMA.R_oeis_a300012_R1_H2_R2
