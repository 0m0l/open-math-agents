import OMAStatements.S_oeis_a131657

/- Crux. For every prime natural number p and every natural number m, the rational
   (∑ j ∈ Finset.range (m / p + 1),
     (coeff (m - p*j) (A 7) * coeff j (B 7) -
      (p : ℚ) * coeff j (A 7) * coeff (m - p*j) (B 7))) / ((p : ℚ) * 108)
   has denominator coprime to p. -/

open Finset

private def Scaled (R : Subring ℚ) (d x : ℚ) : Prop :=
  ∃ z ∈ R, x = d * z

private theorem Scaled.zero (R : Subring ℚ) (d : ℚ) : Scaled R d 0 :=
  ⟨0, R.zero_mem, by ring⟩

private theorem Scaled.add {R : Subring ℚ} {d x y : ℚ}
    (hx : Scaled R d x) (hy : Scaled R d y) : Scaled R d (x + y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u + v, R.add_mem hu hv, by ring⟩

private theorem Scaled.neg {R : Subring ℚ} {d x : ℚ}
    (hx : Scaled R d x) : Scaled R d (-x) := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨-u, R.neg_mem hu, by ring⟩

private theorem Scaled.sub {R : Subring ℚ} {d x y : ℚ}
    (hx : Scaled R d x) (hy : Scaled R d y) : Scaled R d (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

private theorem Scaled.trans {R : Subring ℚ} {d x y z : ℚ}
    (hxy : Scaled R d (x - y)) (hyz : Scaled R d (y - z)) : Scaled R d (x - z) := by
  convert hxy.add hyz using 1 <;> ring

private theorem Scaled.sum {ι : Type*} {R : Subring ℚ} {d : ℚ} {f : ι → ℚ}
    (s : Finset ι) (h : ∀ i ∈ s, Scaled R d (f i)) : Scaled R d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Scaled.zero R d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem sum_ranges_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (a b : ℕ) : ∑ j ∈ range (a * b), f j =
      ∑ u ∈ range a, ∑ v ∈ range b, f (u * b + v) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private def blockTerm (F g : ℕ → ℚ) (K j : ℕ) : ℚ :=
  if j ≤ K then F j * F (K - j) * (g (K - j) - g j) else 0

private def blockSum (p : ℕ) (F g : ℕ → ℚ) (K s m : ℕ) : ℚ :=
  ∑ j ∈ range (p ^ s), blockTerm F g K (m * p ^ s + j)

private theorem blockSum_succ (p : ℕ) (F g : ℕ → ℚ) (K t u : ℕ) :
    blockSum p F g K (t+1) u =
      ∑ v ∈ range p, blockSum p F g K t (u*p+v) := by
  unfold blockSum
  rw [pow_succ', sum_ranges_blocks]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

private theorem blockTerm_sum (F g : ℕ → ℚ) (K : ℕ) :
    ∑ j ∈ range (K + 1), blockTerm F g K j = 0 := by
  have hr := Finset.sum_range_reflect (blockTerm F g K) (K+1)
  simp only [Nat.add_sub_cancel] at hr
  have he : (∑ j ∈ range (K+1), blockTerm F g K (K-j)) =
      -(∑ j ∈ range (K+1), blockTerm F g K j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjK : j ≤ K := by simpa using hj
    rw [blockTerm, if_pos (Nat.sub_le _ _), Nat.sub_sub_self hjK, blockTerm, if_pos hjK]
    ring
  linarith

private theorem blockSum_zero (p : ℕ) (F g : ℕ → ℚ) {K s m : ℕ} (h : K < m*p^s) :
    blockSum p F g K s m = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  exact if_neg (by omega)

/- Prove the shift congruence for a block, then recover divisibility at block zero
   from antisymmetry and induction on the length of the convolution. -/
private theorem blockDwork (R : Subring ℚ) {p a : ℕ} (hp : 0 < p) (ha : a < p)
    (F : ℕ → ℚ) (hF0 : F 0 = 1) (hnz : ∀ j, F j ≠ 0)
    (hF : ∀ j, F j ∈ R)
    (hshift : ∀ s u m : ℕ, u < p^s → F (u + m*p^s) / F m ∈ R)
    (hcong : ∀ v : ℕ, v < p → ∀ s u m : ℕ, u < p^s →
      Scaled R ((p : ℚ)^(s+1))
        (F (v + p*(u + m*p^s)) / F (u + m*p^s) - F (v + p*u) / F u))
    (s K m : ℕ) :
    Scaled R ((p : ℚ)^(s+1) * F m)
      (blockSum p F (fun j => F (a+p*j) / F j) K s m) := by
  let g (v j : ℕ) := F (v + p*j) / F j
  change Scaled R _ (blockSum p F (g a) K s m)
  have pg (v : ℕ) (hv : v < p) (s u m : ℕ) (hu : u < p^s) :
      Scaled R ((p : ℚ)^(s+1)) (g v (u+m*p^s) - g v u) := hcong v hv s u m hu
  have gl (v j : ℕ) : g v j * F j = F (v+p*j) := by
    dsimp [g]
    field_simp [hnz]
  induction s using Nat.strong_induction_on generalizing K m with
  | h s ih =>
    have cov (K m : ℕ) : Scaled R ((p : ℚ)^(s+1) * F m)
        (blockSum p F (g a) (K+m*p^s) s m - F m * blockSum p F (g a) K s 0) := by
      let W (r u : ℕ) := F (u+m*p^r) / F u
      let T (t : ℕ) := ∑ j ∈ range (p^(s-t)), W (s-t) j * blockSum p F (g a) K t j
      have base : Scaled R ((p : ℚ)^(s+1) * F m)
          (blockSum p F (g a) (K+m*p^s) s m - T 0) := by
        rw [show T 0 = ∑ j ∈ range (p^s), W s j * blockTerm F (g a) K j by
          simp [T, blockSum]]
        unfold blockSum
        rw [← Finset.sum_sub_distrib]
        apply Scaled.sum
        intro j hj
        have hlt := Finset.mem_range.mp hj
        by_cases hjK : j ≤ K
        · obtain ⟨z, hz, he⟩ := pg a ha s j m hlt
          have he' : g a (j+m*p^s) = g a j + (p : ℚ)^(s+1)*z := by linarith
          have hle : m*p^s+j ≤ K+m*p^s := by omega
          have hdiff : K+m*p^s-(m*p^s+j) = K-j := by omega
          rw [blockTerm, if_pos hle, hdiff, blockTerm, if_pos hjK, add_comm (m*p^s) j, he']
          refine ⟨-(F (j+m*p^s)/F m * F (K-j) * z),
            R.neg_mem (R.mul_mem (R.mul_mem (hshift s j m hlt) (hF _)) hz), ?_⟩
          dsimp [W]
          field_simp [hnz]
          <;> ring
        · have hgt : ¬m*p^s+j ≤ K+m*p^s := by omega
          rw [blockTerm, if_neg hgt, blockTerm, if_neg hjK, mul_zero, sub_zero]
          exact Scaled.zero _ _
      -- Group child blocks by their parent and replace each weight by the parent weight.
      have step (t : ℕ) (ht : t < s) : Scaled R ((p : ℚ)^(s+1) * F m)
          (T t - T (t+1)) := by
        let r := s - (t+1)
        have hrt : s - t = r+1 := by dsimp [r]; omega
        have hrs : (r+1)+(t+1)=s+1 := by dsimp [r]; omega
        have hfirst : T t = ∑ u ∈ range (p^r), ∑ v ∈ range p,
            W (r+1) (u*p+v) * blockSum p F (g a) K t (u*p+v) := by
          simp only [T, hrt, pow_succ, sum_ranges_blocks]
        have hsecond : T (t+1) = ∑ u ∈ range (p^r), ∑ v ∈ range p,
            W r u * blockSum p F (g a) K t (u*p+v) := by
          simp only [T, r, blockSum_succ, Finset.mul_sum]
        rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
        apply Scaled.sum
        intro u hu
        rw [← Finset.sum_sub_distrib]
        apply Scaled.sum
        intro v hv
        have hult := Finset.mem_range.mp hu
        have hvlt := Finset.mem_range.mp hv
        obtain ⟨z, hz, he⟩ := pg v hvlt r u m hult
        obtain ⟨y, hy, hS⟩ := ih t ht K (u*p+v)
        rw [hS]
        refine ⟨F (u+m*p^r)/F m * z*y,
          R.mul_mem (R.mul_mem (hshift r u m hult) hz) hy, ?_⟩
        have he' : g v (u+m*p^r) = g v u + (p : ℚ)^(r+1)*z := by linarith
        have harg : u*p+v+m*p^(r+1) = v+p*(u+m*p^r) := by rw [pow_succ]; ring
        have harg' : u*p+v = v+p*u := by ring
        have hweight : (W (r+1) (u*p+v) - W r u) * F (u*p+v) =
            F (u+m*p^r) * ((p : ℚ)^(r+1)*z) := by
          rw [show W (r+1) (u*p+v) = F (v+p*(u+m*p^r))/F (u*p+v) by
            dsimp [W]
            rw [harg]]
          have hfu : F (v+p*(u+m*p^r)) = g v (u+m*p^r) * F (u+m*p^r) := (gl v _).symm
          have hfv : F (u*p+v) = g v u * F u := by rw [harg', gl]
          rw [sub_mul, div_mul_cancel₀ _ (hnz _), hfu, hfv, he']
          dsimp [W]
          field_simp [hnz]
          <;> ring
        calc
          _ = ((W (r+1) (u*p+v) - W r u) * F (u*p+v)) * ((p : ℚ)^(t+1)*y) := by ring
          _ = _ := by
            rw [hweight, ← hrs, pow_add]
            field_simp [hnz]
            <;> ring
      have all (t : ℕ) (ht : t ≤ s) : Scaled R ((p : ℚ)^(s+1) * F m)
          (blockSum p F (g a) (K+m*p^s) s m - T t) := by
        induction t with
        | zero => exact base
        | succ t it => exact (it (by omega)).trans (step t (by omega))
      simpa [T, W, hF0] using all s (le_refl s)
    have atZero (K : ℕ) : Scaled R ((p : ℚ)^(s+1)) (blockSum p F (g a) K s 0) := by
      induction K using Nat.strong_induction_on with
      | h K iK =>
        have posq : 0 < p^s := pow_pos hp _
        have hbl (i : ℕ) (hi : i ≠ 0) :
            Scaled R ((p : ℚ)^(s+1)) (blockSum p F (g a) K s i) := by
          by_cases hle : i*p^s ≤ K
          · have hh := cov (K-i*p^s) i
            rw [Nat.sub_add_cancel hle] at hh
            have hlt : K-i*p^s < K := by
              have := Nat.mul_pos (Nat.pos_of_ne_zero hi) posq
              omega
            obtain ⟨y, hy, he⟩ := iK _ hlt
            obtain ⟨z, hz, he'⟩ := hh
            refine ⟨F i*(y+z), R.mul_mem (hF i) (R.add_mem hy hz), ?_⟩
            rw [he] at he'
            linarith only [he']
          · rw [blockSum_zero p F (g a) (by omega : K < i*p^s)]
            exact Scaled.zero _ _
        have hfinish : ∑ i ∈ range (K+1), blockSum p F (g a) K s i = 0 := by
          unfold blockSum
          rw [← sum_ranges_blocks]
          have hbig : K+1 ≤ (K+1)*p^s := by
            calc
              K+1 = (K+1)*1 := by simp
              _ ≤ _ := Nat.mul_le_mul_left _ posq
          rw [← Nat.add_sub_of_le hbig, Finset.sum_range_add, blockTerm_sum, zero_add]
          exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
        rw [Finset.sum_range_succ' (f := fun i => blockSum p F (g a) K s i)] at hfinish
        have hn := (Scaled.sum (range K) fun i _ => hbl (i+1) (by omega)).neg
        convert hn using 1 <;> linarith
    by_cases hle : m*p^s ≤ K
    · have hc := cov (K-m*p^s) m
      rw [Nat.sub_add_cancel hle] at hc
      obtain ⟨y, hy, he⟩ := atZero (K-m*p^s)
      obtain ⟨z, hz, he'⟩ := hc
      refine ⟨y+z, R.add_mem hy hz, ?_⟩
      rw [he] at he'
      linarith only [he']
    · rw [blockSum_zero p F (g a) (by omega : K < m*p^s)]
      exact Scaled.zero _ _

open Finset
open scoped Nat

/- Zero satisfies every divisibility bound. The rational valuation in Mathlib
   assigns zero a finite value, so the predicate treats that input separately. -/
private def ValGE (p : ℕ) (d : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ d ≤ padicValRat p x

private theorem ValGE.mono {p : ℕ} {d e : ℤ} {x : ℚ}
    (hx : ValGE p e x) (h : d ≤ e) : ValGE p d x :=
  hx.imp_right (h.trans ·)

private theorem ValGE.add {p : ℕ} [Fact p.Prime] {d : ℤ} {x y : ℚ}
    (hx : ValGE p d x) (hy : ValGE p d y) : ValGE p d (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa only [add_zero] using (show ValGE p d x from Or.inr hx)
  by_cases h : x+y=0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

private theorem ValGE.neg {p : ℕ} {d : ℤ} {x : ℚ} (hx : ValGE p d x) :
    ValGE p d (-x) := by simpa [ValGE] using hx

private theorem ValGE.sub {p : ℕ} [Fact p.Prime] {d : ℤ} {x y : ℚ}
    (hx : ValGE p d x) (hy : ValGE p d y) : ValGE p d (x-y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

private theorem ValGE.mul {p : ℕ} [Fact p.Prime] {d e : ℤ} {x y : ℚ}
    (hx : ValGE p d x) (hy : ValGE p e y) : ValGE p (d+e) (x*y) := by
  by_cases h : x*y=0
  · exact Or.inl h
  have hx0 := left_ne_zero_of_mul h
  have hy0 := right_ne_zero_of_mul h
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

private theorem ValGE.sum {ι : Type*} {p : ℕ} [Fact p.Prime] {d : ℤ} {f : ι → ℚ}
    (s : Finset ι) (h : ∀ i ∈ s, ValGE p d (f i)) : ValGE p d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private def localRat (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | ValGE p 0 q}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (by simp)
  add_mem' := ValGE.add
  neg_mem' := ValGE.neg
  mul_mem' hx hy := by simpa using ValGE.mul hx hy

private theorem mem_localRat_iff (p : ℕ) [Fact p.Prime] (x : ℚ) :
    x ∈ localRat p ↔ 0 ≤ padicValRat p x := by
  change x = 0 ∨ 0 ≤ padicValRat p x ↔ _
  by_cases h : x = 0 <;> simp [h]

private theorem valGE_div_iff {p : ℕ} [Fact p.Prime] {d : ℤ} {x y : ℚ} (hy : y ≠ 0) :
    ValGE p d (x/y) ↔ ValGE p (d+padicValRat p y) x := by
  by_cases hx : x = 0
  · simp [ValGE, hx]
  simp only [ValGE, div_eq_zero_iff, hx, hy, or_self, false_or, padicValRat.div hx hy]
  omega

private def multinomialRat (n j : ℕ) : ℚ :=
  ((n*j).factorial : ℚ) / (j.factorial : ℚ)^n

private theorem multinomialRat_ne_zero (n j : ℕ) : multinomialRat n j ≠ 0 := by
  unfold multinomialRat
  positivity

private theorem multinomialRat_zero (n : ℕ) : multinomialRat n 0 = 1 := by
  simp [multinomialRat]

private theorem multinomialRat_multiple (n : ℕ) {j : ℕ} (hj : 0 < j) :
    ∃ c : ℕ, multinomialRat n j = (n.factorial : ℚ) * c := by
  induction n with
  | zero => exact ⟨1, by simp [multinomialRat]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have hs : j-1+n*j = (n+1)*j-1 := by rw [Nat.succ_mul]; omega
    have hchoose :
        ((n+1)*j-1).choose (j-1) * (j-1).factorial * (n*j).factorial =
          ((n+1)*j-1).factorial := by
      rw [← hs]
      have ht := Nat.choose_mul_factorial_mul_factorial (n := j-1+n*j) (k := j-1) (by omega)
      simpa using ht
    have hf : ((n+1)*j).factorial =
        ((n+1)*j) * (((n+1)*j-1).choose (j-1) * (j-1).factorial * (n*j).factorial) := by
      rw [hchoose]
      exact (Nat.mul_factorial_pred (by positivity)).symm
    have hjf : j.factorial = j * (j-1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    refine ⟨((n+1)*j-1).choose (j-1)*c, ?_⟩
    have he : multinomialRat (n+1) j =
        (n+1 : ℚ) * (((n+1)*j-1).choose (j-1) : ℚ) * multinomialRat n j := by
      unfold multinomialRat
      have hfn := congrArg (fun k : ℕ => (k : ℚ)) hf
      push_cast at hfn
      rw [hfn, pow_succ]
      have hfj := congrArg (fun k : ℕ => (k : ℚ)) hjf
      push_cast at hfj
      field_simp [ne_of_gt (show (0 : ℚ) < (j.factorial : ℚ) by positivity)]
      nlinarith [hfj]
    rw [he, hc, Nat.factorial_succ]
    push_cast
    ring

private def F := multinomialRat 7

private theorem F_ne_zero (j : ℕ) : F j ≠ 0 := multinomialRat_ne_zero 7 j

private theorem F_zero : F 0 = 1 := multinomialRat_zero 7

private theorem F_val_nat (p j : ℕ) [Fact p.Prime] : 0 ≤ padicValRat p (F j) := by
  cases j with
  | zero => simp [F_zero]
  | succ j =>
    obtain ⟨c, hc⟩ := multinomialRat_multiple 7 (Nat.succ_pos j)
    change (F (j+1)) = _ at hc
    rw [hc, ← Nat.cast_mul, padicValRat.of_nat]
    positivity

private theorem factorial_val_add (p n t : ℕ) [Fact p.Prime] :
    padicValNat p (n+t).factorial =
      padicValNat p n.factorial + ∑ i ∈ range t, padicValNat p (n+i+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _), ih, Finset.sum_range_succ]
    omega

private theorem F_val_step {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p) (j : ℕ) :
    padicValRat p (F (a+p*j)) =
      padicValRat p (F j) + ↑(7*a/p) +
        ∑ i ∈ range (7*a/p), (padicValNat p (7*j+i+1) : ℤ) := by
  have h1 : 7*(a+p*j)/p = 7*j+7*a/p := by
    rw [show 7*(a+p*j) = 7*a+(7*j)*p by ring, Nat.add_mul_div_right _ _ hp.out.pos, add_comm]
  have h2 (x : ℕ) : padicValNat p x.factorial =
      padicValNat p (x/p).factorial + x/p := by
    rw [← padicValNat_factorial_mul, padicValNat_mul_div_factorial]
  have h3 : (a+p*j)/p = j := by
    rw [mul_comm p j, Nat.add_mul_div_right _ _ hp.out.pos, Nat.div_eq_of_lt ha, zero_add]
  have he (x : ℕ) : padicValRat p (F x) =
      ↑(padicValNat p (7*x).factorial) - 7*↑(padicValNat p x.factorial) := by
    simp only [F, multinomialRat, padicValRat.div (by positivity : ((7*x).factorial : ℚ) ≠ 0)
      (by positivity : (x.factorial : ℚ)^7 ≠ 0), padicValRat.pow, padicValRat.of_nat]
    norm_num
  rw [he, he, h2 (7*(a+p*j)), h1, h2 (a+p*j), h3, factorial_val_add p (7*j)]
  push_cast
  ring

private theorem F_shift (p : ℕ) [hp : Fact p.Prime] (s u m : ℕ) (hu : u < p^s) :
    F (u+m*p^s)/F m ∈ localRat p := by
  rw [mem_localRat_iff, padicValRat.div (F_ne_zero _) (F_ne_zero _), sub_nonneg]
  induction s generalizing u with
  | zero =>
    have hu0 : u = 0 := by simpa using hu
    simp [hu0]
  | succ s ih =>
    have hu' : u/p < p^s := by
      rw [Nat.div_lt_iff_lt_mul hp.out.pos]
      simpa [pow_succ] using hu
    have he : u+m*p^(s+1) = u%p+p*(u/p+m*p^s) := by
      have := Nat.div_add_mod u p
      rw [pow_succ, mul_add, ← Nat.add_assoc]
      have : p*(u/p) + u%p = u := Nat.div_add_mod _ _
      rw [add_comm (u%p), this]
      ring
    rw [he, F_val_step (Nat.mod_lt u hp.out.pos)]
    have hval := ih (u/p) hu'
    have hsum : 0 ≤ ∑ i ∈ range (7*(u%p)/p), (padicValNat p (7*(u/p+m*p^s)+i+1) : ℤ) := by positivity
    exact le_trans hval (le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right hsum))

/- Splitting off factorial factors divisible by p gives the digit-ratio congruence. -/
private def unitTerm (p i : ℕ) : ℕ := if p ∣ i+1 then 1 else i+1

private def unitPart (p n : ℕ) : ℕ := ∏ i ∈ range n, unitTerm p i

private theorem unitPart_not_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ unitPart p n := by
  induction n with
  | zero => simpa [unitPart] using hp.not_dvd_one
  | succ n ih =>
    rw [unitPart, Finset.prod_range_succ, ← unitPart, hp.dvd_mul]
    exact not_or_intro ih (by unfold unitTerm; split <;> simp_all [hp.not_dvd_one])

private theorem unitPart_ne_zero {p : ℕ} (hp : p.Prime) (n : ℕ) :
    unitPart p n ≠ 0 := fun h => unitPart_not_dvd hp n (h ▸ dvd_zero p)

private theorem factorial_split {p : ℕ} (hp : 0 < p) (n : ℕ) :
    n.factorial = p^(n/p) * (n/p).factorial * unitPart p n := by
  induction n with
  | zero => simp [unitPart]
  | succ n ih =>
    rw [Nat.factorial_succ, ih]
    unfold unitPart at *
    rw [Finset.prod_range_succ]
    by_cases h : p ∣ n + 1
    · rw [show (n+1)/p = n/p+1 from Nat.succ_div_of_dvd h,
        pow_succ, Nat.factorial_succ, unitTerm, if_pos h, mul_one]
      have hn : n+1 = p*(n/p+1) := by
        rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h]
      grind
    · rw [show (n+1)/p = n/p from Nat.succ_div_of_not_dvd h, unitTerm, if_neg h]
      ring

private theorem modEq_prod {ι : Type*} {q : ℕ} {f g : ι → ℕ} (S : Finset ι)
    (h : ∀ i ∈ S, Nat.ModEq q (f i) (g i)) :
    Nat.ModEq q (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem unitTerm_modEq {p q i j : ℕ} (hpq : p ∣ q) (hij : Nat.ModEq q i j) :
    Nat.ModEq q (unitTerm p i) (unitTerm p j) := by
  have hs := hij.add_right 1
  have hd : p ∣ i+1 ↔ p ∣ j+1 := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (hs.of_dvd hpq).symm.trans h, fun h => (hs.of_dvd hpq).trans h⟩
  unfold unitTerm
  by_cases hh : p ∣ i+1
  · rw [if_pos hh, if_pos (hd.mp hh)]
  · rw [if_neg hh, if_neg (mt hd.mpr hh)]
    exact hs

private theorem unitPart_shift {p q : ℕ} (hpq : p ∣ q) (n m : ℕ) :
    Nat.ModEq q (unitPart p (n+m*q)) (unitPart p n * unitPart p q ^ m) := by
  have hshift (k l : ℕ) :
      Nat.ModEq q (unitPart p (k*q+l)) (unitPart p (k*q)*unitPart p l) := by
    rw [unitPart, Finset.prod_range_add, ← unitPart]
    apply Nat.ModEq.mul_left
    exact modEq_prod _ fun i _ => unitTerm_modEq hpq (by
      rw [mul_comm k q]
      exact Nat.ModEq.modulus_mul_add)
  have hrep (k : ℕ) : Nat.ModEq q (unitPart p (k*q)) (unitPart p q ^ k) := by
    induction k with
    | zero => simp [unitPart, Nat.ModEq]
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (hshift k q).trans (ih.mul_right _)
  rw [add_comm n, mul_comm (unitPart p n)]
  exact (hshift m n).trans ((hrep m).mul_right _)

private theorem modEq_ascFactorial {q x y : ℕ} (h : Nat.ModEq q x y) (t : ℕ) :
    Nat.ModEq q (x.ascFactorial t) (y.ascFactorial t) := by
  simp only [Nat.ascFactorial_eq_prod_range]
  exact modEq_prod _ fun i _ => h.add_right i

private theorem F_digit_ratio {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p) (j : ℕ) :
    F (a+p*j)/F j =
      ((p^(7*a/p) * (7*j+1).ascFactorial (7*a/p) * unitPart p (7*(a+p*j)) : ℕ) : ℚ) /
        (unitPart p (a+p*j) : ℚ)^7 := by
  have h1 : 7*(a+p*j)/p = 7*j+7*a/p := by
    rw [show 7*(a+p*j) = 7*a+(7*j)*p by ring, Nat.add_mul_div_right _ _ hp.out.pos, add_comm]
  have h2 : (a+p*j)/p = j := by
    rw [mul_comm p j, Nat.add_mul_div_right _ _ hp.out.pos, Nat.div_eq_of_lt ha, zero_add]
  have h3 : ((7*j+7*a/p).factorial : ℚ) =
      ((7*j).factorial : ℚ) * ((7*j+1).ascFactorial (7*a/p) : ℚ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial (7*j) (7*a/p)).symm
  unfold F multinomialRat
  rw [factorial_split hp.out.pos (7*(a+p*j)), factorial_split hp.out.pos (a+p*j), h1, h2]
  push_cast
  rw [h3, pow_add]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hU : (unitPart p (a+p*j) : ℚ) ≠ 0 := by exact_mod_cast unitPart_ne_zero hp.out _
  field_simp [hp0, hU, Nat.factorial_ne_zero]
  ring

private theorem F_digit_num_mod {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p)
    (s u m : ℕ) :
    let T (j : ℕ) := p^(7*a/p) * (7*j+1).ascFactorial (7*a/p)
    let N (j : ℕ) := T j * unitPart p (7*(a+p*j))
    let D (j : ℕ) := unitPart p (a+p*j)^7
    Nat.ModEq (p^(s+1)) (N (u+m*p^s)*D u) (N u*D (u+m*p^s)) := by
  let T (j : ℕ) := p^(7*a/p) * (7*j+1).ascFactorial (7*a/p)
  let Q := p^(s+1)
  let U := unitPart p Q
  have hT : Nat.ModEq Q (T (u+m*p^s)) (T u) := by
    unfold T
    generalize 7*a/p = t
    cases t with
    | zero => simp [Nat.ModEq]
    | succ t =>
      have hA : Nat.ModEq (p^s) (7*(u+m*p^s)+1) (7*u+1) := by
        rw [show 7*(u+m*p^s)+1 = p^s*(7*m)+(7*u+1) by ring]
        exact Nat.ModEq.modulus_mul_add
      have hh := ((modEq_ascFactorial hA (t+1)).mul_left (p^t)).mul_left' p
      simpa only [Q, pow_succ', mul_assoc] using hh
  have hpQ : p ∣ Q := by dsimp [Q]; exact dvd_pow_self _ (by omega)
  have hn : Nat.ModEq Q (unitPart p (7*(a+p*(u+m*p^s))))
      (unitPart p (7*(a+p*u))*U^(7*m)) := by
    rw [show 7*(a+p*(u+m*p^s)) = 7*(a+p*u)+(7*m)*Q by dsimp [Q]; rw [pow_succ]; ring]
    exact unitPart_shift hpQ _ _
  have hd : Nat.ModEq Q (unitPart p (a+p*(u+m*p^s))^7)
      (unitPart p (a+p*u)^7*U^(7*m)) := by
    rw [show a+p*(u+m*p^s) = a+p*u+m*Q by dsimp [Q]; rw [pow_succ]; ring]
    simpa only [mul_pow, ← pow_mul, mul_comm m 7] using (unitPart_shift hpQ (a+p*u) m).pow 7
  change Nat.ModEq Q ((T (u+m*p^s)*_)*_) ((T u*_)*_)
  refine ((hT.mul hn).mul_right _).trans ?_
  convert (hd.mul_left (T u*unitPart p (7*(a+p*u)))).symm using 1
  ring

private theorem F_digit_cong {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p) (s u m : ℕ) :
    Scaled (localRat p) ((p : ℚ)^(s+1))
      (F (a+p*(u+m*p^s))/F (u+m*p^s)-F (a+p*u)/F u) := by
  let A₁ := p^(7*a/p) * (7*(u+m*p^s)+1).ascFactorial (7*a/p) * unitPart p (7*(a+p*(u+m*p^s)))
  let A₀ := p^(7*a/p) * (7*u+1).ascFactorial (7*a/p) * unitPart p (7*(a+p*u))
  let B₁ := unitPart p (a+p*(u+m*p^s))^7
  let B₀ := unitPart p (a+p*u)^7
  have he : Nat.ModEq (p^(s+1)) (A₁*B₀) (A₀*B₁) := F_digit_num_mod ha s u m
  obtain ⟨z, hz⟩ := he.symm.dvd
  have hB (j : ℕ) : padicValRat p ((unitPart p (a+p*j) : ℚ)^7) = 0 := by
    rw [padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (unitPart_not_dvd hp.out _)]
    norm_num
  have hn (j : ℕ) : (unitPart p (a+p*j) : ℚ)^7 ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast unitPart_ne_zero hp.out _)
  have hB0 : (B₀ : ℚ) ≠ 0 := by simpa [B₀] using hn u
  have hB1 : (B₁ : ℚ) ≠ 0 := by simpa [B₁] using hn (u+m*p^s)
  refine ⟨(z : ℚ)/((B₁ : ℚ)*B₀), ?_, ?_⟩
  · change ValGE p 0 _
    rw [valGE_div_iff (mul_ne_zero hB1 hB0), padicValRat.mul hB1 hB0]
    simp only [B₀, B₁, Nat.cast_pow, hB, add_zero]
    exact Or.inr (by rw [padicValRat.of_int]; positivity)
  · rw [F_digit_ratio ha, F_digit_ratio ha]
    change (A₁ : ℚ)/B₁-(A₀ : ℚ)/B₀ = _
    have hq := congrArg (fun k : ℤ => (k : ℚ)) hz
    push_cast at hq
    field_simp [hB0, hB1]
    linarith only [hq]

/- Split harmonic sums at multiples of powers of p. For p = 3, the two
   remaining reciprocals in each full triple have sum divisible by 3. -/
private def nondivHarmonic (q n : ℕ) : ℚ :=
  ∑ i ∈ range n, if q ∣ i+1 then 0 else ((i+1 : ℕ) : ℚ)⁻¹

private theorem harmonic_split {q : ℕ} (hq : 0 < q) (n : ℕ) :
    harmonic n = (q : ℚ)⁻¹ * harmonic (n/q) + nondivHarmonic q n := by
  induction n with
  | zero => simp [nondivHarmonic]
  | succ n ih =>
    rw [harmonic_succ, ih, show nondivHarmonic q (n+1) = nondivHarmonic q n +
      (if q ∣ n+1 then 0 else ((n+1 : ℕ) : ℚ)⁻¹) from Finset.sum_range_succ _ _]
    by_cases hd : q ∣ n+1
    · rw [if_pos hd, add_zero, Nat.succ_div_of_dvd hd, harmonic_succ, mul_add]
      have he := Nat.mul_div_cancel' hd
      rw [Nat.succ_div_of_dvd hd] at he
      have hq' : (q : ℚ) * ((n/q+1 : ℕ) : ℚ) = ((n+1 : ℕ) : ℚ) := by
        exact_mod_cast he
      rw [← hq', mul_inv]
      ring
    · rw [if_neg hd, Nat.succ_div_of_not_dvd hd]
      ring

private theorem nondivHarmonic_val (p s n : ℕ) [Fact p.Prime] :
    ValGE p (-(s : ℤ)) (nondivHarmonic (p^(s+1)) n) := by
  apply ValGE.sum
  intro i hi
  split_ifs with h
  · exact Or.inl rfl
  · right
    rw [padicValRat.inv, padicValRat.of_nat]
    have hh := mt (padicValNat_dvd_iff_le (p := p) (a := i+1) (by omega)).mpr h
    omega

private theorem nondivHarmonic_three (n : ℕ) [Fact (Nat.Prime 3)] :
    ValGE 3 1 (nondivHarmonic 3 (3*n)) := by
  induction n with
  | zero => exact Or.inl (by simp [nondivHarmonic])
  | succ n ih =>
    have h₁ : ¬3 ∣ 3*n+1 := by omega
    have h₂ : ¬3 ∣ 3*n+2 := by omega
    have h₃ : 3 ∣ 3*n+3 := by omega
    rw [Nat.mul_succ, nondivHarmonic, Finset.sum_range_add, ← nondivHarmonic]
    refine ih.add ?_
    simp only [show 3 = 2+1 by decide, Finset.sum_range_succ, show 2 = 1+1 by decide,
      Nat.reduceAdd, Finset.sum_range_one, Nat.add_zero, ← Nat.add_assoc, h₁, h₂, h₃,
      if_false, if_true, add_zero, Finset.sum_range_zero, zero_add, Nat.add_assoc]
    have he : ((3*n+1 : ℕ) : ℚ)⁻¹ + ((3*n+2 : ℕ) : ℚ)⁻¹ =
        (3 : ℚ) * ((2*n+1 : ℕ) : ℚ) / (((3*n+1 : ℕ) : ℚ) * ((3*n+2 : ℕ) : ℚ)) := by
      push_cast
      have hn1 : (3 : ℚ)*n+1 ≠ 0 := by positivity
      have hn2 : (3 : ℚ)*n+2 ≠ 0 := by positivity
      field_simp [hn1, hn2]
      <;> ring
    rw [he, valGE_div_iff (by positivity), padicValRat.mul (by positivity) (by positivity),
      padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂]
    have hv : ValGE 3 1 (3 : ℚ) := Or.inr (padicValRat.self (p := 3) (by decide)).ge
    simpa using hv.mul (Or.inr (zero_le_padicValRat_of_nat (p := 3) (2*n+1)) :
      ValGE 3 0 ((2*n+1 : ℕ) : ℚ))

private def extraVal (p : ℕ) : ℤ := if p=2 then 2 else if p=3 then 3 else 0

private theorem val_108 {p : ℕ} [hp : Fact p.Prime] :
    padicValRat p (108 : ℚ) = extraVal p := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (108 : ℚ) = (2 : ℚ)^2 * (3 : ℚ)^3 by norm_num,
    padicValRat.mul (by positivity) (by positivity), padicValRat.pow, padicValRat.pow]
  change (2 : ℤ) * padicValRat p ((2 : ℕ) : ℚ) + 3 * padicValRat p ((3 : ℕ) : ℚ) = _
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [padicValRat.self (p := 2) (by decide), ← padicValRat_of_nat 3,
      padicValNat_primes (by decide : (2 : ℕ) ≠ 3)]
    simp [extraVal]
  rcases eq_or_ne p 3 with rfl | hp3
  · rw [padicValRat.self (p := 3) (by decide), ← padicValRat_of_nat 2,
      padicValNat_primes (by decide : (3 : ℕ) ≠ 2)]
    simp [extraVal]
  rw [← padicValRat_of_nat 2, ← padicValRat_of_nat 3, padicValNat_primes hp2, padicValNat_primes hp3]
  simp [extraVal, hp2, hp3]

private theorem F_val_seven (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : 0 < j) :
    (padicValNat p ((7 : ℕ).factorial) : ℤ) ≤ padicValRat p (F j) := by
  obtain ⟨c, hc⟩ := multinomialRat_multiple 7 hj
  change F j = _ at hc
  have hc0 : (c : ℚ) ≠ 0 := by
    intro hz
    exact F_ne_zero j (by simp [hc, hz])
  rw [hc, padicValRat.mul (by positivity) hc0, padicValRat.of_nat, padicValRat.of_nat]
  exact le_add_of_nonneg_right (by positivity)

private theorem F_val_two [Fact (Nat.Prime 2)] {j : ℕ} (hj : 0 < j) :
    4 ≤ padicValRat 2 (F j) := by
  have h : (4 : ℕ) ≤ padicValNat 2 ((7 : ℕ).factorial) :=
    (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  exact le_trans (by exact_mod_cast h) (F_val_seven 2 hj)

private theorem F_val_three [Fact (Nat.Prime 3)] {j : ℕ} (hj : 0 < j) :
    2 ≤ padicValRat 3 (F j) := by
  have h : (2 : ℕ) ≤ padicValNat 3 ((7 : ℕ).factorial) :=
    (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  exact le_trans (by exact_mod_cast h) (F_val_seven 3 hj)

private theorem F_val_three_nondigit [Fact (Nat.Prime 3)] {a : ℕ} (ha : a < 3)
    (ha' : 0 < a) (j : ℕ) (h : a+3*j ≠ 1) :
    4 ≤ padicValRat 3 (F (a+3*j)) := by
  rw [F_val_step ha]
  have hsum : 0 ≤ ∑ i ∈ range (7*a/3), (padicValNat 3 (7*j+i+1) : ℤ) := by positivity
  have hf := F_val_nat 3 j
  interval_cases a
  · have hj : 0 < j := by omega
    have := F_val_three hj
    norm_num at *
    omega
  · norm_num at *
    omega

private theorem val_three_harmonic_seven [Fact (Nat.Prime 3)] :
    ValGE 3 1 (harmonic 7) := by
  have hh : harmonic 7 = (363 : ℚ)/140 := by
    norm_num [harmonic, Finset.sum_range_succ]
  rw [hh, valGE_div_iff (by norm_num)]
  change ValGE 3 (1+padicValRat 3 ((140 : ℕ) : ℚ)) ((363 : ℕ) : ℚ)
  rw [← padicValRat_of_nat 140, padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ 140)]
  exact Or.inr (by
    rw [← padicValRat_of_nat 363, Nat.cast_zero, add_zero]
    have h : 1 ≤ padicValNat 3 363 := one_le_padicValNat_of_dvd (by decide) (by decide)
    exact_mod_cast h)

private theorem harmonic_seven_scaled (s : ℕ) [Fact (Nat.Prime 3)] :
    ValGE 3 1 ((3 : ℚ)^s * harmonic (7*3^s)) := by
  induction s with
  | zero => simpa using val_three_harmonic_seven
  | succ s ih =>
    have he : 7*3^(s+1) = 3*(7*3^s) := by rw [pow_succ]; ring
    have hsp := harmonic_split (q := 3) (by decide) (7*3^(s+1))
    rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hsp
    rw [he, hsp, mul_add]
    change ValGE 3 1 ((3 : ℚ)^(s+1) * ((3 : ℚ)⁻¹ * harmonic (7*3^s)) + _)
    rw [show (3 : ℚ)^(s+1) * ((3 : ℚ)⁻¹ * harmonic (7*3^s)) =
      (3 : ℚ)^s * harmonic (7*3^s) by rw [pow_succ]; ring]
    apply ih.add
    have hc : ValGE 3 (s+1 : ℕ) ((3 : ℚ)^(s+1)) := Or.inr (by
      rw [padicValRat.pow, show padicValRat 3 (3 : ℚ) = 1 from padicValRat.self (by decide), mul_one])
    exact (hc.mul (nondivHarmonic_three (7*3^s))).mono (by omega)

private theorem digitHarmonic_tail {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p) (j : ℕ) :
    ValGE p (padicValRat p (F j) + ↑(7*a/p))
      (F (a+p*j) * (harmonic (7*j+7*a/p) - harmonic (7*j))) := by
  rw [harmonic, harmonic, Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
  apply ValGE.sum
  intro i hi
  right
  have hinv : (((7*j+i+1 : ℕ) : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  rw [padicValRat.mul (F_ne_zero _) hinv, padicValRat.inv, padicValRat.of_nat, F_val_step ha]
  have hh : (padicValNat p (7*j+i+1) : ℤ) ≤
      ∑ i ∈ range (7*a/p), (padicValNat p (7*j+i+1) : ℤ) :=
    Finset.single_le_sum (f := fun i => (padicValNat p (7*j+i+1) : ℤ)) (fun _ _ => by positivity) hi
  omega

private theorem digitHarmonic_extra {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p)
    (j : ℕ) (hex : ¬(p=3 ∧ a=1 ∧ j=0)) :
    ValGE p (extraVal p+1)
      (F (a+p*j) * (harmonic (7*j+7*a/p) - harmonic (7*j))) := by
  by_cases hz : 7*a/p=0
  · rw [hz, add_zero, sub_self, mul_zero]
    exact Or.inl rfl
  have hf := F_val_nat p j
  refine (digitHarmonic_tail ha j).mono ?_
  rcases eq_or_ne p 2 with rfl | h2
  · have : a=1 := by interval_cases a <;> simp_all
    simp [extraVal, this]
    omega
  rcases eq_or_ne p 3 with rfl | h3
  · interval_cases a
    · simp at hz
    · have hj : 0 < j := by omega
      have := F_val_three hj
      simp [extraVal] at *
      omega
    · simp [extraVal]
      omega
  · simp only [extraVal, h2, h3, if_false, zero_add]
    have ht : 1 ≤ 7*a/p := Nat.pos_of_ne_zero hz
    exact (show (1 : ℤ) ≤ ↑(7*a/p) by exact_mod_cast ht).trans (le_add_of_nonneg_left hf)

private theorem scaledHarmonic_diff {p : ℕ} [hp : Fact p.Prime] (s m : ℕ) :
    ValGE p (extraVal p-(s : ℤ))
      (F m * (harmonic (7*m*p^s) - harmonic (7*(m/p)*p^(s+1)))) := by
  let a := m%p
  let j := m/p
  have hm : m = a+p*j := by dsimp [a, j]; rw [add_comm, Nat.div_add_mod]
  have ha : a < p := Nat.mod_lt _ hp.out.pos
  by_cases haz : a=0
  · have he : 7*m*p^s = 7*j*p^(s+1) := by rw [hm, haz, zero_add, pow_succ]; ring
    rw [show m/p=j from rfl, he, sub_self, mul_zero]
    exact Or.inl rfl
  have hmm : 0 < m := by omega
  have hq : 0 < p^(s+1) := pow_pos hp.out.pos _
  have hn1 : 7*m*p^s/p^(s+1) = 7*j+7*a/p := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (pow_pos hp.out.pos _),
      hm, show 7*(a+p*j) = 7*a+(7*j)*p by ring, Nat.add_mul_div_right _ _ hp.out.pos, add_comm]
  have hn2 : 7*j*p^(s+1)/p^(s+1) = 7*j := Nat.mul_div_cancel _ hq
  by_cases hex : p=3 ∧ a=1 ∧ j=0
  · obtain ⟨rfl, ha1, hj0⟩ := hex
    have hm1 : m=1 := by omega
    rw [hm1]
    simp only [one_mul, show (1 : ℕ)/3 = 0 by decide, mul_zero, zero_mul, harmonic_zero, sub_zero]
    have hF := F_val_three (j := 1) (by decide)
    have h3pow : padicValRat 3 ((3 : ℚ)^s) = s := by
      rw [padicValRat.pow, show padicValRat 3 (3 : ℚ) = 1 from padicValRat.self (by decide), mul_one]
    have h := harmonic_seven_scaled s
    have hH : ValGE 3 (1-(s : ℤ)) (harmonic (7*3^s)) := by
      have hp0 : (3 : ℚ)^s ≠ 0 := by positivity
      have hEq : (3 : ℚ)^s * harmonic (7*3^s) / (3 : ℚ)^s = harmonic (7*3^s) := by
        rw [mul_comm, mul_div_cancel_right₀ _ hp0]
      rw [← hEq, valGE_div_iff hp0, h3pow, sub_add_cancel]
      exact h
    exact (ValGE.mul (show ValGE 3 2 (F 1) from Or.inr hF) hH).mono (by norm_num [extraVal]; omega)
  rw [show m/p=j from rfl, harmonic_split hq (7*m*p^s),
    harmonic_split hq (7*j*p^(s+1)), hn1, hn2]
  have he (x y z w : ℚ) : F m * (x+y-(z+w)) = F m*(x-z) + F m*(y-w) := by ring
  rw [he, ← mul_sub, mul_left_comm]
  apply ValGE.add
  · have ht := digitHarmonic_extra ha j hex
    rw [← hm] at ht
    have hi : ValGE p (-(s+1 : ℕ) : ℤ) ((↑(p^(s+1) : ℕ) : ℚ)⁻¹) := Or.inr (by
      rw [padicValRat.inv, padicValRat.of_nat, padicValNat.prime_pow])
    exact (hi.mul ht).mono (by omega)
  · have hv : ValGE p (extraVal p) (F m) := by
      right
      rcases eq_or_ne p 2 with rfl | h2
      · simp [extraVal]
        linarith [F_val_two hmm]
      rcases eq_or_ne p 3 with rfl | h3
      · rw [hm]
        have hne : a+3*j ≠ 1 := by
          intro hh
          exact hex ⟨rfl, by omega, by omega⟩
        norm_num [extraVal]
        linarith [F_val_three_nondigit ha (Nat.pos_of_ne_zero haz) j hne]
      · simpa [extraVal, h2, h3] using F_val_nat p m
    exact hv.mul ((nondivHarmonic_val p s _).sub (nondivHarmonic_val p s _))

private theorem blockSum_F {p a : ℕ} [hp : Fact p.Prime] (ha : a < p) (K s m : ℕ) :
    Scaled (localRat p) ((p : ℚ)^(s+1)*F m)
      (blockSum p F (fun j => F (a+p*j)/F j) K s m) :=
  blockDwork _ hp.out.pos ha F F_zero F_ne_zero
    (fun j => (mem_localRat_iff p _).mpr (F_val_nat p j))
    (F_shift p) (fun v hv s u m _ => F_digit_cong hv s u m) s K m

/- Telescope the harmonic weight over successive truncations of the base-p index. -/
private theorem block_harmonic_val {p a : ℕ} [hp : Fact p.Prime] (ha : a < p) (K : ℕ) :
    ValGE p (extraVal p + 1)
      (∑ j ∈ range (K+1), blockTerm F (fun j => F (a+p*j)/F j) K j * harmonic (7*j)) := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt K hp.out.one_lt
  let D := blockTerm F (fun j => F (a+p*j)/F j) K
  let S (s : ℕ) := ∑ j ∈ range (p^L), D j * harmonic (7*(j/p^s)*p^s)
  have hstart : S 0 = ∑ j ∈ range (K+1), D j * harmonic (7*j) := by
    simp only [S, pow_zero, Nat.div_one, mul_one]
    have hbig : K+1 ≤ p^L := hL
    rw [← Nat.add_sub_of_le hbig, Finset.sum_range_add]
    have hz : (∑ j ∈ range (p^L-(K+1)), D (K+1+j) * harmonic (7*(K+1+j))) = 0 := by
      exact Finset.sum_eq_zero fun j _ => by simp [D, blockTerm, show ¬K+1+j ≤ K by omega]
    rw [hz, add_zero]
  have hlast : S L = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Nat.div_eq_of_lt (Finset.mem_range.mp hj)]
  have hs (s : ℕ) (hs : s < L) : ValGE p (extraVal p+1) (S s - S (s+1)) := by
    have hp0 : 0 < p^s := pow_pos hp.out.pos _
    have hfact : p^L = p^(L-s)*p^s := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    unfold S
    rw [← Finset.sum_sub_distrib, hfact, sum_ranges_blocks]
    apply ValGE.sum
    intro m hm
    have hd (i : ℕ) (hi : i < p^s) : (m*p^s+i)/p^s = m := by
      rw [Nat.mul_comm m, Nat.mul_add_div hp0, Nat.div_eq_of_lt hi, add_zero]
    have he (i : ℕ) (hi : i < p^s) : (m*p^s+i)/p^(s+1) = m/p := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hd i hi]
    have hrewrite :
        (∑ i ∈ range (p^s), (D (m*p^s+i) * harmonic (7*((m*p^s+i)/p^s)*p^s) -
          D (m*p^s+i) * harmonic (7*((m*p^s+i)/p^(s+1))*p^(s+1)))) =
        blockSum p F (fun j => F (a+p*j)/F j) K s m *
          (harmonic (7*m*p^s) - harmonic (7*(m/p)*p^(s+1))) := by
      rw [blockSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hd i (mem_range.mp hi), he i (mem_range.mp hi)]
      ring
    rw [hrewrite]
    obtain ⟨z, hz, h⟩ := blockSum_F ha K s m
    rw [h]
    have hpow : ValGE p (s+1 : ℕ) ((p : ℚ)^(s+1)) := Or.inr (by
      rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one])
    have hZ : ValGE p 0 z := hz
    have hmul := (hpow.mul hZ).mul (scaledHarmonic_diff (p := p) s m)
    convert hmul.mono (by omega : extraVal p+1 ≤ ((s+1 : ℕ) : ℤ)+0+(extraVal p-s)) using 1 <;> ring
  have hsum (s : ℕ) (hh : s ≤ L) : ValGE p (extraVal p+1) (S 0 - S s) := by
    induction s with
    | zero => exact Or.inl (by simp)
    | succ s ih =>
      have he : S 0 - S (s+1) = (S 0 - S s) + (S s - S (s+1)) := by ring
      rw [he]
      exact (ih (by omega)).add (hs s (by omega))
  simpa [hlast, hstart, D] using hsum L le_rfl

private theorem multiplication_nondiv_val {p a : ℕ} [hp : Fact p.Prime] {K j : ℕ}
    (ha : a < p) (hj : j ≤ K) (hex : ¬(p=3 ∧ a=1 ∧ K=0)) :
    ValGE p (extraVal p+1)
      ((F (a+p*j)*F (K-j)) * ((p : ℚ)*nondivHarmonic p (7*(a+p*j)))) := by
  let x := a+p*j
  have hf (k : ℕ) : ValGE p 0 (F k) := Or.inr (F_val_nat p k)
  have hN : ValGE p 0 (nondivHarmonic p (7*x)) := by
    simpa using nondivHarmonic_val p 0 (7*x)
  have hP : ValGE p 1 (p : ℚ) := Or.inr (padicValRat.self hp.out.one_lt).ge
  by_cases hz : x=0
  · change ValGE _ _ ((F x*F (K-j))*_)
    rw [show a+p*j = x from rfl, hz]
    exact Or.inl (by simp [nondivHarmonic])
  have hx : 0 < x := Nat.pos_of_ne_zero hz
  rcases eq_or_ne p 2 with rfl | h2
  · have h : ValGE 2 4 (F x) := Or.inr (F_val_two hx)
    exact ((h.mul (hf (K-j))).mul (hP.mul hN)).mono (by norm_num [extraVal])
  rcases eq_or_ne p 3 with rfl | h3
  · by_cases ha0 : a=0
    · have he : 7*x = 3*(7*j) := by dsimp [x]; rw [ha0, zero_add]; ring
      change ValGE 3 _ ((F x*F (K-j))*((3 : ℚ)*nondivHarmonic 3 (7*x)))
      rw [he]
      exact ((ValGE.mul (show ValGE 3 2 (F x) from Or.inr (F_val_three hx)) (hf (K-j))).mul
        (hP.mul (nondivHarmonic_three _))).mono (by norm_num [extraVal])
    by_cases hx1 : x=1
    · have ha1 : a=1 := by dsimp [x] at hx1; omega
      have hj0 : j=0 := by dsimp [x] at hx1; omega
      have hk : 0 < K-j := by omega
      exact ((ValGE.mul (show ValGE 3 2 (F x) from Or.inr (F_val_three hx))
        (show ValGE 3 2 (F (K-j)) from Or.inr (F_val_three hk))).mul
        (hP.mul hN)).mono (by norm_num [extraVal])
    · exact ((ValGE.mul (show ValGE 3 4 (F x) from Or.inr (F_val_three_nondigit ha (Nat.pos_of_ne_zero ha0) j hx1))
          (hf (K-j))).mul (hP.mul hN)).mono (by norm_num [extraVal])
  · exact ((hf x).mul (hf (K-j)) |>.mul (hP.mul hN)).mono (by simp [extraVal, h2, h3])

/- The convolution after extracting the factor 108 still has valuation at least one. -/
private theorem harmonic_convolution {p a : ℕ} [hp : Fact p.Prime] (ha : a < p) (K : ℕ) :
    ValGE p (extraVal p+1)
      (∑ j ∈ range (K+1), F (a+p*j)*F (K-j) *
        (harmonic (7*(K-j))-(p : ℚ)*harmonic (7*(a+p*j)))) := by
  by_cases hex : p=3 ∧ a=1 ∧ K=0
  · obtain ⟨rfl, rfl, rfl⟩ := hex
    have h : ValGE 3 2 (F 1) := Or.inr (F_val_three (by decide))
    have hP : ValGE 3 1 (3 : ℚ) := Or.inr (padicValRat.self (by decide)).ge
    have he : -(F 1*((3 : ℚ)*harmonic 7)) = F 1 * (0-(3 : ℚ)*harmonic 7) := by ring
    simpa [extraVal, F_zero, ← he] using (h.mul (hP.mul val_three_harmonic_seven)).neg
  let W (j : ℕ) := F (a+p*j)*F (K-j)
  have Hdiv (j : ℕ) : (p : ℚ)*harmonic (7*(a+p*j)) =
      harmonic (7*j+7*a/p) + (p : ℚ)*nondivHarmonic p (7*(a+p*j)) := by
    have he : 7*(a+p*j)/p = 7*j+7*a/p := by
      rw [show 7*(a+p*j) = 7*a+(7*j)*p by ring, Nat.add_mul_div_right _ _ hp.out.pos, add_comm]
    rw [harmonic_split hp.out.pos (7*(a+p*j)), he, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hp.out.ne_zero), one_mul]
  have Hweighted : ValGE p (extraVal p+1)
      (∑ j ∈ range (K+1), W j * (harmonic (7*(K-j))-harmonic (7*j))) := by
    have hr := Finset.sum_range_reflect (fun j => W j * harmonic (7*(K-j))) (K+1)
    simp only [Nat.add_sub_cancel] at hr
    have hs :
        (∑ j ∈ range (K+1), W j * (harmonic (7*(K-j))-harmonic (7*j))) =
        ∑ j ∈ range (K+1),
          blockTerm F (fun j => F (a+p*j)/F j) K j * harmonic (7*j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hr, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ K := by simpa using hj
      rw [Nat.sub_sub_self hle, blockTerm, if_pos hle]
      dsimp [W]
      rw [Nat.sub_sub_self hle]
      field_simp [F_ne_zero]
      <;> ring
    rw [hs]
    exact block_harmonic_val ha K
  have he (j : ℕ) :
      W j * (harmonic (7*(K-j))-(harmonic (7*j+7*a/p)+(p : ℚ)*nondivHarmonic p (7*(a+p*j)))) =
        W j*(harmonic (7*(K-j))-harmonic (7*j)) -
        (W j*(harmonic (7*j+7*a/p)-harmonic (7*j)) +
          W j*((p : ℚ)*nondivHarmonic p (7*(a+p*j)))) := by ring
  change ValGE p _ (∑ j ∈ range (K+1), W j * _)
  simp_rw [Hdiv, he,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  apply Hweighted.sub
  apply ValGE.add
  · apply ValGE.sum
    intro j hj
    have hj' : j ≤ K := by simpa using hj
    by_cases h : p=3 ∧ a=1 ∧ j=0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      have hk : 0 < K := by omega
      have he := digitHarmonic_tail (p := 3) (a := 1) (by decide) 0
      norm_num [F_zero] at he
      have hf : ValGE 3 2 (F K) := Or.inr (F_val_three hk)
      have hrewrite : W 0*(harmonic (7*0+7*1/3)-harmonic (7*0)) =
          F K*(F 1*harmonic 2) := by dsimp [W]; norm_num; ring
      rw [hrewrite]
      have hh : harmonic 2 = (3 : ℚ) / 2 := by
        norm_num [harmonic, Finset.sum_range_succ]
      rw [hh]
      simpa [extraVal] using hf.mul he
    · have he := digitHarmonic_extra ha j h
      have hF : ValGE p 0 (F (K-j)) := Or.inr (F_val_nat p (K-j))
      convert hF.mul he using 1 <;> simp [W] <;> ring
  · apply ValGE.sum
    intro j hj
    exact multiplication_nondiv_val ha (by simpa using hj) hex

open PowerSeries
open scoped Padic

private noncomputable def seriesExp (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst f

private theorem coeff_seriesExp {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (seriesExp f) =
      ∑ k ∈ range (n+1), coeff n (f^k) / (k.factorial : ℚ) := by
  rw [seriesExp, coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    simp [PowerSeries.coeff_exp, div_eq_mul_inv, mul_comm]
  · intro k hk
    by_contra h
    have hkn : n < k := by
      change k ∉ range (n+1) at h
      simp only [Finset.mem_range] at h
      omega
    have hcoeff := coeff_of_lt_order n
      (lt_of_lt_of_le (show (n : ℕ∞) < k by exact_mod_cast hkn)
        (le_order_pow_of_constantCoeff_eq_zero k hf))
    exact hk (by simp [hcoeff])

private theorem seriesExp_const {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    constantCoeff (seriesExp f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesExp hf]
  simp

private theorem seriesExp_derivative {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    derivative ℚ (seriesExp f) = seriesExp f * derivative ℚ f := by
  rw [seriesExp, derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

private theorem coeff_eq_of_differential_eq
    {u v h : PowerSeries ℚ} (hu : derivative ℚ u = u*h) (hv : derivative ℚ v = v*h)
    (hc : constantCoeff u = constantCoeff v) : u=v := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hc
    | succ n =>
      have he : coeff n (u*h) = coeff n (v*h) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
        have hs : i+j = n := by simpa [Finset.antidiagonal] using hij
        rw [ih i (by omega)]
      rw [← hu, ← hv, coeff_derivative, coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity : (n : ℚ)+1 ≠ 0) he

private theorem seriesExp_add {f g : PowerSeries ℚ} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    seriesExp (f+g) = seriesExp f * seriesExp g := by
  have hfg : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply coeff_eq_of_differential_eq (seriesExp_derivative hfg)
  · rw [map_add, Derivation.leibniz, seriesExp_derivative hf, seriesExp_derivative hg]
    simp only [smul_eq_mul]
    ring
  · simp [seriesExp_const, hfg, hf, hg]

private theorem seriesExp_nsmul {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (k : ℕ) :
    seriesExp (k • f) = seriesExp f ^ k := by
  induction k with
  | zero =>
    simp only [zero_nsmul, pow_zero]
    ext n
    rw [coeff_seriesExp (by simp)]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_one, if_neg (by omega)]
      exact Finset.sum_eq_zero fun k _ => by
        cases k <;> simp [zero_pow, coeff_one]
  | succ k ih =>
    rw [succ_nsmul, seriesExp_add (by simp [hf]) hf, ih, pow_succ]

private theorem seriesExp_expand {p : ℕ} (hp : p ≠ 0) {f : PowerSeries ℚ}
    (hf : constantCoeff f = 0) :
    expand p hp (seriesExp f) = seriesExp (expand p hp f) := by
  exact PowerSeries.expand_subst p hp (HasSubst.of_constantCoeff_zero' hf) (PowerSeries.exp ℚ)

private theorem localRat_map_padic (p : ℕ) [hp : Fact p.Prime] :
    ∀ x : localRat p, ‖((x : ℚ) : ℚ_[p])‖ ≤ 1 := by
  intro x
  have hx := (mem_localRat_iff p (x : ℚ)).mp x.property
  by_cases h : (x : ℚ)=0
  · simp [h]
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h), Padic.valuation_ratCast]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

private noncomputable def localRatToPadicInt (p : ℕ) [Fact p.Prime] : localRat p →+* ℤ_[p] where
  toFun x := ⟨((x : ℚ) : ℚ_[p]), localRat_map_padic p x⟩
  map_zero' := by apply Subtype.ext; simp [PadicInt.coe_zero, PadicInt.coe_one, PadicInt.coe_add, PadicInt.coe_mul]
  map_one' := by apply Subtype.ext; simp [PadicInt.coe_zero, PadicInt.coe_one, PadicInt.coe_add, PadicInt.coe_mul]
  map_add' x y := by
    apply Subtype.ext
    change ((((x+y : localRat p) : ℚ) : ℚ_[p])) = ((x : ℚ) : ℚ_[p]) + ((y : ℚ) : ℚ_[p])
    simp
  map_mul' x y := by
    apply Subtype.ext
    change ((((x*y : localRat p) : ℚ) : ℚ_[p])) = ((x : ℚ) : ℚ_[p]) * ((y : ℚ) : ℚ_[p])
    simp

private theorem localRatToPadicInt_coe (p : ℕ) [Fact p.Prime] (x : localRat p) :
    ((localRatToPadicInt p x : ℤ_[p]) : ℚ_[p]) = ((x : ℚ) : ℚ_[p]) := rfl

private noncomputable def localRatToZMod (p : ℕ) [Fact p.Prime] : localRat p →+* ZMod p :=
  PadicInt.toZMod.comp (localRatToPadicInt p)

private theorem localRatToZMod_zero {p : ℕ} [hp : Fact p.Prime] {x : localRat p}
    (h : localRatToZMod p x = 0) : ValGE p 1 (x : ℚ) := by
  have hh : localRatToPadicInt p x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hh
  obtain ⟨z, hz⟩ := hh
  by_cases hx : (x : ℚ) = 0
  · exact Or.inl hx
  have hz' : (((x : ℚ) : ℚ_[p])) = (p : ℚ_[p]) * (z : ℚ_[p]) := by
    simpa [localRatToPadicInt_coe] using congrArg (fun a : ℤ_[p] => (a : ℚ_[p])) hz
  have hzx : (z : ℚ_[p]) ≠ 0 := by
    intro hz
    simp [hz, hx] at hz'
  have hv := congrArg Padic.valuation hz'
  rw [Padic.valuation_ratCast, Padic.valuation_mul (by exact_mod_cast hp.out.ne_zero) hzx, Padic.valuation_p] at hv
  exact Or.inr (by have := (PadicInt.valuation_coe_nonneg : 0 ≤ (z : ℚ_[p]).valuation); omega)

private noncomputable def coeffLift {R : Subring ℚ} (f : PowerSeries ℚ) (hf : ∀ n, coeff n f ∈ R) :
    PowerSeries R := PowerSeries.mk fun n => ⟨coeff n f, hf n⟩

private theorem map_coeffLift {R : Subring ℚ} (f : PowerSeries ℚ) (hf : ∀ n, coeff n f ∈ R) :
    map R.subtype (coeffLift f hf) = f := by ext n; simp [coeffLift]

private theorem coeff_mem_map {R : Subring ℚ} (f : PowerSeries R) (n : ℕ) :
    coeff n (map R.subtype f) ∈ R := by simpa using (coeff n f).property

private theorem local_frobenius_diff {p : ℕ} [hp : Fact p.Prime] (g : PowerSeries ℚ)
    (hg : ∀ n, coeff n g ∈ localRat p) (n : ℕ) :
    ValGE p 1 (coeff n (g^p-expand p hp.out.ne_zero g)) := by
  let G := coeffLift g hg
  have he {H : PowerSeries (ZMod p)} :
      expand p hp.out.ne_zero H = H^p := by
    simpa [ZMod.frobenius_zmod, PowerSeries.expand, PowerSeries.map] using
      (MvPowerSeries.map_frobenius_expand p hp.out.ne_zero (f := H))
  let D := G^p - expand p hp.out.ne_zero G
  have hd : map (localRatToZMod p) D = 0 := by
    simp only [D, map_sub, map_pow, map_expand, he, sub_self]
  have hz := congrArg (coeff n) hd
  simp only [coeff_map, map_zero] at hz
  have h := localRatToZMod_zero hz
  convert h using 1
  have hD : map (localRat p).subtype D = g^p-expand p hp.out.ne_zero g := by
    simp [D, map_expand, G, map_coeffLift]
  rw [← hD, coeff_map]
  rfl

private theorem coeff_mul_at_first {f g : PowerSeries ℚ} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) : coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · simp
  · intro ⟨i,j⟩ hij hne
    have hs : i+j = n := by simpa [Finset.antidiagonal] using hij
    have hil : i < n := by
      by_contra! hh
      obtain rfl : i = n := by omega
      obtain rfl : j = 0 := by omega
      exact hne rfl
    simp [hf i hil]
  · simp

private theorem coeff_mul_agree {f g h : PowerSeries ℚ} {n : ℕ}
    (hf : ∀ i ≤ n, coeff i f = coeff i g) : coeff n (f*h) = coeff n (g*h) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have hs : i+j = n := by simpa [Finset.antidiagonal] using hij
  rw [hf i (by omega)]

private theorem coeff_pow_diff {f g : PowerSeries ℚ} {n : ℕ}
    (hc : constantCoeff f = 1) (hd : constantCoeff g = 1)
    (hh : ∀ i < n, coeff i f = coeff i g) (k : ℕ) :
    coeff n (f^k-g^k) = (k : ℚ) * (coeff n f - coeff n g) := by
  have same (k i : ℕ) (hi : i < n) : coeff i (f^k) = coeff i (g^k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, coeff_mul_agree (h := f) (fun j hj => ih j (by omega)),
        mul_comm (g^k) f, coeff_mul_agree (h := g^k) (fun j hj => hh j (by omega)), mul_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show f^(k+1)-g^(k+1) = (f^k-g^k)*f + (f-g)*g^k by simp only [pow_succ]; ring,
      map_add, coeff_mul_at_first, coeff_mul_at_first]
    · rw [ih, hc, map_pow, hd, one_pow, map_sub]
      push_cast
      ring
    · intro j hj
      simp [hh j hj]
    · intro j hj
      simp [same k j hj]

private theorem coeff_of_seriesExp_scaled {p : ℕ} [hp : Fact p.Prime]
    (f : PowerSeries ℚ) (hf : constantCoeff f = 0)
    (h : ∀ n, ValGE p 1 (coeff n f)) :
    ∀ n, ValGE p 1 (coeff n (seriesExp f - 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpval : padicValRat p (p : ℚ) = 1 := padicValRat.self hp.out.one_lt
  let g := PowerSeries.mk fun n => coeff n f / (p : ℚ)
  have hg (n : ℕ) : coeff n g ∈ localRat p := by
    change ValGE p 0 (coeff n g)
    simpa [g, valGE_div_iff hp0, hpval] using h n
  have he : f = C (p : ℚ) * g := by
    ext n
    rw [coeff_C_mul]
    simp [g, hp0, mul_div_cancel₀, mul_comm]
  intro n
  rw [map_sub, coeff_seriesExp hf, Finset.sum_range_succ' (f := fun k => coeff n (f^k)/(k.factorial : ℚ))]
  have heq : (∑ k ∈ range n, coeff n (f^(k+1)) / ((k+1).factorial : ℚ)) +
      coeff n (f^0)/((0 : ℕ).factorial : ℚ) - coeff n 1 =
      ∑ k ∈ range n, coeff n (f^(k+1)) / ((k+1).factorial : ℚ) := by simp
  rw [heq]
  apply ValGE.sum
  intro k hk
  have hgn : coeff n (g^(k+1)) ∈ localRat p := by
    rw [← map_coeffLift g hg, ← map_pow]
    exact coeff_mem_map _ _
  rw [he, mul_pow, ← map_pow, coeff_C_mul, valGE_div_iff (by positivity)]
  have hc : ValGE p (k+1 : ℕ) ((p : ℚ)^(k+1)) := Or.inr (by rw [padicValRat.pow, hpval, mul_one])
  have hv := ValGE.mul hc (show ValGE p 0 (coeff n (g^(k+1))) from hgn)
  apply hv.mono
  rw [padicValRat.of_nat]
  have := padicValNat_factorial_lt_of_ne_zero (p := p) (n := k+1) (by omega)
  omega

/- The formal Dwork criterion, proved by induction on the coefficient index
   using Frobenius on the already integral truncation. -/
private theorem dworkExp {p : ℕ} [hp : Fact p.Prime] (f : PowerSeries ℚ)
    (hf : constantCoeff f = 0)
    (hh : ∀ n, ValGE p 1 (coeff n (expand p hp.out.ne_zero f - p • f))) :
    ∀ n, coeff n (seriesExp f) ∈ localRat p := by
  let P := expand p hp.out.ne_zero (R := ℚ)
  let E := seriesExp f
  let d := p • f - P f
  let H := seriesExp d - 1
  have hE : constantCoeff E = 1 := seriesExp_const hf
  have hd : constantCoeff d = 0 := by simp [d, P, hf]
  have hH : constantCoeff H = 0 := by simp [H, seriesExp_const hd]
  have hHval := coeff_of_seriesExp_scaled d hd fun n => by
    have hneg : d = -(P f - p • f) := by dsimp [d]; abel
    rw [hneg, map_neg]
    exact (hh n).neg
  have hId : E^p - P E = P E * H := by
    have hPc : constantCoeff (P f) = 0 := by simp [P, hf]
    have hsum : P f+d=p • f := by dsimp [d]; abel
    change E^p - P E = P E * (seriesExp d - 1)
    rw [mul_sub, mul_one]
    have hPE : P E = seriesExp (P f) := seriesExp_expand hp.out.ne_zero hf
    rw [hPE]
    rw [← seriesExp_add hPc hd, hsum, seriesExp_nsmul hf]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      change coeff 0 E ∈ localRat p
      rw [coeff_zero_eq_constantCoeff_apply, hE]
      exact (localRat p).one_mem
    let g := PowerSeries.mk fun i => if i<n then coeff i E else 0
    have hg (i : ℕ) : coeff i g ∈ localRat p := by
      simp only [g, coeff_mk]
      split
      · exact ih _ ‹_›
      · exact (localRat p).zero_mem
    have hgc : constantCoeff g = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [g, coeff_mk, if_pos (Nat.pos_of_ne_zero hn), coeff_zero_eq_constantCoeff_apply, hE]
    have heq : coeff n (P E) = coeff n (P g) := by
      simp only [P, coeff_expand]
      have hlt : n/p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.out.one_lt
      simp [g, hlt]
    have hright : ValGE p 1 (coeff n (P E * H)) := by
      rw [coeff_mul]
      apply ValGE.sum
      intro ⟨i,j⟩ hij
      have hij' : i+j = n := by simpa [Finset.antidiagonal] using hij
      by_cases hj : j = 0
      · subst j
        exact Or.inl (by simp [hH])
      · have hPi : ValGE p 0 (coeff i (P E)) := by
          simp only [P, coeff_expand]
          split
          · exact ih _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
          · exact Or.inl rfl
        simpa only [zero_add, H] using hPi.mul (hHval j)
    have hfrob := local_frobenius_diff g hg n
    have hdiff : ValGE p 1 (coeff n (E^p-g^p)) := by
      have hcalc := hright.sub hfrob
      rw [← hId] at hcalc
      simp only [map_sub] at hcalc ⊢
      rw [heq] at hcalc
      convert hcalc using 1 <;> ring
    rw [coeff_pow_diff hE hgc (by intro i hi; simp [g, hi]), show coeff n g = 0 by simp [g],
      sub_zero] at hdiff
    change ValGE p 0 (coeff n E)
    by_cases hnz : coeff n E = 0
    · exact Or.inl hnz
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hv := hdiff.resolve_left (mul_ne_zero hp0 hnz)
    rw [padicValRat.mul hp0 hnz, padicValRat.self hp.out.one_lt] at hv
    exact Or.inr (by omega)

open OMA.S_oeis_a131657 PowerSeries

private theorem coeff_expand_mul_range {p : ℕ} (hp : 0 < p) (f g : PowerSeries ℚ) (m : ℕ) :
    coeff m (expand p hp.ne' f * g) =
      ∑ j ∈ range (m/p+1), coeff j f * coeff (m-p*j) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
  · intro j hj
    have hle : j ≤ m/p := by simpa using hj
    have hmj : p*j ≤ m := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hle
    exact Finset.mem_filter.mpr ⟨by simp; omega, dvd_mul_right _ _⟩
  · intro j hj k hk h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro i hi
    obtain ⟨hir, hid⟩ := Finset.mem_filter.mp hi
    have him : i ≤ m := by simpa using hir
    refine ⟨i/p, ?_, Nat.mul_div_cancel' hid⟩
    simpa using Nat.div_le_div_right him
  · intro j hj
    rw [Nat.mul_div_cancel_left _ hp]

private theorem val_convolution {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    ValGE p (extraVal p+1)
      (coeff m (expand p hp.out.ne_zero (B 7)*A 7 -
        p • (expand p hp.out.ne_zero (A 7)*B 7))) := by
  rw [map_sub, map_nsmul, coeff_expand_mul_range hp.out.pos, coeff_expand_mul_range hp.out.pos,
    nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let K := m/p
  let a := m%p
  have ha : a < p := Nat.mod_lt _ hp.out.pos
  have hm : m = a+p*K := by dsimp [a, K]; rw [add_comm, Nat.div_add_mod]
  have hrefl := Finset.sum_range_reflect
    (fun j => coeff j (B 7) * coeff (m-p*j) (A 7) -
      (p : ℚ) * (coeff j (A 7)*coeff (m-p*j) (B 7))) (K+1)
  simp only [Nat.add_sub_cancel] at hrefl
  change ValGE p _ (∑ j ∈ range (K+1), _)
  rw [← hrefl]
  convert harmonic_convolution ha K using 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ K := by simpa [K] using hj
  have he : m-p*(K-j) = a+p*j := by
    rw [hm, Nat.mul_sub]
    have hle := Nat.mul_le_mul_left p hj'
    omega
  rw [he]
  simp only [A, B, coeff_mk, F, multinomialRat]
  ring

private theorem ValGE_cancel_constOne {p : ℕ} [Fact p.Prime] {d : ℤ}
    {f A : PowerSeries ℚ} (hA : ∀ i, ValGE p 0 (coeff i A))
    (hA0 : constantCoeff A = 1) (h : ∀ i, ValGE p d (coeff i (f*A))) :
    ∀ i, ValGE p d (coeff i f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hval := h n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hA0, mul_one] at hval
    have hs : ValGE p d (∑ i ∈ range n, coeff i f*coeff (n-i) A) := by
      apply ValGE.sum
      intro i hi
      simpa using (ih i (mem_range.mp hi)).mul (hA (n-i))
    have hx := hval.sub hs
    rwa [add_sub_cancel_left] at hx

private theorem local_integral (x : ℚ) (hx : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x) :
    ∃ z : ℤ, x = z := by
  refine ⟨x.num, Rat.coe_int_num_of_den_eq_one ?_ |>.symm⟩
  by_contra hd
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  letI : Fact p.Prime := ⟨hp⟩
  have hpn : ¬p ∣ x.num.natAbs := by
    intro hpnd
    exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpnd hpd)
  have hv := hx p hp
  rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd hpn] at hv
  have hh := one_le_padicValNat_of_dvd x.den_ne_zero hpd
  omega

/- Apply the convolution bound to the quotient at every prime. -/
private theorem integralSeven : Integral 7 108 := by
  have hA : constantCoeff (A 7) = 1 := by simp [A, ← coeff_zero_eq_constantCoeff_apply]
  have hB : constantCoeff (B 7) = 0 := by simp [B, ← coeff_zero_eq_constantCoeff_apply]
  have hq : constantCoeff (q 7 108) = 0 := by simp [q, hB]
  have hAq : q 7 108 * A 7 = C ((108 : ℚ)⁻¹) * B 7 := by
    unfold q
    rw [mul_assoc, mul_assoc, invOfUnit_mul _ 1 hA, mul_one]
    rfl
  intro n
  change ∃ z : ℤ, expCoeff 7 108 n = z
  have hexp : expCoeff 7 108 n = coeff n (seriesExp (q 7 108)) := (coeff_seriesExp hq n).symm
  rw [hexp]
  apply local_integral
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let P := expand p hp.ne_zero (R := ℚ)
  let Q := q 7 108
  let M := P (A 7) * A 7
  have hMQ :
      (P Q - p • Q)*M = C ((108 : ℚ)⁻¹)*(P (B 7)*A 7-p • (P (A 7)*B 7)) := by
    have hP : P Q * P (A 7) = C ((108 : ℚ)⁻¹) * P (B 7) := by
      rw [← map_mul, hAq, map_mul, PowerSeries.expand_C]
    have he : Q * M = C ((108 : ℚ)⁻¹) * (P (A 7) * B 7) := by
      calc
        Q * M = (Q * A 7) * P (A 7) := by dsimp [M]; ring
        _ = C ((108 : ℚ)⁻¹) * (P (A 7) * B 7) := by rw [hAq]; ring
    rw [sub_mul, smul_mul_assoc, he]
    change P Q * (P (A 7) * A 7) - _ = _
    rw [← mul_assoc, hP]
    simp only [nsmul_eq_mul]
    ring
  have hM0 : constantCoeff M = 1 := by simp [M, P, hA]
  have hAm (i : ℕ) : ValGE p 0 (coeff i (A 7)) :=
    Or.inr (by simpa [A, F, multinomialRat] using F_val_nat p i)
  have hM (i : ℕ) : ValGE p 0 (coeff i M) := by
    rw [show M = P (A 7) * A 7 from rfl, coeff_mul]
    apply ValGE.sum
    intro ⟨j,k⟩ hj
    have ha : ValGE p 0 (coeff j (P (A 7))) := by
      simp only [P, coeff_expand]
      split
      · exact hAm _
      · exact Or.inl rfl
    simpa using ha.mul (hAm k)
  have hqval : ∀ i, ValGE p 1 (coeff i ((P Q-p • Q)*M)) := by
    intro i
    rw [hMQ, coeff_C_mul, ← div_eq_inv_mul, valGE_div_iff (by norm_num), val_108]
    simpa [add_comm] using val_convolution (p := p) i
  have hh := ValGE_cancel_constOne hM hM0 hqval
  exact (mem_localRat_iff p _).mp (dworkExp Q hq hh n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131657.main) := by
  intro h
  obtain ⟨k, hk, hmax⟩ := h 7 (by decide)
  have hkq : (k : ℚ) = (36 : ℕ) := by
    norm_num [Xi] at hk ⊢
    exact hk
  have hk' : k = 36 := by exact_mod_cast hkq
  have hle : 108 ≤ k := hmax.2 ⟨by decide, integralSeven⟩
  omega
