import OMAStatements.S_oeis_a253900
import Mathlib

/-!
Factor pairs of 4n²−1 identify the sequence with half the divisor count.
The Chinese remainder theorem gives the density of every finite sieve,
and a uniform tail bound shows that the natural density exists.
Forbidding just the exponents 2, 4, 5, and 6 at odd primes up to 500
already forces this density below 703/1000.
-/

namespace A253900Divisors

open Finset OMA.S_oeis_a253900

private theorem from_x {n x y : ℕ} (hn : 1 ≤ n) (he : x^2+x+n^2=y*y) :
    let d := 2*y-(2*x+1)
    let e := 2*y+(2*x+1)
    d*e=4*n^2-1 ∧ d<e := by
  let d := 2*y-(2*x+1)
  let e := 2*y+(2*x+1)
  have hnSq := Nat.one_le_pow 2 n hn
  have hxy : x < y := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    nlinarith only [hh,he,hnSq,show 0≤x by omega]
  have hd : d+(2*x+1) = 2*y := Nat.sub_add_cancel (by omega)
  have he' : e = 2*y+(2*x+1) := rfl
  have hmul := congrArg (fun u => u*e) hd
  have hmul₁ := congrArg (fun u => (2*y)*u) he'
  have hmul₂ := congrArg (fun u => (2*x+1)*u) he'
  have h : d*e+1 = 4*n^2 := by nlinarith only [hmul,hmul₁,hmul₂,he]
  change d*e=4*n^2-1 ∧ d<e
  exact ⟨by omega,by omega⟩

private theorem from_pair {n d e : ℕ} (hn : 1 ≤ n)
    (hm : d*e=4*n^2-1) (hle : d<e) :
    let x := (e-d-2)/4
    let y := (e+d)/4
    x ≤ n^2 ∧ x^2+x+n^2=y*y ∧ 2*y= d+2*x+1 ∧ 2*y+2*x+1=e := by
  let x := (e-d-2)/4
  let y := (e+d)/4
  have hnSq := Nat.one_le_pow 2 n hn
  have hm' : d*e+1 = 4*n^2 := by omega
  have hodd : Odd (d*e) := Nat.odd_iff.mpr (by omega)
  obtain ⟨hd,he⟩ := Nat.odd_mul.mp hodd
  have hd' := Nat.odd_iff.mp hd
  have he' := Nat.odd_iff.mp he
  have hprod : d%4*(e%4)%4 = 3 := by
    rw [← Nat.mul_mod]
    omega
  have hor₁ : d%4=1 ∨ d%4=3 := by omega
  have hor₂ : e%4=1 ∨ e%4=3 := by omega
  have hsym : d%4+e%4=4 := by
    rcases hor₁ with h | h <;> rcases hor₂ with k |k <;> simp [h,k] at hprod ⊢
  have hx : 4*x+d+2=e := by dsimp [x]; omega
  have hy : 4*y=d+e := by dsimp [y]; omega
  have hdpos : 0 < d := by omega
  have heM : e ≤ d*e := Nat.le_mul_of_pos_left _ hdpos
  have hxN : x ≤ n^2 := by omega
  have h₁ : 2*y=d+2*x+1 := by omega
  have h₂ : 2*y+2*x+1=e := by omega
  have h₁' := congrArg (fun u => u*e) h₁
  have h₂' := congrArg (fun u => (2*y)*u) h₂
  have h₃' := congrArg (fun u => (2*x+1)*u) h₂
  have hsq : x^2+x+n^2=y*y := by nlinarith only [hm',h₁',h₂',h₃']
  exact ⟨hxN,hsq,h₁,h₂⟩

theorem identity (n : ℕ) (hn : 1 ≤ n) : (4*n^2-1).divisors.card = 2*a n := by
  classical
  let m := 4*n^2-1
  have hnSq := Nat.one_le_pow 2 n hn
  have hm : m ≠ 0 := by dsimp [m]; omega
  let P := m.divisorsAntidiagonal
  let Q := P.filter (fun x => x.1 < x.2)
  have hs : P.card = m.divisors.card := by
    rw [← Nat.image_fst_divisorsAntidiagonal]
    symm
    apply card_image_of_injOn
    intro x hx y hy he
    have h₁ := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have h₂ := (Nat.mem_divisorsAntidiagonal.mp hy).1
    have hx' : 0 < x.1 := Nat.pos_of_ne_zero fun hz => hm (by simpa [hz] using h₁.symm)
    have he₂ : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx' (h₁.trans (he.symm ▸ h₂.symm))
    exact Prod.ext he he₂
  have hdiag (p : ℕ × ℕ) (hp : p ∈ P) : p.1 ≠ p.2 := by
    intro hp'
    have hd := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [← hp'] at hd
    have hres : (p.1%4)*(p.1%4)%4=3 := by
      rw [← Nat.mul_mod, hd]
      dsimp [m]
      omega
    have hd' : ∀ t : Fin 4, t.val*t.val%4 ≠ 3 := by decide
    exact hd' ⟨_,Nat.mod_lt _ (by decide)⟩ hres
  have hpair : (P.filter (fun x => ¬ x.1 < x.2)).card = Q.card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      have ⟨hx,hy⟩ := mem_filter.mp hp
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by simpa [mul_comm] using hmul,hm⟩,
        lt_of_le_of_ne (by omega : p.2 ≤ p.1) (Ne.symm (hdiag p hx))⟩
    · intro p hp
      have ⟨hx,hy⟩ := mem_filter.mp hp
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by simpa [mul_comm] using hmul,hm⟩,
        not_lt_of_ge hy.le⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
  have htwice : P.card = 2*Q.card := by
    have h := card_filter_add_card_filter_not (s := P) (fun x => x.1<x.2)
    rw [hpair] at h
    change Q.card+Q.card = P.card at h
    omega
  have hq : Q.card = a n := by
    unfold a
    apply card_nbij'
      (fun (p : ℕ × ℕ) => (p.2-p.1-2)/4)
      (fun x => (2*(x^2+x+n^2).sqrt-(2*x+1),2*(x^2+x+n^2).sqrt+(2*x+1)))
    · intro p hp
      obtain ⟨hh,he⟩ := mem_filter.mp hp
      obtain ⟨hb,hsq,_,_⟩ := from_pair hn (Nat.mem_divisorsAntidiagonal.mp hh).1 he
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb), ⟨_,hsq⟩⟩
    · intro x hx
      obtain ⟨_,y,hy⟩ := mem_filter.mp hx
      obtain ⟨hmul,hlt⟩ := from_x hn hy
      simp only [hy,Nat.sqrt_eq]
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hmul,hm⟩,hlt⟩
    · intro p hp
      obtain ⟨hh,he⟩ := mem_filter.mp hp
      obtain ⟨_,hsq,h₁,h₂⟩ := from_pair hn (Nat.mem_divisorsAntidiagonal.mp hh).1 he
      simp only [hsq,Nat.sqrt_eq]
      exact Prod.ext (by omega) h₂
    · intro x hx
      obtain ⟨_,y,hy⟩ := mem_filter.mp hx
      have ⟨_,hlt⟩ := from_x hn hy
      have hxy : x < y := by
        by_contra! h
        have hh := Nat.mul_le_mul h h
        nlinarith only [hh,hy,hnSq,show 0≤x by omega]
      simp only [hy,Nat.sqrt_eq]
      omega
  rw [← hs,htwice,hq]

end A253900Divisors

open Filter Finset
open scoped Topology

open Filter Finset
open scoped Topology

namespace A253900Sieve

/-- A sequence that admits arbitrarily accurate eventual approximations by
convergent sequences itself converges. -/
theorem tendsto_of_approximants {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {c err : ℕ → ℝ}
    (hg : ∀ B, Tendsto (g B) atTop (𝓝 (c B)))
    (he : Tendsto err atTop (𝓝 0))
    (happrox : ∀ B, ∀ᶠ N in atTop, |f N - g B N| ≤ err B) :
    ∃ d : ℝ, Tendsto f atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨B,hB⟩ := ((tendsto_order.1 he).2 (ε/4) (by linarith)).exists
  have hcl : ∀ᶠ N in atTop, dist (g B N) (c B) < ε/4 :=
    (Metric.tendsto_nhds.1 (hg B)) (ε/4) (by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((happrox B).and hcl)
  refine ⟨M,fun m hm n hn => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := hM m hm
  obtain ⟨hn₁,hn₂⟩ := hM n hn
  have hmn := dist_triangle4 (f m) (g B m) (c B) (f n)
  have hnn := dist_triangle (c B) (g B n) (f n)
  simp only [Real.dist_eq] at hmn hnn hm₂ hn₂ ⊢
  rw [abs_sub_comm (c B) (g B n), abs_sub_comm (g B n) (f n)] at hnn
  linarith

/-- In a single residue class modulo a positive modulus, at most
`N / q + 1` integers occur from one through `N`. -/
theorem count_residue_le {N q r : ℕ} :
    ((Icc 1 N).filter (fun n => n % q = r)).card ≤ N/q+1 := by
  have h := Finset.card_le_card_of_injOn (fun n => n/q)
    (s := (Icc 1 N).filter (fun n => n % q = r)) (t := range (N/q+1))
  rw [card_range] at h
  apply h
  · intro n hn
    have hle := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  · intro m hm n hn hmn
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    have h₁ := Nat.mod_add_div m q
    have h₂ := Nat.mod_add_div n q
    change m/q = n/q at hmn
    rw [hm', hmn, ← hn'] at h₁

    exact h₁.symm.trans h₂


theorem periodic_count_mul {q : ℕ} (hq : 0 < q)
    (G : ℕ → Prop) [DecidablePred G] (hG : ∀ n, G n ↔ G (n % q)) (k : ℕ) :
    ((range (q*k)).filter G).card = ((range q).filter G).card*k := by
  calc
    _ = (((range q).filter G) ×ˢ range k).card := ?_
    _ = _ := by simp
  apply card_nbij' (fun n => (n%q,n/q)) (fun p => p.1+q*p.2)
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), (hG n).mp hn₂⟩,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hn₁))⟩
  · intro p hp
    obtain ⟨hr,hj⟩ := mem_product.mp hp
    obtain ⟨hrange,hrG⟩ := mem_filter.mp hr
    have hlt := mem_range.mp hrange
    have hlt' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, (hG _).mpr ?_⟩
    · calc
        p.1+q*p.2 < q+q*p.2 := Nat.add_lt_add_right hlt _
        _ = q*(p.2+1) := by ring
        _ ≤ q*k := Nat.mul_le_mul_left _ (by omega)
    · simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] using hrG
  · intro n _
    exact Nat.mod_add_div _ _
  · intro p hp
    obtain ⟨hr,_⟩ := mem_product.mp hp
    have hlt := mem_range.mp (mem_filter.mp hr).1
    apply Prod.ext
    · simp [Nat.mod_eq_of_lt hlt]
    · change (p.1+q*p.2)/q = p.2
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt, zero_add]


theorem periodic_density {q : ℕ} (hq : 0 < q)
    (G : ℕ → Prop) [DecidablePred G] (hG : ∀ n, G n ↔ G (n % q)) :
    Tendsto (fun N : ℕ => (((range N).filter G).card : ℝ)/N)
      atTop (𝓝 ((((range q).filter G).card : ℝ)/q)) := by
  let D := ((range q).filter G).card
  have hdiv : Tendsto (fun N : ℕ => ((N/q:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 (1/(q:ℝ))) := by
    have t := (tendsto_nat_floor_mul_div_atTop (a := 1/(q:ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine t.congr fun n => ?_
    change (⌊(1/(q:ℝ))*(n:ℝ)⌋₊:ℝ)/(n:ℝ) = _
    rw [show (1/(q:ℝ))*(n:ℝ) = (n:ℝ)/q by ring, Nat.floor_div_eq_div]
  have hLow := hdiv.const_mul (D:ℝ)
  have hHigh := (hdiv.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (D:ℝ)
  rw [mul_one_div] at hLow
  rw [add_zero,mul_one_div] at hHigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
  · apply Eventually.of_forall
    intro N
    have hcount : D*(N/q) ≤ ((range N).filter G).card := by
      rw [← periodic_count_mul hq G hG (N/q)]
      exact card_le_card (filter_subset_filter _ (range_subset_range.mpr (Nat.mul_div_le _ _)))
    rw [← mul_div_assoc]
    gcongr
    exact_mod_cast hcount
  · apply Eventually.of_forall
    intro N
    have hcount : ((range N).filter G).card ≤ D*(N/q+1) := by
      rw [← periodic_count_mul hq G hG (N/q+1)]
      exact card_le_card (filter_subset_filter _
        (range_subset_range.mpr (Nat.lt_mul_div_succ _ hq).le))
    rw [← add_div,← mul_div_assoc]
    gcongr
    exact_mod_cast hcount


/-- An odd modulus can divide an affine form with leading coefficient two
in at most one residue class. -/
theorem count_linear_le {N q : ℕ} (hq : Odd q) (c : ℤ) :
    ((Icc 1 N).filter (fun n : ℕ => (q:ℤ) ∣ 2*(n:ℤ)+c)).card ≤ N/q+1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => (q:ℤ) ∣ 2*(n:ℤ)+c)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simp [h]
  have hcop : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod q) = 2 := by simp [u]
  refine (card_le_card ?_).trans (count_residue_le (N := N) (q := q) (r := r%q))
  intro n hn
  obtain ⟨hN,hd⟩ := mem_filter.mp hn
  have hdz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  have hrz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (mem_filter.mp hr).2
  push_cast at hdz hrz
  have he : (u : ZMod q)*(n:ZMod q) = (u:ZMod q)*(r:ZMod q) := by
    rw [hu]
    exact add_right_cancel (hdz.trans hrz.symm)
  have heq := (Units.mul_right_inj u).mp he
  exact mem_filter.mpr ⟨hN,(ZMod.natCast_eq_natCast_iff _ _ _).mp heq⟩


/-- Union bound for congruence conditions on two parallel affine forms. -/
theorem count_union_bound {N : ℕ} (Q : Finset ℕ) (m : ℕ → ℕ)
    (hodd : ∀ p ∈ Q, Odd (m p)) :
    ((Icc 1 N).filter (fun n : ℕ => ∃ p ∈ Q,
      ((m p:ℕ):ℤ) ∣ (2*(n:ℤ)+1) ∨ ((m p:ℕ):ℤ) ∣ (2*(n:ℤ)-1))).card ≤
    ∑ p ∈ Q, (2*(N/m p+1)) := by
  classical
  let S (p : ℕ) := ((Icc 1 N).filter (fun n : ℕ => (m p:ℤ) ∣ 2*(n:ℤ)+1)) ∪
    ((Icc 1 N).filter (fun n : ℕ => (m p:ℤ) ∣ 2*(n:ℤ)+(-1)))
  have hS : ((Icc 1 N).filter (fun n : ℕ => ∃ p ∈ Q,
      (m p:ℤ) ∣ 2*(n:ℤ)+1 ∨ (m p:ℤ) ∣ 2*(n:ℤ)-1)) = Q.biUnion S := by
    ext n
    simp only [S, mem_filter, mem_biUnion, mem_union, sub_eq_add_neg]
    aesop
  rw [hS]
  calc
    _ ≤ ∑ p ∈ Q, (S p).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have h₁ := count_linear_le (N := N) (hodd p hp) 1
      have h₂ := count_linear_le (N := N) (hodd p hp) (-1)
      have hh := card_union_le
        ((Icc 1 N).filter (fun n : ℕ => (m p:ℤ) ∣ 2*(n:ℤ)+1))
        ((Icc 1 N).filter (fun n : ℕ => (m p:ℤ) ∣ 2*(n:ℤ)+(-1)))
      change (S p).card ≤ _
      dsimp [S]
      omega


theorem periodic_density_Icc {q : ℕ} (hq : 0 < q)
    (G : ℕ → Prop) [DecidablePred G] (hG : ∀ n, G n ↔ G (n % q)) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter G).card : ℝ)/N)
      atTop (𝓝 ((((Icc 1 q).filter G).card : ℝ)/q)) := by
  let H (n : ℕ) := G (n+1)
  let : DecidablePred H := fun n => inferInstanceAs (Decidable (G (n+1)))
  have hH (n : ℕ) : H n ↔ H (n % q) := by
    dsimp [H]
    rw [hG (n+1),hG (n%q+1), ← Nat.mod_add_mod]
  have eq (n : ℕ) : ((range n).filter H).card = ((Icc 1 n).filter G).card := by
    apply card_nbij' (fun j => j+1) (fun j => j-1)
    · intro j hj
      have ⟨hh,hj'⟩ := mem_filter.mp hj
      have he := mem_range.mp hh
      change j+1 ∈ (Icc 1 n).filter G
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hj'⟩
    · intro j hj
      have ⟨hh,hj'⟩ := mem_filter.mp hj
      have ⟨hlo,hhi⟩ := mem_Icc.mp hh
      change j-1 ∈ (range n).filter H
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      change G (j-1+1)
      simpa [Nat.sub_add_cancel hlo] using hj'
    · intro j _
      exact Nat.add_sub_cancel j 1
    · intro j hj
      exact Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hj).1).1
  rw [← eq q]
  refine (periodic_density hq H hH).congr fun n => ?_
  rw [eq n]

theorem real_union_bound {N : ℕ} (Q : Finset ℕ) (m : ℕ → ℕ)
    (hodd : ∀ p ∈ Q, Odd (m p)) :
    (((Icc 1 N).filter (fun n : ℕ => ∃ p ∈ Q,
      (m p:ℤ) ∣ (2*(n:ℤ)+1) ∨ (m p:ℤ) ∣ (2*(n:ℤ)-1))).card : ℝ) ≤
    2 * ((N:ℝ) * ∑ p ∈ Q, 1/(m p:ℝ) + Q.card) := by
  classical
  calc
    _ ≤ ((∑ p ∈ Q, (2*(N/m p+1)) : ℕ) : ℝ) := by
      exact_mod_cast count_union_bound (N := N) Q m hodd
    _ ≤ ∑ p ∈ Q, (2 * ((N:ℝ)/(m p:ℝ)+1)) := by
      push_cast
      gcongr
      exact Nat.cast_div_le
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, mul_sum]
      simp [div_eq_mul_inv]


/-- A finite tail of reciprocal squares is bounded uniformly in its last index. -/
theorem reciprocal_square_tail {B R : ℕ} (hB : 0 < B) :
    ∑ p ∈ Ioc B R, 1/(p:ℝ)^2 ≤ 1/(B:ℝ) := by
  classical
  by_cases hBR : B ≤ R
  · suffices h : ∑ p ∈ Ioc B R, 1/(p:ℝ)^2 ≤ 1/(B:ℝ)-1/(R:ℝ) by
      exact h.trans (sub_le_self _ (by positivity))
    induction R, hBR using Nat.le_induction with
    | base => simp
    | succ R hBR ih =>
      have hle : B < R+1 := by omega
      have he : Ioc B (R+1) = insert (R+1) (Ioc B R) := by
        ext x
        simp only [mem_Ioc,mem_insert]
        omega
      rw [he,sum_insert (by simp)]
      have hp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
      have hineq : 1/((R+1:ℕ):ℝ)^2 ≤ 1/(R:ℝ)-1/((R+1:ℕ):ℝ) := by
        push_cast
        have he : (1/(R:ℝ) - 1/((R:ℝ)+1)) = 1/((R:ℝ)*((R:ℝ)+1)) := by
          field_simp
          ring
        rw [he]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith only [hineq,ih]
  · rw [Ioc_eq_empty (by omega)]
    simp

private theorem sqrt_ratio_zero :
    Tendsto (fun N : ℕ => (Nat.sqrt (2*N+1) : ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ => Real.sqrt (N:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht := hs.const_div_atTop (Real.sqrt 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnl : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hu : (Nat.sqrt (2*n+1):ℝ) ≤ Real.sqrt (2*(n:ℝ)+1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast Nat.sqrt_le' (2*n+1)
    have hv : Real.sqrt (2*(n:ℝ)+1) ≤ Real.sqrt 3 * Real.sqrt (n:ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    apply (div_le_div_of_nonneg_right (hu.trans hv) hnp.le).trans_eq
    field_simp [ne_of_gt (Real.sqrt_pos.2 hnp),hnp.ne']
    exact Real.sq_sqrt hnp.le


/-- An exact odd-prime valuation on either adjacent odd number. -/
def Occurs (p e n : ℕ) : Prop :=
  ((p:ℤ)^e ∣ 2*(n:ℤ)+1) ∧ ¬ ((p:ℤ)^(e+1) ∣ 2*(n:ℤ)+1) ∨
  ((p:ℤ)^e ∣ 2*(n:ℤ)-1) ∧ ¬ ((p:ℤ)^(e+1) ∣ 2*(n:ℤ)-1)

/-- The density condition with a finite cutoff on primes and exponents. -/
def Truncated (Bad : ℕ → ℕ → Prop) (B n : ℕ) : Prop :=
  ∀ p ≤ B, ∀ e < B, p.Prime → Odd p → Bad p e → ¬ Occurs p e n

private theorem affine_mod (q M n : ℕ) (h : q ∣ M) (c : ℤ) :
    (q:ℤ) ∣ 2*(n:ℤ)+c ↔ (q:ℤ) ∣ 2*((n%M:ℕ):ℤ)+c := by
  have hcast : (((n%M:ℕ):ZMod q)) = (n:ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd _ h
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast,hcast]

private theorem occurs_mod (p e n M : ℕ) (h : p^(e+1) ∣ M) :
    Occurs p e n ↔ Occurs p e (n%M) := by
  have hv := affine_mod _ _ n ((Nat.pow_dvd_pow p (Nat.le_succ e)).trans h)
  have hv' := affine_mod _ _ n h
  push_cast at hv hv'
  simp only [Occurs,sub_eq_add_neg,Int.natCast_mod,hv 1,hv (-1),hv' 1,hv' (-1)]

theorem truncated_mod (Bad : ℕ → ℕ → Prop) (B M n : ℕ)
    (hM : ∀ p ≤ B, p.Prime → Odd p → p^B ∣ M) :
    Truncated Bad B n ↔ Truncated Bad B (n%M) := by
  have hlocal (p e : ℕ) (hp : p ≤ B) (he : e < B) (hP : p.Prime) (ho : Odd p) :
      Occurs p e n ↔ Occurs p e (n%M) :=
    occurs_mod p e n M ((Nat.pow_dvd_pow p he).trans (hM p hp hP ho))
  exact ⟨fun h p hp e he hP ho hbad hOcc => h p hp e he hP ho hbad
    ((hlocal p e hp he hP ho).mpr hOcc),
    fun h p hp e he hP ho hbad hOcc => h p hp e he hP ho hbad ((hlocal p e hp he hP ho).mp hOcc)⟩

theorem truncated_periodic (Bad : ℕ → ℕ → Prop) (B n : ℕ) :
    Truncated Bad B n ↔ Truncated Bad B (n % (B.factorial^B)) :=
  truncated_mod Bad B _ n
    (fun _ hp hP _ => pow_dvd_pow_of_dvd (Nat.dvd_factorial hP.pos hp) _)


def Allowed (Bad : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p e, p.Prime → Odd p → Bad p e → ¬ Occurs p e n

private theorem occurs_div {p e k n : ℕ} (he : k ≤ e) (h : Occurs p e n) :
    (p:ℤ)^k ∣ 2*(n:ℤ)+1 ∨ (p:ℤ)^k ∣ 2*(n:ℤ)-1 := by
  have hd : (p:ℤ)^k ∣ (p:ℤ)^e := pow_dvd_pow _ he
  rcases h with h | h
  · exact Or.inl (hd.trans h.1)
  · exact Or.inr (hd.trans h.1)

private theorem occurs_small_prime {p e n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    (he : 2 ≤ e) (h : Occurs p e n) : p ≤ Nat.sqrt (2*N+1) := by
  have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℤ) ≤ N := by exact_mod_cast hN
  apply Nat.le_sqrt.mpr
  have hd : (p:ℤ)^2 ≤ 2*(N:ℤ)+1 := by
    rcases occurs_div he h with hd | hd
    · have hh := Int.le_of_dvd (by omega : 0 < 2*(n:ℤ)+1) hd
      omega
    · have hh := Int.le_of_dvd (by omega : 0 < 2*(n:ℤ)-1) hd
      omega
  rw [← pow_two]
  exact_mod_cast hd

private theorem sq_le_three_pow {B : ℕ} (hB : 2 ≤ B) : B^2 ≤ 3^B := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B hB ih =>
    rw [pow_succ 3 B]
    have hb := Nat.mul_le_mul_right B hB
    nlinarith only [ih,hb,hB]

/-- Prime and exponent truncation changes the density by at most four over the
cutoff, plus the finite-endpoint counting error. -/
theorem cutoff_error (Bad : ℕ → ℕ → Prop) (hbad : ∀ p e, Bad p e → 2 ≤ e)
    (B N : ℕ) (hB : 2 ≤ B) :
    letI : DecidablePred (Allowed Bad) := Classical.decPred _
    letI : DecidablePred (Truncated Bad B) := Classical.decPred _
    (((Icc 1 N).filter (Truncated Bad B)).card : ℝ) -
      (((Icc 1 N).filter (Allowed Bad)).card : ℝ) ≤
    4 * (N:ℝ)/B + 2*((Nat.sqrt (2*N+1):ℝ)+B) := by
  classical
  let S := (Icc 1 N).filter (Truncated Bad B)
  let G := (Icc 1 N).filter (Allowed Bad)
  let X := S.filter (fun n => ¬ Allowed Bad n)
  have hG : G = S.filter (Allowed Bad) := by
    ext n
    simp only [G,S,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,fun p _ e _ hp ho hb => h.2 p e hp ho hb⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have hX : X.card + G.card = S.card := by
    rw [hG,add_comm]
    exact card_filter_add_card_filter_not (Allowed Bad)
  let Q := (Ioc B (Nat.sqrt (2*N+1))).filter Odd
  let R := (Icc 3 B).filter Odd
  let X₁ := (Icc 1 N).filter (fun n : ℕ => ∃ p ∈ Q,
    ((p^2:ℕ):ℤ) ∣ (2*(n:ℤ)+1) ∨ ((p^2:ℕ):ℤ) ∣ (2*(n:ℤ)-1))
  let X₂ := (Icc 1 N).filter (fun n : ℕ => ∃ p ∈ R,
    ((p^B:ℕ):ℤ) ∣ (2*(n:ℤ)+1) ∨ ((p^B:ℕ):ℤ) ∣ (2*(n:ℤ)-1))
  have hcover : X ⊆ X₁ ∪ X₂ := by
    intro n hn
    obtain ⟨hnG,hnot⟩ := mem_filter.mp hn
    obtain ⟨hN,hT⟩ := mem_filter.mp hnG
    have ⟨hn₁,hnN⟩ := mem_Icc.mp hN
    change ¬ Allowed Bad n at hnot
    unfold Allowed at hnot
    push Not at hnot
    obtain ⟨p,e,hp,ho,hb,hOcc⟩ := hnot
    have he := hbad p e hb
    by_cases hpB : p ≤ B
    · have heB : B ≤ e := le_of_not_gt fun hlt => hT p hpB e hlt hp ho hb hOcc
      have hp3 : 3 ≤ p := by
        have h₂ := hp.two_le
        have h_odd := Nat.odd_iff.mp ho
        omega
      have hd := occurs_div heB hOcc
      push_cast
      apply mem_union.mpr
      exact Or.inr (mem_filter.mpr ⟨hN,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3,hpB⟩,ho⟩,
        by simpa only [Nat.cast_pow] using hd⟩)
    · have hpS := occurs_small_prime hn₁ hnN he hOcc
      apply mem_union.mpr
      exact Or.inl (mem_filter.mpr ⟨hN,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hpS⟩,ho⟩,
        by simpa only [Nat.cast_pow] using occurs_div he hOcc⟩)
  have hcount : (X.card : ℝ) ≤ (X₁.card:ℝ)+X₂.card := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  have hcQ : Q.card ≤ Nat.sqrt (2*N+1) := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    simp
  have hcR : R.card ≤ B := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    simp
  have hsumQ : ∑ p ∈ Q, 1/((p^2:ℕ):ℝ) ≤ 1/(B:ℝ) := by
    push_cast
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by positivity)).trans
      (reciprocal_square_tail (show 0 < B by omega))
  have hsumR : ∑ p ∈ R, 1/((p^B:ℕ):ℝ) ≤ 1/(B:ℝ) := by
    have hBP : 0 < (B:ℝ) := by exact_mod_cast (show 0<B by omega)
    calc
      _ ≤ ∑ p ∈ R, 1/((3:ℝ)^B) := by
        apply sum_le_sum
        intro p hp
        rw [Nat.cast_pow]
        have hp' : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hp' _)
      _ ≤ (B:ℝ)*(1/(3:ℝ)^B) := by
        simp only [sum_const,nsmul_eq_mul]
        gcongr
      _ ≤ 1/(B:ℝ) := by
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by positivity) hBP).mpr
        have hh : (B:ℝ)^2 ≤ (3:ℝ)^B := by exact_mod_cast sq_le_three_pow hB
        nlinarith
  have hX₁ := real_union_bound (N := N) Q (fun p => p^2) (fun p hp => (mem_filter.mp hp).2.pow)
  have hX₂ := real_union_bound (N := N) R (fun p => p^B) (fun p hp => (mem_filter.mp hp).2.pow)
  have hQ' := mul_le_mul_of_nonneg_left hsumQ (show 0≤(N:ℝ) by positivity)
  have hR' := mul_le_mul_of_nonneg_left hsumR (show 0≤(N:ℝ) by positivity)
  have hQcard : (Q.card:ℝ) ≤ Nat.sqrt (2*N+1) := by exact_mod_cast hcQ
  have hRcard : (R.card:ℝ) ≤ B := by exact_mod_cast hcR
  have hX' : (X.card:ℝ)+(G.card:ℝ)=S.card := by exact_mod_cast hX
  change (S.card:ℝ)-(G.card:ℝ) ≤ _
  change (X₁.card:ℝ) ≤ _ at hX₁
  change (X₂.card:ℝ) ≤ _ at hX₂
  simp only [div_eq_mul_inv,one_mul] at hQ' hR' ⊢
  ring_nf at hQ' hR' hQcard hX₁ hX₂ ⊢
  linarith only [hcount,hQ',hR',hQcard,hRcard,hX',hX₁,hX₂]


/-- Excluding any prescribed collection of exact valuations at odd primes
defines a set of natural density, so long as all excluded exponents are at
least two. The valuations apply to either affine form `2n-1` and `2n+1`. -/
theorem density_of_valuation_conditions (Bad : ℕ → ℕ → Prop)
    (hbad : ∀ p e, Bad p e → 2 ≤ e) :
    letI : DecidablePred (Allowed Bad) := Classical.decPred _
    ∃ d : ℝ, Tendsto (fun N : ℕ => (((Icc 1 N).filter (Allowed Bad)).card:ℝ)/N)
      atTop (𝓝 d) := by
  classical
  let F (N : ℕ) := (((Icc 1 N).filter (Allowed Bad)).card:ℝ)/N
  let G (B N : ℕ) := (((Icc 1 N).filter (Truncated Bad (B+2))).card:ℝ)/N
  let E (B : ℕ) := 5/((B+2:ℕ):ℝ)
  have hG (B : ℕ) : ∃ d : ℝ, Tendsto (G B) atTop (𝓝 d) := by
    exact ⟨_, periodic_density_Icc (q := (B+2).factorial^(B+2))
      (pow_pos (Nat.factorial_pos _) _) _ (truncated_periodic Bad (B+2))⟩
  choose c hc using hG
  have hE : Tendsto E atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (5:ℝ)).comp (tendsto_add_atTop_nat 2)
  apply tendsto_of_approximants (f := F) (g := G) (c := c) (err := E) hc hE
  intro B
  let b := B+2
  have hb : (0:ℝ) < b := by dsimp [b]; positivity
  have hlim : Tendsto (fun N : ℕ => 2*((Nat.sqrt (2*N+1):ℝ)/(N:ℝ)+(b:ℝ)/(N:ℝ)))
      atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using
      (sqrt_ratio_zero.add (tendsto_const_div_atTop_nhds_zero_nat (b:ℝ))).const_mul (2:ℝ)
  filter_upwards [(tendsto_order.1 hlim).2 (1/(b:ℝ)) (by positivity),
    eventually_gt_atTop (0:ℕ)] with N hN hpos
  have hNp : (0:ℝ) < N := by positivity
  have hcut := cutoff_error Bad hbad b N (by dsimp [b]; omega)
  have hsubset : ((Icc 1 N).filter (Allowed Bad)).card ≤
      ((Icc 1 N).filter (Truncated Bad b)).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hin,h⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hin,fun p _ e _ => h p e⟩
  have hle : F N ≤ G B N := div_le_div_of_nonneg_right (by exact_mod_cast hsubset) hNp.le
  rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
  change (((Icc 1 N).filter (Truncated Bad b)).card:ℝ)/N -
    (((Icc 1 N).filter (Allowed Bad)).card:ℝ)/N ≤ 5/(b:ℝ)
  calc
    _ ≤ (4*(N:ℝ)/b+2*((Nat.sqrt (2*N+1):ℝ)+b))/(N:ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hcut hNp.le
    _ = 4/(b:ℝ) + 2*((Nat.sqrt (2*N+1):ℝ)/(N:ℝ)+(b:ℝ)/(N:ℝ)) := by
      field_simp
    _ ≤ _ := by
      rw [show (5:ℝ) / (b:ℝ) = 4/(b:ℝ)+1/(b:ℝ) by ring]
      exact add_le_add (le_refl _) hN.le


private theorem exact_affine_valuation {n p e : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (he : 0 < e) :
    Occurs p e n ↔ (4*n^2-1).factorization p = e := by
  let A := 2*n-1
  let B := 2*n+1
  have hA : A ≠ 0 := by dsimp [A]; omega
  have hB : B ≠ 0 := by dsimp [B]; omega
  have hAb : A.Coprime B := by
    have h : B = 2 + A := by dsimp [A,B]; omega
    rw [h,Nat.coprime_add_self_right,Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (by dsimp [A]; omega)
  have hMul : 4*n^2-1 = A*B := by
    have hA' : A+1 = 2*n := by dsimp [A]; omega
    have hB' : B = 2*n+1 := rfl
    have ha' := congrArg (fun k => k*B) hA'
    have hb' := congrArg (fun k => 2*n*k) hB'
    have he' : A*B+1=4*n^2 := by nlinarith only [hA',hB',ha',hb']
    omega
  have hcastA : (A:ℤ) = 2*(n:ℤ)-1 := by
    dsimp [A]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hcastB : (B:ℤ) = 2*(n:ℤ)+1 := by simp [B]
  have hf₁ (m : ℕ) (hm : m ≠ 0) :
      ((p:ℤ)^e ∣ (m:ℤ)) ∧ ¬ ((p:ℤ)^(e+1) ∣ (m:ℤ)) ↔ m.factorization p = e := by
    have aux (j : ℕ) : ((p:ℤ)^j ∣ (m:ℤ)) ↔ j ≤ m.factorization p := by
      exact_mod_cast hp.pow_dvd_iff_le_factorization (k := j) hm
    rw [aux,aux]
    omega
  rw [hMul, Nat.factorization_mul hA hB, Finsupp.add_apply]
  unfold Occurs
  rw [← hcastA,← hcastB,hf₁ B hB,hf₁ A hA]
  have hzero : A.factorization p = 0 ∨ B.factorization p = 0 := by
    by_cases h : p ∣ A
    · refine Or.inr (Nat.factorization_eq_zero_of_not_dvd fun h' => ?_)
      have hg := Nat.dvd_gcd h h'
      rw [hAb.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)
  rcases hzero with h | h <;> simp [h,he.ne]

private theorem allowed_half_divisors (a : ℕ → ℕ)
    (hcard : ∀ n, 1 ≤ n → (4*n^2-1).divisors.card = 2*a n) :
    ∀ n, 1 ≤ n →
      (Allowed (fun _ e => ¬ ∃ j : ℕ, e+1 = 2^j) n ↔ ∃ j < a n + 1, a n = 2^j) := by
  classical
  let Bad (_ e : ℕ) := ¬ ∃ j : ℕ, e+1 = 2^j
  have hb (p e : ℕ) (h : Bad p e) : 2 ≤ e := by
    by_contra! hl
    apply h
    interval_cases e
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  intro n hn₀
  let m := 4*n^2-1
  have hm : m ≠ 0 := by
    have := Nat.one_le_pow 2 n hn₀
    dsimp [m]
    omega
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have := Nat.one_le_pow 2 n hn₀
    dsimp [m]
    omega)
  have hcard' : m.divisors.card = 2*a n := hcard n hn₀
  constructor
  · intro h
    have hpow (p : ℕ) (hp : p ∈ m.primeFactors) : ∃ j : ℕ, m.factorization p+1=2^j := by
      have hP := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd p := by
        rcases hP.eq_two_or_odd' with he | ho
        · exact False.elim (hm_odd.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))
        · exact ho
      by_contra ht
      have hbad : Bad p (m.factorization p) := ht
      exact (h p _ hP hodd hbad)
        ((exact_affine_valuation hn₀ hP (by have := hb p _ hbad; omega)).mpr rfl)
    choose j hj using fun p : m.primeFactors => hpow p p.property
    have hp : m.divisors.card = 2^(∑ p : m.primeFactors, j p) := by
      rw [Nat.card_divisors hm, ← Finset.prod_coe_sort]
      simp_rw [hj]
      exact Finset.prod_pow_eq_pow_sum _ _ _
    have hdvd : a n ∣ m.divisors.card := by rw [hcard']; exact dvd_mul_left _ _
    rw [hp] at hdvd
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨i, by have := Nat.lt_two_pow_self (n := i); omega,hi⟩
  · rintro ⟨j,_,hj⟩ p e hP ho hbad hOcc
    have he := (exact_affine_valuation hn₀ hP (by have := hb p e hbad; omega)).mp hOcc
    have he' : m.factorization p = e := he
    have hpos : 1 ≤ m.factorization p := by rw [he']; exact (by have := hb p e hbad; omega)
    have hpp : p ∈ m.primeFactors := hP.mem_primeFactors
      (by simpa using (hP.pow_dvd_iff_le_factorization hm).mpr hpos) hm
    have hD : (m.factorization p+1) ∣ m.divisors.card := by
      rw [Nat.card_divisors hm]
      exact Finset.dvd_prod_of_mem (fun q => m.factorization q+1) hpp
    rw [hcard',hj, ← pow_succ'] at hD
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hD
    exact hbad ⟨u,by simpa [he'] using hu⟩


private theorem density_of_half_divisors (a : ℕ → ℕ)
    (hcard : ∀ n, 1 ≤ n → (4*n^2-1).divisors.card = 2*a n) :
    ∃ d : ℝ, Tendsto (fun N : ℕ =>
      ((((Icc 1 N).filter (fun n => ∃ j < a n + 1, a n = 2^j)).card:ℝ)/N))
      atTop (𝓝 d) := by
  classical
  let Bad (_ e : ℕ) := ¬ ∃ j : ℕ, e+1 = 2^j
  have hb (p e : ℕ) (h : Bad p e) : 2 ≤ e := by
    by_contra! hl
    apply h
    interval_cases e
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨d,hd⟩ := density_of_valuation_conditions Bad hb
  refine ⟨d,hd.congr fun N => ?_⟩
  have hfilter : (Icc 1 N).filter (Allowed Bad) =
      (Icc 1 N).filter (fun n => ∃ j < a n + 1, a n = 2^j) :=
    Finset.filter_congr fun n hn => allowed_half_divisors a hcard n (mem_Icc.mp hn).1
  rw [hfilter]

/-- The period density at cutoff `B` approximates the limiting density from
above, with a deterministic error at most `4/B`. -/
theorem finite_approximation_bounds
    (Bad : ℕ → ℕ → Prop) (hbad : ∀ p e, Bad p e → 2 ≤ e)
    (B M : ℕ) (hB : 2 ≤ B) (hM : 0 < M)
    (hper : ∀ n, Truncated Bad B n ↔ Truncated Bad B (n%M)) {d : ℝ} :
    letI : DecidablePred (Allowed Bad) := Classical.decPred _
    letI : DecidablePred (Truncated Bad B) := Classical.decPred _
    let L := (((Icc 1 M).filter (Truncated Bad B)).card:ℝ)/M
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (Allowed Bad)).card:ℝ)/N) atTop (𝓝 d) →
      d ≤ L ∧ L ≤ d+4/(B:ℝ) := by
  classical
  intro L hd
  let F (N : ℕ) := (((Icc 1 N).filter (Allowed Bad)).card:ℝ)/N
  let G (N : ℕ) := (((Icc 1 N).filter (Truncated Bad B)).card:ℝ)/N
  have hG : Tendsto G atTop (𝓝 L) :=
    periodic_density_Icc hM _ hper
  have hsub (N : ℕ) : ((Icc 1 N).filter (Allowed Bad)).card ≤
      ((Icc 1 N).filter (Truncated Bad B)).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hin,h⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hin,fun p _ e _ => h p e⟩
  constructor
  · apply le_of_tendsto_of_tendsto hd hG
    exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (by exact_mod_cast hsub N) (by positivity)
  · have hlim : Tendsto (fun N : ℕ => 2*((Nat.sqrt (2*N+1):ℝ)/(N:ℝ)+(B:ℝ)/(N:ℝ)))
        atTop (𝓝 0) := by
      simpa only [add_zero,mul_zero] using
        (sqrt_ratio_zero.add (tendsto_const_div_atTop_nhds_zero_nat (B:ℝ))).const_mul (2:ℝ)
    have hlim' := (show Tendsto (fun _ : ℕ => (4:ℝ)/(B:ℝ)) atTop
      (𝓝 (4/(B:ℝ))) from tendsto_const_nhds).add hlim
    rw [add_zero] at hlim'
    have hD := hG.sub hd
    have hh : L-d ≤ 4/(B:ℝ) := by
      apply le_of_tendsto_of_tendsto hD hlim'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      change G N - F N ≤ _
      have hNp : (0:ℝ) < N := by positivity
      have hc := cutoff_error Bad hbad B N hB
      calc
        _ ≤ (4*(N:ℝ)/B+2*((Nat.sqrt (2*N+1):ℝ)+B))/(N:ℝ) := by
          dsimp [G,F]
          rw [← sub_div]
          exact div_le_div_of_nonneg_right hc hNp.le
        _ = _ := by
          have hBp : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
          field_simp
    linarith


section CRT
variable {ι : Type*} [Fintype ι]

private def residueEquiv (q : ℕ) [NeZero q] (G : ℕ → Prop) [DecidablePred G] :
    ↥((range q).filter G) ≃ {r : ZMod q // G r.val} where
  toFun n := ⟨((n:ℕ):ZMod q), by
    have h := mem_filter.mp n.property
    rw [ZMod.val_natCast_of_lt (mem_range.mp h.1)]
    exact h.2⟩
  invFun r := ⟨r.val.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt r.val),r.property⟩⟩
  left_inv n := Subtype.ext (ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp n.property).1))
  right_inv r := Subtype.ext (ZMod.natCast_zmod_val r.val)

open scoped Function in
/-- Count Boolean combinations of residue conditions by the Chinese remainder theorem. -/
theorem independent_residue_count
    (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hc : Pairwise (Nat.Coprime on q))
    (G : ι → ℕ → Prop) [∀ i, DecidablePred (G i)]
    (hG : ∀ i n, G i n ↔ G i (n % q i)) :
    letI : DecidablePred (fun n => ∀ i, G i n) := Classical.decPred _
    ((range (∏ i,q i)).filter (fun n => ∀ i, G i n)).card =
      ∏ i, ((range (q i)).filter (G i)).card := by
  letI : DecidableEq ι := Classical.decEq _
  letI : DecidablePred (fun n => ∀ i, G i n) := Classical.decPred _
  let Q := ∏ i, q i
  let : NeZero Q := ⟨(Finset.prod_pos (fun i _ => hq i)).ne'⟩
  let (i : ι) : NeZero (q i) := ⟨(hq i).ne'⟩
  let E := ZMod.prodEquivPi q hc
  have he (r : ZMod Q) : (∀ i, G i r.val) ↔ ∀ i, G i ((E r i).val) := by
    apply forall_congr'
    intro i
    have hv : (E r i).val = r.val % q i := by
      dsimp [E]
      rw [ZMod.prodEquivPi_apply, ← ZMod.natCast_zmod_val r, map_natCast,
        ZMod.val_natCast,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem q (mem_univ i))]
    rw [hv]
    exact hG i r.val
  let e := (residueEquiv Q (fun n => ∀ i, G i n)).trans
    ((Equiv.subtypeEquiv E.toEquiv he).trans
      (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun i => (residueEquiv (q i) (G i)).symm)))
  simpa only [Q,Fintype.card_coe,Fintype.card_pi] using Fintype.card_congr e

end CRT


private theorem period_count_eq_range {q : ℕ} (hq : 0 < q)
    (G : ℕ → Prop) [DecidablePred G] (hG : ∀ n, G n ↔ G (n % q)) :
    ((Icc 1 q).filter G).card = ((range q).filter G).card := by
  have hzero : G q ↔ G 0 := by simpa using hG q
  apply card_nbij' (fun n => if n=q then 0 else n) (fun n => if n=0 then q else n)
  · intro n hn
    obtain ⟨hin,hP⟩ := mem_filter.mp hn
    have ⟨hlo,hhi⟩ := mem_Icc.mp hin
    by_cases he : n=q
    · subst n
      exact mem_filter.mpr ⟨mem_range.mpr (by simp [hq]),by simpa using hzero.mp hP⟩
    · simp [he,mem_filter,mem_range,lt_of_le_of_ne hhi he,hP]
  · intro n hn
    obtain ⟨hin,hP⟩ := mem_filter.mp hn
    have hlt := mem_range.mp hin
    by_cases he : n=0
    · subst n
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,le_rfl⟩,by simpa using hzero.mpr hP⟩
    · simp [he,mem_filter,mem_Icc,Nat.one_le_iff_ne_zero, hlt.le,hP]
  · intro n hn
    have hlo := (mem_Icc.mp (mem_filter.mp hn).1).1
    by_cases he : n=q <;> simp [he,show n≠0 by omega]
  · intro n hn
    have hlt := mem_range.mp (mem_filter.mp hn).1
    by_cases he : n=0 <;> simp [he,hlt.ne]

end A253900Sieve

namespace A253900Sieve

private theorem count_linear_period {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ((range q).filter (fun n : ℕ => (q:ℤ) ∣ 2*(n:ℤ)+c)).card = 1 := by
  classical
  obtain ⟨a,ha⟩ := hq
  let r := if c = 1 then a else a+1
  have hr : r < q := by
    dsimp [r]
    split <;> omega
  have hrs : 2*(r:ℤ)+c = q := by
    rcases hc with rfl | rfl <;> simp [r] <;> omega
  have hcop : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show Odd q from ⟨a,ha⟩).not_two_dvd_nat
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod q) = 2 := by simp [u]
  have hd (n : ℕ) (hn : n < q) :
      (q:ℤ) ∣ 2*(n:ℤ)+c ↔ n = r := by
    refine ⟨fun h => ?_, fun h => by subst n; rw [hrs]⟩
    have hdz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    have hrz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (show
      (q:ℤ) ∣ 2*(r:ℤ)+c by rw [hrs])
    push_cast at hdz hrz
    have he : (u : ZMod q)*(n:ZMod q) = (u:ZMod q)*(r:ZMod q) := by
      rw [hu]
      exact add_right_cancel (hdz.trans hrz.symm)
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mp ((Units.mul_right_inj u).mp he)
    simpa [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hr] using (show n % q = r % q from hz)
  have hsingle : (range q).filter (fun n : ℕ => (q:ℤ) ∣ 2*(n:ℤ)+c) = {r} := by
    ext n
    simp only [mem_filter,mem_range,mem_singleton]
    exact ⟨fun h => (hd n h.1).mp h.2, fun h => ⟨h.symm ▸ hr,(hd n (h.symm ▸ hr)).mpr h⟩⟩
  simp [hsingle]

private theorem count_linear_powers {p k : ℕ} (hp : Odd p) (hp3 : 3 ≤ p)
    (hk0 : 0 < k) (hk : k ≤ 7) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ((range (p^7)).filter (fun n : ℕ => (p:ℤ)^k ∣ 2*(n:ℤ)+c)).card = p^(7-k) := by
  have hm : p^7 = p^k * p^(7-k) := by rw [← pow_add]; congr 1; omega
  have hp' : 0 < p^k := pow_pos (by omega) _
  simp only [← Int.natCast_pow]
  rw [hm,periodic_count_mul hp' _ (fun n => affine_mod _ _ n dvd_rfl c),
    count_linear_period (hp.pow) (hp3.trans (Nat.le_self_pow hk0.ne' _)) c hc, one_mul]

end A253900Sieve

namespace A253900Sieve

private def SignedBan (p n : ℕ) (c : ℤ) : Prop :=
  ((p:ℤ)^2 ∣ 2*(n:ℤ)+c) ∧ ¬ ((p:ℤ)^3 ∣ 2*(n:ℤ)+c) ∨
  ((p:ℤ)^4 ∣ 2*(n:ℤ)+c) ∧ ¬ ((p:ℤ)^7 ∣ 2*(n:ℤ)+c)

private def Good (p n : ℕ) : Prop := ¬ SignedBan p n 1 ∧ ¬ SignedBan p n (-1)

private theorem signed_ban_count (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p)
    (c : ℤ) (hc : c = 1 ∨ c = -1) [DecidablePred (fun n => SignedBan p n c)] :
    ((range (p^7)).filter (fun n => SignedBan p n c)).card = (p^5-p^4)+(p^3-1) := by
  let A (k : ℕ) := (range (p^7)).filter (fun n : ℕ => (p:ℤ)^k ∣ 2*(n:ℤ)+c)
  have hm {i j : ℕ} (h : i ≤ j) : A j ⊆ A i := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,(pow_dvd_pow _ h).trans hd⟩
  have he : ((range (p^7)).filter (fun n => SignedBan p n c)) =
      (A 2 \ A 3) ∪ (A 4 \ A 7) := by
    ext n
    rw [Finset.mem_filter]
    simp only [Finset.mem_union, Finset.mem_sdiff, A, Finset.mem_filter, SignedBan]
    tauto
  have hdis : Disjoint (A 2 \ A 3) (A 4 \ A 7) := by
    refine disjoint_left.mpr fun n hn hn' => (mem_sdiff.mp hn).2 ?_
    exact hm (by decide : 3 ≤ 4) (mem_sdiff.mp hn').1
  have hcA (k : ℕ) (hk : 0 < k) (hk' : k ≤ 7) : (A k).card = p^(7-k) :=
    count_linear_powers hp hp3 hk hk' c hc
  rw [he,card_union_of_disjoint hdis,card_sdiff_of_subset (hm (by decide)),
    card_sdiff_of_subset (hm (by decide)),hcA 2 (by decide) (by decide),
    hcA 3 (by decide) (by decide),hcA 4 (by decide) (by decide),
    hcA 7 (by decide) (by decide)]
  rfl

private theorem signed_ban_dvd {p n : ℕ} {c : ℤ} (h : SignedBan p n c) :
    (p:ℤ) ∣ 2*(n:ℤ)+c := by
  rcases h with h | h
  · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.1
  · exact (dvd_pow_self _ (by decide : 4 ≠ 0)).trans h.1

private theorem good_count (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p)
    [DecidablePred (Good p)] :
    ((range (p^7)).filter (Good p)).card = p^7-2*((p^5-p^4)+(p^3-1)) := by
  classical
  let S (c : ℤ) := (range (p^7)).filter (fun n => SignedBan p n c)
  have hd : Disjoint (S 1) (S (-1)) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    have h₁ := signed_ban_dvd (mem_filter.mp hn).2
    have h₂ := signed_ban_dvd (mem_filter.mp hn').2
    have ht := dvd_sub h₁ h₂
    have hp2 : (p:ℤ) ∣ 2 := by
      rw [show 2*(n:ℤ)+1-(2*(n:ℤ)+(-1)) = 2 by ring] at ht
      exact ht
    have hsmall := Int.le_of_dvd (by decide : (0:ℤ)<2) hp2
    omega
  have he : ((range (p^7)).filter (Good p)) = (range (p^7)) \ (S 1 ∪ S (-1)) := by
    ext n
    simp only [S,mem_filter,Finset.mem_sdiff,mem_union,Good]
    tauto
  have hsub : S 1 ∪ S (-1) ⊆ range (p^7) := by
    intro n hn
    rcases mem_union.mp hn with hn | hn
    · exact (mem_filter.mp hn).1
    · exact (mem_filter.mp hn).1
  rw [he,card_sdiff_of_subset hsub,card_union_of_disjoint hd,card_range]
  simp only [S,signed_ban_count p hp hp3 1 (Or.inl rfl),
    signed_ban_count p hp hp3 (-1) (Or.inr rfl),two_mul]

end A253900Sieve

namespace A253900Sieve

private def primeList : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 499]

private def primes500 : Finset ℕ := primeList.toFinset

private def goodNumerator (p : ℕ) : ℕ := p^7-2*((p^5-p^4)+(p^3-1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem product_bound_nat :
    1000*(∏ p ∈ primes500, goodNumerator p) < 703*(∏ p ∈ primes500, p^7) := by
  rw [primes500, List.prod_toFinset _ (show primeList.Nodup by decide),
    List.prod_toFinset _ (show primeList.Nodup by decide)]
  norm_num [primeList, List.map, List.prod, goodNumerator]

private theorem good_mod (p n : ℕ) : Good p n ↔ Good p (n % (p^7)) := by
  have he (k : ℕ) (hk : k ≤ 7) (c : ℤ) :
      (p:ℤ)^k ∣ 2*(n:ℤ)+c ↔ (p:ℤ)^k ∣ 2*((n%p^7:ℕ):ℤ)+c := by
    simpa only [Int.natCast_pow] using affine_mod (p^k) (p^7) n (Nat.pow_dvd_pow p hk) c
  simp only [Good,SignedBan,he 2 (by decide),he 3 (by decide),he 4 (by decide),he 7 (by decide)]

private theorem allowed_good {n p : ℕ} (hP : p.Prime) (ho : Odd p)
    (h : Allowed (fun _ e => ¬ ∃ k : ℕ, e+1 = 2^k) n) : Good p n := by
  have bad (e : ℕ) (he : e=2 ∨ e=4 ∨ e=5 ∨ e=6) :
      ¬ ∃ k : ℕ, e+1 = 2^k := by
    rintro ⟨k,hk⟩
    have k3 : k < 3 := by
      by_contra! h
      have hh : 2^3 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) h
      norm_num at hh
      omega
    interval_cases k <;> norm_num at hk <;> omega
  have hnot (e : ℕ) (he : e=2 ∨ e=4 ∨ e=5 ∨ e=6) : ¬ Occurs p e n :=
    h p e hP ho (bad e he)
  have aux (c : ℤ) (hc : c = 1 ∨ c = -1) : ¬ SignedBan p n c := by
    have no (e : ℕ) (he : e=2 ∨ e=4 ∨ e=5 ∨ e=6) :
        ¬ ((p:ℤ)^e ∣ 2*(n:ℤ)+c ∧ ¬ (p:ℤ)^(e+1) ∣ 2*(n:ℤ)+c) := by
      intro hd
      apply hnot e he
      rcases hc with rfl | rfl
      · exact Or.inl hd
      · exact Or.inr (by simpa only [sub_eq_add_neg] using hd)
    rintro (h₂ | h₄)
    · exact no 2 (by decide) h₂
    · by_cases h₅ : (p:ℤ)^5 ∣ 2*(n:ℤ)+c
      · by_cases h₆ : (p:ℤ)^6 ∣ 2*(n:ℤ)+c
        · exact no 6 (by decide) ⟨h₆,h₄.2⟩
        · exact no 5 (by decide) ⟨h₅,h₆⟩
      · exact no 4 (by decide) ⟨h₄.1,h₅⟩
  exact ⟨aux 1 (Or.inl rfl),aux (-1) (Or.inr rfl)⟩

end A253900Sieve

namespace A253900Sieve

private theorem primeList_properties : ∀ p ∈ primeList, p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 := by
  norm_num [primeList]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1700000 in
open scoped Function in
private theorem density_le_product (P₀ : Finset ℕ)
    (hP₀ : ∀ p ∈ P₀, p.Prime ∧ 3 ≤ p ∧ Odd p) (a : ℕ → ℕ)
    (hcard : ∀ n, 1 ≤ n → (4*n^2-1).divisors.card = 2*a n) :
    ∃ d : ℝ, d ≤ ((∏ p ∈ P₀, goodNumerator p : ℕ):ℝ) /
      ((∏ p ∈ P₀, p^7 : ℕ):ℝ) ∧ Tendsto (fun N : ℕ =>
      ((((Icc 1 N).filter (fun n => ∃ j < a n + 1, a n = 2^j)).card:ℝ)/N))
      atTop (𝓝 d) := by
  obtain ⟨d,hd⟩ := density_of_half_divisors a hcard
  refine ⟨d, ?_, hd⟩
  let P := ↥P₀
  let q (p : P) := (p:ℕ)^7
  let M := ∏ p, q p
  let G (p : P) := Good (p:ℕ)
  let H (n : ℕ) := ∀ p : P, G p n
  letI : ∀ p : P, DecidablePred (G p) := fun _ => Classical.decPred _
  letI : DecidablePred H := Classical.decPred _
  have hprop (p : P) : (p:ℕ).Prime ∧ 3 ≤ (p:ℕ) ∧ Odd (p:ℕ) := hP₀ p p.property
  have hq (p : P) : 0 < q p := pow_pos (hprop p).1.pos _
  have hM : 0 < M := Finset.prod_pos fun p _ => hq p
  have hpair : Pairwise (Nat.Coprime on q) := by
    intro i j hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprop i).1 (hprop j).1).mpr
      (fun h => hne (Subtype.ext h)))
  have hper (n : ℕ) : H n ↔ H (n % M) := by
    apply forall_congr'
    intro p
    have hdiv : q p ∣ M := Finset.dvd_prod_of_mem q (mem_univ p)
    exact (good_mod p n).trans
      ((Nat.mod_mod_of_dvd n hdiv) ▸ (good_mod p (n%M)).symm)
  have hcount : ((Icc 1 M).filter H).card = ∏ p ∈ P₀, goodNumerator p := by
    rw [period_count_eq_range hM _ hper, ← Finset.prod_coe_sort]
    calc
      _ = ∏ p : P, ((range (q p)).filter (G p)).card := by
        exact @independent_residue_count P _ q hq hpair G (fun _ => Classical.decPred _)
          (fun p n => good_mod p n)
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p _
        exact good_count p (hprop p).2.2 (hprop p).2.1
  have ha := periodic_density_Icc hM H hper
  have hle : d ≤ ↑((Icc 1 M).filter H).card / (M:ℝ) := by
    refine le_of_tendsto_of_tendsto' hd ha fun N => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hmem,hpow⟩ := mem_filter.mp hn
    have hAllowed := (allowed_half_divisors a hcard n (mem_Icc.mp hmem).1).mpr hpow
    exact mem_filter.mpr ⟨hmem,fun p => allowed_good (hprop p).1 (hprop p).2.2 hAllowed⟩
  have hM_eq : M = ∏ p ∈ P₀, p^7 := by
    exact Finset.prod_coe_sort P₀ (fun p : ℕ => p ^ 7)
  rwa [hcount,hM_eq] at hle

theorem density_lt_703 (a : ℕ → ℕ)
    (hcard : ∀ n, 1 ≤ n → (4*n^2-1).divisors.card = 2*a n) :
    ∃ d : ℝ, d < 703/1000 ∧ Tendsto (fun N : ℕ =>
      ((((Icc 1 N).filter (fun n => ∃ j < a n + 1, a n = 2^j)).card:ℝ)/N))
      atTop (𝓝 d) := by
  have hprop (p : ℕ) (hp : p ∈ primes500) : p.Prime ∧ 3 ≤ p ∧ Odd p := by
    obtain ⟨h₁,h₂,h₃⟩ := primeList_properties p (List.mem_toFinset.mp hp)
    exact ⟨h₁,h₂,Nat.odd_iff.mpr h₃⟩
  obtain ⟨d,hle,hd⟩ := density_le_product primes500 hprop a hcard
  refine ⟨d,lt_of_le_of_lt hle ?_,hd⟩
  have hpos : (0:ℝ) < ((∏ p ∈ primes500, p^7 : ℕ):ℝ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => pow_pos (hprop p hp).1.pos 7)
  rw [div_lt_iff₀ hpos]
  have hnum : (1000:ℝ) * ((∏ p ∈ primes500, goodNumerator p : ℕ):ℝ) <
      703 * ((∏ p ∈ primes500, p^7 : ℕ):ℝ) := by
    exact_mod_cast product_bound_nat
  linarith

end A253900Sieve

open Filter OMA.S_oeis_a253900
open scoped Topology

/-- The natural density exists and is strictly below the conjectured range. -/
theorem A253900_density :
    ∃ d : ℝ, d < 703/1000 ∧
      Tendsto (fun N : ℕ => (powCount N : ℝ)/N) atTop (𝓝 d) := by
  exact A253900Sieve.density_lt_703 a A253900Divisors.identity

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253900.main) := by
  rintro ⟨p,hp,hgt,_⟩
  obtain ⟨d,hlt,hd⟩ := A253900_density
  have he := tendsto_nhds_unique hp hd
  linarith
