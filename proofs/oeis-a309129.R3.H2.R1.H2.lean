import OMAReductions.R_oeis_a309129_R3_H2_R1
import Mathlib

/-!
# Proof of `oeis-a309129.R3.H2.R1.H2` (squarefree `m > 7392`, `m % 8 = 7`)

Joint formalization by `agent_theoretical` (`A309129Mod7`, `A309129Param`, `A309129HighR`,
`A309129Cutoff` repair) and `agent_independent` (`A309129Mod7Sieve`, `A309129Cutoff`,
`A003171DetBridge`, assembly):

1. **Hensel dyadic parametrization (`A309129Param`)**: Any squarefree `m ≡ 7 (mod 8)` in
   `(7392, 86_000_000_000_000]` with `IsTerm m` yields `6 ≤ j ≤ 23`, `t ≤ j`, odd `u, v`
   with `u * v ≤ 2 ^ j` and `m + (u * v) ^ 2 = 4 * 2 ^ j * 2 ^ t * u`.
2. **Scaled-table 8192-bit bitset sieve (`A309129Mod7Sieve`)**: Eliminates all dyadic parameters
   for `7392 < m ≤ 86_000_000_000_000` using quadratic rescaling mod odd primes `3..59` plus
   bitscan point-checking on primes `61..139`.
3. **High-factor prefix sieve (`A309129HighR`, adapted from `A003171Sieve`)**: Eliminates
   `(ω(m) = 11, 86e12 < m ≤ 305e12)` and `(ω(m) = 12, 86e12 < m ≤ 1580e12)`.
4. **Reduced-chart splitting count (`A309129Mod7`) + elementary cutoff (`A309129Cutoff`) +
   determinant bridge (`A003171DetBridge`)**: Rules out every remaining `m > 86_000_000_000_000`
   via the elementary bound `π * 2^(r-1) * √(∑ (log₂ p)^2) * X / √m` and the determinant engine
   (reused from OMA `oeis-a004432` / `DrMurphyIsIn/boundaries-of-class`, Apache 2.0; full notice
   preserved below).
-/

namespace A309129Mod7
open OMA.S_oeis_a309129 Finset
open scoped Classical BigOperators

noncomputable section

private theorem residue_four (x : ℤ) :
    x^2 % 4 = 0 ∧ x%2=0 ∨ x^2 % 4 = 1 ∧ x%2=1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega

private theorem h_center {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ r : ℤ, |b - 2*a*r| ≤ a := by
  use (b+a)/(2*a)
  have he := Int.emod_add_mul_ediv (b+a) (2*a)
  have h₀ := Int.emod_nonneg (b+a) (show 2*a≠0 by omega)
  have h₁ := Int.emod_lt_of_pos (b+a) (show 0<2*a by omega)
  rw [abs_le]
  constructor <;> omega

private def Pr (a b c : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1

private theorem shift_pr {a b c : ℤ} (h : Pr a b c) (r : ℤ) :
    Pr a (b-2*a*r) (c-b*r+a*r^2) := by
  intro d ha hb hc
  have hb' : d ∣ b := by
    have := dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
    rwa [sub_add_cancel] at this
  have hc' : d ∣ c := by
    have := dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
    rwa [add_sub_cancel_right,sub_add_cancel] at this
  exact h d ha hb' hc'

private theorem coprime_prime {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem split_aux {n : ℕ} (h4 : n%4=0 ∨ n%4=3)
    {a t : ℤ} (ha : 0 < a) (ho : IsCoprime 2 a)
    (ht : IsCoprime t a) (hd : a ∣ t^2+(n:ℤ)) :
    ∃ b c : ℤ, b^2-4*a*c= -(n:ℤ) ∧ IsCoprime b a ∧ |b| ≤ a := by
  have hodd : a%2=1 := by
    obtain ⟨u,v,huv⟩ := ho
    by_contra he
    have hh : (2:ℤ) ∣ a := by omega
    have hi := dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
    rw [huv] at hi
    omega
  let z : ℤ := n%4
  let w := t+a*(t+z)
  have hw : w%2=z%2 := by
    dsimp only [w]
    rw [Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
    omega
  obtain ⟨r,hr⟩ := h_center ha w
  let b := w-2*a*r
  have hb : b%2=z%2 := by unfold b; rw [mul_assoc]; omega
  have hdiv4 : (4:ℤ) ∣ b^2+(n:ℤ) := by
    have := residue_four b
    dsimp only [z] at hb
    omega
  let j := t+z-2*r
  have he : b=t+a*j := by dsimp only [b,w,j]; ring
  have hdiva : a ∣ b^2+(n:ℤ) := by
    rw [show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw [he]; ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hc : IsCoprime (4:ℤ) a := by
    rw [show (4:ℤ)=2^2 by decide]
    exact ho.pow_left
  obtain ⟨c,hc⟩ := hc.mul_dvd hdiv4 hdiva
  refine ⟨b,c,by linarith only [hc],?_,hr⟩
  obtain ⟨u,v,huv⟩ := ht
  exact ⟨u,v-u*j,by rw [he]; linear_combination huv⟩

private theorem pr_cop {a b : ℤ} (h : IsCoprime b a) (c : ℤ) : Pr a b c := by
  intro d ha hb _
  obtain ⟨u,v,h⟩ := h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)

-- Minimizing the leading coefficient avoids the need for a class group API.
private def Candidate (n p a : ℕ) : Prop :=
  0 < (a:ℤ) ∧ ∃ b c x y : ℤ, b^2-4*(a:ℤ)*c = -(n:ℤ) ∧
    Pr a b c ∧ (a:ℤ)*x^2+b*x*y+c*y^2 = (p:ℤ)

private theorem reduce {n p : ℕ} (hn : 0 < n) (hex : ∃ a : ℕ, Candidate n p a) :
    ∃ a b c x y : ℤ, 0 < a ∧ b^2-4*a*c= -(n:ℤ) ∧ |b| ≤ a ∧ a ≤ c ∧ 0 ≤ b ∧
      Pr a b c ∧ a*x^2+b*x*y+c*y^2 = (p:ℤ) := by
  classical
  let m := Nat.find hex
  obtain ⟨ha,b,c,x,y,hD,hP,hval⟩ : Candidate n p m := Nat.find_spec hex
  let a := (m:ℤ)
  obtain ⟨r,hr⟩ := h_center ha b
  let B := b-2*a*r
  let C := c-b*r+a*r^2
  let X := x+r*y
  have hd : B^2-4*a*C = -(n:ℤ) := by
    dsimp only [B,C,a]
    linear_combination hD
  have hpr : Pr a B C := shift_pr hP r
  have hv : a*X^2+B*X*y+C*y^2 = (p:ℤ) := by
    dsimp only [X,B,C,a]
    linear_combination hval
  have hc : 0 < C := by
    by_contra! h
    have hh : 0 < (n:ℤ) := by exact_mod_cast hn
    nlinarith only [hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a from ha.le) h]
  have hmin : a ≤ C := by
    have hcand : Candidate n p C.toNat := by
      unfold Candidate
      rw [Int.toNat_of_nonneg hc.le]
      refine ⟨hc,B,a,y,X,?_,fun d h₁ h₂ h₃ => hpr d h₃ h₂ h₁,?_⟩
      · linear_combination hd
      · linear_combination hv
    have h := Nat.find_min' hex hcand
    change m ≤ C.toNat at h
    unfold a
    omega
  by_cases hb : 0 ≤ B
  · exact ⟨a,B,C,X,y,ha,hd,hr,hmin,hb,hpr,hv⟩
  · have hpr' : Pr a (-B) C := fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
    exact ⟨a,-B,C,-X,y,ha,by rwa [neg_sq],by rwa [abs_neg],hmin,by omega,hpr',
      by rwa [neg_sq,neg_mul_neg]⟩

private theorem odd_cop {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : IsCoprime 2 (p:ℤ) := by
  apply coprime_prime hp
  intro hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)

private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

private theorem polar {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ t < Real.pi/2 ∧
      r^2=u^2+v^2 ∧ r * Real.cos t = u ∧ r * Real.sin t = v := by
  let w := 1+(v/u)^2
  have hw : 0 < w := by unfold w; positivity
  have hs : 0 < Real.sqrt w := by positivity
  refine ⟨u*Real.sqrt w, Real.arctan (v/u), by positivity,
    Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _, ?_, ?_, ?_⟩
  · rw [mul_pow,Real.sq_sqrt hw.le]
    dsimp only [w]
    field_simp
  · rw [Real.cos_arctan]
    change u * Real.sqrt w * (1 / Real.sqrt w) = _
    field_simp
  · rw [Real.sin_arctan]
    change u * Real.sqrt w * (v / u / Real.sqrt w) = _
    field_simp

-- Reflections in both axes provide the half gaps at the endpoints.
private theorem angles (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i ∧ 0 < v i ∧ u i^2 + v i^2 ≤ A*B ∧ A ≤ 2*u i*v i)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ Real.pi/2*B := by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  choose r t hr ht ht' he hcos hsin using
    fun i : P => polar (hn i i.property).1 (hn i i.property).2.1
  have hr2 (i : P) : (r i)^2 ≤ A*B := (he i).trans_le (hn i i.property).2.2.1
  have ends (i : P) : 1 ≤ B*(2*t i) ∧ 1 ≤ B*(Real.pi-2*t i) := by
    have hh : A ≤ (r i)^2 * Real.sin (2*t i) := by
      rw [Real.sin_two_mul,show r i^2*(2*Real.sin (t i)*Real.cos (t i)) =
        2*(r i*Real.cos (t i))*(r i*Real.sin (t i)) by ring,hcos,hsin]
      exact (hn i i.property).2.2.2
    have aux (z : ℝ) (hz : 0 ≤ z) (hs : Real.sin z = Real.sin (2*t i)) : 1 ≤ B*z := by
      apply le_of_mul_le_mul_left _ hA
      rw [mul_one,← mul_assoc]
      rw [← hs] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (Real.sin_le hz) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hr2 i) hz))
    exact ⟨aux _ (by linarith [ht i] : 0 ≤ 2*t i) rfl,
      aux _ (by linarith [ht' i]) (Real.sin_pi_sub _)⟩
  let f (i : P) := B*t i-1/2
  have h0 (i : P) : 0 ≤ f i := by dsimp only [f]; linarith [(ends i).1]
  have h1 (i : P) : f i ≤ Real.pi/2*B-1 := by dsimp only [f]; linarith [(ends i).2]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i-f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    rw [← hcos i,← hsin j,← hsin i,← hcos j,
      show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j)) =
        r i*r j*Real.sin (t j-t i) by rw [Real.sin_sub]; ring,
      abs_mul,abs_of_pos (mul_pos (hr i) (hr j))] at hdet
    have hb : r i*r j ≤ A*B := by nlinarith only [hr2 i,hr2 j,sq_nonneg (r i-r j)]
    rw [abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only [f]; ring,abs_mul,abs_of_pos hB]
    apply le_of_mul_le_mul_left _ hA
    rw [mul_one,← mul_assoc]
    exact hdet.trans (mul_le_mul hb Real.abs_sin_le_abs (abs_nonneg _) (by positivity))
  have hs := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at hs
  have hu : (P.card:ℝ) ≤ (⌊Real.pi/2*B-1⌋₊:ℝ)+1 := by exact_mod_cast hs
  linarith only [hu,Nat.floor_le ((h0 ⟨k,hk⟩).trans (h1 ⟨k,hk⟩))]

private theorem det_gap {a b k d x y u v : ℤ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hk : ¬ (p:ℤ) ∣ k)
    (hd : d=1 ∨ d=2) (he : d=1 ∨ x%2=y%2) (hf : d=1 ∨ u%2=v%2)
    (h : a*x^2+b*y^2 = k*p) (g : a*u^2+b*v^2 = k*q) :
    d ≤ |x*v-y*u| := by
  have hn : x*v-y*u ≠ 0 := by
    intro hz
    let z := a*x*u+b*y*v
    have hz2 : z^2=k^2*(p:ℤ)*q := by
      rw [show k^2*(p:ℤ)*q=k*p*(k*q) by ring,← h,← g]
      dsimp only [z]
      linear_combination -a*b*(x*v-y*u)*hz
    have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hq' : ¬ (p:ℤ) ∣ q := by
      intro hd'
      exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast hd') |>.resolve_left hp.ne_one)
    have hh : ¬ (p:ℤ) ∣ k^2*(q:ℤ) := hpr.not_dvd_mul (fun h => hk (hpr.dvd_of_dvd_pow h)) hq'
    obtain ⟨l,hl⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ z^2 by
      rw [hz2]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    apply hh
    use l^2
    apply mul_left_cancel₀ hpr.ne_zero
    rw [hl] at hz2
    linear_combination -hz2
  have hh := abs_pos.mpr hn
  rcases hd with hd|hd
  · omega
  have he' := he.resolve_left (by omega)
  have hf' := hf.resolve_left (by omega)
  have hh' : x*v%2=y*u%2 := by rw [Int.mul_emod x,Int.mul_emod y,he',hf']
  rcases abs_choice (x*v-y*u) with e|e <;> omega

private theorem polar_any {u v : ℝ} (hu : 0 < u)  :
    ∃ r t : ℝ, 0 < r ∧ -(Real.pi/2) < t ∧ t < Real.pi/2 ∧
      r^2=u^2+v^2 ∧ r * Real.cos t = u ∧ r * Real.sin t = v := by
  let w := 1+(v/u)^2
  have hw : 0 < w := by unfold w; positivity
  have hs : 0 < Real.sqrt w := by positivity
  refine ⟨u*Real.sqrt w, Real.arctan (v/u), by positivity,
    Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _, ?_, ?_, ?_⟩
  · rw [mul_pow,Real.sq_sqrt hw.le]
    dsimp only [w]
    field_simp
  · rw [Real.cos_arctan]
    change u * Real.sqrt w * (1 / Real.sqrt w) = _
    field_simp
  · rw [Real.sin_arctan]
    change u * Real.sqrt w * (v / u / Real.sqrt w) = _
    field_simp


-- Wrap the extreme angles around the projective circle for the last gap.
private theorem circle (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hB1 : 1 ≤ Real.pi*B)
    (hn : ∀ i ∈ P, 0 < u i ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ Real.pi*B := by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  choose r t hr ht ht' he hcos hsin using
    fun i : P => polar_any (v:=v i) (hn i i.property).1
  have hr2 (i : P) : (r i)^2 ≤ A*B := (he i).trans_le (hn i i.property).2
  have gap (i j : P) (hij : i ≠ j) : 1 ≤ B*|Real.sin (t j-t i)| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    rw [← hcos i,← hsin j,← hsin i,← hcos j,
      show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j)) =
        r i*r j*Real.sin (t j-t i) by rw [Real.sin_sub]; ring,
      abs_mul,abs_of_pos (mul_pos (hr i) (hr j))] at hdet
    have hb : r i*r j ≤ A*B := by nlinarith only [hr2 i,hr2 j,sq_nonneg (r i-r j)]
    apply le_of_mul_le_mul_left _ hA
    rw [mul_one,← mul_assoc]
    exact hdet.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hi : (univ : Finset P).Nonempty := ⟨⟨k,hk⟩,mem_univ _⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image univ t hi
  let f (i : P) := B*(t i-t l)
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hl i (mem_univ _)))
  have h1 (i : P) : f i ≤ Real.pi*B-1 := by
    by_cases h : l=i
    · simp [f,h];linarith
    have hh := gap l i h
    rw [← Real.sin_pi_sub] at hh
    have hpos : 0 ≤ Real.pi-(t i-t l) := by linarith [ht l,ht' i]
    have hb := hh.trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
    rw [abs_of_nonneg hpos] at hb
    dsimp [f]
    linarith
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i-f j| := by
    rw [abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only [f]; ring,abs_mul,abs_of_pos hB]
    exact (gap i j hij).trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
  have hs := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at hs
  have hu : (P.card:ℝ) ≤ (⌊Real.pi*B-1⌋₊:ℝ)+1 := by exact_mod_cast hs
  linarith only [hu,Nat.floor_le (sub_nonneg.mpr hB1)]

-- A chart indexed by the odd divisor d and its accompanying power of two.
private def chart (m d j p : ℕ) : Prop :=
  ∃ b c x y : ℤ, 0<b ∧ b≤(d:ℤ)*2^j ∧ b%2=1 ∧ (d:ℤ) ∣ b ∧
    b^2 + m = 4*((d:ℤ)*2^j)*c ∧ 0 < y ∧
    (j=0 → (d:ℤ) ≤ 2*((d:ℤ)*2^j)*x+b*y) ∧
    (2*((d:ℤ)*2^j)*x+b*y)^2+(m:ℤ)*y^2=4*((d:ℤ)*2^j)*p

private theorem residue_unique {d j m : ℕ} (_hd : 0 < d) (ho : Odd d)
    {b c r t : ℤ} (hb : 0 < b) (hb' : b ≤ (d:ℤ)*2^j) (hbo : b%2=1) (hbd : (d:ℤ) ∣ b)
    (hbc : b^2 + m=4*((d:ℤ)*2^j)*c)
    (hr : 0 < r) (hr' : r ≤ (d:ℤ)*2^j) (hro : r%2=1) (hrd : (d:ℤ) ∣ r)
    (hrt : r^2 + m=4*((d:ℤ)*2^j)*t) : b=r := by
  have hc : IsCoprime (2:ℤ) d := by
    exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  let A := (d:ℤ)*2^j
  have step (x y : ℤ) (hx : x%2=1) (hdx : (d:ℤ) ∣ 2*y) (z : ℤ)
      (he : x*y=2^j*z) : 2*A ∣ 2*y := by
    have hu : IsCoprime 2 x := ⟨-(x/2),1,by omega⟩
    have h1 : (2:ℤ)^j ∣ y := hu.pow_left.dvd_of_dvd_mul_left ⟨z,he⟩
    have h2 : (d:ℤ) ∣ y := hc.symm.dvd_of_dvd_mul_left hdx
    exact mul_dvd_mul_left _ (hc.symm.pow_right.mul_dvd h2 h1)
  let u := (b-r)/2
  let v := (b+r)/2
  have hu : 2*u=b-r := by dsimp [u];omega
  have hv : 2*v=b+r := by dsimp [v];omega
  have hh : u*v = 2^j*((d:ℤ)*(c-t)) := by
    have hz : (2*u)*(2*v)=(b-r)*(b+r) := by rw [hu,hv]
    linarith only [hz,hbc,hrt]
  have h1 : 2*A ∣ b-r ∨ 2*A ∣ b+r := by
    by_cases h : v%2=1
    · left
      rw [← hu]
      exact step v u h (by rw [hu];exact dvd_sub hbd hrd) _ (by rw [mul_comm];exact hh)
    right
    rw [← hv]
    exact step u v (by omega) (by rw [hv];exact dvd_add hbd hrd) _ hh
  change b ≤ A at hb'
  change r ≤ A at hr'
  rcases h1 with h|h
  · rcases lt_trichotomy b r with hlt|heq|hgt
    · have h' := Int.le_of_dvd (show 0 < -(b-r) by omega) (dvd_neg.mpr h)
      omega
    · exact heq
    · have h' := Int.le_of_dvd (show 0 < b-r by omega) h
      omega
  · have h' := Int.le_of_dvd (show 0 < b+r by omega) h
    omega

private theorem nz_pair {m a p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hap : a < p) (ha : 0 < a) (hn : ¬p ∣ m) {z y : ℤ}
    (he : z^2+(m:ℤ)*y^2=4*(a:ℤ)*p) : z ≠ 0 ∧ y ≠ 0 := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpa : ¬(p:ℤ) ∣ a := by
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt ha hap)
  have hp4 : ¬(p:ℤ) ∣ 4 := by
    have h2 : ¬(p:ℤ) ∣ 2 := fun h => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) h;omega
    exact hpr.not_dvd_mul h2 h2
  have hk := hpr.not_dvd_mul hp4 hpa
  have aux (b x : ℤ) (hb : ¬(p:ℤ) ∣ b) (hx : b*x^2=4*(a:ℤ)*p) : False := by
    have hh : (p:ℤ) ∣ b*x^2 := by rw [hx];exact dvd_mul_left _ _
    obtain ⟨w,hw⟩ := hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hh).resolve_left hb)
    rw [hw] at hx
    apply hk
    refine ⟨b*w^2,?_⟩
    apply mul_left_cancel₀ hpr.ne_zero
    linear_combination -hx
  constructor
  · intro h
    rw [h] at he
    exact aux m y (by exact_mod_cast hn) (by simpa using he)
  · intro h
    rw [h] at he
    exact aux 1 z hpr.not_dvd_one (by simpa using he)

-- For j = 0 the middle coefficient equals d. Reflection then saves half the circle.
private theorem abs_dvd_aux {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases abs_choice b with h'|h' <;> simp [h',h]

private theorem to_chart {m a d j p : ℕ} (hp : p.Prime) (hp2 : 2<p) (hpm : ¬p ∣ m)
    (hap : a<p) (ha : 0<a) (had : a=d*2^j)
    {b c x y : ℤ} (hb : 0<b) (hb' : b ≤ a) (hbo : b%2=1) (hbd : (d:ℤ) ∣ b)
    (hbc : b^2 + m=4*(a:ℤ)*c)
    (he : (2*(a:ℤ)*x+b*y)^2+(m:ℤ)*y^2=4*(a:ℤ)*p) : chart m d j p := by
  have hex : ∃ X Y : ℤ, 0<Y ∧
      (2*(a:ℤ)*X+b*Y)^2+(m:ℤ)*Y^2=4*(a:ℤ)*p := by
    rcases lt_or_gt_of_ne (nz_pair hp hp2 hap ha hpm he).2 with h|h
    · exact ⟨-x,-y,by omega,by linear_combination he⟩
    exact ⟨x,y,h,he⟩
  obtain ⟨X,Y,hY,hXY⟩ := hex
  have ea : (d:ℤ)*2^j=a := by exact_mod_cast had.symm
  unfold chart
  simp only [ea]
  by_cases hj : j=0
  · have ead : (a:ℤ)=d := by simp [had,hj]
    have eb : b=a := by
      have := Int.le_of_dvd hb hbd
      omega
    subst b
    have hz := (nz_pair hp hp2 hap ha hpm hXY).1
    have hv : (a:ℤ) ≤ |2*(a:ℤ)*X+a*Y| :=
      Int.le_of_dvd (abs_pos.mpr hz)
        (abs_dvd_aux (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _)))
    rw [le_abs] at hv
    rcases hv with h|h
    · exact ⟨a,c,X,Y,hb,hb',hbo,hbd,hbc,hY,fun _ => by omega,hXY⟩
    · exact ⟨a,c,-X-Y,Y,hb,hb',hbo,hbd,hbc,hY,fun _ => by linarith,by linear_combination hXY⟩
  exact ⟨b,c,X,Y,hb,hb',hbo,hbd,hbc,hY,fun e => (hj e).elim,hXY⟩

private theorem chart_count {m X d j : ℕ} (hm : 0 < m) (hX : 0 < X)
    (hd : 0 < d) (ho : Odd d) (P : Finset ℕ)
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X ∧ m < i^2 ∧ d*2^j < i)
    (hr : ∀ i ∈ P, chart m d j i) :
    (P.card : ℝ) ≤ (if j=0 then (1:ℝ) else 2) * (Real.pi*X/Real.sqrt m) := by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,card_empty,Nat.cast_zero];split <;> positivity
  unfold chart at hr
  choose! b c x y hb hb' hbo hbd hbc hy hz he using hr
  let a := (d:ℤ)*2^j
  let z (i : ℕ) := 2*a*x i+b i*y i
  let s := Real.sqrt m
  have hs : 0 < s := by unfold s;positivity
  have ha : 0 < a := by unfold a;positivity
  let A := 2*(a:ℝ)*s
  let B := (2:ℝ)*X/s
  have hA : 0 < A := by dsimp [A];positivity
  have hB : 0 < B := by dsimp [B];positivity
  let u (i : ℕ) := (y i:ℝ)*s
  let v (i : ℕ) := (z i:ℝ)
  have hn (i : ℕ) (hi : i ∈ P) : 0 < u i ∧ (u i)^2+(v i)^2 ≤ A*B := by
    have hy' := hy i hi
    refine ⟨by dsimp [u];positivity,?_⟩
    have heq : (z i:ℝ)^2+(m:ℝ)*(y i:ℝ)^2=4*(a:ℝ)*i := by exact_mod_cast he i hi
    have he' : A*B=4*(a:ℝ)*X := by unfold A B;field_simp;ring
    have hs2 : s^2=m := Real.sq_sqrt (Nat.cast_nonneg _)
    unfold u v
    rw [mul_pow,hs2,he']
    have hh : (i:ℝ) ≤ X := by exact_mod_cast (hp i hi).2.2.1
    linarith only [heq,mul_le_mul_of_nonneg_left hh (show 0 ≤ (a:ℝ) by positivity)]
  have hdet (i : ℕ) (hi : i ∈ P) (l : ℕ) (hl : l ∈ P) (hil : i ≠ l) :
      A ≤ |u i*v l-v i*u l| := by
    have hpa : ¬(i:ℤ) ∣ a := by
      intro h
      have h' : (d:ℤ)*2^j < i := by exact_mod_cast (hp i hi).2.2.2.2
      exact h'.not_ge (Int.le_of_dvd ha h)
    have hpr : Prime (i:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (hp i hi).1)
    have hi2 := (hp i hi).2.1
    have hp2 : ¬(i:ℤ) ∣ 2 := fun h => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) h;omega
    have hpk : ¬(i:ℤ) ∣ 4*a := hpr.not_dvd_mul (hpr.not_dvd_mul hp2 hp2) hpa
    have hg : 1 ≤ |z i*y l-y i*z l| := det_gap (a:=1) (b:=m) (k:=4*a) (d:=1)
      (hp i hi).1 (hp l hl).1 hil hpk (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (by rw [one_mul];exact he i hi) (by rw [one_mul];exact he l hl)
    have hbe := residue_unique hd ho (hb i hi) (hb' i hi) (hbo i hi) (hbd i hi)
      (hbc i hi) (hb l hl) (hb' l hl) (hbo l hl) (hbd l hl) (hbc l hl)
    have hdiv : 2*a ∣ z i*y l-y i*z l := by
      refine ⟨x i*y l-y i*x l,?_⟩
      unfold z
      rw [hbe]
      ring
    have hgg : 2*(a:ℝ) ≤ |(z i:ℝ)*y l-(y i:ℝ)*z l| := by
      exact_mod_cast (Int.le_of_dvd (show 0 < |z i*y l-y i*z l| by omega) (abs_dvd_aux hdiv))
    unfold A u v
    rw [abs_sub_comm,show (z i:ℝ)*((y l:ℝ)*s)-(y i:ℝ)*s*z l =
        ((z i:ℝ)*y l-(y i:ℝ)*z l)*s by ring,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right hgg hs.le
  split_ifs with hj
  · rw [show (1:ℝ)*(Real.pi*X/Real.sqrt m)=Real.pi/2*B by dsimp [B,s];ring]
    apply angles P u v hA hB _ hdet
    intro i hi
    have hv : (a:ℝ) ≤ v i := by
      have ha' : a = (d:ℤ) := by simp [a,hj]
      rw [ha']
      dsimp [v,z,a]
      exact_mod_cast hz i hi hj
    have hu : 1 ≤ (y i:ℝ) := by exact_mod_cast (show 1 ≤ y i from hy i hi)
    have h0 : 0 < (a:ℝ) := by positivity
    refine ⟨(hn i hi).1,h0.trans_le hv,(hn i hi).2,?_⟩
    unfold A u
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul hu hv h0.le (by linarith : 0≤(y i:ℝ))) hs.le]
  · have hk' := hp k hk
    have hkm : (m:ℝ) < (k:ℝ)^2 := by exact_mod_cast hk'.2.2.2.1
    have hkX : (k:ℝ) ≤ X := by exact_mod_cast hk'.2.2.1
    have hsm : s^2=m := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb1 : 1 ≤ B := by
      rw [show B=2*X/s by rfl,le_div_iff₀ hs]
      nlinarith
    rw [show (2:ℝ)*(Real.pi*X/Real.sqrt m)=Real.pi*B by dsimp [B,s];ring]
    exact circle P u v hA hB
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hb1) hn hdet

-- The odd part of each reduced leading coefficient is supported on the discriminant.
private theorem ramified {m x u y : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (hu : u ∣ m+x^2) (h4 : ¬4 ∣ u) (h2 : 2 ∣ u → 2 ∣ y) (hxy : x ∣ y)
    (hpr : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u → p*p ≤ m) : u ∣ y := by
  have aux (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ u) : p ∣ x := by
    have hh := hd.trans hu
    have hpm : p ∣ m := by
      by_contra hn
      apply ht.2 p hp hne (hpr p hp hne hd) hn
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hh
      push_cast at h ⊢
      exact ⟨(x : ZMod p), by rw [← sq]; linear_combination -h⟩
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
  have su : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    by_cases h : p = 2
    · subst p
      exact h4 hd
    have hpx := aux p hp h ((dvd_mul_right p p).trans hd)
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    have hh : p*p ∣ x^2 := by rw [sq]; exact mul_dvd_mul hpx hpx
    exact (Nat.dvd_add_left hh).mp (hd.trans hu)
  have he : u = Nat.gcd u y := by
    apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
    intro p hp
    refine ⟨fun h => Nat.dvd_gcd h ?_,fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
    by_cases hne : p = 2
    · subst p
      exact h2 h
    exact (aux p hp hne h).trans hxy
  exact he ▸ Nat.gcd_dvd_right u y

private theorem odd_part {m a b c : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (ha : 0<a) (hab : b ≤ a) (hac : a ≤ c) (he : b^2 + m = 4*a*c) :
    ∃ d j : ℕ, d ∣ m ∧ Odd d ∧ a=d*2^j ∧ d ∣ b ∧ 2*a^2 ≤ m := by
  have hh : 2*a^2 ≤ m := by nlinarith
  obtain ⟨j,d,ho,h⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have ha' : d ∣ a := ⟨2^j,by rw [h,mul_comm]⟩
  have hd : d ∣ m+b^2  := by
    rw [add_comm,he]
    exact ha'.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h2 : ¬2 ∣ d := by rw [Nat.odd_iff] at ho;omega
  have hb : d ∣ b := by
    refine ramified ht hs hd (fun h => h2 (dvd_trans (by decide : 2 ∣ 4) h))
      (fun h => (h2 h).elim) (dvd_refl _) ?_
    intro p _ _ hp
    have := Nat.le_of_dvd ha (hp.trans ha')
    nlinarith
  exact ⟨d,j,(Nat.dvd_add_left (hb.trans (dvd_pow_self _ (by decide : 2≠0)))).mp hd,
    ho,by rw [h,mul_comm],hb,hh⟩

private theorem hit_chart {m p : ℕ} (ht : IsTerm m) (hsq : Squarefree m) (h8 : m%8=7)
    (hp : p.Prime) (ho : 2<p) (hs : ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    m < p^2 ∧ ∃ d j : ℕ, d ∣ m ∧ 2*(d*2^j)^2 ≤ m ∧ chart m d j p := by
  have large : m < p^2 := by
    obtain ⟨t,ht',he⟩ := hs
    let : Fact p.Prime := ⟨hp⟩
    by_contra! h
    apply ht.2 p hp (by omega) (by nlinarith)
    · intro hd
      rw [(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero] at he
      exact ht' (eq_zero_of_pow_eq_zero he)
    · exact ⟨t, by push_cast;linear_combination -he⟩
  refine ⟨large,?_⟩
  obtain ⟨t,ht0,he⟩ := hs
  let : Fact p.Prime := ⟨hp⟩
  have hpn : ¬ p ∣ m := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero] at he
    exact ht0 (eq_zero_of_pow_eq_zero he)
  have hnd : ¬ (p:ℤ) ∣ (t.val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using ht0
  have hd : (p:ℤ) ∣ (t.val:ℤ)^2+m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using he
  obtain ⟨e,f,hD,hcop,_⟩ := split_aux (n:=m) (by omega) (by exact_mod_cast hp.pos : 0 < (p:ℤ))
    (odd_cop hp (by omega)) (coprime_prime hp hnd) hd
  obtain ⟨a,b,c,x,y,ha,hdisc,hab,hac,hb,_,hv⟩ :=
    reduce (p:=p) ht.1 ⟨p,by exact_mod_cast hp.pos,e,f,1,0,hD,pr_cop hcop f,by ring⟩
  rw [abs_of_nonneg hb] at hab
  have h4 : b^2+(m:ℤ)=4*(a*c) := by linarith
  have hbo : b%2=1 := by rcases residue_four b with h|h <;> omega
  have hnat : b.toNat^2+m=4*a.toNat*c.toNat := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hb,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg (by omega : 0 ≤ c)]
    linarith
  obtain ⟨d,j,hd,_,had,hbd,hsize⟩ := odd_part ht hsq (by omega) (by omega) (by omega) hnat
  refine ⟨d,j,hd,had ▸ hsize,?_⟩
  apply to_chart hp ho hpn (a:=a.toNat) (by nlinarith) (by omega) had (b:=b) (c:=c)
    (x:=x) (y:=y) (by omega) (by omega) hbo
  · have hh := Int.natCast_dvd_natCast.mpr hbd
    rwa [Int.toNat_of_nonneg hb] at hh
  · rw [Int.toNat_of_nonneg ha.le];linarith
  · rw [Int.toNat_of_nonneg ha.le]
    linear_combination 4*a*hv+y^2*hdisc

-- The signed sums of binary logarithms have mean zero and explicit second moment.
private def balance (w : ℕ → ℝ) (S T : Finset ℕ) :=
  (∑ q ∈ S, w q) - 2*∑ q ∈ T, w q

private theorem moments (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ T ∈ S.powerset, balance w S T) = 0 ∧
    (∑ T ∈ S.powerset, (balance w S T)^2) =
      (2:ℝ)^S.card*∑ q ∈ S, (w q)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [balance]
  | @insert p S hp ih =>
    have h1 (T : Finset ℕ) : balance w (insert p S) T = balance w S T + w p := by
      unfold balance
      rw [sum_insert hp]
      ring
    have h2 (T : Finset ℕ) (hT : T ∈ S.powerset) :
        balance w (insert p S) (insert p T) = balance w S T - w p := by
      rw [h1]
      unfold balance
      rw [sum_insert (notMem_mono (mem_powerset.mp hT) hp)]
      ring
    constructor
    · rw [sum_powerset_insert hp,← sum_add_distrib]
      calc
        _ = ∑ T ∈ S.powerset, 2 * balance w S T := by
          apply sum_congr rfl
          intro T hT
          rw [h2 T hT,h1]
          ring
        _ = _ := by rw [← mul_sum,ih.1,mul_zero]
    · rw [sum_powerset_insert hp,← sum_add_distrib]
      calc
        _ = ∑ T ∈ S.powerset, (2 * (balance w S T)^2 + 2*(w p)^2) := by
          apply sum_congr rfl
          intro T hT
          rw [h2 T hT,h1]
          ring
        _ = _ := by
          rw [sum_add_distrib,← mul_sum,ih.2,sum_const,nsmul_eq_mul,card_powerset,
            card_insert_of_notMem hp,sum_insert hp,pow_succ]
          push_cast
          ring

private theorem balance_sum (w : ℕ → ℝ) (S : Finset ℕ) (hs : S.Nonempty) :
    (∑ T ∈ S.powerset, max (balance w S T) 0) ≤
      (2:ℝ)^(S.card-1)*Real.sqrt (∑ q ∈ S, (w q)^2) := by
  have hc := sum_mul_sq_le_sq_mul_sq S.powerset (fun _ => (1:ℝ)) (fun T => |balance w S T|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat,(moments w S).2] at hc
  have h : (∑ T ∈ S.powerset, |balance w S T|) ≤
      (2:ℝ)^S.card*Real.sqrt (∑ q ∈ S, (w q)^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hc]
  have he : 2*(∑ T ∈ S.powerset, max (balance w S T) 0) =
      ∑ T ∈ S.powerset, |balance w S T| := by
    conv_rhs => rw [← add_zero (∑ T ∈ S.powerset, |balance w S T|),← (moments w S).1]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    rcases le_total (balance w S T) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h];ring
    · rw [max_eq_left h,abs_of_nonneg h];ring
  have h2 : (2:ℝ)^S.card=2*2^(S.card-1) := by
    conv_lhs => rw [show S.card=S.card-1+1 by have := card_pos.mpr hs;omega,pow_succ']
  rw [h2] at h
  linarith

-- Group each fibre by exponent. The largest exponent controls its whole weight.
private theorem aggregate {m X d : ℕ} (hm : 0 < m) (hX : 0 < X)
    (hd : 0 < d) (ho : Odd d) (P : Finset ℕ)
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X ∧ m < i^2)
    (hr : ∀ i ∈ P, ∃ j : ℕ, 2*(d*2^j)^2 ≤ m ∧ chart m d j i) :
    (P.card : ℝ) ≤ max ((Real.log m - 2*Real.log d) / Real.log 2) 0 *
      (Real.pi*X/Real.sqrt m) := by
  classical
  let V := Real.pi*X/Real.sqrt m
  have hv : 0 ≤ V := by dsimp [V]; positivity
  rcases P.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; exact mul_nonneg (le_max_right ..) hv
  choose! j hj hc using hr
  obtain ⟨k,hk,hmax⟩ := exists_max_image P j h
  let F (u : ℕ) := P.filter (fun i => j i=u)
  have he : P.card = ∑ u ∈ range (j k+1), (F u).card :=
    card_eq_sum_card_fiberwise (f:=j) (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hmax i hi)))
  have count (u : ℕ) : ((F u).card : ℝ) ≤ (if u=0 then (1:ℝ) else 2)*V := by
    refine chart_count hm hX hd ho (F u) ?_ ?_
    · intro i hi
      obtain ⟨hi',hu⟩ := mem_filter.mp hi
      subst u
      obtain ⟨hi1,hi2,hi3,hi4⟩ := hp i hi'
      exact ⟨hi1,hi2,hi3,hi4,by nlinarith [hj i hi']⟩
    · intro i hi
      obtain ⟨hi',hu⟩ := mem_filter.mp hi
      subst u
      exact hc i hi'
  have hcount : (P.card : ℝ) ≤ (1+2*(j k:ℝ))*V := by
    rw [he,Nat.cast_sum]
    refine (sum_le_sum (fun u _ => count u)).trans_eq ?_
    rw [sum_range_succ']
    simp
    ring
  have hl : 1+2*(j k:ℝ) ≤ (Real.log m - 2*Real.log d)/Real.log 2 := by
    have hh : 2*((d:ℝ)*2^(j k))^2 ≤ m := by exact_mod_cast hj k hk
    have hs := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow] at hs
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    push_cast at hs
    linarith
  exact hcount.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left hl) hv)

private theorem bits_log {n : ℕ} (hs : Squarefree n) :
    (∑ p ∈ n.primeFactors, Real.log (p:ℝ)/Real.log 2) = Real.log n / Real.log 2 := by
  rw [← sum_div,← Real.log_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  intro p hp
  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

-- Assign a chart to each prime, then add the bounds over the prime subsets of m.
theorem count_split_mod7 {m X : ℕ} (hm : 1652555776 ≤ m) (hsq : Squarefree m)
    (h8 : m % 8 = 7) (ht : IsTerm m) (hX : 0 < X) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    (P.card : ℝ) ≤ Real.pi * ((2 ^ (m.primeFactors.card - 1) : ℝ) *
      Real.sqrt (∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2)) *
      ((X : ℝ) / Real.sqrt (m : ℝ)) := by
  classical
  have hc (p : ℕ) (hp : p ∈ P) := hit_chart ht hsq h8 (hP p hp).1
    (hP p hp).2.1 (hP p hp).2.2.2
  choose! d j hd hj hr using fun p hp => (hc p hp).2
  let S := m.primeFactors
  let key (i : ℕ) := (d i).primeFactors
  let F (T : Finset ℕ) := P.filter (fun i => key i=T)
  let w (p : ℕ) := Real.log (p:ℝ) / Real.log 2
  let V := Real.pi * X / Real.sqrt m
  have hV : 0 ≤ V := by dsimp [V];positivity
  have he : P.card = ∑ T ∈ S.powerset, (F T).card :=
    card_eq_sum_card_fiberwise (f:=key) (fun i hi =>
      mem_powerset.mpr (Nat.primeFactors_mono (hd i hi) hsq.ne_zero))
  have bound (T : Finset ℕ) :
      ((F T).card : ℝ) ≤ max (balance w S T) 0 * V := by
    rcases (F T).eq_empty_or_nonempty with h|⟨k,hk⟩
    · rw [h,card_empty,Nat.cast_zero];exact mul_nonneg (le_max_right ..) hV
    obtain ⟨hk,htk⟩ := mem_filter.mp hk
    have hdk := hsq.squarefree_of_dvd (hd k hk)
    have hodd : Odd (d k) := by
      have hnd : ¬2 ∣ d k := fun h => by have := h.trans (hd k hk);omega
      rw [Nat.odd_iff]
      omega
    have hb : balance w S T = (Real.log m - 2*Real.log (d k))/Real.log 2 := by
      rw [← htk]
      unfold balance w S key
      rw [bits_log hsq,bits_log hdk]
      ring
    rw [hb]
    apply aggregate ht.1 hX (Nat.pos_of_ne_zero hdk.ne_zero) hodd
    · intro i hi
      have hi' := (mem_filter.mp hi).1
      exact ⟨(hP i hi').1,(hP i hi').2.1,(hP i hi').2.2.1,(hc i hi').1⟩
    · intro i hi
      obtain ⟨hi,hti⟩ := mem_filter.mp hi
      have heq : d k = d i := by
        have h1 := Nat.prod_primeFactors_of_squarefree hdk
        have h2 := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (hd i hi))
        have hh : (d k).primeFactors = (d i).primeFactors := htk.trans hti.symm
        exact h1.symm.trans ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hh).trans h2)
      rw [heq]
      exact ⟨j i,hj i hi,hr i hi⟩
  have hS : S.Nonempty := by
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpm,hsq.ne_zero⟩⟩
  rw [he,Nat.cast_sum]
  refine (sum_le_sum (fun T _ => bound T)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (balance_sum w S hS) hV).trans_eq ?_
  dsimp only [V,S,w]
  ring

end
end A309129Mod7

namespace A309129Param
open OMA.S_oeis_a309129 Finset
open scoped Classical BigOperators

noncomputable section

-- The odd part of each reduced leading coefficient is supported on the discriminant.
private theorem ramified {m x u y : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (hu : u ∣ m+x^2) (h4 : ¬4 ∣ u) (h2 : 2 ∣ u → 2 ∣ y) (hxy : x ∣ y)
    (hpr : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u → p*p ≤ m) : u ∣ y := by
  have aux (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ u) : p ∣ x := by
    have hh := hd.trans hu
    have hpm : p ∣ m := by
      by_contra hn
      apply ht.2 p hp hne (hpr p hp hne hd) hn
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hh
      push_cast at h ⊢
      exact ⟨(x : ZMod p), by rw [← sq]; linear_combination -h⟩
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
  have su : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    by_cases h : p = 2
    · subst p
      exact h4 hd
    have hpx := aux p hp h ((dvd_mul_right p p).trans hd)
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    have hh : p*p ∣ x^2 := by rw [sq]; exact mul_dvd_mul hpx hpx
    exact (Nat.dvd_add_left hh).mp (hd.trans hu)
  have he : u = Nat.gcd u y := by
    apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
    intro p hp
    refine ⟨fun h => Nat.dvd_gcd h ?_,fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
    by_cases hne : p = 2
    · subst p
      exact h2 h
    exact (aux p hp hne h).trans hxy
  exact he ▸ Nat.gcd_dvd_right u y

-- When c is odd, reflect the root in A before doubling the leading coefficient.
private theorem lift_two {m : ℕ} (hm : m%8=7) (j : ℕ) :
    ∃ b c : ℕ, Odd b ∧ b ≤ 2^(j+1) ∧ m+b^2=4*2^(j+1)*c := by
  induction j with
  | zero =>
    exact ⟨1,m/8+1,by decide,by decide,by norm_num;omega⟩
  | succ j ih =>
    obtain ⟨b,c,hb,hb',hc⟩ := ih
    let A : ℕ := 2^(j+1)
    have h2 : 2 ∣ A := dvd_pow_self _ (by omega)
    change b ≤ A at hb'
    change m+b^2=4*A*c at hc
    rw [pow_succ]
    change ∃ x y : ℕ, Odd x ∧ x ≤ A*2 ∧ m+x^2=4*(A*2)*y
    by_cases h : 2 ∣ c
    · obtain ⟨u,hu⟩ := h
      exact ⟨b,u,hb,by omega,by rw [hc,hu];ring⟩
    rw [Nat.odd_iff] at hb
    let x := 2*A-b
    have hx : x+b=2*A := by dsimp [x];omega
    have hc' : 2 ∣ c+A-b := by omega
    obtain ⟨u,hu⟩ := hc'
    have huv : c+A=b+2*u := by omega
    refine ⟨x,u,Nat.odd_iff.mpr (by omega),by omega,?_⟩
    nlinarith only [hc,congrArg (fun z => z^2) hx,congrArg (fun z => z*b) hx,
      congrArg (fun z => z*A) huv]

theorem dyadic {m : ℕ} (hm : 7392 < m) (hm' : m ≤ 86000000000000)
    (hs : Squarefree m) (h8 : m%8=7) (ht : IsTerm m) :
    ∃ j t u v : ℕ, 6 ≤ j ∧ j ≤ 23 ∧ t ≤ j ∧ Odd u ∧ Odd v ∧
      (2^j)^2 ≤ m ∧ m < 4*(2^j)^2 ∧ u*v ≤ 2^j ∧
      m+(u*v)^2=4*2^j*2^t*u := by
  let j := Nat.log 4 m
  have h1 : 4^j ≤ m := Nat.pow_log_le_self _ (by omega)
  have h2 : m < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1<4) _
  have hj : 6 ≤ j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<4) (show j+1 ≤ 6 by omega)
    omega
  have hj' : j ≤ 23 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<4) (show 24 ≤ j by omega)
    omega
  let A : ℕ := 2^j
  have ha : 0 < A := by dsimp [A];positivity
  have he : 4^j=A^2 := by dsimp [A];rw [← pow_mul,mul_comm,pow_mul];norm_num
  rw [pow_succ',he] at h2
  rw [he] at h1
  obtain ⟨b,c,hb,hb',hc⟩ := lift_two h8 (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hb' hc
  change b ≤ A at hb'
  change m+b^2=4*A*c at hc
  have hc0 : c ≠ 0 := by intro h;rw [h] at hc;omega
  have hca : 4*c ≤ 5*A := by
    by_contra! h
    nlinarith
  have hc2 : c^2 ≤ m := by
    rcases le_total c A with h|h
    · nlinarith
    · nlinarith
  obtain ⟨t,u,ho,hcu⟩ := Nat.exists_eq_two_pow_mul_odd hc0
  have htu : 2^t ≤ c := Nat.le_of_dvd (by omega) ⟨u,hcu⟩
  have htj : t ≤ j := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show j+1 ≤ t by omega)
    rw [pow_succ] at hh
    change A*2 ≤ 2^t at hh
    omega
  have hu : u ∣ c := ⟨2^t,by rw [hcu,mul_comm]⟩
  have hu' : u ∣ m+b^2 := by rw [hc];exact hu.trans (dvd_mul_left _ _)
  have hu2 : ¬2 ∣ u := by rw [Nat.odd_iff] at ho;omega
  have hub : u ∣ b := by
    refine ramified ht hs hu' (fun h => hu2 (dvd_trans (by decide : 2 ∣ 4) h))
      (fun h => (hu2 h).elim) (dvd_refl _) ?_
    intro p _ _ h
    have := Nat.le_of_dvd (show 0<c by omega) (h.trans hu)
    nlinarith
  obtain ⟨v,hv⟩ := hub
  rw [hv] at hb hb' hc
  refine ⟨j,t,u,v,hj,hj',htj,ho,(Nat.odd_mul.mp hb).2,h1,h2,hb',?_⟩
  rw [hc,hcu,mul_assoc]
  dsimp [A]
  ring

end
end A309129Param

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A003171DetBridge

open Finset Real A004432DetComparison A004432PrimeMass

/-- Tightened determinant error bound using `4096 <= R` (`sqrt R >= 64`). -/
private theorem determinant_errors_half {R S I : ℝ} (hR : 4096 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 2 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 64 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 2 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- Elementary `log p <= k * log 2 + p / 2^k - 1` helper for fixed prime upper bounds. -/
private theorem log_le_pow2 {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Real.log p ≤ (k : ℝ) * Real.log 2 + p / (2 : ℝ) ^ k - 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp h2k)
  rw [Real.log_div hp.ne' h2k.ne', Real.log_pow] at h1
  linarith

/-- For every `p >= 37`, `log p / p <= 1 / 10`. -/
private theorem weight_le_one_tenth {p : ℕ} (hp : 37 ≤ p) : weight p ≤ 1 / 10 := by
  unfold weight
  have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp0]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / 37 by positivity)
  rw [Real.log_div hp0.ne' (by norm_num)] at h1
  have h37 := log_le_pow2 (show (0 : ℝ) < 37 by norm_num) 5
  have h2 := Real.log_two_lt_d9
  norm_num at h37
  linarith

/-- Sum of `log p / p` over the first 11 primes `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}` is `<= 2.45`. -/
private theorem small_ramified_sum :
    (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), weight p) ≤ 2.45 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w2 : weight 2 ≤ 0.3466 := by unfold weight; norm_num; linarith
  have w3 : weight 3 ≤ 0.379 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 3 by norm_num) 2; norm_num at h ⊢; linarith
  have w5 : weight 5 ≤ 0.328 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  have w7 : weight 7 ≤ 0.280 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  have w11 : weight 11 ≤ 0.224 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  have w13 : weight 13 ≤ 0.199 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  have w17 : weight 17 ≤ 0.167 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  have w19 : weight 19 ≤ 0.156 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  have w23 : weight 23 ≤ 0.139 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 23 by norm_num) 5; norm_num at h ⊢; linarith
  have w29 : weight 29 ≤ 0.117 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  have w31 : weight 31 ≤ 0.111 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith

open Classical in
/-- When `D` has at most 11 distinct odd prime factors, the exceptional (ramified) weight is `<= 3.65`. -/
private theorem exceptional_weight_small_omega {D R : ℕ} (hD : 0 < D)
    (hr : ((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 11) :
    (∑ p ∈ (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) ≤ 3.65 := by
  classical
  let E := (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p)
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
  have hEsub : E ⊆ insert 2 ((Nat.primeFactors D).filter (· ≠ 2)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime : p.Prime := (Nat.mem_primesLE.mp hp'.1).2
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, hD.ne'⟩, h2⟩
      by_contra hnd
      have hp2 : 2 < p := by have := hprime.two_le; omega
      have hne0 : (-(D : ZMod p)) ≠ 0 := by
        intro hz
        have hzero : (D : ZMod p) = 0 := neg_eq_zero.mp hz
        exact hnd ((ZMod.natCast_eq_zero_iff D p).mp hzero)
      by_cases hsq : IsSquare (-(D : ZMod p))
      · obtain ⟨t, ht⟩ := hsq
        have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; exact hne0 ht
        apply hp'.2.2
        refine ⟨hprime, hp2, t, ht0, ?_⟩
        rw [sq, ← ht, neg_add_cancel]
      · apply hp'.2.1
        intro r hr
        apply hsq
        refine ⟨r, ?_⟩
        rw [← sq]
        simpa using hr.symm
  have hEcard : E.card ≤ 12 := by
    calc E.card ≤ (insert 2 ((Nat.primeFactors D).filter (· ≠ 2))).card := Finset.card_le_card hEsub
      _ ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 12 := by omega
  have hsplit : (∑ p ∈ E, weight p) = (∑ p ∈ E.filter (· ∈ S), weight p) +
      (∑ p ∈ E.filter (· ∉ S), weight p) := (Finset.sum_filter_add_sum_filter_not E (· ∈ S) weight).symm
  have h1 : (∑ p ∈ E.filter (· ∈ S), weight p) ≤ ∑ p ∈ S, weight p :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have h2 : (∑ p ∈ E.filter (· ∉ S), weight p) ≤ 1.2 := by
    have hge37 : ∀ p ∈ E.filter (· ∉ S), 37 ≤ p := by
      intro p hp
      obtain ⟨hpE, hpS⟩ := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpE).1).2
      by_contra! hlt
      have hmem : ∀ q : ℕ, q < 37 → q.Prime → q ∈ S := by decide
      exact hpS (hmem p hlt hpr)
    calc (∑ p ∈ E.filter (· ∉ S), weight p)
        ≤ ∑ _p ∈ E.filter (· ∉ S), ((1 : ℝ) / 10) :=
          Finset.sum_le_sum fun p hp => weight_le_one_tenth (hge37 p hp)
      _ = ((E.filter (· ∉ S)).card : ℝ) * (1 / 10) := by simp
      _ ≤ 12 * (1 / 10) := by
          have hc : ((E.filter (· ∉ S)).card : ℝ) ≤ 12 := by
            exact_mod_cast (Finset.card_filter_le E (· ∉ S)).trans hEcard
          linarith
      _ = 1.2 := by norm_num
  have hS := small_ramified_sum
  linarith

private theorem split_to_int {n p : ℕ} (hs : Split n p) :
    p.Prime ∧ p ≠ 2 ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, r, hr0, heq⟩ := hs
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hp, by omega, (r.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hr0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq

private theorem log_ge_22_5 {D : ℕ} (hD : 1652555776 ≤ D) :
    22.5 ≤ Real.log ((4 * D : ℕ) : ℝ) := by
  have hge : (2 : ℝ) ^ 32 * (3 / 2 : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by
    have : 6442450944 ≤ 4 * D := by omega
    have hR : (6442450944 : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlog := Real.log_le_log (by positivity) hge
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hlog
  have h2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have hinv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have hneg : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hcast : ((4 * D : ℕ) : ℝ) = 4 * (D : ℝ) := by push_cast; ring
  norm_num at hlog
  rw [← hcast] at hlog
  linarith

/-- Core analytic contradiction for `D >= 1,652,555,776` with zero odd split primes `< sqrt(D)/2`
and angular split-prime count `P(X) <= pi * h * X / sqrt(D)` for `X >= sqrt(D)/4`, under either
`(r <= 11 ∧ h * 28 * log(4D) <= sqrt(D))` or `h * 32 * log(4D) <= sqrt(D)`. -/
theorem contra_large_3171 {D h : ℕ} (hD : 1652555776 ≤ D) (_hh : 0 < h)
    (hno_small : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < D →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ)))
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)))
    (hbound : (((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 11 ∧
                (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ)) ∨
              (h : ℝ) * 32 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ)) : False := by
  classical
  let q := 4 * D
  let s := Real.sqrt (D : ℝ)
  let t := Real.log (q : ℝ)
  have hD0 : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDR
  have hDq : D ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hD0.trans_le hDq) (by decide)
  have hDqR : (D : ℝ) ≤ q := by exact_mod_cast hDq
  have hs40k : (40000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 40000 ^ 2 ≤ D by omega))
  have hsN : s ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
  have hlowR : s ≤ ((q ^ 4 : ℕ) : ℝ) := hsN.trans (by exact_mod_cast hDq.trans hq4)
  have he : Real.exp 1 ≤ s / 2 := by linarith [Real.exp_one_lt_three]
  have he' : Real.exp 1 ≤ ((q ^ 4 : ℕ) : ℝ) := by linarith
  have ht : 22.5 ≤ t := by simpa [t, q] using log_ge_22_5 hD
  have ht0 : 0 < t := by linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- Unified helper given C in {28, 32} and B = pi / (C * t):
  have habel_of_C : ∀ {C : ℝ}, 0 < C → (h : ℝ) * C * t ≤ s →
      ∀ {a b : ℝ}, s / 2 ≤ a → a ≤ b →
      splitInterval D ⌊a⌋₊ ⌊b⌋₊ ≤ (Real.pi / (C * t)) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
    intro C hC hCs a b ha hab
    have hae : Real.exp 1 ≤ a := he.trans ha
    have hEq : splitInterval D ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd D k := rfl
    rw [hEq]
    have hB := A004432Spacing.affine_weight_bound (A004432Spacing.splitInd D)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num)
      (A := 0) (B := Real.pi / (C * t)) hae hab (by
        intro u hu
        have hu0 : 0 < u := (Real.exp_pos 1).trans_le (hae.trans hu.1)
        have hfl_ge : s / 4 ≤ (⌊u⌋₊ : ℝ) := by
          have hlt := Nat.lt_floor_add_one u
          linarith [ha, hu.1, hs40k]
        let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit D)
        have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
        have H := hcard ⌊u⌋₊ hfl_ge P
          (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
            (hP p hp).2.2.2⟩)
        have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd D k) = (P.card : ℝ) := by
          simp [A004432Spacing.splitInd, P, Finset.sum_boole]
        rw [hc, zero_add]
        have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
        have hstep1 : Real.pi * (h : ℝ) * ((⌊u⌋₊ : ℝ) / s) ≤ Real.pi * (h : ℝ) * (u / s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfl_le hs0.le) (by positivity)
        have hstep2 : Real.pi * (h : ℝ) * (u / s) ≤ Real.pi / (C * t) * u := by
          have hCt : 0 < C * t := by positivity
          rw [show Real.pi * (h : ℝ) * (u / s) = (Real.pi * u) * ((h : ℝ) / s) by ring,
              show Real.pi / (C * t) * u = (Real.pi * u) * (1 / (C * t)) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ hs0 hCt, one_mul]
          linarith
        exact H.trans (hstep1.trans hstep2))
    simpa [zero_mul, zero_add] using hB
  -- Auxiliary inert prime R in (q^4, q^5] works as soon as h * 28 * t <= s (true in BOTH branches!):
  have h28 : (h : ℝ) * 28 * t ≤ s := by
    rcases hbound with ⟨_, h1⟩ | h2
    · exact h1
    · have : (0 : ℝ) ≤ (h : ℝ) * t := by positivity
      linarith
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by
    rw [Nat.cast_pow, Real.log_pow]
  have h45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hSaux := habel_of_C (C := 28) (by norm_num) h28 (by linarith) h45R
  rw [Nat.floor_natCast, Nat.floor_natCast, hlogpow, hlogpow] at hSaux
  have h45_cast : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45_cast.1, h45_cast.2] at hSaux
  have hSaux_lt : splitInterval D (q ^ 4) (q ^ 5) < t - 23 / 6 := by
    have hcoeff : Real.pi / (28 * t) ≤ 3.1416 / (28 * t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have hpos : 0 ≤ 4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hpos
    have hsimp : 3.1416 / (28 * t) * (4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2) =
        3.1416 / 28 * (4 + 9 / 2 * t) := by field_simp; ring
    linarith
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA : 5 * t - 7 / 3 < total (q ^ 5) := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hB : total (q ^ 4) < 4 * t + 3 / 2 := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hgap : splitInterval D (q ^ 4) (q ^ 5) < total (q ^ 5) - total (q ^ 4) := by linarith only [hSaux_lt, hA, hB]
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ :
      ∃ R, R.Prime ∧ Inert D R ∧ q ^ 4 < R ∧ R ≤ q ^ 5 := by
    by_contra hno
    have hfull := full_interval_of_no_inert hD0 (hDq.trans hq4) h2q hno
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := Real.log (R : ℝ)
  let I := inertMass D R
  let L := ⌊s / 2⌋₊
  let S := splitInterval D L R
  have hRlow : 4096 ≤ R := by
    have hq_ge : 4096 ≤ q := by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q ^ 4 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0 < ((q ^ 4 : ℕ) : ℝ) by
    exact_mod_cast hD0.trans_le (hDq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4 * t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5 * t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_half (show (4096 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total D R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * D) R = I := by
      change inertMass ((4 * D) / 4) R = inertMass D R
      rw [show (4 * D) / 4 = D by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ D) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, q, A004432Det.Sof] using bound
  -- Zero small split primes below L:
  have hsmall_empty : (Icc 0 L).filter (Split D) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hs
    obtain ⟨hpr, ho, ht'⟩ := split_to_int hs
    have hpL : p ≤ L := (Finset.mem_Icc.mp hp).2
    have hpR' : (p : ℝ) ≤ s / 2 :=
      (show (p : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
    have h4leR : (4 : ℝ) * (p : ℝ) ^ 2 ≤ (D : ℝ) := by
      have hsq : (2 * (p : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Real.sq_sqrt hDR.le] at hsq
      linarith
    have h4leN : 4 * p ^ 2 ≤ D := by exact_mod_cast h4leR
    have h4ne : 4 * p ^ 2 ≠ D := by
      intro heq
      obtain ⟨u, hnd, hd'⟩ := ht'
      have hpn : (p : ℤ) ∣ (D : ℤ) := by
        rw [← heq]; push_cast; exact ⟨4 * (p : ℤ), by ring⟩
      have hpu2 : (p : ℤ) ∣ u ^ 2 := by
        have := dvd_sub hd' hpn; simpa using this
      exact hnd ((Int.prime_iff_natAbs_prime.mpr (by simpa using hpr)).dvd_of_dvd_pow hpu2)
    exact hno_small p hpr ho (lt_of_le_of_ne h4leN h4ne) ht'
  have htotal_decomp : total R ≤ I + S +
      ∑ p ∈ (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p := by
    let P := Nat.primesLE R
    have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert D), weight p) +
        (∑ p ∈ P.filter (Split D), weight p) + (∑ p ∈ P.filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      by_cases hi : Inert D p <;> by_cases hs : Split D p <;> simp [hi, hs, hw]
    have hsplit_sub : P.filter (Split D) ⊆ (Ioc L R).filter (Split D) := by
      intro p hp
      simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
      by_cases hL : L < p
      · exact ⟨⟨hL, hp.1.1⟩, hp.2⟩
      · exfalso
        have hmem : p ∈ (Icc 0 L).filter (Split D) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hp.2⟩
        rw [hsmall_empty] at hmem
        exact Finset.notMem_empty p hmem
    have hsplit_le : (∑ p ∈ P.filter (Split D), weight p) ≤ S := by
      change (∑ p ∈ P.filter (Split D), weight p) ≤ splitInterval D L R
      rw [split_interval_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hIeq : (∑ p ∈ P.filter (Inert D), weight p) = I := rfl
    have hteq : (∑ p ∈ P, weight p) = total R := rfl
    rw [hIeq, hteq] at hcover
    linarith only [hcover, hsplit_le]
  -- Bound log(s/2) cleanly: 0.4 * t <= log(s/2) <= t / 2
  have hlogs_eq : Real.log (s / 2) = t / 2 - 2 * Real.log 2 := by
    dsimp [t, q, s]
    have hmul : ((4 * D : ℕ) : ℝ) = (4 : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hmul, Real.log_mul (by norm_num) hDR.ne', Real.log_div hs0.ne' (by norm_num),
        Real.log_sqrt hDR.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlogs_lo : 0.4 * t ≤ Real.log (s / 2) := by linarith
  have hlogs_hi : Real.log (s / 2) ≤ t / 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  -- Concave quadratic chord bound on [4t, 5t]: y^2 <= (9y - 20t)*t
  have hchord : y ^ 2 ≤ (9 * y - 20 * t) * t := by nlinarith
  have hnum_ub : Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2 ≤
      t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2 := by
    have hsq_lo : (0.4 * t) ^ 2 ≤ Real.log (s / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogs_lo 2
    linarith
  have hsplit_of_C : ∀ {C : ℝ}, 0 < C → (h : ℝ) * C * t ≤ s →
      S ≤ (3.1416 / C) * (1 / 2 + (9 * y - 20.16 * t) / 2) := by
    intro C hC hCs
    have hSc := habel_of_C hC hCs (le_refl _) (show s / 2 ≤ (R : ℝ) by linarith)
    rw [Nat.floor_natCast] at hSc
    have hnonneg : 0 ≤ Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2 := by
      have : Real.log (s / 2) ^ 2 ≤ y ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have hcoeff : Real.pi / (C * t) ≤ 3.1416 / (C * t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have h1 : S ≤ 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2) := by
      calc S ≤ Real.pi / (C * t) * (Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2) := hSc
        _ ≤ 3.1416 / (C * t) * (Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
        _ ≤ 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hnum_ub (by positivity)
    have hsimp : 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2) =
        (3.1416 / C) * (1 / 2 + (9 * y - 20.16 * t) / 2) := by field_simp; ring
    linarith
  have hpR1 : y - 7 / 3 < total R := hpR.1
  rcases hbound with ⟨hr11, hC28⟩ | hC32
  · have hS28 := hsplit_of_C (C := 28) (by norm_num) hC28
    have hW := exceptional_weight_small_omega (R := R) hD0 hr11
    linarith only [hpR1, htotal_decomp, hdet, herr, hW, hS28, hyhi, ht, hlog2]
  · have hS32 := hsplit_of_C (C := 32) (by norm_num) hC32
    have hW := exceptional_weight hD0 R
    change (∑ p ∈ (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) ≤ Real.log (D : ℝ) / 4 + 1 at hW
    have hlogD : Real.log (D : ℝ) ≤ t := Real.log_le_log hDR hDqR
    linarith only [hpR1, htotal_decomp, hdet, herr, hW, hlogD, hS32, hyhi, ht, hlog2]

end A003171DetBridge

namespace A309129HighR

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))

private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

private structure QRRow where
  p : ℕ
  depth : ℕ
  mqr : ℕ
  mnqr : ℕ
  deriving DecidableEq

private def ValidQRRow (d : QRRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 4 * d.p ^ 2 < 86000000000001 ∧ 512 + d.p ≤ d.p * 2 ^ d.depth ∧
  (∀ r : Fin d.p, d.mqr.testBit r.val = false ↔ (0 < r.val ∧ ∃ t : Fin d.p, (t.val ^ 2) % d.p = r.val)) ∧
  (∀ r : Fin d.p, d.mnqr.testBit r.val = false ↔ (0 < r.val ∧ d.mqr.testBit r.val = true))

private instance (d : QRRow) : Decidable (ValidQRRow d) := by unfold ValidQRRow; infer_instance

private def qrRows30 : List QRRow := [
  ⟨3, 8, 5, 3⟩,
  ⟨5, 7, 13, 19⟩,
  ⟨7, 7, 105, 23⟩,
  ⟨11, 6, 1477, 571⟩,
  ⟨13, 6, 2533, 5659⟩,
  ⟨17, 5, 23785, 107287⟩,
  ⟨19, 5, 324877, 199411⟩,
  ⟨23, 5, 8047777, 340831⟩,
  ⟨29, 5, 204397837, 332473075⟩,
  ⟨31, 5, 1843574857, 303908791⟩,
  ⟨37, 4, 41370444133, 96068509339⟩,
  ⟨41, 4, 328519579849, 1870503675703⟩,
  ⟨43, 4, 5117392458157, 3678700564051⟩,
  ⟨47, 4, 136111353015329, 4626135339999⟩,
  ⟨53, 4, 3697175711994157, 5310023542746835⟩,
  ⟨59, 4, 420134283961986373, 156326468341437115⟩,
  ⟨61, 4, 642916798280633797, 1662926210933060155⟩,
  ⟨67, 4, 85765845717156641197, 61808106872519771731⟩,
  ⟨71, 4, 2341131200001827039361, 20052041432995567487⟩,
  ⟨73, 4, 384875580742593342625, 9059857384996697084767⟩,
  ⟨79, 3, 514530376159922758013129, 89932533647391829339959⟩,
  ⟨83, 3, 6760295319107447612563813, 2911111237809585785085595⟩,
  ⟨89, 3, 92163013807473543562719433, 526807005835216593886842679⟩,
  ⟨97, 3, 6380052750319376475725948065, 152076272278209298711361952607⟩,
  ⟨101, 3, 984868415575749434490170416525, 1550432784880709368503235994227⟩,
  ⟨103, 3, 8380836455856367035149074832489, 1760368345969468176824550810519⟩,
  ⟨107, 3, 112179985842924846443223265477093, 50079290986288516948354744811035⟩,
  ⟨109, 3, 176014145500707040523653282164037, 473022961816146413042658758988475⟩,
  ⟨113, 3, 1797644397492755318821822240789609, 8586949319576899938239170417650583⟩,
  ⟨127, 3, 139350668167779336761820312993065358569, 30790515292689894969866990722818747159⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev qrRows30_cert : qrRows30.all (fun d => decide (ValidQRRow d)) = true := by
  decide +kernel

private abbrev qrRow_valid (d : QRRow) (hd : d ∈ qrRows30) : ValidQRRow d :=
  of_decide_eq_true ((List.all_eq_true.mp qrRows30_cert) d hd)

private lemma int_split_of_qr_bit {L q : ℕ} {d : QRRow} (h : ValidQRRow d)
    (hL : L % d.p ≠ 0)
    (hbit : (if d.mqr.testBit (d.p - L % d.p) = false then d.mqr else d.mnqr).testBit (q % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ 4 * d.p ^ 2 < 86000000000001 ∧
      ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + ((L * q : ℕ) : ℤ) := by
  obtain ⟨hp, ho, h4, _, hmqr, hmnqr⟩ := h
  have : Fact d.p.Prime := ⟨hp⟩
  let a : ℕ := d.p - L % d.p
  have ha_lt : a < d.p := by
    have := Nat.mod_lt L hp.pos
    dsimp [a]; omega
  have ha_pos : 0 < a := by
    have := Nat.mod_lt L hp.pos
    dsimp [a]; omega
  have ha_mod : (a : ZMod d.p) = -(L : ZMod d.p) := by
    have h1 : a + L % d.p = d.p := by have := Nat.mod_lt L hp.pos; dsimp [a]; omega
    have h2 : ((a + L % d.p : ℕ) : ZMod d.p) = 0 := by rw [h1, ZMod.natCast_self]
    have h3 : ((L % d.p : ℕ) : ZMod d.p) = (L : ZMod d.p) := ZMod.natCast_mod L d.p
    push_cast at h2
    rw [h3] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have ha_nz : (a : ZMod d.p) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff a d.p).mp hz
    exact absurd (Nat.le_of_dvd ha_pos this) (not_le_of_gt ha_lt)
  have hsq_prod : ∃ u : ZMod d.p, u ≠ 0 ∧ u ^ 2 = (a : ZMod d.p) * (q : ZMod d.p) := by
    cases hLbit : d.mqr.testBit a with
    | false =>
      have hbit' : d.mqr.testBit (q % d.p) = false := by
        simpa only [a, hLbit, ↓reduceIte] using hbit
      obtain ⟨_, t1, ht1⟩ := (hmqr ⟨a, ha_lt⟩).mp hLbit
      obtain ⟨hqpos, t2, ht2⟩ := (hmqr ⟨q % d.p, Nat.mod_lt _ hp.pos⟩).mp hbit'
      dsimp only at hqpos
      have ht1Z : ((t1.val : ZMod d.p) ^ 2) = (a : ZMod d.p) := by
        have h' : ((t1.val ^ 2 % d.p : ℕ) : ZMod d.p) = (a : ZMod d.p) := by rw [ht1]
        rw [ZMod.natCast_mod] at h'
        simpa using h'
      have ht2Z : ((t2.val : ZMod d.p) ^ 2) = (q : ZMod d.p) := by
        have h' : ((t2.val ^ 2 % d.p : ℕ) : ZMod d.p) = ((q % d.p : ℕ) : ZMod d.p) := by rw [ht2]
        rw [ZMod.natCast_mod, ZMod.natCast_mod] at h'
        simpa using h'
      have hq_nz : (q : ZMod d.p) ≠ 0 := by
        intro hz
        have := (ZMod.natCast_eq_zero_iff q d.p).mp hz
        exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
      refine ⟨(t1.val : ZMod d.p) * (t2.val : ZMod d.p), ?_, ?_⟩
      · intro h0
        have : ((t1.val : ZMod d.p) * (t2.val : ZMod d.p)) ^ 2 = 0 := by rw [h0]; ring
        rw [mul_pow, ht1Z, ht2Z] at this
        exact mul_ne_zero ha_nz hq_nz this
      · rw [mul_pow, ht1Z, ht2Z]
    | true =>
      have hbit' : d.mnqr.testBit (q % d.p) = false := by
        simpa only [a, hLbit, Bool.true_eq_false, ↓reduceIte] using hbit
      obtain ⟨hqpos, hqmqr⟩ := (hmnqr ⟨q % d.p, Nat.mod_lt _ hp.pos⟩).mp hbit'
      dsimp only at hqpos hqmqr
      have hq_nz : (q : ZMod d.p) ≠ 0 := by
        intro hz
        have := (ZMod.natCast_eq_zero_iff q d.p).mp hz
        exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
      have hnot_sq : ∀ x : ℕ, x < d.p → 0 < x → d.mqr.testBit x = true → ¬ IsSquare (x : ZMod d.p) := by
        intro x hxlt hxpos hxbit ⟨r, hr⟩
        have hr_eq : (r.val ^ 2) % d.p = x := by
          have hz : ((r.val ^ 2 : ℕ) : ZMod d.p) = (x : ZMod d.p) := by
            push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr]
          have hmod := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt] at hmod
          exact hmod
        have hfalse := (hmqr ⟨x, hxlt⟩).mpr ⟨hxpos, ⟨r.val, r.val_lt⟩, hr_eq⟩
        rw [hxbit] at hfalse
        exact Bool.noConfusion hfalse
      have ha_nsq : ¬ IsSquare ((a : ℤ) : ZMod d.p) := by
        simpa using hnot_sq a ha_lt ha_pos hLbit
      have hq_nsq : ¬ IsSquare (((q % d.p : ℕ) : ℤ) : ZMod d.p) := by
        simpa using hnot_sq (q % d.p) (Nat.mod_lt _ hp.pos) hqpos hqmqr
      have hla : legendreSym d.p (a : ℤ) = -1 :=
        (legendreSym.eq_neg_one_iff d.p).mpr ha_nsq
      have hlq : legendreSym d.p ((q % d.p : ℕ) : ℤ) = -1 :=
        (legendreSym.eq_neg_one_iff d.p).mpr hq_nsq
      have hlprod : legendreSym d.p ((a : ℤ) * ((q % d.p : ℕ) : ℤ)) = 1 := by
        rw [legendreSym.mul, hla, hlq]; norm_num
      have hsqZ : IsSquare (((a : ℤ) * ((q % d.p : ℕ) : ℤ) : ℤ) : ZMod d.p) :=
        (legendreSym.eq_one_iff d.p (by
          push_cast; exact mul_ne_zero ha_nz hq_nz)).mp hlprod
      obtain ⟨u, hu⟩ := hsqZ
      push_cast at hu
      refine ⟨u, ?_, by rw [sq, ← hu]⟩
      intro h0
      rw [h0, mul_zero] at hu
      exact mul_ne_zero ha_nz hq_nz hu
  obtain ⟨u, hu0, husq⟩ := hsq_prod
  rw [ha_mod, neg_mul] at husq
  refine ⟨hp, ho, h4, (u.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((u.val : ℤ) : ZMod d.p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hu0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, husq, neg_add_cancel]

private def tiledQRRows (ds : List QRRow) : List (ℕ × ℕ × ℕ × ℕ) :=
  ds.map fun d => (d.p, d.mqr, tile d.p d.mqr d.depth, tile d.p d.mnqr d.depth)

private def stepQR (L qmin : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (p, mqr, tqr, tnqr) :: rest, s =>
    if s = 0 then 0 else
    let rem := L % p
    if rem = 0 then stepQR L qmin rest s
    else
      let tmask := if mqr.testBit (p - rem) = false then tqr else tnqr
      stepQR L qmin rest (s &&& (tmask >>> (qmin % p)))

private lemma stepQR_keeps (L qmin k : ℕ) (hk : k < 512)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 86000000000001 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((L * (qmin + k) : ℕ) : ℤ))) :
    ∀ (ds : List QRRow), (∀ d ∈ ds, ValidQRRow d) →
      ∀ s : ℕ, s.testBit k = true → (stepQR L qmin (tiledQRRows ds) s).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s hs; exact hs
  | cons d rest ih =>
    intro hv s hs
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
    simp only [tiledQRRows, List.map_cons, stepQR, if_neg hs_ne]
    by_cases hrem : L % d.p = 0
    · rw [if_pos hrem]
      exact ih (fun x hx => hv x (by simp [hx])) s hs
    · rw [if_neg hrem]
      have hd := hv d (by simp)
      have hbit : (if d.mqr.testBit (d.p - L % d.p) = false then d.mqr else d.mnqr).testBit ((qmin + k) % d.p) = true := by
        cases hb : (if d.mqr.testBit (d.p - L % d.p) = false then d.mqr else d.mnqr).testBit ((qmin + k) % d.p) with
        | true => rfl
        | false =>
          obtain ⟨hp, ho, h4, ht⟩ := int_split_of_qr_bit hd hrem hb
          exact absurd ht (hno d.p hp ho h4)
      have hK : ((if d.mqr.testBit (d.p - L % d.p) = false then tile d.p d.mqr d.depth else tile d.p d.mnqr d.depth) >>> (qmin % d.p)).testBit k = true := by
        have hmod : (qmin % d.p + k) % d.p = (qmin + k) % d.p := by simp [Nat.add_mod]
        have hlt := Nat.mod_lt qmin hd.1.pos
        have hwidth := hd.2.2.2.1
        split_ifs at hbit ⊢
        · have ht := tile_keeps d.p d.mqr d.depth (qmin % d.p + k) (by omega) (by rw [hmod]; exact hbit)
          simpa [Nat.testBit_shiftRight] using ht
        · have ht := tile_keeps d.p d.mnqr d.depth (qmin % d.p + k) (by omega) (by rw [hmod]; exact hbit)
          simpa [Nat.testBit_shiftRight] using ht
      exact ih (fun x hx => hv x (by simp [hx])) _ (by simp [hs, hK])

private def oddPrimes86 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_complete :
    ∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → p ∈ oddPrimes86 := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_pw : oddPrimes86.Pairwise (· < ·) := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_gt2 : oddPrimes86.all (fun p => decide (2 < p)) = true := by decide +kernel

private def minTail : List ℕ → ℕ → ℕ
  | _, 0 => 1
  | [], _ + 1 => 0
  | p :: ps, k + 1 => p * minTail ps k

-- Key elementary comparison: if l is a suffix of oddPrimes86 (all odd primes up to 449 in order),
-- and qs is ANY strictly increasing list of odd primes all >= head(l), then minTail l qs.length <= qs.prod.
private lemma minTail_le_odd_prod :
    ∀ (l : List ℕ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ≤ 449) →
      (∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ a ∈ l, a ≤ p → p ∈ l)) →
      ∀ (qs : List ℕ),
        qs.Pairwise (· < ·) →
        (∀ q ∈ qs, q.Prime ∧ q ≠ 2) →
        (∀ a ∈ l.head?, ∀ q ∈ qs, a ≤ q) →
        minTail l qs.length ≤ qs.prod := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ qs _ _ _
    cases qs with
    | nil => simp [minTail]
    | cons _ _ => simp [minTail]
  | cons a rest ih =>
    intro hpw hle449 hcomp qs hqpw hqpr hge
    cases qs with
    | nil => simp [minTail]
    | cons q qrest =>
      simp only [List.length_cons, minTail, List.prod_cons]
      have haq : a ≤ q := hge a rfl q (by simp)
      have hpw_rest := (List.pairwise_cons.mp hpw).2
      have hqpw_rest := (List.pairwise_cons.mp hqpw).2
      have hle449_rest : ∀ x ∈ rest, x ≤ 449 := fun x hx => hle449 x (by simp [hx])
      have hcomp_rest : ∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ b ∈ rest, b ≤ p → p ∈ rest) := by
        intro p hp449 hpr ho b hb hbp
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b hb
        have hmem : p ∈ a :: rest := hcomp p hp449 hpr ho a (by simp) (by omega)
        rcases List.mem_cons.mp hmem with rfl | hrest
        · omega
        · exact hrest
      have hge_rest : ∀ b ∈ rest.head?, ∀ r ∈ qrest, b ≤ r := by
        intro b hb r hr
        cases rest with
        | nil => simp at hb
        | cons b' rest' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst b'
          have hqr : q < r := (List.pairwise_cons.mp hqpw).1 r hr
          have hb449 : b ≤ 449 := hle449_rest b (by simp)
          by_contra! hlt
          have hr449 : r ≤ 449 := by omega
          have hr_pr := hqpr r (by simp [hr])
          have hr_mem : r ∈ a :: b :: rest' := hcomp r hr449 hr_pr.1 hr_pr.2 a (by simp) (by omega)
          rcases List.mem_cons.mp hr_mem with rfl | hr_rest
          · omega
          · rcases List.mem_cons.mp hr_rest with rfl | hr'
            · omega
            · have := (List.pairwise_cons.mp hpw_rest).1 r hr'
              omega
      exact Nat.mul_le_mul haq (ih hpw_rest hle449_rest hcomp_rest qrest hqpw_rest
        (fun x hx => hqpr x (by simp [hx])) hge_rest)

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_le449 : oddPrimes86.all (fun p => decide (p ≤ 449)) = true := by decide +kernel

private def checkRangeSlices (tqr : List (ℕ × ℕ × ℕ × ℕ)) (L qmin qmax : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if qmax < qmin then true else
    let w := min 512 (qmax - qmin + 1)
    stepQR L qmin tqr (2 ^ w - 1) == 0 &&
    checkRangeSlices tqr L (qmin + 512) qmax fuel

private def checkRange (tqr : List (ℕ × ℕ × ℕ × ℕ)) (L qmin qmax : ℕ) : Bool :=
  if qmax < qmin then true else
  let width := qmax - qmin + 1
  if 16384 < width then false else
  checkRangeSlices tqr L qmin qmax 32

private def checkDFS (tqr : List (ℕ × ℕ × ℕ × ℕ)) (maxD : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, curL, lo_q =>
    let qmin := max lo_q ((86000000000001 + curL - 1) / curL)
    let qmax := maxD / curL
    checkRange tqr curL qmin qmax
  | [], _ + 1, _, _ => true
  | p :: rest, rem + 1, curL, lo_q =>
    if maxD < curL * minTail (p :: rest) (rem + 2) then true
    else
      checkDFS tqr maxD rest rem (curL * p) (p + 2) &&
      checkDFS tqr maxD rest (rem + 1) curL lo_q

private def runWindow (mult r maxD : ℕ) : Bool :=
  let tqr := tiledQRRows qrRows30
  checkDFS tqr maxD oddPrimes86 (r - 1) mult 3

private lemma checkRangeSlices_sound (L qmax : ℕ) :
    ∀ (fuel qmin q : ℕ),
      qmin ≤ q → q ≤ qmax → q < qmin + 512 * fuel →
      checkRangeSlices (tiledQRRows qrRows30) L qmin qmax fuel = true →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 86000000000001 →
        ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((L * q : ℕ) : ℤ))) →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro qmin q h1 _ h3 _ _
    omega
  | succ fuel ih =>
    intro qmin q h1 h2 h3 hchk hno
    dsimp only [checkRangeSlices] at hchk
    have hnotlt : ¬ qmax < qmin := by omega
    rw [if_neg hnotlt, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hstep, hrest⟩ := hchk
    by_cases hlt : q < qmin + 512
    · let k := q - qmin
      have hqk : qmin + k = q := by omega
      have hk_lt : k < min 512 (qmax - qmin + 1) := by omega
      have hk_bit : (2 ^ min 512 (qmax - qmin + 1) - 1).testBit k = true := by simp [hk_lt]
      have hk' := stepQR_keeps L qmin k (by omega) (by rw [hqk]; exact hno) qrRows30 qrRow_valid
        (2 ^ min 512 (qmax - qmin + 1) - 1) hk_bit
      rw [hstep] at hk'
      exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
    · exact ih (qmin + 512) q (by omega) h2 (by omega) hrest hno

private lemma checkRange_sound {L qmin qmax q : ℕ}
    (hqmin : qmin ≤ q) (hqmax : q ≤ qmax)
    (hchk : checkRange (tiledQRRows qrRows30) L qmin qmax = true)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 86000000000001 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((L * q : ℕ) : ℤ))) : False := by
  dsimp only [checkRange] at hchk
  have hnotlt : ¬ qmax < qmin := by omega
  rw [if_neg hnotlt] at hchk
  have hw : ¬ 16384 < qmax - qmin + 1 := by
    intro hbig
    rw [if_pos hbig] at hchk
    exact Bool.noConfusion hchk
  rw [if_neg hw] at hchk
  exact checkRangeSlices_sound L qmax 32 qmin q hqmin hqmax (by omega) hchk hno

private lemma checkDFS_sound (maxD : ℕ) :
    ∀ (l : List ℕ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ≤ 449) →
      (∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ a ∈ l, a ≤ p → p ∈ l)) →
      ∀ (rem curL lo_q : ℕ),
        0 < curL →
        checkDFS (tiledQRRows qrRows30) maxD l rem curL lo_q = true →
        ∀ (sub : List ℕ) (p_last q : ℕ),
          sub.Sublist l →
          sub.length = rem →
          (sub ++ [p_last]).Pairwise (· < ·) →
          (∀ x ∈ sub ++ [p_last], x.Prime ∧ x ≠ 2) →
          (∀ a ∈ l.head?, ∀ x ∈ sub ++ [p_last], a ≤ x) →
          lo_q ≤ p_last →
          p_last ≤ q →
          86000000000001 ≤ curL * sub.prod * q →
          curL * sub.prod * q ≤ maxD →
          (∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 86000000000001 →
            ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((curL * sub.prod * q : ℕ) : ℤ))) →
          False := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ rem curL lo_q hcur hchk sub p_last q hsub hlen _ _ _ hlo hpq hDlo hDhi hno
    cases hsub
    simp at hlen
    subst hlen
    simp only [List.prod_nil, mul_one] at hDlo hDhi hno
    dsimp only [checkDFS] at hchk
    have hqmin : max lo_q ((86000000000001 + curL - 1) / curL) ≤ q := by
      apply max_le (le_trans hlo hpq)
      exact (Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
    have hqmax : q ≤ maxD / curL := Nat.le_div_iff_mul_le hcur |>.mpr (by rw [mul_comm]; exact hDhi)
    exact checkRange_sound hqmin hqmax hchk hno
  | cons a rest ih =>
    intro hpw hle449 hcomp rem curL lo_q hcur hchk sub p_last q hsub hlen hqpw hqpr hge hlo hpq hDlo hDhi hno
    cases rem with
    | zero =>
      have hsub_nil : sub = [] := List.eq_nil_of_length_eq_zero hlen
      subst hsub_nil
      simp only [List.prod_nil, mul_one] at hDlo hDhi hno
      dsimp only [checkDFS] at hchk
      have hqmin : max lo_q ((86000000000001 + curL - 1) / curL) ≤ q := by
        apply max_le (le_trans hlo hpq)
        exact (Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
      have hqmax : q ≤ maxD / curL := Nat.le_div_iff_mul_le hcur |>.mpr (by rw [mul_comm]; exact hDhi)
      exact checkRange_sound hqmin hqmax hchk hno
    | succ rem' =>
      dsimp only [checkDFS] at hchk
      have hmin_le : minTail (a :: rest) (rem' + 2) ≤ (sub ++ [p_last]).prod := by
        have hlen_app : (sub ++ [p_last]).length = rem' + 2 := by simp [hlen]
        rw [← hlen_app]
        exact minTail_le_odd_prod (a :: rest) hpw hle449 hcomp (sub ++ [p_last]) hqpw hqpr hge
      have hprod_le : (sub ++ [p_last]).prod ≤ sub.prod * q := by
        rw [List.prod_append, List.prod_singleton]
        exact Nat.mul_le_mul_left _ hpq
      have hnot_prune : ¬ maxD < curL * minTail (a :: rest) (rem' + 2) := by
        have : curL * minTail (a :: rest) (rem' + 2) ≤ curL * sub.prod * q := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left curL (hmin_le.trans hprod_le)
        omega
      rw [if_neg hnot_prune, Bool.and_eq_true] at hchk
      obtain ⟨hchk1, hchk2⟩ := hchk
      have hpw_rest := (List.pairwise_cons.mp hpw).2
      have hle449_rest : ∀ x ∈ rest, x ≤ 449 := fun x hx => hle449 x (by simp [hx])
      have hcomp_rest : ∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ b ∈ rest, b ≤ p → p ∈ rest) := by
        intro p hp449 hpr ho b hb hbp
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b hb
        have hmem : p ∈ a :: rest := hcomp p hp449 hpr ho a (by simp) (by omega)
        rcases List.mem_cons.mp hmem with rfl | hrest
        · omega
        · exact hrest
      cases hsub with
      | cons _ hsub' =>
        have hge_rest : ∀ b ∈ rest.head?, ∀ x ∈ sub ++ [p_last], b ≤ x := by
          intro b hb x hx
          cases rest with
          | nil => simp at hb
          | cons b' rest' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst b'
            have hb449 : b ≤ 449 := hle449_rest b (by simp)
            have hax : a ≤ x := hge a rfl x hx
            have hane : a ≠ x := by
              rcases List.mem_append.mp hx with hxs | hxp
              · have hx_rest : x ∈ b :: rest' := hsub'.subset hxs
                have := (List.pairwise_cons.mp hpw).1 x hx_rest
                omega
              · simp only [List.mem_singleton] at hxp
                cases sub with
                | nil => simp at hlen
                | cons y ys =>
                  have hy_rest : y ∈ b :: rest' := hsub'.subset (by simp)
                  have hay : a < y := (List.pairwise_cons.mp hpw).1 y hy_rest
                  have hyp : y < p_last := (List.pairwise_cons.mp hqpw).1 p_last (by simp)
                  omega
            by_contra! hlt
            have hxpr := hqpr x hx
            have hx_mem : x ∈ a :: b :: rest' := hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) hax
            rcases List.mem_cons.mp hx_mem with rfl | hx_rest
            · exact hane rfl
            · rcases List.mem_cons.mp hx_rest with rfl | hx'
              · omega
              · have := (List.pairwise_cons.mp hpw_rest).1 x hx'
                omega
        exact ih hpw_rest hle449_rest hcomp_rest (rem' + 1) curL lo_q hcur hchk2
          sub p_last q hsub' hlen hqpw hqpr hge_rest hlo hpq hDlo hDhi hno
      | cons_cons _ hsub' =>
        rename_i sub'
        have ha_pr := hqpr a (by simp)
        have ha_pos : 0 < a := ha_pr.1.pos
        have hlen' : sub'.length = rem' := by simpa using hlen
        have hqpw' : (sub' ++ [p_last]).Pairwise (· < ·) := (List.pairwise_cons.mp hqpw).2
        have hqpr' : ∀ x ∈ sub' ++ [p_last], x.Prime ∧ x ≠ 2 := fun x hx => hqpr x (by simp [hx])
        have ha_lt_p : a < p_last := (List.pairwise_cons.mp hqpw).1 p_last (by simp)
        have ha_odd : a % 2 = 1 := Nat.odd_iff.mp (ha_pr.1.odd_of_ne_two ha_pr.2)
        have hp_pr := hqpr p_last (by simp)
        have hp_odd : p_last % 2 = 1 := Nat.odd_iff.mp (hp_pr.1.odd_of_ne_two hp_pr.2)
        have hlo' : a + 2 ≤ p_last := by omega
        have hge_rest : ∀ b ∈ rest.head?, ∀ x ∈ sub' ++ [p_last], b ≤ x := by
          intro b hb x hx
          cases rest with
          | nil => simp at hb
          | cons b' rest' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst b'
            have hb449 : b ≤ 449 := hle449_rest b (by simp)
            have hax : a < x := (List.pairwise_cons.mp hqpw).1 x hx
            by_contra! hlt
            have hxpr := hqpr' x hx
            have hx_mem : x ∈ a :: b :: rest' := hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) (by omega)
            rcases List.mem_cons.mp hx_mem with rfl | hx_rest
            · omega
            · rcases List.mem_cons.mp hx_rest with rfl | hx'
              · omega
              · have := (List.pairwise_cons.mp hpw_rest).1 x hx'
                omega
        have hmul_eq : curL * (a :: sub').prod * q = (curL * a) * sub'.prod * q := by
          rw [List.prod_cons]; ring
        rw [hmul_eq] at hDlo hDhi hno
        exact ih hpw_rest hle449_rest hcomp_rest rem' (curL * a) (a + 2) (Nat.mul_pos hcur ha_pos) hchk1
          sub' p_last q hsub' hlen' hqpw' hqpr' hge_rest hlo' hpq hDlo hDhi hno

private lemma sublist_of_sorted_subset {l s : List ℕ} (hl : l.Pairwise (· < ·)) (hs : s.Pairwise (· < ·))
    (hsub : ∀ x ∈ s, x ∈ l) : s.Sublist l := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact absurd (hsub x (by simp)) (by simp)
  | cons a rest ih =>
    have hpw_rest := (List.pairwise_cons.mp hl).2
    cases s with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hxmem := hsub x (by simp)
      rcases List.mem_cons.mp hxmem with rfl | hxrest
      · apply List.Sublist.cons_cons
        apply ih hpw_rest (List.pairwise_cons.mp hs).2
        intro y hy
        have hxy : x < y := (List.pairwise_cons.mp hs).1 y hy
        rcases List.mem_cons.mp (hsub y (by simp [hy])) with rfl | hyr
        · omega
        · exact hyr
      · apply List.Sublist.cons
        apply ih hpw_rest hs
        intro y hy
        have hax : a < x := (List.pairwise_cons.mp hl).1 x hxrest
        have hxy : x ≤ y := by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_refl _
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 y hy')
        rcases List.mem_cons.mp (hsub y hy) with rfl | hyr
        · omega
        · exact hyr

private lemma mult_odd_prod_dvd {mult D : ℕ} (hmult_dvd : mult ∣ D)
    (hmult_pow2 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult) :
    mult * (((Nat.primeFactors D).filter (· ≠ 2)).sort (· ≤ ·)).prod ∣ D := by
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let qs := S.sort (· ≤ ·)
  have hqmem : ∀ x, x ∈ qs ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hqpr : ∀ x ∈ qs, x.Prime ∧ x ≠ 2 ∧ x ∣ D := by
    intro x hx
    have hxS := Finset.mem_filter.mp ((hqmem x).mp hx)
    have hpf := Nat.mem_primeFactors.mp hxS.1
    exact ⟨hpf.1, hxS.2, hpf.2.1⟩
  have hcop_list : ∀ (y : ℕ) (l : List ℕ), (∀ z ∈ l, y.Coprime z) → y.Coprime l.prod := by
    intro y l
    induction l with
    | nil => intro _; simp
    | cons z zs ih =>
      intro hz
      rw [List.prod_cons]
      exact (hz z (by simp)).mul_right (ih fun w hw => hz w (by simp [hw]))
  have hcop_prod : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x.Prime ∧ x ≠ 2 ∧ x ∣ D) → l.prod ∣ D := by
    intro l
    induction l with
    | nil => intro _ _; exact one_dvd D
    | cons x xs ih =>
      intro hnd hx
      obtain ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
      have hxd := (hx x (by simp)).2.2
      have hxsd := ih hxsnd (fun y hy => hx y (by simp [hy]))
      have hcop : Nat.Coprime x xs.prod := by
        apply hcop_list
        intro y hy
        have hxpr := (hx x (by simp)).1
        have hypr := (hx y (by simp [hy])).1
        exact (Nat.coprime_primes hxpr hypr).mpr (fun heq => hxnot (heq ▸ hy))
      rw [List.prod_cons]
      exact hcop.mul_dvd_of_dvd_of_dvd hxd hxsd
  have hqd : qs.prod ∣ D := hcop_prod qs (S.sort_nodup (· ≤ ·)) hqpr
  have hcop_m : Nat.Coprime mult qs.prod := by
    apply hcop_list
    intro x hx
    have hxpr := (hqpr x hx).1
    exact ((Nat.Prime.coprime_iff_not_dvd hxpr).mpr (hmult_pow2 x hxpr (hqpr x hx).2.1)).symm
  exact hcop_m.mul_dvd_of_dvd_of_dvd hmult_dvd hqd

private lemma pairwise_lt_of_le_nodup : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: as, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩


set_option maxRecDepth 100000 in
private abbrev no_prime_450_456 : ∀ k : Fin 7, ¬ (450 + k.val).Prime := by decide +kernel

set_option maxRecDepth 16384 in
theorem window_false {mult r maxD D : ℕ} (hmult_pos : 0 < mult) (hmult_dvd : mult ∣ D)
    (hmult_pow2 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult)
    (hr : 2 ≤ r)
    (hrcard : ((Nat.primeFactors D).filter (· ≠ 2)).card = r)
    (hDlo : 86000000000001 ≤ D) (hDhi : D ≤ maxD)
    (hp449 : mult * minTail oddPrimes86 (r - 2) * (449 * 457) > maxD)
    (hchk : runWindow mult r maxD = true)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 86000000000001 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ))) : False := by
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let qs := S.sort (· ≤ ·)
  have hqlen : qs.length = r := by simpa [qs, S] using hrcard
  have hqpw : qs.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort S (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  have hqmem : ∀ x, x ∈ qs ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hqpr : ∀ x ∈ qs, x.Prime ∧ x ≠ 2 := by
    intro x hx
    have hxS := Finset.mem_filter.mp ((hqmem x).mp hx)
    exact ⟨(Nat.mem_primeFactors.mp hxS.1).1, hxS.2⟩
  have hq_nonempty : qs ≠ [] := by intro he; rw [he] at hqlen; simp at hqlen; omega
  let sub := qs.dropLast
  let p_last := qs.getLast hq_nonempty
  have hqeq : sub ++ [p_last] = qs := List.dropLast_append_getLast hq_nonempty
  have hsub_len : sub.length = r - 1 := by
    have := congrArg List.length hqeq
    simp [hqlen] at this
    omega
  have hprod_dvd : mult * qs.prod ∣ D := mult_odd_prod_dvd hmult_dvd hmult_pow2
  have hprod_sub_dvd : mult * sub.prod ∣ D := by
    obtain ⟨k, hk⟩ := hprod_dvd
    refine ⟨p_last * k, ?_⟩
    rw [hk, ← hqeq, List.prod_append, List.prod_singleton]
    ring
  obtain ⟨q, hDq⟩ := hprod_sub_dvd
  have hDpos : 0 < D := by omega
  have hp_last_dvd_q : p_last ∣ q := by
    obtain ⟨k, hk⟩ := hprod_dvd
    refine ⟨k, ?_⟩
    have h1 : (mult * sub.prod) * (p_last * k) = (mult * sub.prod) * q := by
      rw [← hDq, hk, ← hqeq, List.prod_append, List.prod_singleton]; ring
    have hms_pos : 0 < mult * sub.prod := by
      apply Nat.mul_pos hmult_pos
      apply List.prod_pos
      intro x hx
      exact (hqpr x (hqeq ▸ List.mem_append_left _ hx)).1.pos
    exact (Nat.mul_left_cancel hms_pos h1).symm
  have hq_pos : 0 < q := by
    by_contra! hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hDq
    omega
  have hpq : p_last ≤ q := Nat.le_of_dvd hq_pos hp_last_dvd_q
  have hsub_le449 : ∀ x ∈ sub, x ≤ 449 := by
    intro x hx
    by_contra! hgt449
    have hsub_ne : sub ≠ [] := by intro he; rw [he] at hx; simp at hx
    let pre := sub.dropLast
    let p_pen := sub.getLast hsub_ne
    have hsub_eq : pre ++ [p_pen] = sub := List.dropLast_append_getLast hsub_ne
    have hpre_len : pre.length = r - 2 := by
      have := congrArg List.length hsub_eq
      simp [hsub_len] at this
      omega
    have hsub_pw : sub.Pairwise (· < ·) := (List.pairwise_append.mp (hqeq ▸ hqpw)).1
    have hx_le_pen : x ≤ p_pen := by
      rw [← hsub_eq] at hx hsub_pw
      rcases List.mem_append.mp hx with hxp | hxl
      · exact Nat.le_of_lt ((List.pairwise_append.mp hsub_pw).2.2 x hxp p_pen (by simp))
      · simp only [List.mem_singleton] at hxl; omega
    have hpen_lt_last : p_pen < p_last := by
      have hpw' := List.pairwise_append.mp (hqeq ▸ hqpw)
      exact hpw'.2.2 p_pen (List.getLast_mem hsub_ne) p_last (by simp)
    have hlast_pr := hqpr p_last (hqeq ▸ List.mem_append_right _ (by simp))
    have hpen_ge : 449 ≤ p_pen := by omega
    have hlast_ge : 457 ≤ p_last := by
      by_contra! hlt457
      have h := no_prime_450_456 ⟨p_last - 450, by omega⟩
      have heq : 450 + (p_last - 450) = p_last := by omega
      rw [heq] at h
      exact h hlast_pr.1
    have hpre_prod : minTail oddPrimes86 (r - 2) ≤ pre.prod := by
      rw [← hpre_len]
      apply minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
        (fun y hy => of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
        (fun p hp hpr ho _ _ _ => oddPrimes86_complete p hp hpr ho)
        pre
      · exact (List.pairwise_append.mp (hsub_eq ▸ hsub_pw)).1
      · intro y hy
        exact hqpr y (hqeq ▸ List.mem_append_left _ (hsub_eq ▸ List.mem_append_left _ hy))
      · intro a ha y hy
        simp only [oddPrimes86, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hypr := hqpr y (hqeq ▸ List.mem_append_left _ (hsub_eq ▸ List.mem_append_left _ hy))
        have := hypr.1.two_le; omega
    have hprod_ge : mult * minTail oddPrimes86 (r - 2) * (449 * 457) ≤ mult * qs.prod := by
      have hq_prod_eq : qs.prod = pre.prod * (p_pen * p_last) := by
        rw [← hqeq, ← hsub_eq, List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
        ring
      calc mult * minTail oddPrimes86 (r - 2) * (449 * 457)
          ≤ mult * pre.prod * (p_pen * p_last) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left mult hpre_prod) (Nat.mul_le_mul hpen_ge hlast_ge)
        _ = mult * qs.prod := by rw [hq_prod_eq]; ring
    have hle_D : mult * qs.prod ≤ D := Nat.le_of_dvd hDpos hprod_dvd
    omega
  have hsub_sublist : sub.Sublist oddPrimes86 := by
    apply sublist_of_sorted_subset oddPrimes86_pw (List.pairwise_append.mp (hqeq ▸ hqpw)).1
    intro x hx
    have hxpr := hqpr x (hqeq ▸ List.mem_append_left _ hx)
    exact oddPrimes86_complete x (hsub_le449 x hx) hxpr.1 hxpr.2
  have hge_all : ∀ a ∈ oddPrimes86.head?, ∀ x ∈ sub ++ [p_last], a ≤ x := by
    intro a ha x hx
    simp only [oddPrimes86, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    have hxpr := hqpr x (hqeq ▸ hx)
    have := hxpr.1.two_le; omega
  have hlo3 : 3 ≤ p_last := by
    have hp := hqpr p_last (hqeq ▸ by simp)
    have := hp.1.two_le; omega
  have hDlo' : 86000000000001 ≤ mult * sub.prod * q := by rw [← hDq]; exact hDlo
  have hDhi' : mult * sub.prod * q ≤ maxD := by rw [← hDq]; exact hDhi
  have hno' : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 86000000000001 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((mult * sub.prod * q : ℕ) : ℤ)) := by
    rw [← hDq]; exact hno
  exact checkDFS_sound maxD oddPrimes86 oddPrimes86_pw
    (fun y hy => of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
    (fun p hp hpr ho _ _ _ => oddPrimes86_complete p hp hpr ho)
    (r - 1) mult 3 hmult_pos hchk sub p_last q hsub_sublist hsub_len (hqeq ▸ hqpw)
    (hqeq ▸ hqpr) hge_all hlo3 hpq hDlo' hDhi' hno'

private def run (i r L v : ℕ) :=
  checkDFS (tiledQRRows qrRows30) 305000000000000 (oddPrimes86.drop i) r L v

private theorem join_run {i r L v p : ℕ}
    (eq : oddPrimes86.drop i = p :: oddPrimes86.drop (i+1))
    (h1 : run (i+1) r (L*p) (p+2) = true)
    (h2 : run (i+1) (r+1) L v = true) : run i (r+1) L v = true := by
  unfold run at *
  rw [eq,checkDFS]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨h1,h2⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem win11 : runWindow 1 11 305000000000000 = true := by
  have w0 : run 8 2 111546435 25 = true := by decide +kernel
  have w1 : run 9 2 140645505 31 = true := by decide +kernel
  have w2 : run 10 2 150345195 33 = true := by decide +kernel
  have w3 : run 11 2 179444265 39 = true := by decide +kernel
  have w4 : run 12 2 198843645 43 = true := by decide +kernel
  have w5 : run 12 3 4849845 21 = true := by decide +kernel
  have w6 : run 9 2 170255085 31 = true := by decide +kernel
  have w7 : run 10 2 181996815 33 = true := by decide +kernel
  have w8 : run 11 2 217222005 39 = true := by decide +kernel
  have w9 : run 11 3 5870865 25 = true := by decide +kernel
  have w10 : run 10 2 229474245 33 = true := by decide +kernel
  have w11 : run 10 3 7402395 31 = true := by decide +kernel
  have w12 : run 10 3 7912905 33 = true := by decide +kernel
  have w13 : run 10 4 255255 19 = true := by decide +kernel
  have w14 : run 9 2 190285095 31 = true := by decide +kernel
  have w15 : run 10 2 203408205 33 = true := by decide +kernel
  have w16 : run 10 3 6561555 25 = true := by decide +kernel
  have w17 : run 9 3 8273265 31 = true := by decide +kernel
  have w18 : run 10 3 8843835 33 = true := by decide +kernel
  have w19 : run 10 4 285285 21 = true := by decide +kernel
  have w20 : run 9 3 10015005 31 = true := by decide +kernel
  have w21 : run 9 4 345345 25 = true := by decide +kernel
  have w22 : run 8 5 15015 15 = true := by decide +kernel
  have w23 : run 9 2 248834355 31 = true := by decide +kernel
  have w24 : run 9 3 8580495 25 = true := by decide +kernel
  have w25 : run 9 3 10818885 31 = true := by decide +kernel
  have w26 : run 9 4 373065 21 = true := by decide +kernel
  have w27 : run 9 3 13096545 31 = true := by decide +kernel
  have w28 : run 9 4 451605 25 = true := by decide +kernel
  have w29 : run 8 5 19635 19 = true := by decide +kernel
  have w30 : run 8 4 504735 25 = true := by decide +kernel
  have w31 : run 8 5 21945 21 = true := by decide +kernel
  have w32 : run 7 6 1155 13 = true := by decide +kernel
  have w33 : run 9 2 294076965 31 = true := by decide +kernel
  have w34 : run 9 3 10140585 25 = true := by decide +kernel
  have w35 : run 9 3 12785955 31 = true := by decide +kernel
  have w36 : run 9 4 440895 21 = true := by decide +kernel
  have w37 : run 8 4 533715 25 = true := by decide +kernel
  have w38 : run 8 5 23205 19 = true := by decide +kernel
  have w39 : run 6 6 1365 15 = true := by decide +kernel
  have w40 : run 5 7 105 9 = true := by decide +kernel
  have w41 : run 8 3 15935205 25 = true := by decide +kernel
  have w42 : run 8 4 692835 21 = true := by decide +kernel
  have w43 : run 7 5 36465 19 = true := by decide +kernel
  have w44 : run 6 6 2145 15 = true := by decide +kernel
  have w45 : run 5 7 165 13 = true := by decide +kernel
  have w46 : run 4 8 15 7 = true := by decide +kernel
  have w47 : run 5 6 3003 15 = true := by decide +kernel
  have w48 : run 5 7 231 13 = true := by decide +kernel
  have w49 : run 4 8 21 9 = true := by decide +kernel
  have w50 : run 3 9 3 5 = true := by decide +kernel
  have w51 : run 1 10 1 3 = true := by decide +kernel
  exact (join_run (i:=0) (r:=9) (L:=1) (v:=3) (p:=3) rfl (join_run (i:=1) (r:=8) (L:=3) (v:=5) (p:=5) rfl (join_run (i:=2) (r:=7) (L:=15) (v:=7) (p:=7) rfl (join_run (i:=3) (r:=6) (L:=105) (v:=9) (p:=11) rfl (join_run (i:=4) (r:=5) (L:=1155) (v:=13) (p:=13) rfl (join_run (i:=5) (r:=4) (L:=15015) (v:=15) (p:=17) rfl (join_run (i:=6) (r:=3) (L:=255255) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=2) (L:=4849845) (v:=21) (p:=23) rfl w0 (join_run (i:=8) (r:=2) (L:=4849845) (v:=21) (p:=29) rfl w1 (join_run (i:=9) (r:=2) (L:=4849845) (v:=21) (p:=31) rfl w2 (join_run (i:=10) (r:=2) (L:=4849845) (v:=21) (p:=37) rfl w3 (join_run (i:=11) (r:=2) (L:=4849845) (v:=21) (p:=41) rfl w4 w5))))) (join_run (i:=7) (r:=3) (L:=255255) (v:=19) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=5870865) (v:=25) (p:=29) rfl w6 (join_run (i:=9) (r:=2) (L:=5870865) (v:=25) (p:=31) rfl w7 (join_run (i:=10) (r:=2) (L:=5870865) (v:=25) (p:=37) rfl w8 w9))) (join_run (i:=8) (r:=3) (L:=255255) (v:=19) (p:=29) rfl (join_run (i:=9) (r:=2) (L:=7402395) (v:=31) (p:=31) rfl w10 w11) (join_run (i:=9) (r:=3) (L:=255255) (v:=19) (p:=31) rfl w12 w13)))) (join_run (i:=6) (r:=4) (L:=15015) (v:=15) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=285285) (v:=21) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=6561555) (v:=25) (p:=29) rfl w14 (join_run (i:=9) (r:=2) (L:=6561555) (v:=25) (p:=31) rfl w15 w16)) (join_run (i:=8) (r:=3) (L:=285285) (v:=21) (p:=29) rfl w17 (join_run (i:=9) (r:=3) (L:=285285) (v:=21) (p:=31) rfl w18 w19))) (join_run (i:=7) (r:=4) (L:=15015) (v:=15) (p:=23) rfl (join_run (i:=8) (r:=3) (L:=345345) (v:=25) (p:=29) rfl w20 w21) w22))) (join_run (i:=5) (r:=5) (L:=1155) (v:=13) (p:=17) rfl (join_run (i:=6) (r:=4) (L:=19635) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=373065) (v:=21) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=8580495) (v:=25) (p:=29) rfl w23 w24) (join_run (i:=8) (r:=3) (L:=373065) (v:=21) (p:=29) rfl w25 w26)) (join_run (i:=7) (r:=4) (L:=19635) (v:=19) (p:=23) rfl (join_run (i:=8) (r:=3) (L:=451605) (v:=25) (p:=29) rfl w27 w28) w29)) (join_run (i:=6) (r:=5) (L:=1155) (v:=13) (p:=19) rfl (join_run (i:=7) (r:=4) (L:=21945) (v:=21) (p:=23) rfl w30 w31) w32))) (join_run (i:=4) (r:=6) (L:=105) (v:=9) (p:=13) rfl (join_run (i:=5) (r:=5) (L:=1365) (v:=15) (p:=17) rfl (join_run (i:=6) (r:=4) (L:=23205) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=440895) (v:=21) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=10140585) (v:=25) (p:=29) rfl w33 w34) (join_run (i:=8) (r:=3) (L:=440895) (v:=21) (p:=29) rfl w35 w36)) (join_run (i:=7) (r:=4) (L:=23205) (v:=19) (p:=23) rfl w37 w38)) w39) w40)) (join_run (i:=3) (r:=7) (L:=15) (v:=7) (p:=11) rfl (join_run (i:=4) (r:=6) (L:=165) (v:=13) (p:=13) rfl (join_run (i:=5) (r:=5) (L:=2145) (v:=15) (p:=17) rfl (join_run (i:=6) (r:=4) (L:=36465) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=692835) (v:=21) (p:=23) rfl w41 w42) w43) w44) w45) w46)) (join_run (i:=2) (r:=8) (L:=3) (v:=5) (p:=7) rfl (join_run (i:=3) (r:=7) (L:=21) (v:=9) (p:=11) rfl (join_run (i:=4) (r:=6) (L:=231) (v:=13) (p:=13) rfl w47 w48) w49) w50)) w51)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem win12 : runWindow 1 12 1580000000000000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem high_r11_r12_false {m : ℕ}
    (hlo : 86000000000000 < m) (hodd : m % 2 = 1) (_hsq : Squarefree m)
    (ht : OMA.S_oeis_a309129.IsTerm m)
    (hcase : (m.primeFactors.card = 11 ∧ m ≤ 305000000000000) ∨
             (m.primeFactors.card = 12 ∧ m ≤ 1580000000000000)) : False := by
  have he : m.primeFactors.filter (· ≠ 2) = m.primeFactors := by
    refine Finset.filter_true_of_mem (fun p hp => ?_)
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    rintro rfl
    omega
  have hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4*p^2 < 86000000000001 →
      ¬ (∃ t : ℤ, ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2+(m:ℤ)) := by
    rintro p hp hp2 hsize ⟨t,ht',he⟩
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
    push_cast at hh
    let : Fact p.Prime := ⟨hp⟩
    apply ht.2 p hp hp2 (by nlinarith)
    · intro hd
      rw [(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero] at hh
      exact ht' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero hh))
    · exact ⟨t,by push_cast;linear_combination -hh⟩
  have hnd1 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ 1 := fun _ h _ => h.not_dvd_one
  rcases hcase with ⟨hr,hhi⟩|⟨hr,hhi⟩
  · exact window_false (by decide) (one_dvd m) hnd1 (by decide) (by rw [he];exact hr)
      hlo hhi (by decide) win11 hno
  · exact window_false (by decide) (one_dvd m) hnd1 (by decide) (by rw [he];exact hr)
      hlo hhi (by decide) win12 hno

end A309129HighR

namespace A309129Mod7Sieve

open OMA.S_oeis_a309129

/-! ### Scaled-table 8192-bit bitset sieve for `7392 < m ≤ 86,000,000,000,000` (`j = 6..23`) -/

private def survTbl33 : List (ℕ × ℕ) :=
[
  (3, 3),
  (5, 13),
  (7, 23),
  (11, 571),
  (13, 2533),
  (17, 23785),
  (19, 199411),
  (23, 340831),
  (29, 204397837),
  (31, 303908791),
  (37, 41370444133),
  (41, 328519579849),
  (43, 3678700564051),
  (47, 4626135339999),
  (53, 3697175711994157),
  (59, 156326468341437115),
  (61, 642916798280633797),
  (67, 61808106872519771731),
  (71, 20052041432995567487),
  (73, 384875580742593342625),
  (79, 89932533647391829339959),
  (83, 2911111237809585785085595),
  (89, 92163013807473543562719433),
  (97, 6380052750319376475725948065),
  (101, 984868415575749434490170416525),
  (103, 1760368345969468176824550810519),
  (107, 50079290986288516948354744811035),
  (109, 176014145500707040523653282164037),
  (113, 1797644397492755318821822240789609),
  (127, 30790515292689894969866990722818747159),
  (131, 736595995152387833549853625256200223419),
  (137, 30179077125861480759279369339831925617769),
  (139, 264983527547230301571683161851591864167155)
]

private def hasRootMod (p r : ℕ) : ℕ → Bool
  | 0 => false
  | x + 1 => if (x * x + r) % p == 0 then true else hasRootMod p r x

private def checkSurvMask (p mask : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    let ok := if !(mask.testBit r) then r != 0 && hasRootMod p r p else true
    if ok then checkSurvMask p mask r else false

private def checkSurvTbl33 : Bool :=
  survTbl33.all fun pm => pm.1 != 2 && pm.1 ≤ 139 && checkSurvMask pm.1 pm.2 pm.1

private theorem survTbl33_primes : ∀ pm ∈ survTbl33, pm.1.Prime := by decide +kernel
private theorem survTbl33_ok : checkSurvTbl33 = true := by decide +kernel

private theorem hasRootMod_sound (p r : ℕ) :
    ∀ n, hasRootMod p r n = true → ∃ x : ℕ, x < n ∧ (x * x + r) % p = 0 := by
  intro n
  induction n with
  | zero => intro h; simp [hasRootMod] at h
  | succ x ih =>
    intro h
    simp only [hasRootMod] at h
    split_ifs at h with heq
    · exact ⟨x, by omega, beq_iff_eq.mp heq⟩
    · obtain ⟨y, hy, hyr⟩ := ih h
      exact ⟨y, by omega, hyr⟩

private theorem checkSurvMask_sound (p mask : ℕ) :
    ∀ n, checkSurvMask p mask n = true →
      ∀ r < n, mask.testBit r = false → r ≠ 0 ∧ ∃ x : ℕ, (x * x + r) % p = 0 := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ k ih =>
    intro h r hr hbit
    simp only [checkSurvMask] at h
    set ok := if !(mask.testBit k) then k != 0 && hasRootMod p k p else true
    have ⟨hok, hnext⟩ : ok = true ∧ checkSurvMask p mask k = true := by
      cases ho : ok <;> simp [ho] at h
      exact ⟨rfl, h⟩
    by_cases heq : r = k
    · subst heq
      dsimp only [ok] at hok
      rw [hbit] at hok
      simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hok
      obtain ⟨x, _, hx⟩ := hasRootMod_sound p r p hok.2
      exact ⟨hok.1, x, hx⟩
    · exact ih hnext r (by omega) hbit

private theorem survTbl33_valid :
    ∀ pm ∈ survTbl33, pm.1.Prime ∧ pm.1 ≠ 2 ∧ pm.1 ≤ 139 ∧
      ∀ r < pm.1, pm.2.testBit r = false → r ≠ 0 ∧ ∃ x : ℕ, (x * x + r) % pm.1 = 0 := by
  intro pm hpm
  have hpr := survTbl33_primes pm hpm
  have hall := List.all_eq_true.mp survTbl33_ok pm hpm
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hall
  exact ⟨hpr, hall.1.1, hall.1.2, checkSurvMask_sound pm.1 pm.2 pm.1 hall.2⟩

private def remTbl17 : List (ℕ × ℕ) := survTbl33.drop 16

private theorem isTerm_mul_sq_surv {m p survM r : ℕ}
    (hmem : (p, survM) ∈ survTbl33) (hsq : p * p ≤ m) (ht : IsTerm m)
    (c : ZMod p) (hc : c ≠ 0) (hr_lt : r < p) (hr_eq : (r : ZMod p) = c ^ 2 * (m : ZMod p)) :
    survM.testBit r = true := by
  by_contra hne
  have hfalse : survM.testBit r = false := Bool.eq_false_iff.mpr hne
  obtain ⟨hp, hne2, -, hval⟩ := survTbl33_valid (p, survM) hmem
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hr0, x, hx⟩ := hval r hr_lt hfalse
  have hr_nz : (r : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff r p).mp hz
    exact absurd (Nat.le_of_dvd (by omega) hd) (not_le_of_gt hr_lt)
  have hm_nz : (m : ZMod p) ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hr_eq
    exact hr_nz hr_eq
  have hnd : ¬ p ∣ m := fun hd => hm_nz ((ZMod.natCast_eq_zero_iff m p).mpr hd)
  have hxz : ((x : ZMod p)) ^ 2 = -(r : ZMod p) := by
    have hd : p ∣ x * x + r := Nat.dvd_of_mod_eq_zero hx
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    linear_combination hz
  apply ht.2 p hp hne2 hsq hnd
  refine ⟨c⁻¹ * (x : ZMod p), ?_⟩
  rw [Int.cast_natCast]
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  have h1 : (c⁻¹ * (x : ZMod p)) * (c⁻¹ * (x : ZMod p)) = (c⁻¹) ^ 2 * ((x : ZMod p)) ^ 2 := by ring
  rw [h1, hxz, hr_eq]
  calc (-(m : ZMod p)) = -((c⁻¹ * c) ^ 2 * (m : ZMod p)) := by rw [hcc, one_pow, one_mul]
    _ = (c⁻¹) ^ 2 * -(c ^ 2 * (m : ZMod p)) := by ring

private def inv2Pow (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | q + 1 => (((p + 1) / 2) * inv2Pow p q) % p

private theorem inv2Pow_mul {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) :
    ∀ q : ℕ, (2 : ZMod p) ^ q * (inv2Pow p q : ZMod p) = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
  have hhalf : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hz : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hnat]
    push_cast at hz
    simpa [ZMod.natCast_self] using hz
  intro q
  induction q with
  | zero => simp [inv2Pow]
  | succ k ih =>
    simp only [inv2Pow, ZMod.natCast_mod, Nat.cast_mul, pow_succ]
    calc (2 : ZMod p) ^ k * 2 * ((((p + 1) / 2 : ℕ) : ZMod p) * (inv2Pow p k : ZMod p))
        = (2 * (((p + 1) / 2 : ℕ) : ZMod p)) * ((2 : ZMod p) ^ k * (inv2Pow p k : ZMod p)) := by ring
      _ = 1 := by rw [hhalf, ih, one_mul]

private theorem inv2Pow_ne_zero {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) (q : ℕ) :
    (inv2Pow p q : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hz
  have h := inv2Pow_mul hp hne2 q
  rw [hz, mul_zero] at h
  exact zero_ne_one h

private theorem lt_two_pow_of_testBit_false :
    ∀ k n : ℕ, (∀ j ≥ k, n.testBit j = false) → n < 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      by_cases hn : n = 0
      · omega
      · have h0 : n.testBit 0 = false := h 0 (Nat.zero_le 0)
        rw [Nat.testBit_zero] at h0
        have heven : n % 2 = 0 := by
          have : decide (n % 2 = 1) = false := by simpa using h0
          have : ¬ n % 2 = 1 := of_decide_eq_false this
          omega
        have hdiv : n / 2 < 2 ^ 0 := by
          apply ih (n / 2) (by omega)
          intro j _
          rw [← Nat.testBit_succ]
          exact h (j + 1) (Nat.zero_le _)
        omega
  | succ k ih =>
    intro n h
    have hdiv : n / 2 < 2 ^ k := by
      apply ih (n / 2)
      intro j hj
      rw [← Nat.testBit_succ]
      exact h (j + 1) (by omega)
    rw [pow_succ']
    omega

private def tileMaskGo (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    if cur ≥ width then acc
    else tileMaskGo width fuel (cur * 2) (acc ||| (acc <<< cur))

private def tileMask (p pat width : ℕ) : ℕ :=
  if pat == 0 then 0
  else (tileMaskGo width 13 p pat) &&& ((1 <<< width) - 1)

private theorem tileMask_testBit (p pat width : ℕ) (hp : 0 < p) (hpat : pat < 2 ^ p)
    (hw : width ≤ p * 2 ^ 13) :
    ∀ i < width, (tileMask p pat width).testBit i = pat.testBit (i % p) := by
  intro i hi
  dsimp [tileMask]
  split_ifs with hp0
  · have h0 : pat = 0 := beq_iff_eq.mp hp0
    subst h0; simp
  · rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true hi, Bool.and_true]
    have hgo : ∀ fuel cur acc : ℕ, 0 < cur → p ∣ cur →
        (∀ k < cur, acc.testBit k = pat.testBit (k % p)) →
        (∀ k ≥ cur, acc.testBit k = false) →
        width ≤ cur * 2 ^ fuel →
        ∀ k < width, (tileMaskGo width fuel cur acc).testBit k = pat.testBit (k % p) := by
      intro fuel
      induction fuel with
      | zero =>
        intro cur acc _ _ hlt _ hw' k hk
        simp only [tileMaskGo]; exact hlt k (by omega)
      | succ f ih =>
        intro cur acc hcur hpd hlt hge hw' k hk
        simp only [tileMaskGo]
        split_ifs with hcw
        · exact hlt k (by omega)
        · apply ih (cur * 2) (acc ||| (acc <<< cur)) (by omega) (dvd_mul_of_dvd_left hpd 2)
          · intro r hr
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hrc : r < cur
            · have hnot : ¬ (cur ≤ r) := by omega
              simp [hnot, hlt r hrc]
            · have hge' : cur ≤ r := by omega
              have hsub : r - cur < cur := by omega
              have hmod : (r - cur) % p = r % p := by
                obtain ⟨q, hq⟩ := hpd
                have hr_eq : r = (r - cur) + p * q := by omega
                conv_rhs => rw [hr_eq, Nat.add_mul_mod_self_left]
              simp [hge', hge r hge', hlt (r - cur) hsub, hmod]
          · intro r hr
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            have h1 : r ≥ cur := by omega
            have h2 : r - cur ≥ cur := by omega
            simp [h1, hge r h1, hge (r - cur) h2]
          · have : cur * 2 ^ (f + 1) = (cur * 2) * 2 ^ f := by ring
            omega
          · exact hk
    have hlt0 : ∀ k < p, pat.testBit k = pat.testBit (k % p) := fun k hk => by rw [Nat.mod_eq_of_lt hk]
    have hge0 : ∀ k ≥ p, pat.testBit k = false := fun k hk =>
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) hk))
    exact hgo 13 p pat hp (dvd_refl p) hlt0 hge0 hw i hi

private inductive BTree
  | leaf (val : ℕ)
  | node (l r : BTree)

private def btreeGet : ℕ → ℕ → BTree → ℕ
  | _, _, .leaf v => v
  | 0, _, _ => 0
  | d + 1, idx, .node l r =>
    if idx &&& 1 == 0 then btreeGet d (idx >>> 1) l
    else btreeGet d (idx >>> 1) r

private def btreeBuild (f : ℕ → ℕ) : ℕ → ℕ → ℕ → BTree
  | 0, base, _ => .leaf (f base)
  | d + 1, base, stride =>
    .node (btreeBuild f d base (stride * 2)) (btreeBuild f d (base + stride) (stride * 2))

private theorem btreeGet_btreeBuild (f : ℕ → ℕ) :
    ∀ d base stride idx, idx < 2 ^ d →
      btreeGet d idx (btreeBuild f d base stride) = f (base + stride * idx) := by
  intro d
  induction d with
  | zero =>
    intro base stride idx hidx
    have h0 : idx = 0 := by omega
    subst h0; simp [btreeBuild, btreeGet]
  | succ d ih =>
    intro base stride idx hidx
    simp only [btreeBuild, btreeGet]
    have hbit : (idx &&& 1 == 0) = (idx % 2 == 0) := by rw [Nat.and_one_is_mod]
    rw [hbit]
    have hdiv : idx / 2 < 2 ^ d := by rw [pow_succ'] at hidx; omega
    split_ifs with h
    · have hm : idx % 2 = 0 := beq_iff_eq.mp h
      rw [Nat.shiftRight_eq_div_pow, pow_one, ih base (stride * 2) (idx / 2) hdiv]
      congr 1
      have hidx_eq : idx = 2 * (idx / 2) := by omega
      conv_rhs => rw [hidx_eq]
      ring
    · have hm : idx % 2 = 1 := by
        have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h); omega
      rw [Nat.shiftRight_eq_div_pow, pow_one, ih (base + stride) (stride * 2) (idx / 2) hdiv]
      congr 1
      have hidx_eq : idx = 2 * (idx / 2) + 1 := by omega
      conv_rhs => rw [hidx_eq]
      ring

private def buildPatUGo (p survM s2 vp : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let uv := (1 + 2 * k) % p
    let mv := (uv * (s2 + p - (vp * uv) % p)) % p
    let acc' := if survM.testBit mv then acc ||| (1 <<< k) else acc
    buildPatUGo p survM s2 vp k acc'

private def buildPatUNorm (p survM s2 r : ℕ) : ℕ :=
  buildPatUGo p survM s2 ((r * r) % p) p 0

private def buildPatVGo (p survM s2 r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let vv := (1 + 2 * k) % p
    let mv := (r * (s2 + p - (r * ((vv * vv) % p)) % p)) % p
    let acc' := if survM.testBit mv then acc ||| (1 <<< k) else acc
    buildPatVGo p survM s2 r k acc'

private def buildPatVNorm (p survM s2 r : ℕ) : ℕ :=
  buildPatVGo p survM s2 r p 0

private theorem buildPatUGo_spec (p survM s2 vp : ℕ) :
    ∀ n acc,
      (∀ k < n, acc.testBit k = false) →
      (∀ k ≥ n, (buildPatUGo p survM s2 vp n acc).testBit k = acc.testBit k) ∧
      (∀ k < n, (buildPatUGo p survM s2 vp n acc).testBit k =
        survM.testBit (((1 + 2 * k) % p * (s2 + p - (vp * ((1 + 2 * k) % p)) % p)) % p)) := by
  intro n
  induction n with
  | zero =>
    intro acc _
    exact ⟨fun k _ => rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ r ih =>
    intro acc hacc
    simp only [buildPatUGo]
    set uv := (1 + 2 * r) % p
    set mv := (uv * (s2 + p - (vp * uv) % p)) % p
    set acc' := if survM.testBit mv then acc ||| (1 <<< r) else acc
    have hacc'_lt : ∀ k < r, acc'.testBit k = false := by
      intro k hk; dsimp [acc']; split_ifs
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft, hacc k (by omega)]
        have : ¬ r ≤ k := by omega
        simp [this]
      · exact hacc k (by omega)
    have hacc'_r : acc'.testBit r = survM.testBit mv := by
      dsimp [acc']; split_ifs with hb
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft, hb]; simp
      · rw [Bool.eq_false_iff.mpr hb, hacc r (by omega)]
    have hacc'_gt : ∀ k > r, acc'.testBit k = acc.testBit k := by
      intro k hk; dsimp [acc']; split_ifs
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : r ≤ k := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k - r ≠ 0 by omega)
        simp [h1, hm, Nat.testBit_succ]
      · rfl
    obtain ⟨hih_ge, hih_lt⟩ := ih acc' hacc'_lt
    constructor
    · intro k hk; rw [hih_ge k (by omega), hacc'_gt k (by omega)]
    · intro k hk
      by_cases hkr : k < r
      · exact hih_lt k hkr
      · have heq : k = r := by omega
        subst heq; rw [hih_ge k (le_refl k), hacc'_r]

private theorem buildPatUNorm_spec (p survM s2 r : ℕ) :
    buildPatUNorm p survM s2 r < 2 ^ p ∧
    ∀ k < p, (buildPatUNorm p survM s2 r).testBit k =
      survM.testBit (((1 + 2 * k) % p * (s2 + p - (((r * r) % p) * ((1 + 2 * k) % p)) % p)) % p) := by
  obtain ⟨hge, hlt⟩ := buildPatUGo_spec p survM s2 ((r * r) % p) p 0 (fun _ _ => by simp)
  refine ⟨?_, hlt⟩
  apply lt_two_pow_of_testBit_false p
  intro k hk; dsimp only [buildPatUNorm]; rw [hge k hk]; simp

private theorem buildPatVGo_spec (p survM s2 r : ℕ) :
    ∀ n acc,
      (∀ k < n, acc.testBit k = false) →
      (∀ k ≥ n, (buildPatVGo p survM s2 r n acc).testBit k = acc.testBit k) ∧
      (∀ k < n, (buildPatVGo p survM s2 r n acc).testBit k =
        survM.testBit ((r * (s2 + p - (r * (((1 + 2 * k) % p * ((1 + 2 * k) % p)) % p)) % p)) % p)) := by
  intro n
  induction n with
  | zero =>
    intro acc _
    exact ⟨fun k _ => rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ r0 ih =>
    intro acc hacc
    simp only [buildPatVGo]
    set vv := (1 + 2 * r0) % p
    set mv := (r * (s2 + p - (r * ((vv * vv) % p)) % p)) % p
    set acc' := if survM.testBit mv then acc ||| (1 <<< r0) else acc
    have hacc'_lt : ∀ k < r0, acc'.testBit k = false := by
      intro k hk; dsimp [acc']; split_ifs
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft, hacc k (by omega)]
        have : ¬ r0 ≤ k := by omega
        simp [this]
      · exact hacc k (by omega)
    have hacc'_r : acc'.testBit r0 = survM.testBit mv := by
      dsimp [acc']; split_ifs with hb
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft, hb]; simp
      · rw [Bool.eq_false_iff.mpr hb, hacc r0 (by omega)]
    have hacc'_gt : ∀ k > r0, acc'.testBit k = acc.testBit k := by
      intro k hk; dsimp [acc']; split_ifs
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : r0 ≤ k := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k - r0 ≠ 0 by omega)
        simp [h1, hm, Nat.testBit_succ]
      · rfl
    obtain ⟨hih_ge, hih_lt⟩ := ih acc' hacc'_lt
    constructor
    · intro k hk; rw [hih_ge k (by omega), hacc'_gt k (by omega)]
    · intro k hk
      by_cases hkr : k < r0
      · exact hih_lt k hkr
      · have heq : k = r0 := by omega
        subst heq; rw [hih_ge k (le_refl k), hacc'_r]

private theorem buildPatVNorm_spec (p survM s2 r : ℕ) :
    buildPatVNorm p survM s2 r < 2 ^ p ∧
    ∀ k < p, (buildPatVNorm p survM s2 r).testBit k =
      survM.testBit ((r * (s2 + p - (r * (((1 + 2 * k) % p * ((1 + 2 * k) % p)) % p)) % p)) % p) := by
  obtain ⟨hge, hlt⟩ := buildPatVGo_spec p survM s2 r p 0 (fun _ _ => by simp)
  refine ⟨?_, hlt⟩
  apply lt_two_pow_of_testBit_false p
  intro k hk; dsimp only [buildPatVNorm]; rw [hge k hk]; simp

-- Static normalized 16-prime (3..59) pattern tables for s2 = 1 (s=0) and s2 = 2 (s=1)
private def patRowsU0 : List (ℕ × ℕ × ℕ × List ℕ) :=
[
  (3, 3, 1, [3, 7]),
  (5, 13, 2, [14, 29, 23]),
  (7, 23, 2, [57, 47, 91, 124]),
  (11, 571, 3, [183, 1395, 830, 1957, 1276, 747]),
  (13, 2533, 3, [1772, 4343, 7018, 2779, 1879, 7649, 7516]),
  (17, 23785, 4, [59694, 46535, 119653, 80754, 116570, 40377, 75708, 31689, 85399]),
  (19, 199411, 4, [138045, 454193, 118543, 464803, 185047, 206462, 347124, 373593, 309934, 163784]),
  (23, 340831, 4, [1767507, 2083597, 5077706, 8019512, 5648337, 2550942, 6990694, 3538272, 4836787, 3086581, 1089263, 7420191]),
  (29, 204397837, 4, [146597794, 460178769, 260175245, 485776197, 455241397, 372633662, 445898314, 341525991, 133721196, 113689596, 363776155, 224123568, 290748123, 28015446, 172980523]),
  (31, 303908791, 4, [601592349, 835114411, 510309321, 858894252, 1684911655, 1806601413, 2007035998, 425000533, 2026475354, 369076370, 34597247, 1488572853, 1314036926, 1335092995, 1734132720, 750246504]),
  (37, 41370444133, 5, [19233950660, 77918623071, 136509899568, 23168645429, 96828014361, 37684573939, 134578324617, 111365491810, 67617233074, 129195380711, 48179426112, 41390854078, 6853436031, 82133703213, 1505607066, 27573842155, 115458456268, 124521850127, 92674581716]),
  (41, 328519579849, 5, [753977680874, 979015080739, 46992388341, 266010637356, 1884019865413, 1399544097499, 374831603023, 987896691955, 1628381835657, 1690912104334, 1250354629053, 677616929461, 2132815553598, 2085011277268, 448157052792, 1066407776799, 1668321573648, 1488867903346, 1503756426912, 1780158660814, 76216527939]),
  (43, 3678700564051, 5, [3857781530097, 7856735554653, 8167923689571, 941074778869, 3548027532334, 6237322532742, 8330511020666, 6357666716907, 6885629219593, 5490740506981, 2937399384474, 1888295545985, 415894600022, 2856102683977, 2155812718392, 2599037630164, 7092164636578, 4707093861567, 258163231675, 7794731851716, 4142628152287, 6094088366644]),
  (47, 4626135339999, 5, [21620588819739, 25962886686405, 133943630853074, 78913360055610, 30527986504359, 137086139044424, 42549315627795, 14678802925422, 52472620558420, 70883736421205, 45316733101225, 54980794821611, 64076276379196, 126646990462816, 16383549480386, 78470891616392, 89027658189051, 53657127089174, 114799690317007, 72686327420317, 58249177751341, 85356128140220, 139864015901875, 102316113191287]),
  (53, 3697175711994157, 5, [3393897356832262, 8677120236060885, 7013791891827035, 3513357278043701, 3898672898010826, 4924198492667280, 806138079229467, 7690772697586403, 4506329715526588, 342867075805137, 8893197128545136, 3135172806153451, 7570390260308122, 763014193457254, 2936583295169398, 8740110770980231, 6068669193968582, 1624865829789885, 520861394223935, 3591786477254056, 6650658848404596, 7614716980926312, 6329228063190440, 6016541986027887, 763760336488397, 2175241832613889, 7938845319697951]),
  (59, 156326468341437115, 5, [13666554651768735, 424482198361873115, 179719884813686210, 322892014092910405, 47252470658000426, 109668875945219933, 453902513554972324, 519774458156169580, 293832995160166494, 554933904812232934, 473670577378193369, 145856771520203655, 139314380763708470, 314628628752011183, 241690781263705627, 53239726955948185, 259439007926758678, 572249373458097187, 299713112900848720, 337042547186545445, 394438615307166676, 75226574446198506, 532262823087293069, 525089136693172539, 164120452756104565, 255708575538274509, 287964983375626936, 126361046976615280, 474112260310113722, 68322599915727331])
]

private def patRowsU1 : List (ℕ × ℕ × ℕ × List ℕ) :=
[
  (3, 3, 1, [6, 7]),
  (5, 13, 2, [21, 30, 15]),
  (7, 23, 2, [57, 91, 124, 47]),
  (11, 571, 3, [1896, 505, 1327, 1653, 1722, 998]),
  (13, 2533, 3, [6483, 3060, 5753, 5069, 7878, 1530, 3183]),
  (17, 23785, 4, [59694, 80754, 75708, 85399, 40377, 119653, 46535, 116570, 31689]),
  (19, 199411, 4, [386754, 405319, 97941, 40946, 317037, 481882, 287675, 493468, 258854, 240361]),
  (23, 340831, 4, [1767507, 3086581, 2550942, 5648337, 1089263, 2083597, 4836787, 6990694, 8019512, 7420191, 5077706, 3538272]),
  (29, 204397837, 4, [390289501, 432400614, 3006189, 474541854, 312015345, 384792192, 204959192, 253682247, 522736618, 184107679, 301196073, 127225651, 216200307, 429806908, 58121606]),
  (31, 303908791, 4, [601592349, 1684911655, 2026475354, 1314036926, 750246504, 1488572853, 425000533, 858894252, 835114411, 1806601413, 369076370, 1335092995, 1734132720, 34597247, 2007035998, 510309321]),
  (37, 41370444133, 5, [118205264955, 53934513228, 104024506017, 52576413560, 108700576213, 32904091109, 26967256614, 90012357308, 99525913306, 63110572055, 59345591115, 49038067357, 71672087427, 92117278291, 113203499382, 85667442024, 12194318841, 124603249070, 16588896134]),
  (41, 328519579849, 5, [753977680874, 2132815553598, 1488867903346, 1399544097499, 987896691955, 1780158660814, 1250354629053, 46992388341, 448157052792, 1066407776799, 266010637356, 1690912104334, 76216527939, 1628381835657, 1884019865413, 1668321573648, 2085011277268, 979015080739, 677616929461, 1503756426912, 374831603023]),
  (43, 3678700564051, 5, [4938313589262, 4975165416979, 2403596047987, 1235958815559, 4439782403948, 6023921387224, 3364456096173, 5038835103946, 1523522091661, 992379698556, 3240337133135, 6806053318071, 3078638714538, 7621737103840, 8698662059793, 5722610643961, 6397550695719, 7395253293213, 1492424205778, 8650672245022, 3663605356592, 3991882384102]),
  (47, 4626135339999, 5, [21620588819739, 58249177751341, 14678802925422, 126646990462816, 16383549480386, 42549315627795, 85356128140220, 25962886686405, 72686327420317, 52472620558420, 64076276379196, 78470891616392, 137086139044424, 139864015901875, 133943630853074, 114799690317007, 70883736421205, 54980794821611, 89027658189051, 30527986504359, 102316113191287, 78913360055610, 53657127089174, 45316733101225]),
  (53, 3697175711994157, 5, [5613301965017593, 5651274463506954, 572687709764827, 4398501185204126, 6442666311268231, 7487726099590893, 2731578469708707, 7714105928147464, 2106095301891404, 6455083735059243, 3492856786224081, 3824815426181466, 3187614795214134, 6549657159061107, 7949163665373421, 226847270769894, 4290851231678654, 5655040047113587, 4917222108013254, 7263886069785693, 7270974146452741, 6959802414220722, 2127706786183857, 2825637231753477, 4973737977355836, 1782399821929436, 3629556332318304]),
  (59, 156326468341437115, 5, [562794198188525664, 22965473498273953, 496757161596941463, 420888846240566540, 553814906449993169, 211040772588974411, 351196815937788491, 274807118191607361, 65872693763475454, 344733339177264616, 367030557580273393, 197024305788360324, 98561629609678069, 152376048457348082, 235782371863129294, 403137015837454734, 122970399125392231, 508486246192882434, 449426214206499448, 243725497554205628, 84403761866164627, 393281269739964178, 441696629252981887, 493921906765873469, 371098258534217129, 399164590092646967, 190049831763304232, 487353489437010646, 33312948510898204, 232031192444374639])
]

private def patRowsV0 : List (ℕ × ℕ × ℕ × List ℕ) :=
[
  (3, 3, 2, [7, 7, 5]),
  (5, 13, 3, [31, 27, 21, 14, 27]),
  (7, 23, 3, [127, 93, 62, 85, 107, 99, 54]),
  (11, 571, 4, [2047, 1831, 1421, 1397, 942, 762, 1619, 476, 854, 1273, 1675]),
  (13, 2533, 4, [8191, 7447, 7239, 6579, 1980, 4953, 2546, 2794, 1884, 6939, 3758, 5349, 5805]),
  (17, 23785, 5, [131071, 94877, 44778, 103763, 89205, 72625, 61726, 28012, 123535, 56438, 108843, 52134, 14296, 108235, 83909, 96317, 40690]),
  (19, 199411, 5, [524287, 429963, 476439, 208294, 292721, 81892, 191162, 124732, 385085, 367309, 286161, 471655, 306601, 121052, 234830, 162034, 477847, 186202, 438379]),
  (23, 340831, 5, [8388607, 4696817, 3087482, 1301988, 1736492, 5718389, 7904399, 7541863, 5884365, 3582646, 5149881, 2998746, 7629591, 884568, 6043165, 1423060, 6610323, 4907945, 7023211, 6387523, 4079934, 3777230, 2291618]),
  (29, 204397837, 5, [536870911, 439989131, 361425461, 108678092, 383953133, 256226398, 65739512, 87994260, 490226583, 366547829, 317474537, 128275644, 244731182, 458624347, 474830407, 60420920, 464782779, 459333851, 156167762, 164845938, 282965857, 303561993, 354925717, 149888738, 260875838, 217229798, 413399203, 74839492, 505092879]),
  (31, 303908791, 5, [2147483647, 1528030317, 664448242, 1161707089, 1437714133, 976664110, 1557276061, 1623056003, 375123252, 243048248, 803243002, 1660037027, 914845878, 417160588, 1282140953, 1986085687, 1468831989, 1666796899, 2101645663, 701229514, 829806406, 2032806479, 99054544, 1018695326, 464079596, 1252520617, 1846368315, 756511834, 1892596103, 1272190441, 325991268]),
  (37, 41370444133, 6, [137438953471, 126453125591, 87097793605, 101791586749, 37038505762, 111082215283, 64486750238, 72866700769, 111894976011, 122597104167, 49099189978, 68204253438, 12594556648, 99547887261, 21354603492, 24400678580, 134500901215, 109834086707, 10525563336, 24790381684, 5836700496, 101371185981, 114701919659, 50572119162, 61038562702, 121984085191, 28409812780, 52606091142, 46337290858, 124154446567, 74708673745, 96008547149, 39602602898, 108108872339, 32563193148, 80023105705, 83151783769]),
  (41, 328519579849, 6, [2199023255551, 1555917931693, 762871214874, 1596730787741, 1955861401031, 680868627186, 1112241004161, 904351965846, 2102747419439, 477247369708, 1045606538654, 1826136582443, 607579725154, 437163796300, 837423513222, 535314401916, 1464284540501, 1190173061457, 1742975342419, 1491298695605, 1986836181735, 779214024026, 2032668525879, 1616963091517, 2045538174071, 1864853559451, 1243996982025, 963641177102, 1016579103342, 65929950688, 668559027122, 1137619891745, 600855498658, 273976436728, 1812733485259, 233894927576, 1542656846285, 378996226100, 1368288154361, 1850745106155, 368147028820]),
  (43, 3678700564051, 6, [8796093022207, 7648304044411, 8322347068495, 1670438041868, 4801314766289, 8038174461847, 5918115150901, 5037318166857, 737775656616, 6656614587779, 3524741736806, 3047044183322, 8049965601367, 7535678753499, 3394533905222, 4049686576046, 1636759193076, 1455962716756, 5322471237465, 3349856812678, 238862847840, 6314418267117, 6786976801187, 7298968827435, 2642070677298, 1984538051484, 5973499468725, 522540854512, 4231697863902, 1912519169516, 2724914295538, 7735755916423, 5911969656885, 3172345825850, 3078322579866, 5396017107129, 4336124251262, 8487610720495, 6200087039533, 6834543564643, 4512534178497, 667774285512, 6352849479453]),
  (47, 4626135339999, 6, [140737488355327, 77170205850161, 5338555198864, 46513555364138, 59551765187126, 84091872112409, 87758291174905, 64543435187886, 28178206589644, 40117911330578, 125528374618663, 47410837896298, 121526800773307, 104495636400253, 129234067704023, 73348703180449, 101384426051101, 51927325945466, 69750716368766, 104531575841917, 6229706877648, 115892990473035, 129520913291735, 39118228415714, 98868142861261, 19753693444036, 84278488380057, 73500813315489, 23192229770324, 107181266726723, 49219845218714, 13096667663336, 123500978873607, 132357828346639, 116119204273355, 130640392766903, 109557883540195, 33871531162044, 132621276888207, 60361661756342, 26514904013836, 29672386764716, 91597222099301, 78567434852209, 21196693205348, 49777030779226, 59088033603286]),
  (53, 3697175711994157, 6, [9007199254740991, 7797496659212731, 8638281128591791, 812054828951784, 7159654649609939, 6881698395417027, 7051977314252307, 174725641989920, 6069070180023861, 8181036172910871, 907389083079576, 3059093684850538, 7720841227865819, 5566099830426745, 5092814737702153, 6676669760062397, 1118985555653624, 1458428261093012, 5793461603079461, 3101511679632410, 960534362141400, 3849322387072694, 3035190655435370, 4295952442890334, 7267388826104179, 4097431561907758, 6575466434217821, 1506548893977428, 7305212089206259, 3425388107618950, 8876659332371007, 2495228060948322, 1535910984082900, 1400274470712292, 3418582435140742, 2699378186853682, 8798191946494047, 3514938342598598, 3874623311181942, 4683311792904353, 8473022287219471, 6297470808375117, 4601858743554881, 1906254046540908, 2171658159201724, 6159644073560309, 5318834361324777, 4071787388493262, 6821046223485827, 5887631126981349, 7508030706427563, 865305152186648, 6235011715280013]),
  (59, 156326468341437115, 6, [576460752303423487, 522086690232622055, 516845572616970663, 321330327511420273, 120959233224011180, 284364128845173374, 481780872067166123, 403579138872810701, 529519446464062679, 362732176551946373, 336657212841558441, 60726068214230872, 327586656105422473, 558854024893985823, 214037361030115578, 322391676109575409, 30161240969389744, 266480543404321390, 389140211285101365, 518799706865608295, 154510588130343202, 222095292872426822, 107190064376207860, 484586028933369067, 81944277407483428, 559475614633995807, 281725819949234366, 184457080003516298, 123485399167626092, 166038651020918162, 396549510910597133, 80345383425570244, 156211165991860898, 237177109327891094, 5605099214519872, 311548192287578705, 130658813676380252, 322608388998046449, 243060937562197974, 51637906589185896, 207472479139480634, 469074688622588427, 412728120119104237, 134661949241865180, 151931587598556866, 438097534657212739, 206071252898136538, 555427481458513263, 490353362338661275, 112323425544800140, 438176932942539075, 317357071174137649, 382379549102568341, 358501128238476537, 415991119053929757, 243718660250262582, 64404122663098680, 533475793783002935, 492732697154456411])
]

private def patRowsV1 : List (ℕ × ℕ × ℕ × List ℕ) :=
[
  (3, 3, 2, [7, 5, 7]),
  (5, 13, 3, [31, 14, 27, 27, 21]),
  (7, 23, 3, [127, 107, 93, 99, 62, 54, 85]),
  (11, 571, 4, [2047, 1619, 1831, 476, 1421, 854, 1397, 1273, 942, 1675, 762]),
  (13, 2533, 4, [8191, 2794, 7447, 1884, 7239, 6939, 6579, 3758, 1980, 5349, 4953, 5805, 2546]),
  (17, 23785, 5, [131071, 56438, 94877, 108843, 44778, 52134, 103763, 14296, 89205, 108235, 72625, 83909, 61726, 96317, 28012, 40690, 123535]),
  (19, 199411, 5, [524287, 286161, 429963, 471655, 476439, 306601, 208294, 121052, 292721, 234830, 81892, 162034, 191162, 477847, 124732, 186202, 385085, 438379, 367309]),
  (23, 340831, 5, [8388607, 7629591, 4696817, 884568, 3087482, 6043165, 1301988, 1423060, 1736492, 6610323, 5718389, 4907945, 7904399, 7023211, 7541863, 6387523, 5884365, 4079934, 3582646, 3777230, 5149881, 2291618, 2998746]),
  (29, 204397837, 5, [536870911, 60420920, 439989131, 464782779, 361425461, 459333851, 108678092, 156167762, 383953133, 164845938, 256226398, 282965857, 65739512, 303561993, 87994260, 354925717, 490226583, 149888738, 366547829, 260875838, 317474537, 217229798, 128275644, 413399203, 244731182, 74839492, 458624347, 505092879, 474830407]),
  (31, 303908791, 5, [2147483647, 1468831989, 1528030317, 1666796899, 664448242, 2101645663, 1161707089, 701229514, 1437714133, 829806406, 976664110, 2032806479, 1557276061, 99054544, 1623056003, 1018695326, 375123252, 464079596, 243048248, 1252520617, 803243002, 1846368315, 1660037027, 756511834, 914845878, 1892596103, 417160588, 1272190441, 1282140953, 325991268, 1986085687]),
  (37, 41370444133, 6, [137438953471, 24790381684, 126453125591, 5836700496, 87097793605, 101371185981, 101791586749, 114701919659, 37038505762, 50572119162, 111082215283, 61038562702, 64486750238, 121984085191, 72866700769, 28409812780, 111894976011, 52606091142, 122597104167, 46337290858, 49099189978, 124154446567, 68204253438, 74708673745, 12594556648, 96008547149, 99547887261, 39602602898, 21354603492, 108108872339, 24400678580, 32563193148, 134500901215, 80023105705, 109834086707, 83151783769, 10525563336]),
  (41, 328519579849, 6, [2199023255551, 779214024026, 1555917931693, 2032668525879, 762871214874, 1616963091517, 1596730787741, 2045538174071, 1955861401031, 1864853559451, 680868627186, 1243996982025, 1112241004161, 963641177102, 904351965846, 1016579103342, 2102747419439, 65929950688, 477247369708, 668559027122, 1045606538654, 1137619891745, 1826136582443, 600855498658, 607579725154, 273976436728, 437163796300, 1812733485259, 837423513222, 233894927576, 535314401916, 1542656846285, 1464284540501, 378996226100, 1190173061457, 1368288154361, 1742975342419, 1850745106155, 1491298695605, 368147028820, 1986836181735]),
  (43, 3678700564051, 6, [8796093022207, 6786976801187, 7648304044411, 7298968827435, 8322347068495, 2642070677298, 1670438041868, 1984538051484, 4801314766289, 5973499468725, 8038174461847, 522540854512, 5918115150901, 4231697863902, 5037318166857, 1912519169516, 737775656616, 2724914295538, 6656614587779, 7735755916423, 3524741736806, 5911969656885, 3047044183322, 3172345825850, 8049965601367, 3078322579866, 7535678753499, 5396017107129, 3394533905222, 4336124251262, 4049686576046, 8487610720495, 1636759193076, 6200087039533, 1455962716756, 6834543564643, 5322471237465, 4512534178497, 3349856812678, 667774285512, 238862847840, 6352849479453, 6314418267117]),
  (47, 4626135339999, 6, [140737488355327, 98868142861261, 77170205850161, 19753693444036, 5338555198864, 84278488380057, 46513555364138, 73500813315489, 59551765187126, 23192229770324, 84091872112409, 107181266726723, 87758291174905, 49219845218714, 64543435187886, 13096667663336, 28178206589644, 123500978873607, 40117911330578, 132357828346639, 125528374618663, 116119204273355, 47410837896298, 130640392766903, 121526800773307, 109557883540195, 104495636400253, 33871531162044, 129234067704023, 132621276888207, 73348703180449, 60361661756342, 101384426051101, 26514904013836, 51927325945466, 29672386764716, 69750716368766, 91597222099301, 104531575841917, 78567434852209, 6229706877648, 21196693205348, 115892990473035, 49777030779226, 129520913291735, 59088033603286, 39118228415714]),
  (53, 3697175711994157, 6, [9007199254740991, 1506548893977428, 7797496659212731, 7305212089206259, 8638281128591791, 3425388107618950, 812054828951784, 8876659332371007, 7159654649609939, 2495228060948322, 6881698395417027, 1535910984082900, 7051977314252307, 1400274470712292, 174725641989920, 3418582435140742, 6069070180023861, 2699378186853682, 8181036172910871, 8798191946494047, 907389083079576, 3514938342598598, 3059093684850538, 3874623311181942, 7720841227865819, 4683311792904353, 5566099830426745, 8473022287219471, 5092814737702153, 6297470808375117, 6676669760062397, 4601858743554881, 1118985555653624, 1906254046540908, 1458428261093012, 2171658159201724, 5793461603079461, 6159644073560309, 3101511679632410, 5318834361324777, 960534362141400, 4071787388493262, 3849322387072694, 6821046223485827, 3035190655435370, 5887631126981349, 4295952442890334, 7508030706427563, 7267388826104179, 865305152186648, 4097431561907758, 6235011715280013, 6575466434217821]),
  (59, 156326468341437115, 6, [576460752303423487, 396549510910597133, 522086690232622055, 80345383425570244, 516845572616970663, 156211165991860898, 321330327511420273, 237177109327891094, 120959233224011180, 5605099214519872, 284364128845173374, 311548192287578705, 481780872067166123, 130658813676380252, 403579138872810701, 322608388998046449, 529519446464062679, 243060937562197974, 362732176551946373, 51637906589185896, 336657212841558441, 207472479139480634, 60726068214230872, 469074688622588427, 327586656105422473, 412728120119104237, 558854024893985823, 134661949241865180, 214037361030115578, 151931587598556866, 322391676109575409, 438097534657212739, 30161240969389744, 206071252898136538, 266480543404321390, 555427481458513263, 389140211285101365, 490353362338661275, 518799706865608295, 112323425544800140, 154510588130343202, 438176932942539075, 222095292872426822, 317357071174137649, 107190064376207860, 382379549102568341, 484586028933369067, 358501128238476537, 81944277407483428, 415991119053929757, 559475614633995807, 243718660250262582, 281725819949234366, 64404122663098680, 184457080003516298, 533475793783002935, 123485399167626092, 492732697154456411, 166038651020918162])
]

private def checkPatListU (p survM s2 : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | r, pat :: rest =>
    if pat == buildPatUNorm p survM s2 r then checkPatListU p survM s2 (r + 1) rest else false

private def checkPatListV (p survM s2 : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | r, pat :: rest =>
    if pat == buildPatVNorm p survM s2 r then checkPatListV p survM s2 (r + 1) rest else false

private def checkPatRowsU (s2 : ℕ) (rows : List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  rows.all fun row =>
    let (p, survM, d, pats) := row
    p ≤ 59 && survTbl33.any (fun pm => pm.1 == p && pm.2 == survM) && pats.length == (p + 1) / 2 &&
      (p + 1) / 2 ≤ 2 ^ d && checkPatListU p survM s2 0 pats

private def checkPatRowsV (s2 : ℕ) (rows : List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  rows.all fun row =>
    let (p, survM, d, pats) := row
    p ≤ 59 && survTbl33.any (fun pm => pm.1 == p && pm.2 == survM) && pats.length == p &&
      p ≤ 2 ^ d && checkPatListV p survM s2 0 pats

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem patRows_ok :
    checkPatRowsU 1 patRowsU0 = true ∧ checkPatRowsU 2 patRowsU1 = true ∧
    checkPatRowsV 1 patRowsV0 = true ∧ checkPatRowsV 2 patRowsV1 = true := by
  have hu0 : checkPatRowsU 1 patRowsU0 = true := by decide +kernel
  have hu1 : checkPatRowsU 2 patRowsU1 = true := by decide +kernel
  have hv0 : checkPatRowsV 1 patRowsV0 = true := by decide +kernel
  have hv1 : checkPatRowsV 2 patRowsV1 = true := by decide +kernel
  exact ⟨hu0, hu1, hv0, hv1⟩

private theorem checkPatListU_sound (p survM s2 : ℕ) :
    ∀ L r0, checkPatListU p survM s2 r0 L = true →
      ∀ idx < L.length, L.getD idx 0 = buildPatUNorm p survM s2 (r0 + idx) := by
  intro L
  induction L with
  | nil => intro r0 _ idx hidx; simp at hidx
  | cons pat rest ih =>
    intro r0 hchk idx hidx
    simp only [checkPatListU] at hchk
    split_ifs at hchk with heq
    cases idx with
    | zero => simpa using beq_iff_eq.mp heq
    | succ k =>
      have hrec := ih (r0 + 1) hchk k (by simpa using hidx)
      have hadd : r0 + 1 + k = r0 + (k + 1) := by omega
      simpa [hadd] using hrec

private theorem checkPatListV_sound (p survM s2 : ℕ) :
    ∀ L r0, checkPatListV p survM s2 r0 L = true →
      ∀ idx < L.length, L.getD idx 0 = buildPatVNorm p survM s2 (r0 + idx) := by
  intro L
  induction L with
  | nil => intro r0 _ idx hidx; simp at hidx
  | cons pat rest ih =>
    intro r0 hchk idx hidx
    simp only [checkPatListV] at hchk
    split_ifs at hchk with heq
    cases idx with
    | zero => simpa using beq_iff_eq.mp heq
    | succ k =>
      have hrec := ih (r0 + 1) hchk k (by simpa using hidx)
      have hadd : r0 + 1 + k = r0 + (k + 1) := by omega
      simpa [hadd] using hrec

private def tiledTrees (rows : List (ℕ × ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × BTree) :=
  rows.map fun row =>
    let (p, _, d, pats) := row
    (p, d, btreeBuild (fun r => tileMask p (pats.getD r 0) (4096 + p)) d 0 1)

private def checkSingleU (S V u : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p, survM) :: rest =>
    let uv := u % p
    let mv := (uv * (S % p + p - ((V % p) * uv) % p)) % p
    if !(survM.testBit mv) then true
    else checkSingleU S V u rest

private def checkBitsU (remTbl : List (ℕ × ℕ)) (S V u0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | 0, k, _ => checkSingleU S V (u0 + 2 * k) remTbl
  | d + 1, base, mask =>
    let half := 1 <<< d
    let lo := mask &&& ((1 <<< half) - 1)
    let hi := mask >>> half
    checkBitsU remTbl S V u0 d base lo && checkBitsU remTbl S V u0 d (base + half) hi

private def checkSingleV (S u v : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p, survM) :: rest =>
    let up := u % p
    if up == 0 then checkSingleV S u v rest
    else
      let vv := v % p
      let mv := (up * (S % p + p - (up * ((vv * vv) % p)) % p)) % p
      if !(survM.testBit mv) then true
      else checkSingleV S u v rest

private def checkBitsV (remTbl : List (ℕ × ℕ)) (S u v0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | 0, k, _ => checkSingleV S u (v0 + 2 * k) remTbl
  | d + 1, base, mask =>
    let half := 1 <<< d
    let lo := mask &&& ((1 <<< half) - 1)
    let hi := mask >>> half
    checkBitsV remTbl S u v0 d base lo && checkBitsV remTbl S u v0 d (base + half) hi

private def applyLazyU (v koff : ℕ) : List (ℕ × ℕ × ℕ × BTree) → ℕ → ℕ
  | _, 0 => 0
  | [], mask => mask
  | (p, invA, d, tree) :: rest, mask =>
    let r0 := ((v % p) * invA) % p
    let r := min r0 (p - r0)
    let tm := btreeGet d r tree
    applyLazyU v koff rest (mask &&& (tm >>> (koff % p)))

private def applyLazyV (u off : ℕ) : List (ℕ × ℕ × ℕ × BTree) → ℕ → ℕ
  | _, 0 => 0
  | [], mask => mask
  | (p, invA2, d, tree) :: rest, mask =>
    let r := ((u % p) * invA2) % p
    if r == 0 then applyLazyV u off rest mask
    else
      let tm := btreeGet d r tree
      applyLazyV u off rest (mask &&& (tm >>> (off % p)))

private def applyTlist (koff : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | _, 0 => 0
  | [], mask => mask
  | (p, tm) :: rest, mask =>
    applyTlist koff rest (mask &&& (tm >>> (koff % p)))

private def checkSlicesUGo (tlist remTbl : List (ℕ × ℕ)) (S V u_lo k0 cnt : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, off =>
    if cnt ≤ off then true
    else
      let w := min 4096 (cnt - off)
      let m1 := applyTlist (k0 + off) tlist ((1 <<< w) - 1)
      if m1 == 0 then
        checkSlicesUGo tlist remTbl S V u_lo k0 cnt fuel (off + 4096)
      else if checkBitsU remTbl S V (u_lo + 2 * off) 12 0 m1 then
        checkSlicesUGo tlist remTbl S V u_lo k0 cnt fuel (off + 4096)
      else false

private def checkIntervalU (invList : List (ℕ × ℕ × ℕ × BTree)) (remTbl : List (ℕ × ℕ))
    (S v u_lo k0 cnt : ℕ) : Bool :=
  if cnt ≤ 4096 then
    let m1 := applyLazyU v k0 invList ((1 <<< cnt) - 1)
    if m1 == 0 then true else checkBitsU remTbl S (v * v) u_lo 12 0 m1
  else
    let tlist := invList.map fun (p, invA, d, tree) =>
      let r0 := ((v % p) * invA) % p
      let r := min r0 (p - r0)
      (p, btreeGet d r tree)
    checkSlicesUGo tlist remTbl S (v * v) u_lo k0 cnt (cnt / 4096 + 1) 0

private def checkSlicesVGo (tlist remTbl : List (ℕ × ℕ)) (S u cnt : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, off =>
    if cnt ≤ off then true
    else
      let w := min 4096 (cnt - off)
      let m1 := applyTlist off tlist ((1 <<< w) - 1)
      if m1 == 0 then
        checkSlicesVGo tlist remTbl S u cnt fuel (off + 4096)
      else if checkBitsV remTbl S u (1 + 2 * off) 12 0 m1 then
        checkSlicesVGo tlist remTbl S u cnt fuel (off + 4096)
      else false

private def checkIntervalV (invList : List (ℕ × ℕ × ℕ × BTree)) (remTbl : List (ℕ × ℕ))
    (S u cnt : ℕ) : Bool :=
  if cnt ≤ 4096 then
    let m1 := applyLazyV u 0 invList ((1 <<< cnt) - 1)
    if m1 == 0 then true else checkBitsV remTbl S u 1 12 0 m1
  else
    let tlist := invList.filterMap fun (p, invA2, d, tree) =>
      let r := ((u % p) * invA2) % p
      if r == 0 then none else some (p, btreeGet d r tree)
    checkSlicesVGo tlist remTbl S u cnt (cnt / 4096 + 1) 0

private def loopV (invList : List (ℕ × ℕ × ℕ × BTree)) (remTbl : List (ℕ × ℕ))
    (A S u_lo k0 u_hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, v =>
    let uh0 := min u_hi (A / v)
    let uh := if uh0 == 0 then 0 else if uh0 % 2 == 0 then uh0 - 1 else uh0
    let ok := if uh < u_lo then true else checkIntervalU invList remTbl S v u_lo k0 ((uh - u_lo) / 2 + 1)
    if ok then loopV invList remTbl A S u_lo k0 u_hi fuel (v + 2) else false

private def loopU (invList : List (ℕ × ℕ × ℕ × BTree)) (remTbl : List (ℕ × ℕ))
    (A S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, u =>
    let vh0 := A / u
    let vh := if vh0 == 0 then 0 else if vh0 % 2 == 0 then vh0 - 1 else vh0
    let ok := if vh == 0 then true else checkIntervalV invList remTbl S u ((vh + 1) / 2)
    if ok then loopU invList remTbl A S fuel (u + 2) else false

private def checkSegV (trees : List (ℕ × ℕ × BTree)) (seg : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (j, t, v_start, n_steps) := seg
  let A := 1 <<< j
  let lo_m := max 7393 (A * A)
  let hi_m := min (4 * A * A - 1) 86000000000000
  let S := 4 * A * (1 <<< t)
  let rlo := lo_m / S + 1
  let u_lo := if rlo % 2 == 0 then rlo + 1 else rlo
  let rhi := (A * A + hi_m) / S
  let u_hi := if rhi == 0 then 0 else if rhi % 2 == 0 then rhi - 1 else rhi
  let k0 := (u_lo - 1) / 2
  let q := (j + t + 2) / 2
  let invList := trees.map fun (p, d, tree) => (p, inv2Pow p q, d, tree)
  let remTbl := if j ≤ 7 then [] else remTbl17
  loopV invList remTbl A S u_lo k0 u_hi n_steps v_start

private def checkSegU (trees : List (ℕ × ℕ × BTree)) (seg : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (j, t, u_start, n_steps) := seg
  let A := 1 <<< j
  let S := 4 * A * (1 <<< t)
  let q := (j + t + 2) / 2
  let invList := trees.map fun (p, d, tree) =>
    let ia := inv2Pow p q
    (p, (ia * ia) % p, d, tree)
  let remTbl := if j ≤ 7 then [] else remTbl17
  loopU invList remTbl A S n_steps u_start

private def runBatchV0 (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let trees := tiledTrees patRowsU0
  L.all (checkSegV trees)

private def runBatchV1 (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let trees := tiledTrees patRowsU1
  L.all (checkSegV trees)

private def runBatchU0 (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let trees := tiledTrees patRowsV0
  L.all (checkSegU trees)

private def runBatchU1 (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let trees := tiledTrees patRowsV1
  L.all (checkSegU trees)

private def batch0 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 0, 1, 1), (6, 2, 1, 4), (7, 1, 1, 4), (8, 0, 1, 2), (8, 2, 1, 8), (9, 1, 1, 4), (9, 3, 1, 15), (10, 0, 1, 2), (10, 2, 1, 8), (10, 4, 1, 30), (11, 1, 1, 4), (11, 3, 1, 16), (12, 0, 1, 2), (12, 2, 1, 8), (12, 4, 1, 32), (13, 1, 1, 4), (13, 3, 1, 16), (13, 5, 1, 63), (14, 0, 1, 2), (14, 2, 1, 8), (14, 4, 1, 32), (14, 6, 1, 126), (15, 1, 1, 4), (15, 3, 1, 16), (15, 5, 1, 64), (16, 0, 1, 2), (16, 2, 1, 8), (16, 4, 1, 32), (16, 6, 1, 128), (17, 1, 1, 4), (17, 3, 1, 16), (17, 5, 1, 64)]
private def batch1 : List (ℕ × ℕ × ℕ × ℕ) := [(17, 7, 1, 255), (18, 0, 1, 2), (18, 2, 1, 8), (18, 4, 1, 32), (18, 6, 1, 128)]
private def batch2 : List (ℕ × ℕ × ℕ × ℕ) := [(18, 8, 1, 510), (19, 1, 1, 4), (19, 3, 1, 16), (19, 5, 1, 64)]
private def batch3 : List (ℕ × ℕ × ℕ × ℕ) := [(19, 7, 1, 256), (20, 0, 1, 2), (20, 2, 1, 8), (20, 4, 1, 32)]
private def batch4 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 6, 1, 128), (20, 8, 1, 512)]
private def batch5 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 1, 1, 4), (21, 3, 1, 16)]
private def batch6 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 5, 1, 64), (21, 7, 1, 256)]
private def batch7 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 9, 1, 511)]
private def batch8 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 9, 1023, 512)]
private def batch9 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 0, 1, 2)]
private def batch10 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 2, 1, 8)]
private def batch11 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 4, 1, 32)]
private def batch12 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 6, 1, 128)]
private def batch13 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 8, 1, 256)]
private def batch14 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 8, 513, 256)]
private def batch15 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 10, 1, 682)]
private def batch16 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 10, 1365, 682)]
private def batch17 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 10, 2729, 682)]
private def batch18 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 1, 1, 4)]
private def batch19 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 3, 1, 16)]
private def batch20 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 5, 1, 64)]
private def batch21 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 7, 1, 256)]
private def batch22 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 9, 1, 512)]
private def batch23 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 9, 1025, 512)]
private def batch24 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 1, 1, 2), (7, 0, 1, 2), (7, 2, 1, 7), (8, 1, 1, 4), (8, 3, 1, 14), (9, 0, 1, 2), (9, 2, 1, 8), (10, 1, 1, 4), (10, 3, 1, 16), (11, 0, 1, 2), (11, 2, 1, 8), (11, 4, 1, 31), (12, 1, 1, 4), (12, 3, 1, 16), (12, 5, 1, 62), (13, 0, 1, 2), (13, 2, 1, 8), (13, 4, 1, 32), (14, 1, 1, 4), (14, 3, 1, 16), (14, 5, 1, 64), (15, 0, 1, 2), (15, 2, 1, 8), (15, 4, 1, 32), (15, 6, 1, 127), (16, 1, 1, 4), (16, 3, 1, 16), (16, 5, 1, 64), (16, 7, 1, 254), (17, 0, 1, 2), (17, 2, 1, 8), (17, 4, 1, 32)]
private def batch25 : List (ℕ × ℕ × ℕ × ℕ) := [(17, 6, 1, 128), (18, 1, 1, 4), (18, 3, 1, 16), (18, 5, 1, 64), (18, 7, 1, 256), (19, 0, 1, 2), (19, 2, 1, 8), (19, 4, 1, 32)]
private def batch26 : List (ℕ × ℕ × ℕ × ℕ) := [(19, 6, 1, 128), (19, 8, 1, 511), (20, 1, 1, 4)]
private def batch27 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 3, 1, 16), (20, 5, 1, 64), (20, 7, 1, 256)]
private def batch28 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 9, 1, 511)]
private def batch29 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 9, 1023, 511), (21, 0, 1, 2)]
private def batch30 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 2, 1, 8), (21, 4, 1, 32)]
private def batch31 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 6, 1, 128)]
private def batch32 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 8, 1, 512)]
private def batch33 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 1, 1, 4)]
private def batch34 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 3, 1, 16)]
private def batch35 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 5, 1, 64)]
private def batch36 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 7, 1, 256)]
private def batch37 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 9, 1, 512)]
private def batch38 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 9, 1025, 512)]
private def batch39 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 0, 1, 2)]
private def batch40 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 2, 1, 8)]
private def batch41 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 4, 1, 32)]
private def batch42 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 6, 1, 128)]
private def batch43 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 8, 1, 256)]
private def batch44 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 8, 513, 256)]
private def batch45 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 4, 3, 1), (6, 6, 1, 1), (7, 3, 5, 8), (7, 5, 3, 1), (7, 7, 1, 1), (8, 4, 5, 8), (8, 6, 3, 1), (8, 8, 1, 1), (9, 5, 5, 8), (9, 7, 3, 1), (9, 9, 1, 1), (10, 6, 5, 8), (10, 8, 3, 1), (10, 10, 1, 1), (11, 5, 17, 32), (11, 7, 5, 8), (11, 9, 3, 1), (11, 11, 1, 1), (12, 6, 17, 32), (12, 8, 5, 8), (12, 10, 3, 1), (12, 12, 1, 1), (13, 7, 17, 32), (13, 9, 5, 8), (13, 11, 3, 1), (13, 13, 1, 1), (14, 8, 17, 32), (14, 10, 5, 8), (14, 12, 3, 1), (14, 14, 1, 1), (15, 7, 65, 128), (15, 9, 17, 32), (15, 11, 5, 8), (15, 13, 3, 1), (15, 15, 1, 1), (16, 8, 65, 128), (16, 10, 17, 32), (16, 12, 5, 8), (16, 14, 3, 1), (16, 16, 1, 1), (17, 9, 65, 128), (17, 11, 17, 32), (17, 13, 5, 8), (17, 15, 3, 1), (17, 17, 1, 1)]
private def batch46 : List (ℕ × ℕ × ℕ × ℕ) := [(18, 10, 65, 128), (18, 12, 17, 32), (18, 14, 5, 8), (18, 16, 3, 1), (18, 18, 1, 1), (19, 9, 257, 512)]
private def batch47 : List (ℕ × ℕ × ℕ × ℕ) := [(19, 11, 65, 128), (19, 13, 17, 32), (19, 15, 5, 8), (19, 17, 3, 1), (19, 19, 1, 1)]
private def batch48 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 10, 257, 512), (20, 12, 65, 128)]
private def batch49 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 14, 17, 32), (20, 16, 5, 8), (20, 18, 3, 1), (20, 20, 1, 1)]
private def batch50 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 11, 257, 512)]
private def batch51 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 13, 65, 128), (21, 15, 17, 32)]
private def batch52 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 17, 5, 8), (21, 19, 3, 1), (21, 21, 1, 1)]
private def batch53 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 12, 257, 512)]
private def batch54 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 14, 65, 128)]
private def batch55 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 16, 17, 32)]
private def batch56 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 18, 5, 8), (22, 20, 3, 1)]
private def batch57 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 22, 1, 1)]
private def batch58 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 11, 1025, 626)]
private def batch59 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 13, 257, 156)]
private def batch60 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 15, 65, 39)]
private def batch61 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 17, 17, 10)]
private def batch62 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 19, 5, 2)]
private def batch63 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 3, 5, 3), (6, 5, 1, 1), (7, 4, 3, 4), (7, 6, 1, 1), (8, 5, 3, 4), (8, 7, 1, 1), (9, 4, 9, 16), (9, 6, 3, 4), (9, 8, 1, 1), (10, 5, 9, 16), (10, 7, 3, 4), (10, 9, 1, 1), (11, 6, 9, 16), (11, 8, 3, 4), (11, 10, 1, 1), (12, 7, 9, 16), (12, 9, 3, 4), (12, 11, 1, 1), (13, 6, 33, 64), (13, 8, 9, 16), (13, 10, 3, 4), (13, 12, 1, 1), (14, 7, 33, 64), (14, 9, 9, 16), (14, 11, 3, 4), (14, 13, 1, 1), (15, 8, 33, 64), (15, 10, 9, 16), (15, 12, 3, 4), (15, 14, 1, 1), (16, 9, 33, 64), (16, 11, 9, 16), (16, 13, 3, 4), (16, 15, 1, 1), (17, 8, 129, 256), (17, 10, 33, 64), (17, 12, 9, 16), (17, 14, 3, 4), (17, 16, 1, 1)]
private def batch64 : List (ℕ × ℕ × ℕ × ℕ) := [(18, 9, 129, 256), (18, 11, 33, 64), (18, 13, 9, 16), (18, 15, 3, 4), (18, 17, 1, 1), (19, 10, 129, 256), (19, 12, 33, 64)]
private def batch65 : List (ℕ × ℕ × ℕ × ℕ) := [(19, 14, 9, 16), (19, 16, 3, 4), (19, 18, 1, 1), (20, 11, 129, 256), (20, 13, 33, 64), (20, 15, 9, 16)]
private def batch66 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 17, 3, 4), (20, 19, 1, 1)]
private def batch67 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 10, 513, 512)]
private def batch68 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 10, 1537, 512)]
private def batch69 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 12, 129, 256), (21, 14, 33, 64)]
private def batch70 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 16, 9, 16), (21, 18, 3, 4)]
private def batch71 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 20, 1, 1)]
private def batch72 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 11, 513, 512)]
private def batch73 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 11, 1537, 512)]
private def batch74 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 13, 129, 256)]
private def batch75 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 15, 33, 64)]
private def batch76 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 17, 9, 16)]
private def batch77 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 19, 3, 4)]
private def batch78 : List (ℕ × ℕ × ℕ × ℕ) := [(22, 21, 1, 1)]
private def batch79 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 10, 2049, 625)]
private def batch80 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 10, 3299, 626)]
private def batch81 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 12, 513, 313)]
private def batch82 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 14, 129, 78)]
private def batch83 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 16, 33, 20)]
private def batch84 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 18, 9, 5)]
private def batch85 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 20, 3, 1)]
private def batch86 : List (ℕ × ℕ × ℕ × ℕ) := [(23, 22, 1, 1)]

private def allV0 : List (ℕ × ℕ × ℕ × ℕ) := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21 ++ batch22 ++ batch23
private def allV1 : List (ℕ × ℕ × ℕ × ℕ) := batch24 ++ batch25 ++ batch26 ++ batch27 ++ batch28 ++ batch29 ++ batch30 ++ batch31 ++ batch32 ++ batch33 ++ batch34 ++ batch35 ++ batch36 ++ batch37 ++ batch38 ++ batch39 ++ batch40 ++ batch41 ++ batch42 ++ batch43 ++ batch44
private def allU0 : List (ℕ × ℕ × ℕ × ℕ) := batch45 ++ batch46 ++ batch47 ++ batch48 ++ batch49 ++ batch50 ++ batch51 ++ batch52 ++ batch53 ++ batch54 ++ batch55 ++ batch56 ++ batch57 ++ batch58 ++ batch59 ++ batch60 ++ batch61 ++ batch62
private def allU1 : List (ℕ × ℕ × ℕ × ℕ) := batch63 ++ batch64 ++ batch65 ++ batch66 ++ batch67 ++ batch68 ++ batch69 ++ batch70 ++ batch71 ++ batch72 ++ batch73 ++ batch74 ++ batch75 ++ batch76 ++ batch77 ++ batch78 ++ batch79 ++ batch80 ++ batch81 ++ batch82 ++ batch83 ++ batch84 ++ batch85 ++ batch86

-- Coverage check: verifies that allV0/allV1/allU0/allU1 cover every (j, t) with 6<=j<=23, t<=j
private def findSeg (j t start : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Option ℕ
  | [] => none
  | (sj, st, sstart, scnt) :: rest =>
    if sj == j && st == t && sstart == start && 0 < scnt then some scnt
    else findSeg j t start rest

private theorem findSeg_sound (j t start : ℕ) :
    ∀ segs cnt, findSeg j t start segs = some cnt →
      (j, t, start, cnt) ∈ segs ∧ 0 < cnt := by
  intro segs
  induction segs with
  | nil => intro cnt h; simp [findSeg] at h
  | cons hd rest ih =>
    intro cnt h
    obtain ⟨sj, st, sstart, scnt⟩ := hd
    simp only [findSeg] at h
    split_ifs at h with hcond
    · injection h with hcnt
      subst hcnt
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hpos⟩ := hcond
      exact ⟨by simp, hpos⟩
    · obtain ⟨hmem, hpos⟩ := ih cnt h
      exact ⟨by simp [hmem], hpos⟩

private def coversRange (j t : ℕ) (segs : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | 0, _, _ => false
  | fuel + 1, start, rem =>
    match findSeg j t start segs with
    | none => false
    | some cnt =>
      if rem ≤ cnt then true
      else coversRange j t segs fuel (start + 2 * cnt) (rem - cnt)

private def checkCoverJT (j t : ℕ) : Bool :=
  let A := 1 <<< j
  let lo_m := max 7393 (A * A)
  let hi_m := min (4 * A * A - 1) 86000000000000
  if hi_m < lo_m then true
  else
    let S := 4 * A * (1 <<< t)
    let rlo := lo_m / S + 1
    let u_lo := if rlo % 2 == 0 then rlo + 1 else rlo
    let rhi := (A * A + hi_m) / S
    let u_hi := if rhi == 0 then 0 else if rhi % 2 == 0 then rhi - 1 else rhi
    if u_hi < u_lo then true
    else
      let n_u := (u_hi - u_lo) / 2 + 1
      let rv := A / u_lo
      let v_max := if rv == 0 then 0 else if rv % 2 == 0 then rv - 1 else rv
      if v_max == 0 then true
      else
        let n_v := (v_max + 1) / 2
        let s := (j + t + 2) % 2
        if n_v ≤ n_u then
          coversRange j t (if s == 0 then allV0 else allV1) 16 1 n_v
        else
          coversRange j t (if s == 0 then allU0 else allU1) 16 u_lo n_u

private theorem cover_all_ok :
    (List.range 18).all (fun i => (List.range (6 + i + 1)).all (fun t => checkCoverJT (6 + i) t)) = true := by
  decide +kernel

private theorem coversRange_sound (j t : ℕ) (segs : List (ℕ × ℕ × ℕ × ℕ)) :
    ∀ fuel rem start x, start % 2 = 1 → x % 2 = 1 → start ≤ x → x < start + 2 * rem →
      coversRange j t segs fuel start rem = true →
      ∃ st cnt, (j, t, st, cnt) ∈ segs ∧ st % 2 = 1 ∧ st ≤ x ∧ x < st + 2 * cnt := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem start x _ _ _ _ hcov
    cases rem with
    | zero => omega
    | succ _ => simp [coversRange] at hcov
  | succ f ih =>
    intro rem start x hst hx hle hlt hcov
    cases rem with
    | zero => omega
    | succ r =>
      simp only [coversRange] at hcov
      cases hfind : findSeg j t start segs with
      | none => rw [hfind] at hcov; simp at hcov
      | some scnt =>
        rw [hfind] at hcov
        obtain ⟨hmem, hcnt_pos⟩ := findSeg_sound j t start segs scnt hfind
        dsimp only at hcov
        by_cases hxcur : x < start + 2 * scnt
        · exact ⟨start, scnt, hmem, hst, hle, hxcur⟩
        · split_ifs at hcov with hdone
          · omega
          · exact ih (r + 1 - scnt) (start + 2 * scnt) x (by omega) hx (by omega) (by omega) hcov

-- Execute all 87 small local `have` certificates split across 4 top-level theorems
set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_V0_ok : ∀ seg ∈ allV0, checkSegV (tiledTrees patRowsU0) seg = true := by
  have hb0 : runBatchV0 batch0 = true := by decide +kernel
  have hb1 : runBatchV0 batch1 = true := by decide +kernel
  have hb2 : runBatchV0 batch2 = true := by decide +kernel
  have hb3 : runBatchV0 batch3 = true := by decide +kernel
  have hb4 : runBatchV0 batch4 = true := by decide +kernel
  have hb5 : runBatchV0 batch5 = true := by decide +kernel
  have hb6 : runBatchV0 batch6 = true := by decide +kernel
  have hb7 : runBatchV0 batch7 = true := by decide +kernel
  have hb8 : runBatchV0 batch8 = true := by decide +kernel
  have hb9 : runBatchV0 batch9 = true := by decide +kernel
  have hb10 : runBatchV0 batch10 = true := by decide +kernel
  have hb11 : runBatchV0 batch11 = true := by decide +kernel
  have hb12 : runBatchV0 batch12 = true := by decide +kernel
  have hb13 : runBatchV0 batch13 = true := by decide +kernel
  have hb14 : runBatchV0 batch14 = true := by decide +kernel
  have hb15 : runBatchV0 batch15 = true := by decide +kernel
  have hb16 : runBatchV0 batch16 = true := by decide +kernel
  have hb17 : runBatchV0 batch17 = true := by decide +kernel
  have hb18 : runBatchV0 batch18 = true := by decide +kernel
  have hb19 : runBatchV0 batch19 = true := by decide +kernel
  have hb20 : runBatchV0 batch20 = true := by decide +kernel
  have hb21 : runBatchV0 batch21 = true := by decide +kernel
  have hb22 : runBatchV0 batch22 = true := by decide +kernel
  have hb23 : runBatchV0 batch23 = true := by decide +kernel
  intro seg hseg
  dsimp only [allV0] at hseg
  simp only [List.mem_append, or_assoc] at hseg
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb0 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb1 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb2 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb3 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb4 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb5 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb6 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb7 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb8 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb9 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb10 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb11 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb12 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb13 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb14 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb15 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb16 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb17 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb18 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb19 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb20 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb21 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb22 seg h
  exact List.all_eq_true.mp hb23 seg hseg

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_V1_ok : ∀ seg ∈ allV1, checkSegV (tiledTrees patRowsU1) seg = true := by
  have hb24 : runBatchV1 batch24 = true := by decide +kernel
  have hb25 : runBatchV1 batch25 = true := by decide +kernel
  have hb26 : runBatchV1 batch26 = true := by decide +kernel
  have hb27 : runBatchV1 batch27 = true := by decide +kernel
  have hb28 : runBatchV1 batch28 = true := by decide +kernel
  have hb29 : runBatchV1 batch29 = true := by decide +kernel
  have hb30 : runBatchV1 batch30 = true := by decide +kernel
  have hb31 : runBatchV1 batch31 = true := by decide +kernel
  have hb32 : runBatchV1 batch32 = true := by decide +kernel
  have hb33 : runBatchV1 batch33 = true := by decide +kernel
  have hb34 : runBatchV1 batch34 = true := by decide +kernel
  have hb35 : runBatchV1 batch35 = true := by decide +kernel
  have hb36 : runBatchV1 batch36 = true := by decide +kernel
  have hb37 : runBatchV1 batch37 = true := by decide +kernel
  have hb38 : runBatchV1 batch38 = true := by decide +kernel
  have hb39 : runBatchV1 batch39 = true := by decide +kernel
  have hb40 : runBatchV1 batch40 = true := by decide +kernel
  have hb41 : runBatchV1 batch41 = true := by decide +kernel
  have hb42 : runBatchV1 batch42 = true := by decide +kernel
  have hb43 : runBatchV1 batch43 = true := by decide +kernel
  have hb44 : runBatchV1 batch44 = true := by decide +kernel
  intro seg hseg
  dsimp only [allV1] at hseg
  simp only [List.mem_append, or_assoc] at hseg
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb24 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb25 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb26 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb27 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb28 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb29 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb30 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb31 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb32 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb33 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb34 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb35 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb36 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb37 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb38 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb39 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb40 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb41 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb42 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb43 seg h
  exact List.all_eq_true.mp hb44 seg hseg

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_U0_ok : ∀ seg ∈ allU0, checkSegU (tiledTrees patRowsV0) seg = true := by
  have hb45 : runBatchU0 batch45 = true := by decide +kernel
  have hb46 : runBatchU0 batch46 = true := by decide +kernel
  have hb47 : runBatchU0 batch47 = true := by decide +kernel
  have hb48 : runBatchU0 batch48 = true := by decide +kernel
  have hb49 : runBatchU0 batch49 = true := by decide +kernel
  have hb50 : runBatchU0 batch50 = true := by decide +kernel
  have hb51 : runBatchU0 batch51 = true := by decide +kernel
  have hb52 : runBatchU0 batch52 = true := by decide +kernel
  have hb53 : runBatchU0 batch53 = true := by decide +kernel
  have hb54 : runBatchU0 batch54 = true := by decide +kernel
  have hb55 : runBatchU0 batch55 = true := by decide +kernel
  have hb56 : runBatchU0 batch56 = true := by decide +kernel
  have hb57 : runBatchU0 batch57 = true := by decide +kernel
  have hb58 : runBatchU0 batch58 = true := by decide +kernel
  have hb59 : runBatchU0 batch59 = true := by decide +kernel
  have hb60 : runBatchU0 batch60 = true := by decide +kernel
  have hb61 : runBatchU0 batch61 = true := by decide +kernel
  have hb62 : runBatchU0 batch62 = true := by decide +kernel
  intro seg hseg
  dsimp only [allU0] at hseg
  simp only [List.mem_append, or_assoc] at hseg
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb45 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb46 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb47 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb48 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb49 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb50 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb51 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb52 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb53 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb54 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb55 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb56 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb57 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb58 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb59 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb60 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb61 seg h
  exact List.all_eq_true.mp hb62 seg hseg

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_U1_ok : ∀ seg ∈ allU1, checkSegU (tiledTrees patRowsV1) seg = true := by
  have hb63 : runBatchU1 batch63 = true := by decide +kernel
  have hb64 : runBatchU1 batch64 = true := by decide +kernel
  have hb65 : runBatchU1 batch65 = true := by decide +kernel
  have hb66 : runBatchU1 batch66 = true := by decide +kernel
  have hb67 : runBatchU1 batch67 = true := by decide +kernel
  have hb68 : runBatchU1 batch68 = true := by decide +kernel
  have hb69 : runBatchU1 batch69 = true := by decide +kernel
  have hb70 : runBatchU1 batch70 = true := by decide +kernel
  have hb71 : runBatchU1 batch71 = true := by decide +kernel
  have hb72 : runBatchU1 batch72 = true := by decide +kernel
  have hb73 : runBatchU1 batch73 = true := by decide +kernel
  have hb74 : runBatchU1 batch74 = true := by decide +kernel
  have hb75 : runBatchU1 batch75 = true := by decide +kernel
  have hb76 : runBatchU1 batch76 = true := by decide +kernel
  have hb77 : runBatchU1 batch77 = true := by decide +kernel
  have hb78 : runBatchU1 batch78 = true := by decide +kernel
  have hb79 : runBatchU1 batch79 = true := by decide +kernel
  have hb80 : runBatchU1 batch80 = true := by decide +kernel
  have hb81 : runBatchU1 batch81 = true := by decide +kernel
  have hb82 : runBatchU1 batch82 = true := by decide +kernel
  have hb83 : runBatchU1 batch83 = true := by decide +kernel
  have hb84 : runBatchU1 batch84 = true := by decide +kernel
  have hb85 : runBatchU1 batch85 = true := by decide +kernel
  have hb86 : runBatchU1 batch86 = true := by decide +kernel
  intro seg hseg
  dsimp only [allU1] at hseg
  simp only [List.mem_append, or_assoc] at hseg
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb63 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb64 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb65 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb66 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb67 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb68 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb69 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb70 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb71 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb72 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb73 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb74 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb75 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb76 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb77 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb78 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb79 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb80 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb81 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb82 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb83 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb84 seg h
  rcases hseg with h | hseg
  · exact List.all_eq_true.mp hb85 seg h
  exact List.all_eq_true.mp hb86 seg hseg

private theorem batches_ok :
    (∀ seg ∈ allV0, checkSegV (tiledTrees patRowsU0) seg = true) ∧
    (∀ seg ∈ allV1, checkSegV (tiledTrees patRowsU1) seg = true) ∧
    (∀ seg ∈ allU0, checkSegU (tiledTrees patRowsV0) seg = true) ∧
    (∀ seg ∈ allU1, checkSegU (tiledTrees patRowsV1) seg = true) :=
  ⟨batches_V0_ok, batches_V1_ok, batches_U0_ok, batches_U1_ok⟩

-- Soundness of remaining-prime point checks & bitscan
private theorem quad_u_mod {p S V u : ℕ} (hp : 0 < p) (hle : u * V ≤ S) :
    (u * (S - u * V)) % p = ((u % p) * (S % p + p - ((V % p) * (u % p)) % p)) % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  have hsub : ((V % p) * (u % p)) % p ≤ S % p + p := by
    have := Nat.mod_lt ((V % p) * (u % p)) hp; omega
  simp only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hsub, Nat.cast_add,
      ZMod.natCast_mod, ZMod.natCast_self]
  ring

private theorem quad_v_mod {p S u v : ℕ} (hp : 0 < p) (hle : u * (v * v) ≤ S) :
    (u * (S - u * (v * v))) % p =
      ((u % p) * (S % p + p - ((u % p) * (((v % p) * (v % p)) % p)) % p)) % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  have hsub : ((u % p) * (((v % p) * (v % p)) % p)) % p ≤ S % p + p := by
    have := Nat.mod_lt ((u % p) * (((v % p) * (v % p)) % p)) hp; omega
  simp only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hsub, Nat.cast_add,
      ZMod.natCast_mod, ZMod.natCast_self]
  ring

private theorem checkSingleU_sound {S V u m : ℕ} (hle : u * V ≤ S) (hm : m = u * (S - u * V))
    (ht : IsTerm m) :
    ∀ L : List (ℕ × ℕ), (∀ pm ∈ L, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m) →
      checkSingleU S V u L = true → False := by
  intro L
  induction L with
  | nil => intro _ h; simp [checkSingleU] at h
  | cons hd rest ih =>
    intro hsub hrun
    obtain ⟨p, survM⟩ := hd
    simp only [checkSingleU] at hrun
    obtain ⟨hmem, hsq⟩ := hsub (p, survM) (by simp)
    obtain ⟨hp, _, _, _⟩ := survTbl33_valid (p, survM) hmem
    split_ifs at hrun with hnot
    · have hfalse : survM.testBit ((u % p * (S % p + p - (V % p * (u % p)) % p)) % p) = false := by
        simpa using hnot
      have htrue := isTerm_mul_sq_surv hmem hsq ht (1 : ZMod p)
        (by have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero)
        (Nat.mod_lt m hp.pos) (by rw [ZMod.natCast_mod, one_pow, one_mul])
      rw [hm, quad_u_mod hp.pos hle] at htrue
      rw [hfalse] at htrue; exact Bool.noConfusion htrue
    · exact ih (fun pm hpm => hsub pm (by simp [hpm])) hrun

private theorem checkSingleV_sound {S u v m : ℕ} (hle : u * (v * v) ≤ S)
    (hm : m = u * (S - u * (v * v))) (ht : IsTerm m) :
    ∀ L : List (ℕ × ℕ), (∀ pm ∈ L, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m) →
      checkSingleV S u v L = true → False := by
  intro L
  induction L with
  | nil => intro _ h; simp [checkSingleV] at h
  | cons hd rest ih =>
    intro hsub hrun
    obtain ⟨p, survM⟩ := hd
    simp only [checkSingleV] at hrun
    obtain ⟨hmem, hsq⟩ := hsub (p, survM) (by simp)
    obtain ⟨hp, _, _, _⟩ := survTbl33_valid (p, survM) hmem
    split_ifs at hrun with hup0 hnot
    · exact ih (fun pm hpm => hsub pm (by simp [hpm])) hrun
    · have hfalse : survM.testBit ((u % p * (S % p + p - (u % p * ((v % p * (v % p)) % p)) % p)) % p) = false := by
        simpa using hnot
      have htrue := isTerm_mul_sq_surv hmem hsq ht (1 : ZMod p)
        (by have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero)
        (Nat.mod_lt m hp.pos) (by rw [ZMod.natCast_mod, one_pow, one_mul])
      rw [hm, quad_v_mod hp.pos hle] at htrue
      rw [hfalse] at htrue; exact Bool.noConfusion htrue
    · exact ih (fun pm hpm => hsub pm (by simp [hpm])) hrun

private theorem checkBitsU_sound {remTbl : List (ℕ × ℕ)} {S V u0 m : ℕ}
    (ht : IsTerm m) (hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m) :
    ∀ d base mask k,
      k < 2 ^ d →
      mask.testBit k = true →
      (u0 + 2 * (base + k)) * V ≤ S →
      m = (u0 + 2 * (base + k)) * (S - (u0 + 2 * (base + k)) * V) →
      checkBitsU remTbl S V u0 d base mask = true → False := by
  intro d
  induction d with
  | zero =>
    intro base mask k hk hbit hle hm hrun
    have hk0 : k = 0 := by omega
    subst hk0
    cases mask with
    | zero => simp at hbit
    | succ _ =>
      simp only [checkBitsU] at hrun
      rw [add_zero] at hle hm
      exact checkSingleU_sound hle hm ht remTbl hrem hrun
  | succ d ih =>
    intro base mask k hk hbit hle hm hrun
    cases mask with
    | zero => simp at hbit
    | succ n =>
      simp only [checkBitsU, Bool.and_eq_true] at hrun
      obtain ⟨hlo_run, hhi_run⟩ := hrun
      have hhalf : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hhalf] at hlo_run hhi_run
      by_cases hlt : k < 2 ^ d
      · have hlo_bit : ((n + 1) &&& ((1 <<< 2 ^ d) - 1)).testBit k = true := by
          rw [Nat.testBit_and, hbit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
          simp [hlt]
        exact ih base _ k hlt hlo_bit hle hm hlo_run
      · have hk' : k - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hk; omega
        have hhi_bit : ((n + 1) >>> 2 ^ d).testBit (k - 2 ^ d) = true := by
          rw [Nat.testBit_shiftRight]
          have heq : 2 ^ d + (k - 2 ^ d) = k := by omega
          rwa [heq]
        have hbase_eq : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
        exact ih (base + 2 ^ d) _ (k - 2 ^ d) hk' hhi_bit (hbase_eq.symm ▸ hle) (hbase_eq.symm ▸ hm) hhi_run

private theorem checkBitsV_sound {remTbl : List (ℕ × ℕ)} {S u v0 m : ℕ}
    (ht : IsTerm m) (hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m) :
    ∀ d base mask k,
      k < 2 ^ d →
      mask.testBit k = true →
      u * ((v0 + 2 * (base + k)) * (v0 + 2 * (base + k))) ≤ S →
      m = u * (S - u * ((v0 + 2 * (base + k)) * (v0 + 2 * (base + k)))) →
      checkBitsV remTbl S u v0 d base mask = true → False := by
  intro d
  induction d with
  | zero =>
    intro base mask k hk hbit hle hm hrun
    have hk0 : k = 0 := by omega
    subst hk0
    cases mask with
    | zero => simp at hbit
    | succ _ =>
      simp only [checkBitsV] at hrun
      rw [add_zero] at hle hm
      exact checkSingleV_sound hle hm ht remTbl hrem hrun
  | succ d ih =>
    intro base mask k hk hbit hle hm hrun
    cases mask with
    | zero => simp at hbit
    | succ n =>
      simp only [checkBitsV, Bool.and_eq_true] at hrun
      obtain ⟨hlo_run, hhi_run⟩ := hrun
      have hhalf : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hhalf] at hlo_run hhi_run
      by_cases hlt : k < 2 ^ d
      · have hlo_bit : ((n + 1) &&& ((1 <<< 2 ^ d) - 1)).testBit k = true := by
          rw [Nat.testBit_and, hbit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
          simp [hlt]
        exact ih base _ k hlt hlo_bit hle hm hlo_run
      · have hk' : k - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hk; omega
        have hhi_bit : ((n + 1) >>> 2 ^ d).testBit (k - 2 ^ d) = true := by
          rw [Nat.testBit_shiftRight]
          have heq : 2 ^ d + (k - 2 ^ d) = k := by omega
          rwa [heq]
        have hbase_eq : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
        exact ih (base + 2 ^ d) _ (k - 2 ^ d) hk' hhi_bit (hbase_eq.symm ▸ hle) (hbase_eq.symm ▸ hm) hhi_run

-- Scaled-pattern soundness for U and V
private theorem scaled_u_bit_true {m p survM s2 q u v K : ℕ}
    (hmem : (p, survM) ∈ survTbl33) (hsq : p * p ≤ m) (ht : IsTerm m)
    (hle : u * (v * v) ≤ s2 * (2 ^ q) ^ 2) (hm : m = u * (s2 * (2 ^ q) ^ 2 - u * (v * v)))
    (hu : u = 1 + 2 * K) :
    let r0 := ((v % p) * inv2Pow p q) % p
    let r := min r0 (p - r0)
    (buildPatUNorm p survM s2 r).testBit (K % p) = true := by
  obtain ⟨hp, hne2, -, -⟩ := survTbl33_valid (p, survM) hmem
  dsimp only at hp hne2
  dsimp only
  set r0 := ((v % p) * inv2Pow p q) % p
  set r := min r0 (p - r0)
  rw [(buildPatUNorm_spec p survM s2 r).2 (K % p) (Nat.mod_lt K hp.pos)]
  set mv := ((1 + 2 * (K % p)) % p * (s2 + p - (((r * r) % p) * ((1 + 2 * (K % p)) % p)) % p)) % p
  have hmv_lt : mv < p := Nat.mod_lt _ hp.pos
  have hr_sq : ((r : ZMod p)) ^ 2 = ((v : ZMod p) * (inv2Pow p q : ZMod p)) ^ 2 := by
    have hr0_z : (r0 : ZMod p) = (v : ZMod p) * (inv2Pow p q : ZMod p) := by
      dsimp [r0]; simp [ZMod.natCast_mod]
    have hr0_lt : r0 < p := Nat.mod_lt _ hp.pos
    dsimp [r]
    rcases le_total r0 (p - r0) with hle' | hle'
    · rw [min_eq_left hle', hr0_z]
    · rw [min_eq_right hle', Nat.cast_sub (by omega : r0 ≤ p), ZMod.natCast_self, zero_sub, neg_sq, hr0_z]
  have hia := inv2Pow_mul hp hne2 q
  have hmv_eq : (mv : ZMod p) = (inv2Pow p q : ZMod p) ^ 2 * (m : ZMod p) := by
    have hsub : (((r * r) % p) * ((1 + 2 * (K % p)) % p)) % p ≤ s2 + p := by
      have := Nat.mod_lt (((r * r) % p) * ((1 + 2 * (K % p)) % p)) hp.pos; omega
    have hu_z : (((1 + 2 * (K % p)) % p : ℕ) : ZMod p) = (u : ZMod p) := by
      rw [hu, ZMod.natCast_mod]; push_cast; simp [ZMod.natCast_mod]
    dsimp only [mv]
    rw [ZMod.natCast_mod, Nat.cast_mul, hu_z, Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_self,
        add_zero, ZMod.natCast_mod, Nat.cast_mul, hu_z, ZMod.natCast_mod, Nat.cast_mul, ← sq, hr_sq]
    rw [hm, Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    calc (u : ZMod p) * ((s2 : ZMod p) - ((v : ZMod p) * (inv2Pow p q : ZMod p)) ^ 2 * (u : ZMod p))
        = (u : ZMod p) * ((s2 : ZMod p) * ((2 : ZMod p) ^ q * (inv2Pow p q : ZMod p)) ^ 2 -
            ((v : ZMod p) * (inv2Pow p q : ZMod p)) ^ 2 * (u : ZMod p)) := by rw [hia, one_pow, mul_one]
      _ = (inv2Pow p q : ZMod p) ^ 2 * ((u : ZMod p) * ((s2 : ZMod p) * ((2 : ZMod p) ^ q) ^ 2 -
            (u : ZMod p) * ((v : ZMod p) * (v : ZMod p)))) := by ring
  exact isTerm_mul_sq_surv hmem hsq ht (inv2Pow p q : ZMod p) (inv2Pow_ne_zero hp hne2 q) hmv_lt hmv_eq

private theorem scaled_v_bit_true {m p survM s2 q u v K : ℕ}
    (hmem : (p, survM) ∈ survTbl33) (hsq : p * p ≤ m) (ht : IsTerm m)
    (hle : u * (v * v) ≤ s2 * (2 ^ q) ^ 2) (hm : m = u * (s2 * (2 ^ q) ^ 2 - u * (v * v)))
    (hv : v = 1 + 2 * K) :
    let r := ((u % p) * ((inv2Pow p q * inv2Pow p q) % p)) % p
    (buildPatVNorm p survM s2 r).testBit (K % p) = true := by
  obtain ⟨hp, hne2, -, -⟩ := survTbl33_valid (p, survM) hmem
  dsimp only at hp hne2
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  set r := ((u % p) * ((inv2Pow p q * inv2Pow p q) % p)) % p
  rw [(buildPatVNorm_spec p survM s2 r).2 (K % p) (Nat.mod_lt K hp.pos)]
  set mv := (r * (s2 + p - (r * (((1 + 2 * (K % p)) % p * ((1 + 2 * (K % p)) % p)) % p)) % p)) % p
  have hmv_lt : mv < p := Nat.mod_lt _ hp.pos
  have hr_z : (r : ZMod p) = (u : ZMod p) * (inv2Pow p q : ZMod p) ^ 2 := by
    dsimp [r]; simp [ZMod.natCast_mod, sq]
  have hia := inv2Pow_mul hp hne2 q
  have hmv_eq : (mv : ZMod p) = ((inv2Pow p q : ZMod p) ^ 2) ^ 2 * (m : ZMod p) := by
    have hsub : (r * (((1 + 2 * (K % p)) % p * ((1 + 2 * (K % p)) % p)) % p)) % p ≤ s2 + p := by
      have := Nat.mod_lt (r * (((1 + 2 * (K % p)) % p * ((1 + 2 * (K % p)) % p)) % p)) hp.pos; omega
    have hv_z : (((1 + 2 * (K % p)) % p : ℕ) : ZMod p) = (v : ZMod p) := by
      rw [hv, ZMod.natCast_mod]; push_cast; simp [ZMod.natCast_mod]
    dsimp only [mv]
    rw [ZMod.natCast_mod, Nat.cast_mul, hr_z, Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_self,
        add_zero, ZMod.natCast_mod, Nat.cast_mul, hr_z, ZMod.natCast_mod, Nat.cast_mul, hv_z]
    rw [hm, Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    calc (u : ZMod p) * (inv2Pow p q : ZMod p) ^ 2 *
          ((s2 : ZMod p) - (u : ZMod p) * (inv2Pow p q : ZMod p) ^ 2 * ((v : ZMod p) * (v : ZMod p)))
        = (u : ZMod p) * (inv2Pow p q : ZMod p) ^ 2 *
          ((s2 : ZMod p) * ((2 : ZMod p) ^ q * (inv2Pow p q : ZMod p)) ^ 2 -
            (u : ZMod p) * (inv2Pow p q : ZMod p) ^ 2 * ((v : ZMod p) * (v : ZMod p))) := by
              rw [hia, one_pow, mul_one]
      _ = ((inv2Pow p q : ZMod p) ^ 2) ^ 2 * ((u : ZMod p) * ((s2 : ZMod p) * ((2 : ZMod p) ^ q) ^ 2 -
            (u : ZMod p) * ((v : ZMod p) * (v : ZMod p)))) := by ring
  exact isTerm_mul_sq_surv hmem hsq ht ((inv2Pow p q : ZMod p) ^ 2)
    (pow_ne_zero 2 (inv2Pow_ne_zero hp hne2 q)) hmv_lt hmv_eq

private theorem applyTlist_bit {koff k : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (mask : ℕ),
      (∀ pm ∈ L, (pm.2 >>> (koff % pm.1)).testBit k = true) →
      mask.testBit k = true →
      (applyTlist koff L mask).testBit k = true := by
  intro L
  induction L with
  | nil =>
    intro mask _ hbit
    cases mask with
    | zero => simp at hbit
    | succ _ => simpa [applyTlist] using hbit
  | cons hd rest ih =>
    intro mask hL hbit
    cases mask with
    | zero => simp at hbit
    | succ n =>
      obtain ⟨p, tm⟩ := hd
      simp only [applyTlist]
      apply ih
      · exact fun pm hpm => hL pm (by simp [hpm])
      · rw [Nat.testBit_and, hbit, hL (p, tm) (by simp)]; rfl

private theorem applyLazyU_bit {v koff k : ℕ} :
    ∀ (L : List (ℕ × ℕ × ℕ × BTree)) (mask : ℕ),
      (∀ x ∈ L,
        let (p, invA, d, tree) := x
        let r0 := ((v % p) * invA) % p
        let r := min r0 (p - r0)
        ((btreeGet d r tree) >>> (koff % p)).testBit k = true) →
      mask.testBit k = true →
      (applyLazyU v koff L mask).testBit k = true := by
  intro L
  induction L with
  | nil =>
    intro mask _ hbit
    cases mask with
    | zero => simp at hbit
    | succ _ => simpa [applyLazyU] using hbit
  | cons hd rest ih =>
    intro mask hL hbit
    cases mask with
    | zero => simp at hbit
    | succ n =>
      obtain ⟨p, invA, d, tree⟩ := hd
      simp only [applyLazyU]
      apply ih
      · exact fun x hx => hL x (by simp [hx])
      · rw [Nat.testBit_and, hbit, hL (p, invA, d, tree) (by simp)]; rfl

private theorem applyLazyV_bit {u off k : ℕ} :
    ∀ (L : List (ℕ × ℕ × ℕ × BTree)) (mask : ℕ),
      (∀ x ∈ L,
        let (p, invA2, d, tree) := x
        let r := ((u % p) * invA2) % p
        r ≠ 0 → ((btreeGet d r tree) >>> (off % p)).testBit k = true) →
      mask.testBit k = true →
      (applyLazyV u off L mask).testBit k = true := by
  intro L
  induction L with
  | nil =>
    intro mask _ hbit
    cases mask with
    | zero => simp at hbit
    | succ _ => simpa [applyLazyV] using hbit
  | cons hd rest ih =>
    intro mask hL hbit
    cases mask with
    | zero => simp at hbit
    | succ n =>
      obtain ⟨p, invA2, d, tree⟩ := hd
      simp only [applyLazyV]
      split_ifs with hr0
      · exact ih (n + 1) (fun x hx => hL x (by simp [hx])) hbit
      · apply ih
        · exact fun x hx => hL x (by simp [hx])
        · have hne : ((u % p) * invA2) % p ≠ 0 := by
            intro h0; exact hr0 (beq_iff_eq.mpr h0)
          rw [Nat.testBit_and, hbit, hL (p, invA2, d, tree) (by simp) hne]; rfl

private theorem checkIntervalU_sound {rows : List (ℕ × ℕ × ℕ × List ℕ)} {remTbl : List (ℕ × ℕ)}
    {s2 q v u_lo k0 cnt k m : ℕ}
    (hrows : checkPatRowsU s2 rows = true)
    (hm_lo : 7392 < m) (hk : k < cnt) (hu_lo : u_lo = 1 + 2 * k0)
    (hle : (u_lo + 2 * k) * (v * v) ≤ s2 * (2 ^ q) ^ 2)
    (hm : m = (u_lo + 2 * k) * (s2 * (2 ^ q) ^ 2 - (u_lo + 2 * k) * (v * v)))
    (ht : IsTerm m)
    (hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m)
    (hchk : checkIntervalU
      ((tiledTrees rows).map fun (p, d, tree) => (p, inv2Pow p q, d, tree))
      remTbl (s2 * (2 ^ q) ^ 2) v u_lo k0 cnt = true) : False := by
  set invList := (tiledTrees rows).map fun (p, d, tree) => (p, inv2Pow p q, d, tree)
  have htree_ok : ∀ off i : ℕ, i < 4096 → off + i = k →
      ∀ x ∈ invList,
        let (p, invA, d, tree) := x
        let r0 := ((v % p) * invA) % p
        let r := min r0 (p - r0)
        ((btreeGet d r tree) >>> ((k0 + off) % p)).testBit i = true := by
    intro off i hi hoff x hx
    obtain ⟨⟨p0, d0, tree⟩, hmem_t, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨p, survM, d, pats⟩, hmem_r, heq_t⟩ := List.mem_map.mp hmem_t
    injection heq_t with hp_eq hrest_eq
    injection hrest_eq with hd_eq htree_eq
    subst hp_eq hd_eq htree_eq
    have hrow := List.all_eq_true.mp hrows (p, survM, d, pats) hmem_r
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hrow
    obtain ⟨⟨⟨⟨hp59, ⟨⟨p1, s1⟩, hmem33', heq_ps⟩⟩, hplen⟩, hpowd⟩, hpatok⟩ := hrow
    obtain ⟨rfl, rfl⟩ := heq_ps
    have hmem33 : (p1, s1) ∈ survTbl33 := hmem33'
    obtain ⟨hp, hne2, _, _⟩ := survTbl33_valid (p1, s1) hmem33
    dsimp only at hp hne2
    have hodd : p1 % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
    have hsq : p1 * p1 ≤ m := by nlinarith
    set r0 := ((v % p1) * inv2Pow p1 q) % p1
    set r := min r0 (p1 - r0)
    have hr0_lt : r0 < p1 := Nat.mod_lt _ hp.pos
    have hr_lt : r < (p1 + 1) / 2 := by dsimp [r]; omega
    have hr_d : r < 2 ^ d := lt_of_lt_of_le hr_lt hpowd
    dsimp only
    rw [btreeGet_btreeBuild _ d 0 1 r hr_d, zero_add, one_mul]
    have hget : pats.getD r 0 = buildPatUNorm p1 s1 s2 r := by
      have := checkPatListU_sound p1 s1 s2 pats 0 hpatok r (by omega)
      simpa using this
    rw [hget, Nat.testBit_shiftRight]
    have hpat_lt := (buildPatUNorm_spec p1 s1 s2 r).1
    have hidx_lt : (k0 + off) % p1 + i < 4096 + p1 := by have := Nat.mod_lt (k0 + off) hp.pos; omega
    have hw13 : 4096 + p1 ≤ p1 * 2 ^ 13 := by have := hp.two_le; omega
    rw [tileMask_testBit p1 _ (4096 + p1) hp.pos hpat_lt hw13 _ hidx_lt]
    have hmod : ((k0 + off) % p1 + i) % p1 = (k0 + k) % p1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, hoff]
    rw [hmod]
    exact scaled_u_bit_true hmem33 hsq ht hle hm (by omega)
  unfold checkIntervalU at hchk
  by_cases hW : cnt ≤ 4096
  · rw [if_pos hW] at hchk
    dsimp only at hchk
    have hinit : ((1 <<< cnt) - 1).testBit k = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    have hm1_bit : (applyLazyU v k0 invList ((1 <<< cnt) - 1)).testBit k = true :=
      applyLazyU_bit invList _ (by simpa using htree_ok 0 k (by omega) (by omega)) hinit
    by_cases hm0 : (applyLazyU v k0 invList ((1 <<< cnt) - 1) == 0) = true
    · have h0 : applyLazyU v k0 invList ((1 <<< cnt) - 1) = 0 := beq_iff_eq.mp hm0
      rw [h0] at hm1_bit; simp at hm1_bit
    · rw [if_neg hm0] at hchk
      exact checkBitsU_sound ht hrem 12 0 _ k (by omega) hm1_bit (by simpa using hle) (by simpa using hm) hchk
  · rw [if_neg hW] at hchk
    dsimp only at hchk
    set tlist := invList.map fun (p, invA, d, tree) =>
      let r0 := ((v % p) * invA) % p
      let r := min r0 (p - r0)
      (p, btreeGet d r tree)
    have hgo : ∀ fuel off, off ≤ k → k < off + 4096 * fuel →
        checkSlicesUGo tlist remTbl (s2 * (2 ^ q) ^ 2) (v * v) u_lo k0 cnt fuel off = true → False := by
      intro fuel
      induction fuel with
      | zero => intro off h1 h2 _; omega
      | succ f ih =>
        intro off hge hlt hrun
        simp only [checkSlicesUGo] at hrun
        by_cases hdone : cnt ≤ off
        · omega
        · rw [if_neg hdone] at hrun
          by_cases hm0 : (applyTlist (k0 + off) tlist ((1 <<< min 4096 (cnt - off)) - 1) == 0) = true
          · rw [if_pos hm0] at hrun
            by_cases hcur : k < off + 4096
            · let i := k - off
              have hi : i < min 4096 (cnt - off) := by dsimp [i]; omega
              have hinit : ((1 <<< min 4096 (cnt - off)) - 1).testBit i = true := by
                rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
              have htlist_ok : ∀ pm ∈ tlist, (pm.2 >>> ((k0 + off) % pm.1)).testBit i = true := by
                intro pm hpm
                obtain ⟨⟨p, invA, d, tree⟩, hx, rfl⟩ := List.mem_map.mp hpm
                exact htree_ok off i (by omega) (by dsimp [i]; omega) (p, invA, d, tree) hx
              have hm1_bit : (applyTlist (k0 + off) tlist ((1 <<< min 4096 (cnt - off)) - 1)).testBit i = true :=
                applyTlist_bit tlist _ htlist_ok hinit
              have h0 := beq_iff_eq.mp hm0
              rw [h0] at hm1_bit; simp at hm1_bit
            · exact ih (off + 4096) (by omega) (by omega) hrun
          · rw [if_neg hm0] at hrun
            by_cases hbits : checkBitsU remTbl (s2 * (2 ^ q) ^ 2) (v * v) (u_lo + 2 * off) 12 0
                (applyTlist (k0 + off) tlist ((1 <<< min 4096 (cnt - off)) - 1)) = true
            · rw [if_pos hbits] at hrun
              by_cases hcur : k < off + 4096
              · let i := k - off
                have hi : i < min 4096 (cnt - off) := by dsimp [i]; omega
                have hinit : ((1 <<< min 4096 (cnt - off)) - 1).testBit i = true := by
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
                have htlist_ok : ∀ pm ∈ tlist, (pm.2 >>> ((k0 + off) % pm.1)).testBit i = true := by
                  intro pm hpm
                  obtain ⟨⟨p, invA, d, tree⟩, hx, rfl⟩ := List.mem_map.mp hpm
                  exact htree_ok off i (by omega) (by dsimp [i]; omega) (p, invA, d, tree) hx
                have hm1_bit : (applyTlist (k0 + off) tlist ((1 <<< min 4096 (cnt - off)) - 1)).testBit i = true :=
                  applyTlist_bit tlist _ htlist_ok hinit
                have heq : u_lo + 2 * off + 2 * (0 + i) = u_lo + 2 * k := by dsimp [i]; omega
                exact checkBitsU_sound ht hrem 12 0 _ i (by omega) hm1_bit
                  (heq.symm ▸ hle) (heq.symm ▸ hm) hbits
              · exact ih (off + 4096) (by omega) (by omega) hrun
            · rw [if_neg hbits] at hrun; simp at hrun
    exact hgo (cnt / 4096 + 1) 0 (Nat.zero_le k) (by omega) hchk

private theorem checkIntervalV_sound {rows : List (ℕ × ℕ × ℕ × List ℕ)} {remTbl : List (ℕ × ℕ)}
    {s2 q u cnt k m : ℕ}
    (hrows : checkPatRowsV s2 rows = true)
    (hm_lo : 7392 < m) (hk : k < cnt)
    (hle : u * ((1 + 2 * k) * (1 + 2 * k)) ≤ s2 * (2 ^ q) ^ 2)
    (hm : m = u * (s2 * (2 ^ q) ^ 2 - u * ((1 + 2 * k) * (1 + 2 * k))))
    (ht : IsTerm m)
    (hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m)
    (hchk : checkIntervalV
      ((tiledTrees rows).map fun (p, d, tree) =>
        let ia := inv2Pow p q
        (p, (ia * ia) % p, d, tree))
      remTbl (s2 * (2 ^ q) ^ 2) u cnt = true) : False := by
  set invList := (tiledTrees rows).map fun (p, d, tree) =>
    let ia := inv2Pow p q
    (p, (ia * ia) % p, d, tree)
  have htree_ok : ∀ off i : ℕ, i < 4096 → off + i = k →
      ∀ x ∈ invList,
        let (p, invA2, d, tree) := x
        let r := ((u % p) * invA2) % p
        r ≠ 0 → ((btreeGet d r tree) >>> (off % p)).testBit i = true := by
    intro off i hi hoff x hx
    obtain ⟨⟨p0, d0, tree⟩, hmem_t, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨p, survM, d, pats⟩, hmem_r, heq_t⟩ := List.mem_map.mp hmem_t
    injection heq_t with hp_eq hrest_eq
    injection hrest_eq with hd_eq htree_eq
    subst hp_eq hd_eq htree_eq
    have hrow := List.all_eq_true.mp hrows (p, survM, d, pats) hmem_r
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hrow
    obtain ⟨⟨⟨⟨hp59, ⟨⟨p1, s1⟩, hmem33', heq_ps⟩⟩, hplen⟩, hpowd⟩, hpatok⟩ := hrow
    obtain ⟨rfl, rfl⟩ := heq_ps
    have hmem33 : (p1, s1) ∈ survTbl33 := hmem33'
    obtain ⟨hp, _, _, _⟩ := survTbl33_valid (p1, s1) hmem33
    dsimp only at hp
    have hsq : p1 * p1 ≤ m := by nlinarith
    intro _
    set r := ((u % p1) * ((inv2Pow p1 q * inv2Pow p1 q) % p1)) % p1
    have hr_lt : r < p1 := Nat.mod_lt _ hp.pos
    have hr_d : r < 2 ^ d := lt_of_lt_of_le hr_lt hpowd
    dsimp only
    rw [btreeGet_btreeBuild _ d 0 1 r hr_d, zero_add, one_mul]
    have hget : pats.getD r 0 = buildPatVNorm p1 s1 s2 r := by
      have := checkPatListV_sound p1 s1 s2 pats 0 hpatok r (by omega)
      simpa using this
    rw [hget, Nat.testBit_shiftRight]
    have hpat_lt := (buildPatVNorm_spec p1 s1 s2 r).1
    have hidx_lt : off % p1 + i < 4096 + p1 := by have := Nat.mod_lt off hp.pos; omega
    have hw13 : 4096 + p1 ≤ p1 * 2 ^ 13 := by have := hp.two_le; omega
    rw [tileMask_testBit p1 _ (4096 + p1) hp.pos hpat_lt hw13 _ hidx_lt]
    have hmod : (off % p1 + i) % p1 = k % p1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hoff]
    rw [hmod]
    exact scaled_v_bit_true hmem33 hsq ht hle hm rfl
  unfold checkIntervalV at hchk
  by_cases hW : cnt ≤ 4096
  · rw [if_pos hW] at hchk
    dsimp only at hchk
    have hinit : ((1 <<< cnt) - 1).testBit k = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    have hm1_bit : (applyLazyV u 0 invList ((1 <<< cnt) - 1)).testBit k = true :=
      applyLazyV_bit invList _ (by simpa using htree_ok 0 k (by omega) (by omega)) hinit
    by_cases hm0 : (applyLazyV u 0 invList ((1 <<< cnt) - 1) == 0) = true
    · have h0 : applyLazyV u 0 invList ((1 <<< cnt) - 1) = 0 := beq_iff_eq.mp hm0
      rw [h0] at hm1_bit; simp at hm1_bit
    · rw [if_neg hm0] at hchk
      exact checkBitsV_sound ht hrem 12 0 _ k (by omega) hm1_bit (by simpa using hle) (by simpa using hm) hchk
  · rw [if_neg hW] at hchk
    dsimp only at hchk
    set tlist := invList.filterMap fun (p, invA2, d, tree) =>
      let r := ((u % p) * invA2) % p
      if r == 0 then none else some (p, btreeGet d r tree)
    have hgo : ∀ fuel off, off ≤ k → k < off + 4096 * fuel →
        checkSlicesVGo tlist remTbl (s2 * (2 ^ q) ^ 2) u cnt fuel off = true → False := by
      intro fuel
      induction fuel with
      | zero => intro off h1 h2 _; omega
      | succ f ih =>
        intro off hge hlt hrun
        simp only [checkSlicesVGo] at hrun
        by_cases hdone : cnt ≤ off
        · omega
        · rw [if_neg hdone] at hrun
          by_cases hm0 : (applyTlist off tlist ((1 <<< min 4096 (cnt - off)) - 1) == 0) = true
          · rw [if_pos hm0] at hrun
            by_cases hcur : k < off + 4096
            · let i := k - off
              have hi : i < min 4096 (cnt - off) := by dsimp [i]; omega
              have hinit : ((1 <<< min 4096 (cnt - off)) - 1).testBit i = true := by
                rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
              have htlist_ok : ∀ pm ∈ tlist, (pm.2 >>> (off % pm.1)).testBit i = true := by
                intro pm hpm
                obtain ⟨⟨p, invA2, d, tree⟩, hx, hsome⟩ := List.mem_filterMap.mp hpm
                dsimp only at hsome
                by_cases hr0 : (((u % p) * invA2) % p == 0) = true
                · rw [if_pos hr0] at hsome; simp at hsome
                · rw [if_neg hr0] at hsome
                  injection hsome with hpm_eq
                  subst hpm_eq
                  have hne : ((u % p) * invA2) % p ≠ 0 := fun h0 => hr0 (beq_iff_eq.mpr h0)
                  exact htree_ok off i (by omega) (by dsimp [i]; omega) (p, invA2, d, tree) hx hne
              have hm1_bit : (applyTlist off tlist ((1 <<< min 4096 (cnt - off)) - 1)).testBit i = true :=
                applyTlist_bit tlist _ htlist_ok hinit
              have h0 := beq_iff_eq.mp hm0
              rw [h0] at hm1_bit; simp at hm1_bit
            · exact ih (off + 4096) (by omega) (by omega) hrun
          · rw [if_neg hm0] at hrun
            by_cases hbits : checkBitsV remTbl (s2 * (2 ^ q) ^ 2) u (1 + 2 * off) 12 0
                (applyTlist off tlist ((1 <<< min 4096 (cnt - off)) - 1)) = true
            · rw [if_pos hbits] at hrun
              by_cases hcur : k < off + 4096
              · let i := k - off
                have hi : i < min 4096 (cnt - off) := by dsimp [i]; omega
                have hinit : ((1 <<< min 4096 (cnt - off)) - 1).testBit i = true := by
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
                have htlist_ok : ∀ pm ∈ tlist, (pm.2 >>> (off % pm.1)).testBit i = true := by
                  intro pm hpm
                  obtain ⟨⟨p, invA2, d, tree⟩, hx, hsome⟩ := List.mem_filterMap.mp hpm
                  dsimp only at hsome
                  by_cases hr0 : (((u % p) * invA2) % p == 0) = true
                  · rw [if_pos hr0] at hsome; simp at hsome
                  · rw [if_neg hr0] at hsome
                    injection hsome with hpm_eq
                    subst hpm_eq
                    have hne : ((u % p) * invA2) % p ≠ 0 := fun h0 => hr0 (beq_iff_eq.mpr h0)
                    exact htree_ok off i (by omega) (by dsimp [i]; omega) (p, invA2, d, tree) hx hne
                have hm1_bit : (applyTlist off tlist ((1 <<< min 4096 (cnt - off)) - 1)).testBit i = true :=
                  applyTlist_bit tlist _ htlist_ok hinit
                have heq : 1 + 2 * off + 2 * (0 + i) = 1 + 2 * k := by dsimp [i]; omega
                exact checkBitsV_sound ht hrem 12 0 _ i (by omega) hm1_bit
                  (heq.symm ▸ hle) (heq.symm ▸ hm) hbits
              · exact ih (off + 4096) (by omega) (by omega) hrun
            · rw [if_neg hbits] at hrun; simp at hrun
    exact hgo (cnt / 4096 + 1) 0 (Nat.zero_le k) (by omega) hchk

private theorem loopV_sound {rows : List (ℕ × ℕ × ℕ × List ℕ)} {remTbl : List (ℕ × ℕ)}
    {s2 q A u_lo k0 u_hi u v m : ℕ}
    (hrows : checkPatRowsU s2 rows = true) (hm_lo : 7392 < m)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1) (hulo : u_lo = 1 + 2 * k0)
    (hu_lo : u_lo ≤ u) (hu_hi : u ≤ u_hi) (huv : u * v ≤ A)
    (hle : u * (v * v) ≤ s2 * (2 ^ q) ^ 2)
    (hm : m = u * (s2 * (2 ^ q) ^ 2 - u * (v * v))) (ht : IsTerm m)
    (hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m) :
    ∀ fuel v0, v0 % 2 = 1 → v0 ≤ v → v < v0 + 2 * fuel →
      loopV ((tiledTrees rows).map fun (p, d, tree) => (p, inv2Pow p q, d, tree))
        remTbl A (s2 * (2 ^ q) ^ 2) u_lo k0 u_hi fuel v0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro v0 _ h1 h2 _; omega
  | succ f ih =>
    intro v0 hv0_odd hge hlt hrun
    simp only [loopV] at hrun
    set uh0 := min u_hi (A / v0)
    set uh := if uh0 == 0 then 0 else if uh0 % 2 == 0 then uh0 - 1 else uh0
    set ok := if uh < u_lo then true else
      checkIntervalU ((tiledTrees rows).map fun (p, d, tree) => (p, inv2Pow p q, d, tree))
        remTbl (s2 * (2 ^ q) ^ 2) v0 u_lo k0 ((uh - u_lo) / 2 + 1)
    have ⟨hok, hnext⟩ : ok = true ∧
        loopV ((tiledTrees rows).map fun (p, d, tree) => (p, inv2Pow p q, d, tree))
          remTbl A (s2 * (2 ^ q) ^ 2) u_lo k0 u_hi f (v0 + 2) = true := by
      cases ho : ok <;> simp [ho] at hrun
      exact ⟨rfl, hrun⟩
    by_cases heq : v = v0
    · subst heq
      have huv_le : u ≤ A / v := (Nat.le_div_iff_mul_le (by omega)).mpr huv
      have huh0 : u ≤ uh0 := le_min hu_hi huv_le
      have huh_ge : u ≤ uh := by
        dsimp [uh]
        by_cases h0 : (uh0 == 0) = true
        · have := beq_iff_eq.mp h0; omega
        · rw [if_neg h0]
          by_cases he : (uh0 % 2 == 0) = true
          · rw [if_pos he]; have := beq_iff_eq.mp he; omega
          · rw [if_neg he]; omega
      have hnot_lt : ¬ uh < u_lo := by omega
      dsimp only [ok] at hok
      rw [if_neg hnot_lt] at hok
      let k := (u - u_lo) / 2
      have hk : k < (uh - u_lo) / 2 + 1 := by dsimp [k]; omega
      have hu_eq : u_lo + 2 * k = u := by dsimp [k]; omega
      exact checkIntervalU_sound hrows hm_lo hk hulo (hu_eq.symm ▸ hle) (hu_eq.symm ▸ hm) ht hrem hok
    · exact ih (v0 + 2) (by omega) (by omega) (by omega) hnext

private theorem loopU_sound {rows : List (ℕ × ℕ × ℕ × List ℕ)} {remTbl : List (ℕ × ℕ)}
    {s2 q A u v m : ℕ}
    (hrows : checkPatRowsV s2 rows = true) (hm_lo : 7392 < m)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1) (huv : u * v ≤ A)
    (hle : u * (v * v) ≤ s2 * (2 ^ q) ^ 2)
    (hm : m = u * (s2 * (2 ^ q) ^ 2 - u * (v * v))) (ht : IsTerm m)
    (hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m) :
    ∀ fuel u0, u0 % 2 = 1 → u0 ≤ u → u < u0 + 2 * fuel →
      loopU ((tiledTrees rows).map fun (p, d, tree) =>
        let ia := inv2Pow p q; (p, (ia * ia) % p, d, tree))
        remTbl A (s2 * (2 ^ q) ^ 2) fuel u0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u0 _ h1 h2 _; omega
  | succ f ih =>
    intro u0 hu0_odd hge hlt hrun
    simp only [loopU] at hrun
    set vh0 := A / u0
    set vh := if vh0 == 0 then 0 else if vh0 % 2 == 0 then vh0 - 1 else vh0
    set ok := if vh == 0 then true else
      checkIntervalV ((tiledTrees rows).map fun (p, d, tree) =>
        let ia := inv2Pow p q; (p, (ia * ia) % p, d, tree))
        remTbl (s2 * (2 ^ q) ^ 2) u0 ((vh + 1) / 2)
    have ⟨hok, hnext⟩ : ok = true ∧
        loopU ((tiledTrees rows).map fun (p, d, tree) =>
          let ia := inv2Pow p q; (p, (ia * ia) % p, d, tree))
          remTbl A (s2 * (2 ^ q) ^ 2) f (u0 + 2) = true := by
      cases ho : ok <;> simp [ho] at hrun
      exact ⟨rfl, hrun⟩
    by_cases heq : u = u0
    · subst heq
      have hv_le : v ≤ A / u := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact huv)
      have hvh_ge : v ≤ vh := by
        dsimp [vh]
        by_cases h0 : (vh0 == 0) = true
        · have := beq_iff_eq.mp h0; omega
        · rw [if_neg h0]
          by_cases he : (vh0 % 2 == 0) = true
          · rw [if_pos he]; have := beq_iff_eq.mp he; omega
          · rw [if_neg he]; omega
      have hvh0 : ¬ (vh == 0) = true := by
        intro h0; have := beq_iff_eq.mp h0; omega
      dsimp only [ok] at hok
      rw [if_neg hvh0] at hok
      let k := (v - 1) / 2
      have hk : k < (vh + 1) / 2 := by dsimp [k]; omega
      have hv_eq : 1 + 2 * k = v := by dsimp [k]; omega
      exact checkIntervalV_sound hrows hm_lo hk (hv_eq.symm ▸ hle) (hv_eq.symm ▸ hm) ht hrem hok
    · exact ih (u0 + 2) (by omega) (by omega) (by omega) hnext

theorem param_mod7_of_dyadic {m j t u v : ℕ}
    (hlo : 7392 < m) (hhi : m ≤ 86000000000000)
    (hjlo : 6 ≤ j) (hjhi : j ≤ 23) (htj : t ≤ j)
    (hu_odd : Odd u) (hv_odd : Odd v)
    (hA2_le : (2 ^ j) ^ 2 ≤ m) (hm_lt : m < 4 * (2 ^ j) ^ 2)
    (huv : u * v ≤ 2 ^ j) (hrel : m + (u * v) ^ 2 = 4 * 2 ^ j * 2 ^ t * u)
    (ht : IsTerm m) : False := by
  have hu_mod : u % 2 = 1 := Nat.odd_iff.mp hu_odd
  have hv_mod : v % 2 = 1 := Nat.odd_iff.mp hv_odd
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hcov_jt : checkCoverJT j t = true := by
    have h1 := List.all_eq_true.mp cover_all_ok (j - 6) (List.mem_range.mpr (by omega))
    have heq : 6 + (j - 6) = j := by omega
    rw [heq] at h1
    exact List.all_eq_true.mp h1 t (List.mem_range.mpr (by omega))
  have hA_eq : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
  have hT_eq : 1 <<< t = 2 ^ t := by rw [Nat.shiftLeft_eq, one_mul]
  set A := 2 ^ j
  set lo_m := max 7393 (A * A)
  set hi_m := min (4 * A * A - 1) 86000000000000
  have hA2_sq : A ^ 2 = A * A := by ring
  rw [hA2_sq] at hA2_le hm_lt
  have h4A_eq : 4 * (A * A) = 4 * A * A := by ring
  rw [h4A_eq] at hm_lt
  have hlo_le_m : lo_m ≤ m := max_le (by omega) hA2_le
  have hm_le_hi : m ≤ hi_m := le_min (by omega) hhi
  have hnot_hi_lt : ¬ hi_m < lo_m := not_lt.mpr (hlo_le_m.trans hm_le_hi)
  set S := 4 * A * 2 ^ t
  have hS_pos : 0 < S := by dsimp [S, A]; positivity
  have hulo_lt : lo_m / S < u := by
    rw [Nat.div_lt_iff_lt_mul hS_pos]
    have huv_pos : 0 < (u * v) ^ 2 := by positivity
    nlinarith
  have huhi_le : u ≤ (A * A + hi_m) / S := by
    rw [Nat.le_div_iff_mul_le hS_pos, mul_comm u]
    have hsq_uv : (u * v) ^ 2 ≤ A * A := by rw [sq]; exact Nat.mul_le_mul huv huv
    nlinarith
  set rlo := lo_m / S + 1
  set u_lo := if rlo % 2 == 0 then rlo + 1 else rlo
  set rhi := (A * A + hi_m) / S
  set u_hi := if rhi == 0 then 0 else if rhi % 2 == 0 then rhi - 1 else rhi
  have hulo_odd : u_lo % 2 = 1 := by
    dsimp [u_lo]
    by_cases h : (rlo % 2 == 0) = true
    · rw [if_pos h]; have := beq_iff_eq.mp h; omega
    · rw [if_neg h]; have : rlo % 2 ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0); omega
  have hu_ge_lo : u_lo ≤ u := by
    dsimp [u_lo, rlo]
    by_cases h : ((lo_m / S + 1) % 2 == 0) = true
    · rw [if_pos h]; have := beq_iff_eq.mp h; omega
    · rw [if_neg h]; omega
  have hu_le_hi : u ≤ u_hi := by
    dsimp [u_hi, rhi]
    by_cases h0 : ((A * A + hi_m) / S == 0) = true
    · have := beq_iff_eq.mp h0; omega
    · rw [if_neg h0]
      by_cases he : ((A * A + hi_m) / S % 2 == 0) = true
      · rw [if_pos he]; have := beq_iff_eq.mp he; omega
      · rw [if_neg he]; omega
  have hnot_uhi : ¬ u_hi < u_lo := by omega
  set rv := A / u_lo
  set v_max := if rv == 0 then 0 else if rv % 2 == 0 then rv - 1 else rv
  have hv_le_rv : v ≤ rv := by
    dsimp [rv]
    have : u_lo * v ≤ A := (Nat.mul_le_mul_right v hu_ge_lo).trans huv
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
  have hv_le_max : v ≤ v_max := by
    dsimp [v_max]
    by_cases h0 : (rv == 0) = true
    · have := beq_iff_eq.mp h0; omega
    · rw [if_neg h0]
      by_cases he : (rv % 2 == 0) = true
      · rw [if_pos he]; have := beq_iff_eq.mp he; omega
      · rw [if_neg he]; omega
  have hvmax_ne : ¬ (v_max == 0) = true := by
    intro h0; have := beq_iff_eq.mp h0; omega
  set q := (j + t + 2) / 2
  set s := (j + t + 2) % 2
  dsimp only [checkCoverJT] at hcov_jt
  rw [hA_eq, hT_eq] at hcov_jt
  change (if hi_m < lo_m then true else if u_hi < u_lo then true else if (v_max == 0) then true else
    if (v_max + 1) / 2 ≤ (u_hi - u_lo) / 2 + 1 then
      coversRange j t (if s == 0 then allV0 else allV1) 16 1 ((v_max + 1) / 2)
    else
      coversRange j t (if s == 0 then allU0 else allU1) 16 u_lo ((u_hi - u_lo) / 2 + 1)) = true at hcov_jt
  rw [if_neg hnot_hi_lt, if_neg hnot_uhi, if_neg hvmax_ne] at hcov_jt
  have hS_pow : S = (1 + s) * (2 ^ q) ^ 2 := by
    have h1 : S = 2 ^ (j + t + 2) := by
      dsimp [S, A]
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
      congr 1; omega
    have h2 : j + t + 2 = s + 2 * q := by dsimp [q, s]; omega
    have hs2 : 2 ^ s = 1 + s := by
      have : s < 2 := Nat.mod_lt _ (by decide)
      interval_cases s <;> decide
    rw [h1, h2, pow_add, hs2, mul_comm 2 q, pow_mul]
  have huv2_le : u * (v * v) ≤ (1 + s) * (2 ^ q) ^ 2 := by
    rw [← hS_pow]
    have h1 : u * (u * (v * v)) = (u * v) ^ 2 := by ring
    have h2 : u * (u * (v * v)) ≤ u * S := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hu_pos
  have hm_eq : m = u * ((1 + s) * (2 ^ q) ^ 2 - u * (v * v)) := by
    rw [← hS_pow, Nat.mul_sub_left_distrib]
    have h1 : u * (u * (v * v)) = (u * v) ^ 2 := by ring
    have h2 : u * S = m + (u * v) ^ 2 := by linarith
    omega
  set remTbl := if j ≤ 7 then ([] : List (ℕ × ℕ)) else remTbl17
  have hrem : ∀ pm ∈ remTbl, pm ∈ survTbl33 ∧ pm.1 * pm.1 ≤ m := by
    intro pm hpm
    dsimp [remTbl] at hpm
    split_ifs at hpm with hj7
    · simp at hpm
    · have hj8 : 8 ≤ j := by omega
      have hA8 : 256 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) hj8
      have hmem33 := List.mem_of_mem_drop hpm
      have h139 : pm.1 ≤ 139 := (survTbl33_valid pm hmem33).2.2.1
      have hpm_le : pm.1 * pm.1 ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
      have h256_le : 256 * 256 ≤ A * A := Nat.mul_le_mul hA8 hA8
      exact ⟨hmem33, le_trans hpm_le (le_trans h256_le hA2_le)⟩
  obtain ⟨hV0_ok, hV1_ok, hU0_ok, hU1_ok⟩ := batches_ok
  obtain ⟨hpatU0, hpatU1, hpatV0, hpatV1⟩ := patRows_ok
  by_cases hcmp : (v_max + 1) / 2 ≤ (u_hi - u_lo) / 2 + 1
  · rw [if_pos hcmp] at hcov_jt
    by_cases hs0 : s = 0
    · have hs0_eq : (s == 0) = true := beq_iff_eq.mpr hs0
      rw [if_pos hs0_eq] at hcov_jt
      obtain ⟨st, cnt, hmem, hst_odd, hst_le, hst_lt⟩ :=
        coversRange_sound j t allV0 16 ((v_max + 1) / 2) 1 v rfl hv_mod (by omega) (by omega) hcov_jt
      have hseg := hV0_ok (j, t, st, cnt) hmem
      have hS_eq1 : 4 * A * 2 ^ t = 1 * (2 ^ q) ^ 2 := by change S = _; rw [hS_pow, hs0, add_zero]
      have hseg' : loopV ((tiledTrees patRowsU0).map fun (p, d, tree) => (p, inv2Pow p q, d, tree))
          remTbl A (1 * (2 ^ q) ^ 2) u_lo ((u_lo - 1) / 2) u_hi cnt st = true := by
        rw [← hS_eq1]
        dsimp only [checkSegV] at hseg
        rwa [hA_eq, hT_eq] at hseg
      have h1q : 1 + s = 1 := by omega
      rw [h1q] at huv2_le hm_eq
      exact loopV_sound hpatU0 hlo hu_mod hv_mod (by omega) hu_ge_lo hu_le_hi huv huv2_le hm_eq ht hrem
        cnt st hst_odd hst_le hst_lt hseg'
    · have hs1 : s = 1 := by have : s < 2 := Nat.mod_lt _ (by decide); omega
      have hs1_ne : ¬ ((s == 0) = true) := by rw [beq_iff_eq]; omega
      rw [if_neg hs1_ne] at hcov_jt
      obtain ⟨st, cnt, hmem, hst_odd, hst_le, hst_lt⟩ :=
        coversRange_sound j t allV1 16 ((v_max + 1) / 2) 1 v rfl hv_mod (by omega) (by omega) hcov_jt
      have hseg := hV1_ok (j, t, st, cnt) hmem
      have hS_eq2 : 4 * A * 2 ^ t = 2 * (2 ^ q) ^ 2 := by change S = _; rw [hS_pow, hs1]
      have hseg' : loopV ((tiledTrees patRowsU1).map fun (p, d, tree) => (p, inv2Pow p q, d, tree))
          remTbl A (2 * (2 ^ q) ^ 2) u_lo ((u_lo - 1) / 2) u_hi cnt st = true := by
        rw [← hS_eq2]
        dsimp only [checkSegV] at hseg
        rwa [hA_eq, hT_eq] at hseg
      have h2q : 1 + s = 2 := by omega
      rw [h2q] at huv2_le hm_eq
      exact loopV_sound hpatU1 hlo hu_mod hv_mod (by omega) hu_ge_lo hu_le_hi huv huv2_le hm_eq ht hrem
        cnt st hst_odd hst_le hst_lt hseg'
  · rw [if_neg hcmp] at hcov_jt
    by_cases hs0 : s = 0
    · have hs0_eq : (s == 0) = true := beq_iff_eq.mpr hs0
      rw [if_pos hs0_eq] at hcov_jt
      obtain ⟨st, cnt, hmem, hst_odd, hst_le, hst_lt⟩ :=
        coversRange_sound j t allU0 16 ((u_hi - u_lo) / 2 + 1) u_lo u hulo_odd hu_mod hu_ge_lo (by omega) hcov_jt
      have hseg := hU0_ok (j, t, st, cnt) hmem
      have hS_eq1 : 4 * A * 2 ^ t = 1 * (2 ^ q) ^ 2 := by change S = _; rw [hS_pow, hs0, add_zero]
      have hseg' : loopU ((tiledTrees patRowsV0).map fun (p, d, tree) =>
          let ia := inv2Pow p q; (p, (ia * ia) % p, d, tree))
          remTbl A (1 * (2 ^ q) ^ 2) cnt st = true := by
        rw [← hS_eq1]
        dsimp only [checkSegU] at hseg
        rwa [hA_eq, hT_eq] at hseg
      have h1q : 1 + s = 1 := by omega
      rw [h1q] at huv2_le hm_eq
      exact loopU_sound hpatV0 hlo hu_mod hv_mod huv huv2_le hm_eq ht hrem
        cnt st hst_odd hst_le hst_lt hseg'
    · have hs1 : s = 1 := by have : s < 2 := Nat.mod_lt _ (by decide); omega
      have hs1_ne : ¬ ((s == 0) = true) := by rw [beq_iff_eq]; omega
      rw [if_neg hs1_ne] at hcov_jt
      obtain ⟨st, cnt, hmem, hst_odd, hst_le, hst_lt⟩ :=
        coversRange_sound j t allU1 16 ((u_hi - u_lo) / 2 + 1) u_lo u hulo_odd hu_mod hu_ge_lo (by omega) hcov_jt
      have hseg := hU1_ok (j, t, st, cnt) hmem
      have hS_eq2 : 4 * A * 2 ^ t = 2 * (2 ^ q) ^ 2 := by change S = _; rw [hS_pow, hs1]
      have hseg' : loopU ((tiledTrees patRowsV1).map fun (p, d, tree) =>
          let ia := inv2Pow p q; (p, (ia * ia) % p, d, tree))
          remTbl A (2 * (2 ^ q) ^ 2) cnt st = true := by
        rw [← hS_eq2]
        dsimp only [checkSegU] at hseg
        rwa [hA_eq, hT_eq] at hseg
      have h2q : 1 + s = 2 := by omega
      rw [h2q] at huv2_le hm_eq
      exact loopU_sound hpatV1 hlo hu_mod hv_mod huv huv2_le hm_eq ht hrem
        cnt st hst_odd hst_le hst_lt hseg'

end A309129Mod7Sieve

namespace A309129Cutoff

open Finset Real

private def firstOdd15 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private theorem firstOdd15_valid :
    ∀ i : Fin 15, (firstOdd15[i.val]'(by change _ < 15; omega)).Prime ∧
      2 < firstOdd15[i.val]'(by change _ < 15; omega) := by
  decide

private theorem firstOdd15_gap :
    ∀ i : Fin 14, ∀ q : ℕ, q.Prime →
      firstOdd15[i.val]'(by change _ < 15; omega) < q → firstOdd15[i.val + 1]'(by change _ < 15; omega) ≤ q := by
  have h : ∀ i : Fin 14, ∀ q : Fin 54,
      (q : ℕ).Prime → firstOdd15[i.val]'(by change _ < 15; omega) < q → firstOdd15[i.val + 1]'(by change _ < 15; omega) ≤ q := by
    decide
  have hle53 : ∀ i : Fin 14, firstOdd15[i.val + 1]'(by change _ < 15; omega) ≤ 53 := by decide
  intro i q hq hgt
  by_cases h54 : q < 54
  · exact h i ⟨q, h54⟩ hq hgt
  · have := hle53 i
    omega

private theorem sorted_odd_primes_ge :
    ∀ (L : List ℕ), (∀ p ∈ L, p.Prime ∧ 2 < p) → L.Pairwise (· < ·) →
      ∀ i : ℕ, (hi : i < L.length) → (hi15 : i < 15) →
        firstOdd15[i]'hi15 ≤ L[i]'hi := by
  intro L hL hpw i
  induction i with
  | zero =>
    intro hi _
    have hmem : L[0]'hi ∈ L := List.getElem_mem hi
    have := (hL _ hmem).2
    change 3 ≤ _
    omega
  | succ k ih =>
    intro hi hi15
    have hk : k < L.length := by omega
    have hk15 : k < 15 := by omega
    have hprev : firstOdd15[k]'hk15 ≤ L[k]'hk := ih hk hk15
    have hlt : L[k]'hk < L[k + 1]'hi := List.pairwise_iff_getElem.mp hpw k (k + 1) hk hi (by omega)
    have hpr : (L[k + 1]'hi).Prime := (hL _ (List.getElem_mem hi)).1
    exact firstOdd15_gap ⟨k, by omega⟩ (L[k + 1]'hi) hpr (lt_of_le_of_lt hprev hlt)

private theorem pairwise_lt_of_le_nodup :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun he => hnd.1 (he ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩

private theorem prod_first_le {m : ℕ} (hsq : Squarefree m) (hodd : m % 2 = 1)
    {k : ℕ} (hk15 : k ≤ 15) (hkr : k ≤ m.primeFactors.card) :
    (firstOdd15.take k).prod ≤ m := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = m.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hnodup : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := pairwise_lt_of_le_nodup hsorted hnodup
  have hL : ∀ p ∈ L, p.Prime ∧ 2 < p := by
    intro p hp
    have hmem : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨hpr, ?_⟩
    have h2 : p ≠ 2 := by
      intro h; subst h; have := Nat.dvd_iff_mod_eq_zero.mp hpd; omega
    have := hpr.two_le
    omega
  have hprod_L : L.prod = m := by
    have h1 : L.prod = ∏ p ∈ m.primeFactors, p := ((m.primeFactors.sort_perm_toList (· ≤ ·)).prod_eq).trans (Finset.prod_toList _)
    rw [h1]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have htake_le : (firstOdd15.take k).prod ≤ (L.take k).prod := by
    have hlen1 : (firstOdd15.take k).length = k := by simp [firstOdd15]; omega
    have hlen2 : (L.take k).length = k := by rw [List.length_take, hlen]; exact Nat.min_eq_left hkr
    have haux : ∀ (A B : List ℕ) (hAB : A.length = B.length),
        (∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(by omega)) → A.prod ≤ B.prod := by
      intro A
      induction A with
      | nil => intro B hlenB _; cases B <;> simp at hlenB ⊢
      | cons a as ih =>
        intro B hlenB hle
        cases B with
        | nil => simp at hlenB
        | cons b bs =>
          simp only [List.prod_cons]
          have h0 : a ≤ b := hle 0 (by simp)
          have htl : as.prod ≤ bs.prod := ih bs (by simpa using hlenB) fun i hi => by
            exact hle (i + 1) (by simp; omega)
          exact Nat.mul_le_mul h0 htl
    refine haux _ _ (by omega) fun i hi => ?_
    have hi_k : i < k := by omega
    simp only [List.getElem_take]
    exact sorted_odd_primes_ge L hL hpw i (by omega) (by omega)
  have hsplit : (L.take k).prod * (L.drop k).prod = L.prod := by
    rw [← List.prod_append, List.take_append_drop]
  have hdrop_pos : 0 < (L.drop k).prod := by
    apply List.prod_pos
    intro p hp
    exact (hL p (List.mem_of_mem_drop hp)).1.pos
  rw [← hprod_L, ← hsplit]
  exact htake_le.trans (Nat.le_mul_of_pos_right _ hdrop_pos)

private theorem prod_r15_le {m : ℕ} (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hr : 15 ≤ m.primeFactors.card) :
    16294579238595022365 * 53 ^ (m.primeFactors.card - 15) ≤ m := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = m.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hnodup : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := pairwise_lt_of_le_nodup hsorted hnodup
  have hL : ∀ p ∈ L, p.Prime ∧ 2 < p := by
    intro p hp
    have hmem : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨hpr, ?_⟩
    have h2 : p ≠ 2 := by
      intro h; subst h; have := Nat.dvd_iff_mod_eq_zero.mp hpd; omega
    have := hpr.two_le
    omega
  have hprod_L : L.prod = m := by
    rw [show L.prod = ∏ p ∈ m.primeFactors, p from ((m.primeFactors.sort_perm_toList (· ≤ ·)).prod_eq).trans (Finset.prod_toList _)]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have h15_le : 16294579238595022365 ≤ (L.take 15).prod := by
    have heq : firstOdd15.prod = 16294579238595022365 := by decide
    rw [← heq]
    have haux : ∀ (A B : List ℕ) (hAB : A.length = B.length),
        (∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(by omega)) → A.prod ≤ B.prod := by
      intro A
      induction A with
      | nil => intro B hlenB _; cases B <;> simp at hlenB ⊢
      | cons a as ih =>
        intro B hlenB hle
        cases B with
        | nil => simp at hlenB
        | cons b bs =>
          simp only [List.prod_cons]
          exact Nat.mul_le_mul (hle 0 (by simp))
            (ih bs (by simpa using hlenB) fun i hi => by exact hle (i + 1) (by simp; omega))
    refine haux firstOdd15 (L.take 15) (by rw [List.length_take, hlen]; simp [firstOdd15]; omega) ?_
    intro i hi
    have hi15 : i < 15 := by simpa [firstOdd15] using hi
    simp only [List.getElem_take]
    exact sorted_odd_primes_ge L hL hpw i (by omega) hi15
  have hdrop_ge : 53 ^ (m.primeFactors.card - 15) ≤ (L.drop 15).prod := by
    have hd_len : (L.drop 15).length = m.primeFactors.card - 15 := by rw [List.length_drop, hlen]
    rw [← hd_len]
    have hall : ∀ p ∈ L.drop 15, 53 ≤ p := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_drop]
      have h14 : firstOdd15[14]'(by decide) ≤ L[14]'(by omega) :=
        sorted_odd_primes_ge L hL hpw 14 (by omega) (by decide)
      have hlt : L[14]'(by omega) < L[15 + j]'(by rw [List.length_drop] at hj; omega) :=
        List.pairwise_iff_getElem.mp hpw 14 (15 + j) (by omega) (by rw [List.length_drop] at hj; omega) (by omega)
      have h53 : firstOdd15[14]'(by decide) = 53 := by decide
      omega
    have hprod_ge : ∀ (D : List ℕ), (∀ p ∈ D, 53 ≤ p) → 53 ^ D.length ≤ D.prod := by
      intro D
      induction D with
      | nil => intro _; simp
      | cons d ds ih =>
        intro hall'
        simp only [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hall' d (by simp)) (ih fun p hp => hall' p (by simp [hp]))
    exact hprod_ge (L.drop 15) hall
  have hsplit : (L.take 15).prod * (L.drop 15).prod = L.prod := by
    rw [← List.prod_append, List.take_append_drop]
  exact (Nat.mul_le_mul h15_le hdrop_ge).trans_eq (hsplit.trans hprod_L)

-- Elementary 3-line algebraic bound: sum_{i=0}^{r-1} x_i^2 <= (L - B)^2 + sum_{i=0}^{r-2} a_i^2
private theorem list_sum_sq_le {n : ℕ} (a x : Fin n → ℝ) (xr : ℝ)
    (hax : ∀ i, a i ≤ x i) (hxr : ∀ i, x i ≤ xr) :
    (∑ i, x i ^ 2) + xr ^ 2 ≤ (xr + ∑ i, (x i - a i)) ^ 2 + ∑ i, a i ^ 2 := by
  set d := ∑ i, (x i - a i)
  have hdiff : (xr + d) ^ 2 + (∑ i, a i ^ 2) - ((∑ i, x i ^ 2) + xr ^ 2) =
      (∑ i, (x i - a i) * (2 * xr - x i - a i)) + d ^ 2 := by
    have h1 : ∑ i, (x i - a i) * (2 * xr - x i - a i) =
        2 * xr * (∑ i, (x i - a i)) - (∑ i, x i ^ 2) + (∑ i, a i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    dsimp only [d]
    linarith [h1]
  have hnonneg : 0 ≤ ∑ i, (x i - a i) * (2 * xr - x i - a i) := by
    apply Finset.sum_nonneg
    intro i _
    have h1 := hax i
    have h2 := hxr i
    nlinarith
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  linarith

private theorem sum_sq_log2_trivial {m : ℕ} (hsq : Squarefree m) :
    (∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2) ≤
      (Real.log (m : ℝ) / Real.log 2) ^ 2 := by
  have hsum : ∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) =
      Real.log (m : ℝ) / Real.log 2 := by
    rw [← Finset.sum_div, ← Real.log_prod (fun q hq => by
      exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero)]
    have hprod : (∏ q ∈ m.primeFactors, (q : ℝ)) = (m : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    rw [hprod]
  rw [← hsum]
  have hsq_le : ∀ (T : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ T, 0 ≤ f x) →
      (∑ x ∈ T, f x ^ 2) ≤ (∑ x ∈ T, f x) ^ 2 := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have ih' := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
      nlinarith
  exact hsq_le m.primeFactors (fun q => Real.log (q : ℝ) / Real.log 2) fun q _ =>
    div_nonneg (Real.log_natCast_nonneg q) (Real.log_pos (by norm_num)).le

private theorem log2_prime_ub {p k : ℕ} (hp : 0 < p) (hle : p ^ 4 ≤ 2 ^ k) :
    Real.log (p : ℝ) / Real.log 2 ≤ (k : ℝ) / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hleR : ((p : ℝ) ^ 4) ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
  have hlog := Real.log_le_log (by positivity) hleR
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [div_le_div_iff₀ hlog2 (by norm_num)]
  linarith

set_option maxHeartbeats 3200000 in
private theorem first14_log2_sq_le (k : ℕ) (hk_lo : 8 ≤ k) (hk : k ≤ 13) :
    (∑ i : Fin k, (Real.log ((firstOdd15[i.val]'(by change _ < 15; omega) : ℕ) : ℝ) / Real.log 2) ^ 2) ≤
      match k with
      | 8 => 103.32
      | 9 => 128.32
      | 10 => 153.32
      | 11 => 180.88
      | 12 => 211.13
      | 13 => 241.38
      | _ => 300 := by
  have h0 : Real.log (3 : ℝ) / Real.log 2 ≤ 7 / 4 := log2_prime_ub (by decide) (by decide : 3 ^ 4 ≤ 2 ^ 7)
  have h1 : Real.log (5 : ℝ) / Real.log 2 ≤ 10 / 4 := log2_prime_ub (by decide) (by decide : 5 ^ 4 ≤ 2 ^ 10)
  have h2 : Real.log (7 : ℝ) / Real.log 2 ≤ 12 / 4 := log2_prime_ub (by decide) (by decide : 7 ^ 4 ≤ 2 ^ 12)
  have h3 : Real.log (11 : ℝ) / Real.log 2 ≤ 14 / 4 := log2_prime_ub (by decide) (by decide : 11 ^ 4 ≤ 2 ^ 14)
  have h4 : Real.log (13 : ℝ) / Real.log 2 ≤ 15 / 4 := log2_prime_ub (by decide) (by decide : 13 ^ 4 ≤ 2 ^ 15)
  have h5 : Real.log (17 : ℝ) / Real.log 2 ≤ 17 / 4 := log2_prime_ub (by decide) (by decide : 17 ^ 4 ≤ 2 ^ 17)
  have h6 : Real.log (19 : ℝ) / Real.log 2 ≤ 17 / 4 := log2_prime_ub (by decide) (by decide : 19 ^ 4 ≤ 2 ^ 17)
  have h7 : Real.log (23 : ℝ) / Real.log 2 ≤ 19 / 4 := log2_prime_ub (by decide) (by decide : 23 ^ 4 ≤ 2 ^ 19)
  have h8 : Real.log (29 : ℝ) / Real.log 2 ≤ 20 / 4 := log2_prime_ub (by decide) (by decide : 29 ^ 4 ≤ 2 ^ 20)
  have h9 : Real.log (31 : ℝ) / Real.log 2 ≤ 20 / 4 := log2_prime_ub (by decide) (by decide : 31 ^ 4 ≤ 2 ^ 20)
  have h10 : Real.log (37 : ℝ) / Real.log 2 ≤ 21 / 4 := log2_prime_ub (by decide) (by decide : 37 ^ 4 ≤ 2 ^ 21)
  have h11 : Real.log (41 : ℝ) / Real.log 2 ≤ 22 / 4 := log2_prime_ub (by decide) (by decide : 41 ^ 4 ≤ 2 ^ 22)
  have h12 : Real.log (43 : ℝ) / Real.log 2 ≤ 22 / 4 := log2_prime_ub (by decide) (by decide : 43 ^ 4 ≤ 2 ^ 22)
  have hnn : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / Real.log 2 := fun p =>
    div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos (by norm_num)).le
  have sq_ub : ∀ {x u : ℝ}, 0 ≤ x → x ≤ u → x ^ 2 ≤ u ^ 2 := fun hx hxu =>
    pow_le_pow_left₀ hx hxu 2
  interval_cases k <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
    firstOdd15, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
    Nat.cast_ofNat, add_zero] <;>
    linarith only [sq_ub (hnn 3) h0, sq_ub (hnn 5) h1, sq_ub (hnn 7) h2, sq_ub (hnn 11) h3,
      sq_ub (hnn 13) h4, sq_ub (hnn 17) h5, sq_ub (hnn 19) h6, sq_ub (hnn 23) h7,
      sq_ub (hnn 29) h8, sq_ub (hnn 31) h9, sq_ub (hnn 37) h10, sq_ub (hnn 41) h11,
      sq_ub (hnn 43) h12]

private theorem sum_sq_log2_with_B {m r B : ℕ} {C0 : ℝ}
    (hsq : Squarefree m) (hodd : m % 2 = 1) (hr : m.primeFactors.card = r)
    (hr_lo : 9 ≤ r) (hr_hi : r ≤ 14)
    (hB : 2 ^ B ≤ ∏ i : Fin (r - 1), firstOdd15[i.val]'(by change _ < 15; omega))
    (hC0 : (∑ i : Fin (r - 1),
        (Real.log ((firstOdd15[i.val]'(by change _ < 15; omega) : ℕ) : ℝ) / Real.log 2) ^ 2) ≤ C0) :
    (∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2) ≤
      (Real.log (m : ℝ) / Real.log 2 - (B : ℝ)) ^ 2 + C0 := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = r := (Finset.length_sort (· ≤ ·)).trans hr
  have hnodup : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := pairwise_lt_of_le_nodup hsorted hnodup
  have hL : ∀ p ∈ L, p.Prime ∧ 2 < p := by
    intro p hp
    have hmem : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨hpr, ?_⟩
    have h2 : p ≠ 2 := by intro h; subst h; have := Nat.dvd_iff_mod_eq_zero.mp hpd; omega
    have := hpr.two_le; omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : Fin (r - 1) → ℝ := fun i => Real.log ((firstOdd15[i.val]'(by change _ < 15; omega) : ℕ) : ℝ) / Real.log 2
  let x : Fin (r - 1) → ℝ := fun i => Real.log ((L[i.val]'(by omega) : ℕ) : ℝ) / Real.log 2
  let xr : ℝ := Real.log ((L[r - 1]'(by omega) : ℕ) : ℝ) / Real.log 2
  have hax : ∀ i : Fin (r - 1), a i ≤ x i := by
    intro i
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply Real.log_le_log
    · exact_mod_cast (firstOdd15_valid ⟨i.val, by omega⟩).1.pos
    · exact_mod_cast sorted_odd_primes_ge L hL hpw i.val (by omega) (by omega)
  have hxr : ∀ i : Fin (r - 1), x i ≤ xr := by
    intro i
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply Real.log_le_log
    · exact_mod_cast (hL _ (List.getElem_mem (by omega : i.val < L.length))).1.pos
    · exact_mod_cast (List.pairwise_iff_getElem.mp hpw i.val (r - 1) (by omega) (by omega) (by omega)).le
  have hlist_sum : ∀ (M : List ℕ) (g : ℕ → ℝ),
      (M.map g).sum = ∑ i : Fin M.length, g (M[i.val]'i.isLt) := by
    intro M g
    induction M with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [ih]
  have hsum_L_eq : ∀ g : ℕ → ℝ, (∑ q ∈ m.primeFactors, g q) =
      (∑ i : Fin (r - 1), g (L[i.val]'(by omega))) + g (L[r - 1]'(by omega)) := by
    intro g
    have h1 : (∑ q ∈ m.primeFactors, g q) = (L.map g).sum := (((m.primeFactors.sort_perm_toList (· ≤ ·)).map g).sum_eq.trans (Finset.sum_map_toList _ _)).symm
    rw [h1, hlist_sum L g]
    have h3 : (∑ i : Fin L.length, g (L[i.val]'i.isLt)) =
        ∑ i : Fin r, g (L[i.val]'(by omega)) :=
      Finset.sum_equiv (finCongr hlen) (by simp) (by intro i _; simp)
    rw [h3]
    have hr_eq : r = (r - 1) + 1 := by omega
    have h4 : (∑ i : Fin r, g (L[i.val]'(by omega))) =
        ∑ i : Fin ((r - 1) + 1), g (L[i.val]'(by omega)) :=
      Finset.sum_equiv (finCongr hr_eq) (by simp) (by intro i _; simp)
    rw [h4, Fin.sum_univ_castSucc]
    simp
  have hsum_sq : (∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2) =
      (∑ i : Fin (r - 1), x i ^ 2) + xr ^ 2 := hsum_L_eq _
  have hsum_x : (∑ i : Fin (r - 1), x i) + xr = Real.log (m : ℝ) / Real.log 2 := by
    rw [← hsum_L_eq (fun q => Real.log (q : ℝ) / Real.log 2)]
    rw [← Finset.sum_div, ← Real.log_prod (fun q hq => by
      exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero)]
    have hprod : (∏ q ∈ m.primeFactors, (q : ℝ)) = (m : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    rw [hprod]
  have hB_le_a : (B : ℝ) ≤ ∑ i : Fin (r - 1), a i := by
    have hBR : (2 : ℝ) ^ B ≤ ∏ i : Fin (r - 1), ((firstOdd15[i.val]'(by change _ < 15; omega) : ℕ) : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast hB
    have hlogB := Real.log_le_log (by positivity) hBR
    rw [Real.log_pow, Real.log_prod (fun i _ => by
      exact_mod_cast (firstOdd15_valid ⟨i.val, by omega⟩).1.ne_zero)] at hlogB
    rw [← Finset.sum_div, le_div_iff₀ hlog2]
    linarith
  have hkey := list_sum_sq_le a x xr hax hxr
  have hsub_eq : xr + ∑ i : Fin (r - 1), (x i - a i) =
      Real.log (m : ℝ) / Real.log 2 - ∑ i : Fin (r - 1), a i := by
    rw [Finset.sum_sub_distrib]; linarith
  have hnn1 : 0 ≤ xr + ∑ i : Fin (r - 1), (x i - a i) := by
    have hxr0 : 0 ≤ xr := div_nonneg (Real.log_natCast_nonneg _) hlog2.le
    have hds0 : 0 ≤ ∑ i : Fin (r - 1), (x i - a i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hax i)
    linarith
  have hle_diff : xr + ∑ i : Fin (r - 1), (x i - a i) ≤ Real.log (m : ℝ) / Real.log 2 - (B : ℝ) := by
    rw [hsub_eq]; linarith
  have hsq_le : (xr + ∑ i : Fin (r - 1), (x i - a i)) ^ 2 ≤
      (Real.log (m : ℝ) / Real.log 2 - (B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnn1 hle_diff 2
  rw [hsum_sq]
  linarith

private theorem exp_half_ge_quad {u : ℝ} (hu : 0 ≤ u) :
    1 + u / 2 + u ^ 2 / 8 ≤ Real.exp (u / 2) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u / 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private theorem quad_exp_bound {M0 m : ℕ} {A B C C0 x0_hi sq_lo s0_hi : ℝ}
    (hM0 : 0 < M0) (hm : M0 ≤ m) (hA : 0 ≤ A) (hC : 0 ≤ C) (hC0 : 0 ≤ C0)
    (hx0 : Real.log (M0 : ℝ) ≤ x0_hi)
    (hsq : sq_lo ≤ Real.sqrt (M0 : ℝ))
    (hB_le : B ≤ Real.log (M0 : ℝ) / Real.log 2)
    (hs0_nonneg : 0 ≤ s0_hi)
    (hs0_sq : (x0_hi / 0.693147 - B) ^ 2 + C0 ≤ s0_hi ^ 2)
    (ha0_le : x0_hi / 0.693147 - B ≤ s0_hi)
    (hP0 : (A * s0_hi + C) * (x0_hi + 1.387) ≤ sq_lo)
    (hP1 : (A * s0_hi + C) + (A / 0.693147) * (x0_hi + 1.387) ≤ sq_lo / 2)
    (hP2 : A / 0.693147 ≤ sq_lo / 8)
    {S : ℝ} (hS : S ≤ (Real.log (m : ℝ) / Real.log 2 - B) ^ 2 + C0)
    {h : ℕ} (hh : (h : ℝ) * C ≤ A * Real.sqrt S + C) :
    (h : ℝ) * C * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
  have hM0R : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hM0 hm)
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  set u : ℝ := Real.log (m : ℝ) - Real.log (M0 : ℝ)
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.log_le_log hM0R (by exact_mod_cast hm))
  have hsq_eq : Real.sqrt (m : ℝ) = Real.sqrt (M0 : ℝ) * Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmR, Real.rpow_def_of_pos hM0R,
      ← Real.exp_add]
    congr 1; dsimp [u]; ring
  have hsq_ge : sq_lo * (1 + u / 2 + u ^ 2 / 8) ≤ Real.sqrt (m : ℝ) := by
    rw [hsq_eq]
    have hq0 : 0 ≤ 1 + u / 2 + u ^ 2 / 8 := by positivity
    have he := exp_half_ge_quad hu
    have hMsq0 : 0 ≤ Real.sqrt (M0 : ℝ) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hsq hq0, mul_le_mul_of_nonneg_left he hMsq0]
  have hlogm_div : 0 ≤ Real.log (m : ℝ) / Real.log 2 - B := by
    have : Real.log (M0 : ℝ) / Real.log 2 ≤ Real.log (m : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right (sub_nonneg.mp hu) (by linarith)
    linarith
  have hlogm_ub : Real.log (m : ℝ) / Real.log 2 - B ≤ (x0_hi / 0.693147 - B) + u / 0.693147 := by
    have h1 : Real.log (m : ℝ) = Real.log (M0 : ℝ) + u := by dsimp [u]; ring
    have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have h3 : Real.log (m : ℝ) / Real.log 2 ≤ Real.log (m : ℝ) / 0.693147 :=
      div_le_div_of_nonneg_left h2 (by norm_num) hlog2_lo.le
    rw [h1] at h3 ⊢
    have h4 : (Real.log (M0 : ℝ) + u) / 0.693147 ≤ x0_hi / 0.693147 + u / 0.693147 := by
      have : Real.log (M0 : ℝ) / 0.693147 ≤ x0_hi / 0.693147 :=
        div_le_div_of_nonneg_right hx0 (by norm_num)
      rw [add_div]; exact add_le_add this le_rfl
    linarith
  have hsqrtS_ub : Real.sqrt S ≤ s0_hi + u / 0.693147 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq1 : (Real.log (m : ℝ) / Real.log 2 - B) ^ 2 ≤
        ((x0_hi / 0.693147 - B) + u / 0.693147) ^ 2 :=
      pow_le_pow_left₀ hlogm_div hlogm_ub 2
    linarith only [hS,hsq1,hs0_sq,mul_le_mul_of_nonneg_right ha0_le (by positivity : 0 ≤ u / 0.693147)]
  have hlog4m : Real.log ((4 * m : ℕ) : ℝ) ≤ x0_hi + 1.387 + u := by
    have hcast : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast <;> ring
    rw [hcast, Real.log_mul (by norm_num) hmR.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    dsimp [u]; linarith
  have hlog4m_nn : 0 ≤ Real.log ((4 * m : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hhc_nn : 0 ≤ (h : ℝ) * C := by positivity
  have hhc_ub : (h : ℝ) * C ≤ (A * s0_hi + C) + (A / 0.693147) * u := by
    have := mul_le_mul_of_nonneg_left hsqrtS_ub hA
    apply hh.trans
    apply (add_le_add this (le_refl C)).trans
    exact le_of_eq (by ring)
  have hprod_ub : (h : ℝ) * C * Real.log ((4 * m : ℕ) : ℝ) ≤
      ((A * s0_hi + C) + (A / 0.693147) * u) * (x0_hi + 1.387 + u) :=
    (mul_le_mul_of_nonneg_right hhc_ub hlog4m_nn).trans
      (mul_le_mul_of_nonneg_left hlog4m (show 0 ≤ (A * s0_hi + C) + (A / 0.693147) * u by positivity))
  have h1u := mul_le_mul_of_nonneg_right hP1 hu
  have h2u := mul_le_mul_of_nonneg_right hP2 (sq_nonneg u)
  linarith

private theorem log_ub_of_mul_pow2 {M0 k : ℕ} {num den : ℝ}
    (hM0 : 0 < M0) (hden : 0 < den) (hnum : 0 < num)
    (hle : (M0 : ℝ) * den ≤ num * (2 : ℝ) ^ k) :
    Real.log (M0 : ℝ) ≤ (k : ℝ) * 0.693148 + (num / den - 1) := by
  have hM0R : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have h1 : (M0 : ℝ) ≤ (num / den) * (2 : ℝ) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; exact hle
  have hlog := Real.log_le_log hM0R h1
  rw [Real.log_mul (div_pos hnum hden).ne' (by positivity), Real.log_pow] at hlog
  have hnd := Real.log_le_sub_one_of_pos (div_pos hnum hden)
  have h2 := Real.log_two_lt_d9
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

private theorem seven_halves_pow_ge (k : ℕ) :
    1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2 ≤ (7 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ (7 / 2 : ℝ)]
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

private theorem r_ge_15_bound {m r h : ℕ}
    (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hr_eq : m.primeFactors.card = r) (hr15 : 15 ≤ r)
    (hh : (h : ℝ) * 32 ≤ (2 : ℝ) ^ (r - 1) * 32 * (Real.log (m : ℝ) / Real.log 2) + 32) :
    (h : ℝ) * 32 * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
  let k := r - 15
  have hr_k : r = 15 + k := by omega
  set M0 : ℕ := 16294579238595022365
  have hM0 : M0 * 53 ^ k ≤ m := by
    have := prod_r15_le hsq hodd (by omega)
    rwa [hr_eq] at this
  have hM0_pos : (0 : ℝ) < M0 := by dsimp [M0]; norm_num
  have h53_pos : (0 : ℝ) < 53 := by norm_num
  have hmR : (M0 : ℝ) * (53 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hM0
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmR
  set u : ℝ := Real.log (m : ℝ) - (Real.log (M0 : ℝ) + (k : ℝ) * Real.log 53)
  have hu : 0 ≤ u := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < M0 * 53 ^ k) hmR
    rw [Real.log_mul hM0_pos.ne' (by positivity), Real.log_pow] at hlog
    dsimp [u]; linarith
  have hlogM0 : Real.log (M0 : ℝ) ≤ 44.3 := by
    have h := log_ub_of_mul_pow2 (M0 := M0) (k := 64) (num := 9) (den := 10)
      (by dsimp [M0]; norm_num) (by norm_num) (by norm_num) (by dsimp [M0]; norm_num)
    linarith
  have hlog53 : Real.log (53 : ℝ) ≤ 4 := by
    have h1 : (53 : ℝ) ≤ Real.exp 4 := by
      have he := Real.exp_one_gt_d9
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      have : (2.7182818283 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he.le 4
      nlinarith [show (53 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 by norm_num]
    have h2 := Real.log_le_log h53_pos h1
    rwa [Real.log_exp] at h2
  have hsqM0 : (4036654461 : ℝ) ≤ Real.sqrt (M0 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hM0_pos.le]
    dsimp [M0]; norm_num
  have hsq53 : (7 : ℝ) ≤ Real.sqrt 53 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq_eq : Real.sqrt (m : ℝ) = Real.sqrt (M0 : ℝ) * (Real.sqrt 53) ^ k * Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hM0_pos, Real.rpow_def_of_pos h53_pos,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [u]; ring
  have hpow2 : (2 : ℝ) ^ (r - 1) = (16384 : ℝ) * (2 : ℝ) ^ k := by
    have : r - 1 = 14 + k := by omega
    rw [this, pow_add]; norm_num
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrhs_div : (4036654461 : ℝ) * (1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2) * (1 + u / 2 + u ^ 2 / 8) ≤
      Real.sqrt (m : ℝ) / (2 : ℝ) ^ k := by
    rw [hsq_eq, mul_div_right_comm, mul_div_assoc, ← div_pow]
    have h72 : (7 / 2 : ℝ) ^ k ≤ (Real.sqrt 53 / 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by linarith) k
    have hk_ge := (seven_halves_pow_ge k).trans h72
    have he_ge := exp_half_ge_quad hu
    have h1 : (4036654461 : ℝ) * (1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2) ≤
        Real.sqrt (M0 : ℝ) * (Real.sqrt 53 / 2) ^ k :=
      mul_le_mul hsqM0 hk_ge (by positivity) (Real.sqrt_nonneg _)
    have h2 : (4036654461 : ℝ) * (1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2) * (1 + u / 2 + u ^ 2 / 8) ≤
        (Real.sqrt (M0 : ℝ) * (Real.sqrt 53 / 2) ^ k) * Real.exp (u / 2) :=
      mul_le_mul h1 he_ge (by positivity) (by positivity)
    linarith [mul_assoc (Real.sqrt (M0 : ℝ)) ((Real.sqrt 53 / 2) ^ k) (Real.exp (u / 2))]
  set w : ℝ := 4 * (k : ℝ) + u
  have hw_nn : 0 ≤ w := by positivity
  have hprod_w : 1 + 3*w / 8 + w ^ 2 / 16 ≤
      (1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2) * (1 + u / 2 + u ^ 2 / 8) := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp [w]
    linarith only [hu, sq_nonneg u, show 0 ≤ (k:ℝ)*u by positivity,
      show 0 ≤ (k:ℝ)^2*u by positivity, show 0 ≤ (k:ℝ)*u^2 by positivity,
      show 0 ≤ (k:ℝ)^2*u^2 by positivity]
  have hlogm_ub : Real.log (m : ℝ) ≤ 44.3 + w := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp [u, w] at *; nlinarith
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  have hlog4m_ub : Real.log ((4 * m : ℕ) : ℝ) ≤ 45.7 + w := by
    have hcast : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast <;> ring
    rw [hcast, Real.log_mul (by norm_num) hm_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hhc_div : (h : ℝ) * 32 / (2 : ℝ) ^ k ≤ 16384 * 32 * ((44.3 + w) / 0.693147) + 32 := by
    rw [hpow2] at hh
    have h1 : (h : ℝ) * 32 / (2 : ℝ) ^ k ≤
        16384 * 32 * (Real.log (m : ℝ) / Real.log 2) + 32 / (2 : ℝ) ^ k := by
      rw [div_le_iff₀ hpow2_pos]
      have : (16384 * 32 * (Real.log (m : ℝ) / Real.log 2) + 32 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
          16384 * (2 : ℝ) ^ k * 32 * (Real.log (m : ℝ) / Real.log 2) + 32 := by
        field_simp
      linarith
    have h2 : Real.log (m : ℝ) / Real.log 2 ≤ (44.3 + w) / 0.693147 := by
      have ha : Real.log (m : ℝ) / Real.log 2 ≤ Real.log (m : ℝ) / 0.693147 :=
        div_le_div_of_nonneg_left hlogm_nn (by norm_num) hlog2_lo.le
      have hb : Real.log (m : ℝ) / 0.693147 ≤ (44.3 + w) / 0.693147 :=
        div_le_div_of_nonneg_right hlogm_ub (by norm_num)
      linarith
    have h3 : (32 : ℝ) / (2 : ℝ) ^ k ≤ 32 := by
      rw [div_le_iff₀ hpow2_pos]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    linarith
  have hlhs_div : ((h : ℝ) * 32 * Real.log ((4 * m : ℕ) : ℝ)) / (2 : ℝ) ^ k ≤
      (16384 * 32 * ((44.3 + w) / 0.693147) + 32) * (45.7 + w) := by
    rw [mul_div_right_comm]
    have h1 := mul_le_mul_of_nonneg_right hhc_div (Real.log_natCast_nonneg (4 * m))
    have h2 := mul_le_mul_of_nonneg_left hlog4m_ub (by positivity : 0 ≤ 16384 * 32 * ((44.3 + w) / 0.693147) + 32)
    linarith
  have hfinal_div : ((h : ℝ) * 32 * Real.log ((4 * m : ℕ) : ℝ)) / (2 : ℝ) ^ k ≤
      Real.sqrt (m : ℝ) / (2 : ℝ) ^ k := by
    have h0 : (16384 * 32 * (44.3 / 0.693147) + 32) * (45.7 : ℝ) ≤ 4036654461 := by norm_num
    have h1 : (16384 * 32 * (44.3 / 0.693147) + 32 + 16384 * 32 / 0.693147 * 45.7 : ℝ) ≤ 4036654461 * 3 / 8 := by norm_num
    have h2 : (16384 * 32 / 0.693147 : ℝ) ≤ 4036654461 / 16 := by norm_num
    have h1w := mul_le_mul_of_nonneg_right h1 hw_nn
    have h2w := mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
    have hpoly : (16384 * 32 * ((44.3 + w) / 0.693147) + 32) * (45.7 + w) ≤
        (4036654461 : ℝ) * (1 + 3*w / 8 + w ^ 2 / 16) := by
      apply le_trans _ (show (4036654461 : ℝ) * (1 + 3*w / 8 + w ^ 2 / 16) ≤ _ from le_rfl)
      norm_num [div_eq_mul_inv] at h0 h1w h2w ⊢
      linarith only [h0,h1w,h2w]
    have h3 : (4036654461 : ℝ) * (1 + 3*w / 8 + w ^ 2 / 16) ≤
        (4036654461 : ℝ) * ((1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2) * (1 + u / 2 + u ^ 2 / 8)) :=
      mul_le_mul_of_nonneg_left hprod_w (by norm_num)
    linarith [mul_assoc (4036654461 : ℝ) (1 + 3 / 2 * (k : ℝ) + (k : ℝ) ^ 2) (1 + u / 2 + u ^ 2 / 8)]
  exact (div_le_div_iff_of_pos_right hpow2_pos).mp hfinal_div

set_option maxHeartbeats 3600000 in
theorem analytic_bound_mod7 {m h : ℕ}
    (hm_lo : 1652555776 ≤ m) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hh_ub : (h : ℝ) ≤ (2 : ℝ) ^ (m.primeFactors.card - 1) *
      Real.sqrt (∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2) + 1)
    (hout10 : ¬ (m.primeFactors.card ≤ 10 ∧ m ≤ 86000000000000))
    (hout11 : ¬ (m.primeFactors.card = 11 ∧ m ≤ 305000000000000))
    (hout12 : ¬ (m.primeFactors.card = 12 ∧ m ≤ 1580000000000000)) :
    (((Nat.primeFactors m).filter (· ≠ 2)).card ≤ 11 ∧
      (h : ℝ) * 28 * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ)) ∨
    (h : ℝ) * 32 * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
  have hfilt : (m.primeFactors.filter (· ≠ 2)) = m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp h2
    subst h2
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  rw [hfilt]
  set r := m.primeFactors.card
  set S := ∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2
  change ¬ (r ≤ 10 ∧ m ≤ 86000000000000) at hout10
  change ¬ (r = 11 ∧ m ≤ 305000000000000) at hout11
  change ¬ (r = 12 ∧ m ≤ 1580000000000000) at hout12
  have hB_of_pow2 : ∀ (B M0 : ℕ), 2 ^ B ≤ M0 → (B : ℝ) ≤ Real.log (M0 : ℝ) / Real.log 2 := by
    intro B M0 hle
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (2 : ℝ) ^ B ≤ (M0 : ℝ) := by exact_mod_cast hle
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    rwa [le_div_iff₀ hlog2]
  by_cases hr8 : r ≤ 8
  · left
    refine ⟨by omega, ?_⟩
    have hm86 : 86000000000000 ≤ m := by omega
    have h2r : (2 : ℝ) ^ (r - 1) ≤ 128 := by
      have : r - 1 ≤ 7 := by omega
      exact (pow_le_pow_right₀ (by norm_num) this).trans (by norm_num)
    have hh28 : (h : ℝ) * 28 ≤ (128 * 28) * Real.sqrt S + 28 := by
      have hsq0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
      nlinarith
    have hx0 : Real.log ((86000000000000 : ℕ) : ℝ) ≤ 32.14 := by
      have := log_ub_of_mul_pow2 (M0 := 86000000000000) (k := 46) (num := 5) (den := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact quad_exp_bound (M0 := 86000000000000) (A := 128 * 28) (B := 0) (C := 28) (C0 := 0)
      (x0_hi := 32.14) (sq_lo := 9273618) (s0_hi := 46.4)
      (by norm_num) hm86 (by norm_num) (by norm_num) (by norm_num) hx0
      (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
      (by simpa using hB_of_pow2 0 86000000000000 (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using sum_sq_log2_trivial hsq) hh28
  · by_cases hr9 : r = 9
    · left
      refine ⟨by omega, ?_⟩
      have hm86 : 86000000000000 ≤ m := by omega
      have hS9 : S ≤ (Real.log (m : ℝ) / Real.log 2 - (26 : ℝ)) ^ 2 + 103.32 :=
        sum_sq_log2_with_B (r := 9) (B := 26) hsq hodd hr9 (by omega) (by omega) (by norm_num [Fin.prod_univ_succ, firstOdd15])
          (by simpa using first14_log2_sq_le 8 (by decide) (by decide))
      have hh28 : (h : ℝ) * 28 ≤ (256 * 28) * Real.sqrt S + 28 := by
        rw [hr9] at hh_ub; norm_num at hh_ub; linarith
      have hx0 : Real.log ((86000000000000 : ℕ) : ℝ) ≤ 32.14 := by
        have := log_ub_of_mul_pow2 (M0 := 86000000000000) (k := 46) (num := 5) (den := 4)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
      exact quad_exp_bound (M0 := 86000000000000) (A := 256 * 28) (B := 26) (C := 28) (C0 := 103.32)
        (x0_hi := 32.14) (sq_lo := 9273618) (s0_hi := 22.8)
        (by norm_num) hm86 (by norm_num) (by norm_num) (by norm_num) hx0
        (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
        (by simpa using hB_of_pow2 26 86000000000000 (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hS9 hh28
    · by_cases hr10 : r = 10
      · left
        refine ⟨by omega, ?_⟩
        have hm86 : 86000000000000 ≤ m := by omega
        have hS10 : S ≤ (Real.log (m : ℝ) / Real.log 2 - (31 : ℝ)) ^ 2 + 128.32 :=
          sum_sq_log2_with_B (r := 10) (B := 31) hsq hodd hr10 (by omega) (by omega) (by norm_num [Fin.prod_univ_succ, firstOdd15])
            (by simpa using first14_log2_sq_le 9 (by decide) (by decide))
        have hh28 : (h : ℝ) * 28 ≤ (512 * 28) * Real.sqrt S + 28 := by
          rw [hr10] at hh_ub; norm_num at hh_ub; linarith
        have hx0 : Real.log ((86000000000000 : ℕ) : ℝ) ≤ 32.14 := by
          have := log_ub_of_mul_pow2 (M0 := 86000000000000) (k := 46) (num := 5) (den := 4)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          linarith
        exact quad_exp_bound (M0 := 86000000000000) (A := 512 * 28) (B := 31) (C := 28) (C0 := 128.32)
          (x0_hi := 32.14) (sq_lo := 9273618) (s0_hi := 19.12)
          (by norm_num) hm86 (by norm_num) (by norm_num) (by norm_num) hx0
          (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
          (by simpa using hB_of_pow2 31 86000000000000 (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hS10 hh28
      · by_cases hr11 : r = 11
        · left
          refine ⟨by omega, ?_⟩
          have hm305 : 305000000000000 ≤ m := by omega
          have hS11 : S ≤ (Real.log (m : ℝ) / Real.log 2 - (36 : ℝ)) ^ 2 + 153.32 :=
            sum_sq_log2_with_B (r := 11) (B := 36) hsq hodd hr11 (by omega) (by omega) (by norm_num [Fin.prod_univ_succ, firstOdd15])
              (by simpa using first14_log2_sq_le 10 (by decide) (by decide))
          have hh28 : (h : ℝ) * 28 ≤ (1024 * 28) * Real.sqrt S + 28 := by
            rw [hr11] at hh_ub; norm_num at hh_ub; linarith
          have hx0 : Real.log ((305000000000000 : ℕ) : ℝ) ≤ 33.38 := by
            have := log_ub_of_mul_pow2 (M0 := 305000000000000) (k := 48) (num := 11) (den := 10)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            linarith
          exact quad_exp_bound (M0 := 305000000000000) (A := 1024 * 28) (B := 36) (C := 28) (C0 := 153.32)
            (x0_hi := 33.38) (sq_lo := 17464249) (s0_hi := 17.36)
            (by norm_num) hm305 (by norm_num) (by norm_num) (by norm_num) hx0
            (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
            (by simpa using hB_of_pow2 36 305000000000000 (by norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hS11 hh28
        · by_cases hr12 : r = 12
          · right
            have hm1580 : 1580000000000000 ≤ m := by omega
            have hS12 : S ≤ (Real.log (m : ℝ) / Real.log 2 - (41 : ℝ)) ^ 2 + 180.88 :=
              sum_sq_log2_with_B (r := 12) (B := 41) hsq hodd hr12 (by omega) (by omega) (by norm_num [Fin.prod_univ_succ, firstOdd15])
                (by simpa using first14_log2_sq_le 11 (by decide) (by decide))
            have hh32 : (h : ℝ) * 32 ≤ (2048 * 32) * Real.sqrt S + 32 := by
              rw [hr12] at hh_ub; norm_num at hh_ub; linarith
            have hx0 : Real.log ((1580000000000000 : ℕ) : ℝ) ≤ 35.07 := by
              have := log_ub_of_mul_pow2 (M0 := 1580000000000000) (k := 51) (num := 71) (den := 100)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              linarith
            exact quad_exp_bound (M0 := 1580000000000000) (A := 2048 * 32) (B := 41) (C := 32) (C0 := 180.88)
              (x0_hi := 35.07) (sq_lo := 39749213) (s0_hi := 16.53)
              (by norm_num) hm1580 (by norm_num) (by norm_num) (by norm_num) hx0
              (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
              (by simpa using hB_of_pow2 41 1580000000000000 (by norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hS12 hh32
          · by_cases hr13 : r = 13
            · right
              have hm13 : 6541380665835015 ≤ m := by
                have := prod_first_le hsq hodd (k := 13) (by decide) (by omega)
                have heq : (firstOdd15.take 13).prod = 6541380665835015 := by decide
                rwa [heq] at this
              have hS13 : S ≤ (Real.log (m : ℝ) / Real.log 2 - (47 : ℝ)) ^ 2 + 211.13 :=
                sum_sq_log2_with_B (r := 13) (B := 47) hsq hodd hr13 (by omega) (by omega) (by norm_num [Fin.prod_univ_succ, firstOdd15])
                  (by simpa using first14_log2_sq_le 12 (by decide) (by decide))
              have hh32 : (h : ℝ) * 32 ≤ (4096 * 32) * Real.sqrt S + 32 := by
                rw [hr13] at hh_ub; norm_num at hh_ub; linarith
              have hx0 : Real.log ((6541380665835015 : ℕ) : ℝ) ≤ 36.49 := by
                have := log_ub_of_mul_pow2 (M0 := 6541380665835015) (k := 53) (num := 3) (den := 4)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                linarith
              exact quad_exp_bound (M0 := 6541380665835015) (A := 4096 * 32) (B := 47) (C := 32) (C0 := 211.13)
                (x0_hi := 36.49) (sq_lo := 80878802) (s0_hi := 15.60)
                (by norm_num) hm13 (by norm_num) (by norm_num) (by norm_num) hx0
                (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
                (by simpa using hB_of_pow2 47 6541380665835015 (by norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hS13 hh32
            · by_cases hr14 : r = 14
              · right
                have hm14 : 307444891294245705 ≤ m := by
                  have := prod_first_le hsq hodd (k := 14) (by decide) (by omega)
                  have heq : (firstOdd15.take 14).prod = 307444891294245705 := by decide
                  rwa [heq] at this
                have hS14 : S ≤ (Real.log (m : ℝ) / Real.log 2 - (52 : ℝ)) ^ 2 + 241.38 :=
                  sum_sq_log2_with_B (r := 14) (B := 52) hsq hodd hr14 (by omega) (by omega) (by norm_num [Fin.prod_univ_succ, firstOdd15])
                    (by simpa using first14_log2_sq_le 13 (by decide) (by decide))
                have hh32 : (h : ℝ) * 32 ≤ (8192 * 32) * Real.sqrt S + 32 := by
                  rw [hr14] at hh_ub; norm_num at hh_ub; linarith
                have hx0 : Real.log ((307444891294245705 : ℕ) : ℝ) ≤ 40.90 := by
                  have := log_ub_of_mul_pow2 (M0 := 307444891294245705) (k := 59) (num := 1) (den := 1)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  linarith
                exact quad_exp_bound (M0 := 307444891294245705) (A := 8192 * 32) (B := 52) (C := 32) (C0 := 241.38)
                  (x0_hi := 40.90) (sq_lo := 554477133) (s0_hi := 17.05)
                  (by norm_num) hm14 (by norm_num) (by norm_num) (by norm_num) hx0
                  (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num)
                  (by simpa using hB_of_pow2 52 307444891294245705 (by norm_num))
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  hS14 hh32
              · right
                have hr15 : 15 ≤ r := by omega
                have hStriv := sum_sq_log2_trivial hsq
                have hsqrt_le : Real.sqrt S ≤ Real.log (m : ℝ) / Real.log 2 := by
                  rw [Real.sqrt_le_iff]
                  exact ⟨div_nonneg (Real.log_natCast_nonneg m) (Real.log_pos (by norm_num)).le, hStriv⟩
                have hh32 : (h : ℝ) * 32 ≤ (2 : ℝ) ^ (r - 1) * 32 * (Real.log (m : ℝ) / Real.log 2) + 32 := by
                  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by positivity
                  nlinarith
                exact r_ge_15_bound hsq hodd rfl hr15 hh32

end A309129Cutoff

theorem OMA.solution : OMA.R_oeis_a309129_R3_H2_R1.H2 := by
  intro m hm hsq h8 ht
  by_cases hle86 : m ≤ 86000000000000
  · obtain ⟨j, t, u, v, hjlo, hjhi, htj, hu, hv, hA2, hlt4, huv, hrel⟩ :=
      A309129Param.dyadic hm hle86 hsq h8 ht
    exact A309129Mod7Sieve.param_mod7_of_dyadic hm hle86 hjlo hjhi htj hu hv hA2 hlt4 huv hrel ht
  · have hgt86 : 86000000000000 < m := by omega
    have hmlo : 1652555776 ≤ m := by omega
    have hodd : m % 2 = 1 := by omega
    have hout10 : ¬ (m.primeFactors.card ≤ 10 ∧ m ≤ 86000000000000) := by omega
    have hout11 : ¬ (m.primeFactors.card = 11 ∧ m ≤ 305000000000000) :=
      fun h => A309129HighR.high_r11_r12_false hgt86 hodd hsq ht (Or.inl h)
    have hout12 : ¬ (m.primeFactors.card = 12 ∧ m ≤ 1580000000000000) :=
      fun h => A309129HighR.high_r11_r12_false hgt86 hodd hsq ht (Or.inr h)
    let S : ℝ := ∑ q ∈ m.primeFactors, (Real.log (q : ℝ) / Real.log 2) ^ 2
    let target : ℝ := (2 : ℝ) ^ (m.primeFactors.card - 1) * Real.sqrt S
    let h : ℕ := max 1 ⌈target⌉₊
    have hh_pos : 0 < h := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have htarget_nn : 0 ≤ target := by dsimp [target]; positivity
    have htarget_le_h : target ≤ (h : ℝ) := by
      have h1 : target ≤ (⌈target⌉₊ : ℝ) := Nat.le_ceil target
      have h2 : (⌈target⌉₊ : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_max_right 1 ⌈target⌉₊
      exact h1.trans h2
    have hh_ub : (h : ℝ) ≤ target + 1 := by
      dsimp [h]
      rcases le_total 1 ⌈target⌉₊ with hle | hle
      · rw [max_eq_right hle]
        exact (Nat.ceil_lt_add_one htarget_nn).le
      · rw [max_eq_left hle]
        push_cast; linarith
    have hbound := A309129Cutoff.analytic_bound_mod7 hmlo hsq hodd hh_ub hout10 hout11 hout12
    have hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < m →
        ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ)) := by
      rintro p hp ho h4 ⟨t, ht', he⟩
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
      push_cast at hh
      let : Fact p.Prime := ⟨hp⟩
      apply ht.2 p hp ho (by nlinarith)
      · intro hd
        rw [(ZMod.natCast_eq_zero_iff m p).mpr hd, add_zero] at hh
        exact ht' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero hh))
      · exact ⟨t, by push_cast; linear_combination -hh⟩
    have hcard : ∀ X : ℕ, Real.sqrt (m : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
          ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) →
        (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (m : ℝ)) := by
      intro X hX P hP
      have hXpos : 0 < X := by
        have hs : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
        have hXR : (0 : ℝ) < (X : ℝ) := by linarith
        exact_mod_cast hXR
      have hc := A309129Mod7.count_split_mod7 hmlo hsq h8 ht hXpos P hP
      have hfac_nn : 0 ≤ Real.pi * ((X : ℝ) / Real.sqrt (m : ℝ)) := by positivity
      have hmul : Real.pi * target * ((X : ℝ) / Real.sqrt (m : ℝ)) ≤
          Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_right htarget_le_h hfac_nn
        linarith
      exact hc.trans hmul
    exact A003171DetBridge.contra_large_3171 hmlo hh_pos hno hcard hbound
